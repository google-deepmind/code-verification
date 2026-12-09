/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.Keygen.BootBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.PqPartyInvN -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RelPure -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.EquationalTheory.DiffieHellman
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Random
import DY.Actions.ProtocolEvent
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Proofs.Refinement.LemmasPure
import Symbolic.Proofs.Keygen.SemFix
import Symbolic.Proofs.Keygen.MultiKeySetup
import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.TR.Leaks
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj
import Symbolic.Proofs.Swarm.SharedLowHelpers

/-!
# Shared Environment, Setup Layout, Break/Invert, and Leak Slot for `ExplainsKeygen` (`S03a`)

Provides the common foundation shared across all directory-opaque `keygen` refinement slots
(`SlotInit`, `SlotSend`, `SlotRecvW`, `SlotRecvProm`, `RecvPrekeyN`, `MilestoneN0`, and
`RefinementKeygen`) for arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary `ValidAddressPair`:

1. Address-parametric directory invariants (`PartyInvFor`, `PqBobInvFor`, `PqDirInvFor`) and
   post-boot functional contract `PostBootCliCorrectFor` over `AddressParamDefs`.
2. Full `setupTraceN` layout (`setupTraceN_full_layout`) covering all Alice and Bob pre-keys
   (IK, SPK, LR-Kyber, `nA`/`nB` OPKs, `nA`/`nB` OT-Kybers) and `ks_fresh_of_explains`.
3. `ExplainsKeygen` & `¬ ReadCollisionKeygen` step algebra (initial witness, rejected runs,
   environment extensions, `gamma` helpers).
4. Shared trace/record coupling invariants (`RecordEntryInvKg`, `TrRecordStateInvKg`,
   `BobPreKeyTrackInvKg`, `VisStampsLtKg`, `TRNsBoundKg`) preserved by all non-session appends.
5. Complete `breakDH`, `breakKEM`, `invertDH` (all setup + post-boot), `invertKEM` (all
   `2 + nA + nB` Kyber keys), and `LeaksFromKeygen` (all `PartyPreKeyInDir` pre-keys + all
   `KeyInRecord` session secrets via `exposeKey`/`exposeSpqr`/`exposeSkipped`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotEnv

open scoped DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open Arm64.Process (initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey SenderChain SessionState SignalMessage
)
open CryptoGames.LibsignalSessionApi (PendingKyberPreKey PendingPreKey Session)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras UnreachedPqxdhPrimitives
  djbKey encodeRecordUnderExtras initiateTapeLen pqxdhSpqrSession wirePrekey wireWhisper
)
open CryptoVerification.SignalSession (
  Address DirReadEquiv FsReadEquiv Inputs InputsFsValid Outcome OutcomeDirReadEquiv PqParty
  PqSessionMatches baseKeysFile cliProcessInputs coinsFile encodeDirForNoEmptyBaseKeys
  encodeKeygenOutFor encodePublicDir fileCapBytes filesOf identityFile isPublicPath
  lastResortKyberPreKeyFile maxPlaintextBytes oneTimeKyberPreKeyFile oneTimePreKeyFile
  pqKeygenModel realPEParams sessionFile signedPreKeyFile stdinCapBytes
)
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace TraceEntryHas Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics PreKeyFields Step StepsWF VisByteLayout VisEntry
  allFuns concretizeAll concretizeDhPk concretizeKemPk concretizeLit concretizeRandom ecKey
  exposures gamma gamma' kemFuns kyberKey lastSent litFuns litOf newIndices parsePreKey
  pqExposureAt pubBytes randTerm runSteps sessionBaseKeys stepIn stepView trExposureAt vec32
)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot PqFieldsMatch addrOfPair emptyDir peerOfPair preKeyOfBody? sessionPathOfPair
)
open DY.Libsignal.Composed.Refinement.Keygen (
  BundlePreKeyIdsKg CliCallKg CliEventKg CliTurnKg CollisionAfterExplainedPrefixKeygen
  EnvMatchesKeygen ExplainsKeygen ExternContractsHoldKeygen GhostWFKeygen InvertsGuardedKeygen
  KeygenBoot KeygenSetup KeygenSetupWF KeyInDirKeygen LeaksFromKeygen MatchesEventsAtKeygen
  MatchesEventsKeygen ModelRunWFN PartyPreKeyInDir PartyPublicMatches ReadCollisionKeygen
  RealPrimsMatchKg RunMatchesKeygen RunRejectedKg StepReadsCollisionOnKeygen StepsStateFaithfulN
  activeBobBaseKeyKg allKeygenKemSeeds availableStatesKeygen bobDoneBaseKeysKg bobDoneLrBaseKeysKg
  bobDonePqPksKg genPrekeyPairs invertEntryKg keygenCoinsLen keygenIkSec keygenLrKyberNonce
  keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce keygenOtKyberSeed keygenRegId keygenSpkNonce
  keygenSpkSec nextBobBaseKeyKg nextBundleIdsKg partyKemSeeds pinPeerIdentity realKemPk
  realOpaqueSem realXeddsaSignSym runTraceN samePath scrubDir sentBodyKg setupActN setupRandomsAtN
  setupTraceN storedStatesN
)
open DY.Libsignal.HwEvents (EnvEvent RunEvent)
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState opkUsedB)
open DY.Libsignal.Rust (ChainRec KeyInRecord RecordRec SessionRec recordBytes)
open DY.Libsignal.TripleRatchet (TREvent TRState isCurrentSnapshot)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  NoMatchSessionFilePureFor OutcomeMatchesModelExceptPathFor PqxdhPartyInSpecDomainFor
  ReachablePqxdhSessionFor ValidAddressPair addrOfParty pqInitInputsFor pqInitModelFor
  pqRecvInputsFor pqRecvPrekeyModelFor pqRecvWhisperModelFor pqSendInputsFor pqSendModelFor
  pqxdhExpectedOutcomeFor pqxdhSessionParamsFor
)
open Symbolic.Proofs.Keygen.BootBridge (
  KeygenRunMatchesModel keygenBoot_establishes_pqDirInv keygenBoot_publicMatches
)
open Symbolic.Proofs.Keygen.MultiKeySetup (setupRandomsN_length setupTraceN_reachable)
open Symbolic.Proofs.Keygen.PqPartyInvN (
  PartyInvN PqBobInvN PqDirInvN coinsOfParty dirReadEquiv_refl dirReadEquiv_symm
  dirReadEquiv_trans encodeDirForAddrs encodeDirForAddrs_norm_nodup expectedKyberKey
  isPublicPath_false_of_head_ne n_le_100_of_coinsOfParty normalizePath_identityFile_of_valid
  normalizePath_sessionFile_of_valid not_isBaseKeysPath_of_head_ne
  partyPublicMatches_of_agree_public partyTagOf peerIkSecOf records_of_partyInvN
  validCliAddress_of_peerOfPair
)
open Symbolic.Proofs.Keygen.SemFix (realOpaqueSem_ready)
open Symbolic.Swarm.CREF (COooAll SpqrOooBounded)
open Symbolic.Swarm.CREF.Cli (
  RegularFileList encodeRecordX_ne_nil filesOf_eq_none_of_forall_ne filesOf_eq_optFold
  filesOf_eq_some_of_mem_nodup head_norm_dir_nat_suf normalizePath_dir_nat_suf normalizePath_two
  regularFile_root regularFile_two
)
open Symbolic.Swarm.CREF.TR (
  AppendsOnlyExposure EvE NetE RndE Runs StE StateRel TRKeyShape
  at?_append_eq at?_append_eq_of_proj at?_append_of_lt at?_append_self
  eraseSkipped eraseUnmodelled exposeKey_appendsOnlyExposure exposeKey_next_eq
  exposeSkipped_appendsOnlyExposure exposeSkipped_next_eq exposeSpqr_appendsOnlyExposure
  exposeSpqr_next_eq getLocalState_fst getLocalState_fst_of_appendsOnlyExposure
  isCurrentSnapshot_of_appendsOnlyExposure keyInRecord_of_recordBytes_eq newIndices_nil_append
  runs_registerIdentity_a runs_registerIdentity_b serializedKey sessionOf setupTr1 setupTr2
  setupTr2_length visOf_exposeKey_ckr visOf_exposeKey_cks visOf_exposeKey_dhs
  visOf_exposeKey_rk visOf_exposeSkipped visOf_exposeSpqr
)
open Symbolic.Swarm.CREF.TR.Pure (
  slots_NonEmptyV1Q slots_RecordCanonical_Q slots_RecordInScopeP slots_RecordScopeP
)

abbrev TrStE :=
  DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState)

private abbrev PqStE :=
  DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState)

private abbrev TrEvE := DY.ProtocolEvent.ExecEntryT TREvent

private abbrev PqEvE := DY.ProtocolEvent.ExecEntryT PQXDHEvent

/-! ## 1. Address-Parametric `PartyInvFor` / `PqDirInvFor` and `PostBootCliCorrectFor` -/

/-- Address-parametric per-party directory invariant for `keygen`-bootstrapped runs
(`0 ≤ nA, nB ≤ 100`, arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`), identical to
`PqPartyInvN.PartyInvN` except using `ReachablePqxdhSessionFor P ks.aliceAddr ks.bobAddr`. -/
structure PartyInvFor (interp : ExternInterpretation) (P : PEParams) (ks : KeygenSetup)
    (accepted : List HwBytes) (p : Participant) (st : PqParty) (d : DirectorySnapshot) : Prop where
  party_eq : st.party = partyTagOf ks p
  me_eq :
    let (coins, _) := coinsOfParty ks p
    st.me = ⟨toByteVec 32 (keygenIkSec coins), keygenRegId coins⟩
  peerId_eq :
    st.peerId = some ⟨⟨toByteVec 32 (pubBytes interp (peerIkSecOf ks p))⟩⟩
  signed_eq :
    let (coins, _) := coinsOfParty ks p
    let spkSec := keygenSpkSec coins
    let spkSig := realXeddsaSignSym (keygenIkSec coins) (keygenSpkNonce coins)
      (0x05#8 :: pubBytes interp spkSec)
    st.signed = [(1#32, ⟨toByteVec 32 spkSec, toByteVec 64 spkSig, 0#64⟩)]
  oneTime_len :
    let (_, n) := coinsOfParty ks p
    st.oneTime.length = n
  oneTime_entries :
    let (coins, n) := coinsOfParty ks p
    ∀ k, k < n →
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec coins k))) ∨
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), none)
  kyberOneTime_len :
    let (_, n) := coinsOfParty ks p
    st.kyberOneTime.length = n
  kyberOneTime_entries :
    let (coins, n) := coinsOfParty ks p
    ∀ k, k < n →
      st.kyberOneTime[k]? =
        some (BitVec.ofNat 32 (k + 2),
          some (expectedKyberKey (keygenIkSec coins) (keygenOtKyberSeed coins k)
            (keygenOtKyberNonce coins k))) ∨
      st.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), none)
  kyberLastResort_inv :
    let (coins, _) := coinsOfParty ks p
    ∃ seen,
      st.kyberLastResort =
        [(1#32, expectedKyberKey (keygenIkSec coins) (keygenLrKyberSeed coins)
          (keygenLrKyberNonce coins), seen)] ∧
      (∀ q ∈ seen, q.1 = 1#32) ∧
      (p = ks.bob →
        ∀ bk : HwBytes, bk ∈ accepted ↔
          ∃ v : List.Vector (BitVec 8) 32, bk = djbKey v ∧ (1#32, v) ∈ seen)
  session_reach : ∀ x g, st.session = some (x, g) →
    (∃ g₀, ReachablePqxdhSessionFor P ks.aliceAddr ks.bobAddr st.me x g₀ ∧
      g₀.party = g.party ∧ g₀.session = g.session) ∧
    g.party = st.party
  dir_read_equiv :
    DirReadEquiv d
      (filesOf (encodeDirForAddrs P
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st))
  public_matches :
    let (coins, n) := coinsOfParty ks p
    PartyPublicMatches interp (realOpaqueSem interp) coins n d

/-- Address-parametric responder directory invariant accounting for `bobOff` quarantine. -/
@[expose] def PqBobInvFor (interp : ExternInterpretation) (P : PEParams) (ks : KeygenSetup)
    (accepted : List HwBytes) (bobOff : Bool) (stB : PqParty) (d : DirectorySnapshot) : Prop :=
  if bobOff then
    ∃ d₀, PartyInvFor interp P ks accepted ks.bob stB d₀ ∧
      ∀ q, samePath q (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) = false →
        d q = d₀ q
  else
    PartyInvFor interp P ks accepted ks.bob stB d

/-- Address-parametric two-party CLI directory invariant for `keygen`-bootstrapped turns. -/
@[expose] def PqDirInvFor (interp : ExternInterpretation) (P : PEParams) (ks : KeygenSetup)
    (t : CliTurnKg) (accepted : List HwBytes) : Prop :=
  (∃ stA, PartyInvFor interp P ks accepted ks.alice stA (t.dirs ks.alice)) ∧
  (∃ stB, PqBobInvFor interp P ks accepted t.bobOff stB (t.dirs ks.bob)) ∧
  (∀ p, p ≠ ks.alice → p ≠ ks.bob → t.dirs p = emptyDir)

theorem partyInvFor_of_partyInvN_session_none {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} {accepted : List HwBytes} {p : Participant} {st : PqParty}
    {d : DirectorySnapshot}
    (h : PartyInvN interp P ks accepted p st d) (hs : st.session = none) :
    PartyInvFor interp P ks accepted p st d where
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

private theorem indexed_keys_nodup_for {α : Type} {l : List (BitVec 32 × α)} {n base : Nat}
    (hlen : l.length = n) (hn : base + n < 2 ^ 32)
    (hent : ∀ k, k < n → ∃ v, l[k]? = some (BitVec.ofNat 32 (k + base), v)) :
    (l.map Prod.fst).Nodup := by
  have hmap : l.map Prod.fst = (List.range n).map fun k => BitVec.ofNat 32 (k + base) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
    have hin : i < n := by simpa [hlen] using hi
    obtain ⟨v, hv⟩ := hent i hin
    have hgi : l[i]'(by omega) = (BitVec.ofNat 32 (i + base), v) := by
      have h1 : l[i]? = some (l[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [h1] at hv
      exact Option.some.inj hv
    simp [hgi]
  rw [hmap]
  refine List.Nodup.map_on (fun a ha b hb heq => ?_) List.nodup_range
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  have hval := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at hval
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  omega

theorem partyInvFor_keys_nodup {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvFor interp P ks accepted p st d) :
    (st.signed.map Prod.fst).Nodup ∧ (st.oneTime.map Prod.fst).Nodup ∧
      (st.kyberOneTime.map Prod.fst).Nodup ∧ (st.kyberLastResort.map Prod.fst).Nodup := by
  have hn := n_le_100_of_coinsOfParty hwf p
  rcases hc : coinsOfParty ks p with ⟨coins, n⟩
  rw [hc] at hn
  have hsig := h.signed_eq; rw [hc] at hsig
  have hotl := h.oneTime_len; rw [hc] at hotl
  have hote := h.oneTime_entries; rw [hc] at hote
  have hkotl := h.kyberOneTime_len; rw [hc] at hkotl
  have hkote := h.kyberOneTime_entries; rw [hc] at hkote
  have hklr := h.kyberLastResort_inv; rw [hc] at hklr
  obtain ⟨seen, hklr_eq, _⟩ := hklr
  refine ⟨by rw [hsig]; simp, ?_, ?_, by rw [hklr_eq]; simp⟩
  · exact indexed_keys_nodup_for (base := 1) hotl (by omega) fun k hk => by
      rcases hote k hk with h1 | h1
      · exact ⟨_, h1⟩
      · exact ⟨_, h1⟩
  · exact indexed_keys_nodup_for (base := 2) hkotl (by omega) fun k hk => by
      rcases hkote k hk with h1 | h1
      · exact ⟨_, h1⟩
      · exact ⟨_, h1⟩

private theorem regularFileList_encodeDirForAddrs_for (W : PEParams) (myAddr : Address)
    {peerAddr : Address} (hpeer : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress peerAddr)
    (st : PqParty) : RegularFileList (encodeDirForAddrs W myAddr peerAddr st) := by
  intro f hf; unfold encodeDirForAddrs at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · cases hp : st.peerId with
    | none => simp [hp] at h
    | some k => simp only [hp, List.mem_singleton] at h; subst h; exact regularFile_two (normalizePath_identityFile_of_valid hpeer) (by decide) _ (List.mem_singleton.mpr rfl)
  · cases hs : st.session with
    | none => simp [hs] at h
    | some xg => simp only [hs, List.mem_singleton] at h; subst h; exact regularFile_two (normalizePath_sessionFile_of_valid hpeer) (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩; exact regularFile_two (by simpa [signedPreKeyFile] using normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "") i.toNat (by decide) (by decide) (by decide) (by decide)) (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩; exact regularFile_two (by simpa [oneTimePreKeyFile] using normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "") i.toNat (by decide) (by decide) (by decide) (by decide)) (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩; exact regularFile_two (by simpa [oneTimeKyberPreKeyFile] using normalizePath_dir_nat_suf (d := "one-time-kyber-pre-keys") (suf := "") i.toNat (by decide) (by decide) (by decide) (by decide)) (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨l, ⟨⟨i, _, seen⟩, _, rfl⟩, hl⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact regularFile_two (by simpa [lastResortKyberPreKeyFile] using normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat (by decide) (by decide) (by decide) (by decide)) (by decide) _ (List.mem_singleton.mpr rfl)
    · split_ifs at hl'
      · cases hl'
      · rw [List.mem_singleton.mp hl']; exact regularFile_two (by simpa [baseKeysFile] using normalizePath_dir_nat_suf (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat (by decide) (by decide) (by decide) (by decide)) (by decide) _ (List.mem_singleton.mpr rfl)

private theorem head_ne_sessions_of_dir_nat_suf (d suf : String) (n : Nat)
    (hd1 : '/' ∉ d.toList) (hd2 : d.isEmpty = false) (hd3 : (d != ".") = true)
    (hs1 : '/' ∉ suf.toList) (hne : d ≠ "sessions") :
    (Arm64.normalizePath (d ++ "/" ++ toString n ++ suf)).head? ≠ some "sessions" := by
  rw [head_norm_dir_nat_suf d suf n hd1 hd2 hd3 hs1]; intro h; exact hne (Option.some.inj h)

private theorem encodeDirForAddrs_head_ne_sessions {W : PEParams} {myAddr : Address}
    {peerAddr : Address} (hpeer : DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress peerAddr)
    {st : PqParty} (hsess : st.session = none) {f : String × HwBytes}
    (hf : f ∈ encodeDirForAddrs W myAddr peerAddr st) :
    (Arm64.normalizePath f.1).head? ≠ some "sessions" := by
  unfold encodeDirForAddrs at hf
  simp only [hsess, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ | ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hfl⟩
  · dsimp only; decide
  · dsimp only; decide
  · dsimp only; decide
  · cases hpid : st.peerId with
    | none => simp [hpid] at h
    | some _ => simp only [hpid, List.mem_singleton] at h; subst h; dsimp only; rw [normalizePath_identityFile_of_valid hpeer]; simp
  · simpa [signedPreKeyFile] using head_ne_sessions_of_dir_nat_suf "signed-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa [oneTimePreKeyFile] using head_ne_sessions_of_dir_nat_suf "one-time-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa [oneTimeKyberPreKeyFile] using head_ne_sessions_of_dir_nat_suf "one-time-kyber-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide)
  · rcases List.mem_cons.mp hfl with rfl | htail
    · simpa [lastResortKyberPreKeyFile] using head_ne_sessions_of_dir_nat_suf "last-resort-kyber-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide)
    · split at htail
      · cases htail
      · rw [List.mem_singleton] at htail; subst htail
        simpa [baseKeysFile] using head_ne_sessions_of_dir_nat_suf "last-resort-kyber-pre-keys" ".base-keys" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide)

theorem dir_sessionPathOfPair_of_partyInvFor {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvFor interp P ks accepted p st d) :
    d (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) =
      st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g := by
  have hpeer := validCliAddress_of_peerOfPair hwf p
  obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvFor_keys_nodup hwf h
  have hnd := encodeDirForAddrs_norm_nodup P (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p) hpeer st hsig hot hkot hklr
  have hreg := regularFileList_encodeDirForAddrs_for P (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p) hpeer st
  have hsh : (Arm64.normalizePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p)).head? = some "sessions" := by
    unfold sessionPathOfPair; rw [normalizePath_sessionFile_of_valid hpeer]; rfl
  rw [h.dir_read_equiv.1 _ (isPublicPath_false_of_head_ne hsh (by decide)) (not_isBaseKeysPath_of_head_ne hsh (by decide))]
  cases hsess : st.session with
  | some xg => exact filesOf_eq_some_of_mem_nodup hreg hnd (by unfold encodeDirForAddrs sessionPathOfPair; simp [hsess]) rfl
  | none => exact filesOf_eq_none_of_forall_ne hreg fun f hf heq => encodeDirForAddrs_head_ne_sessions hpeer hsess hf (by rw [← heq, hsh])

theorem records_of_partyInvFor {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {t : CliTurnKg}
    {p : Participant} {st : PqParty} (h : PartyInvFor interp P ks accepted p st (t.dirs p)) :
    t.records ks p = st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g := by
  unfold CliTurnKg.records; rw [dir_sessionPathOfPair_of_partyInvFor hwf h]
  cases st.session with | none => rfl | some xg => simp [encodeRecordX_ne_nil xg.1 xg.2]

theorem wfPqFor_of_partyInvFor {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvFor interp P ks accepted p st d)
    (hbnd : DY.Libsignal.Composed.Refinement.Keygen.FilesBoundedKg d)
    (hcap : ∀ f ∈ encodeDirForAddrs P (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p)
        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr p) st,
      (∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ CryptoVerification.SignalSession.fileCapBytes) :
    PqxdhPartyInSpecDomainFor P ks.aliceAddr ks.bobAddr st := by
  have hpeer := validCliAddress_of_peerOfPair hwf p
  let myAddr := addrOfPair ks.alice ks.aliceAddr ks.bobAddr p
  let peerAddr := peerOfPair ks.alice ks.aliceAddr ks.bobAddr p
  obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvFor_keys_nodup hwf h
  have hnd := encodeDirForAddrs_norm_nodup P myAddr hpeer st hsig hot hkot hklr
  have hreg := regularFileList_encodeDirForAddrs_for P myAddr hpeer st
  have hmem_or_empty_bk : ∀ f ∈ LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor P ks.aliceAddr ks.bobAddr st,
      f ∈ encodeDirForAddrs P myAddr peerAddr st ∨ ∃ i, f = (baseKeysFile i, []) := by
    intro f hf
    have hmy : addrOfParty ks.aliceAddr ks.bobAddr st.party = myAddr := by
      by_cases hpa : p = ks.alice <;> simp [myAddr, addrOfPair, addrOfParty, h.party_eq, partyTagOf, hpa]
    have hpr : addrOfParty ks.aliceAddr ks.bobAddr st.party.other = peerAddr := by
      by_cases hpa : p = ks.alice <;> simp [peerAddr, peerOfPair, addrOfParty, h.party_eq, partyTagOf, Party.other, hpa]
    unfold LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor at hf; dsimp only at hf; rw [hmy, hpr] at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_flatten, or_assoc] at hf
    rcases hf with rfl | rfl | rfl | h1 | h1 | h1 | h1 | h1 | ⟨l, ⟨⟨i, k, seen⟩, hmem_klr, rfl⟩, hfl⟩
    · exact Or.inl <| by unfold encodeDirForAddrs; simp [Symbolic.Swarm.CREF.Cli.cliTextBytes_eq_signalTextBytes]
    · exact Or.inl <| by unfold encodeDirForAddrs; simp
    · exact Or.inl <| by unfold encodeDirForAddrs; simp
    · cases hp : st.peerId with
      | none => simp [hp] at h1
      | some _ => exact Or.inl <| by unfold encodeDirForAddrs; simp_all
    · cases hs : st.session with
      | none => simp [hs] at h1
      | some _ => exact Or.inl <| by unfold encodeDirForAddrs; simp_all
    · exact Or.inl <| by unfold encodeDirForAddrs; simp [h1]
    · rcases h1 with ⟨⟨a, b⟩, hab, rfl⟩
      exact Or.inl <| by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inr ⟨(a, b), hab, rfl⟩))
    · rcases h1 with ⟨⟨a, b⟩, hab, rfl⟩
      exact Or.inl <| by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨(a, b), hab, rfl⟩)
    · rcases List.mem_cons.mp hfl with rfl | hfl'
      · exact Or.inl <| by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_flatten, List.mem_map]; exact Or.inr ⟨_, ⟨(i, k, seen), hmem_klr, rfl⟩, List.mem_cons_self ..⟩
      · rw [List.mem_singleton] at hfl'; subst hfl'
        cases hse : seen with
        | nil => exact Or.inr ⟨i, by simp [CryptoVerification.SignalSession.baseKeysBytes]⟩
        | cons hd tl => exact Or.inl <| by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_flatten, List.mem_map]; exact Or.inr ⟨_, ⟨(i, k, hd :: tl), hse ▸ hmem_klr, rfl⟩, by simp⟩
  refine ⟨fun x g hsess => ?_, fun f hf => ?_, hsig, hot, hkot, hklr⟩
  · obtain ⟨hreach, hpty⟩ := h.session_reach x g hsess
    have hdir_eq := dir_sessionPathOfPair_of_partyInvFor hwf h; rw [hsess, Option.map_some] at hdir_eq
    exact ⟨hreach, hpty, hbnd _ _ hdir_eq⟩
  · rcases hmem_or_empty_bk f hf with hf | ⟨i, rfl⟩
    · refine ⟨?_, hcap f hf⟩
      by_cases hbk : ∀ i, f.1 ≠ baseKeysFile i
      · have hle := hcap f hf hbk; unfold CryptoVerification.SignalSession.fileCapBytes at hle; omega
      · push Not at hbk; obtain ⟨i, hfi⟩ := hbk
        have hbi := h.dir_read_equiv.2 i
        have hval : filesOf (encodeDirForAddrs P myAddr peerAddr st) (baseKeysFile i) = some f.2 := by
          rw [← hfi]; exact filesOf_eq_some_of_mem_nodup hreg hnd hf rfl
        rw [hval] at hbi
        cases hd : d (baseKeysFile i) with
        | none => rw [hd] at hbi; have hnil : f.2 = [] := (by simpa using hbi.symm); rw [hnil]; decide
        | some bs => rw [hd] at hbi; have heq : bs = f.2 := (by simpa using hbi); exact heq ▸ hbnd _ _ hd
    · exact ⟨by dsimp only; decide, fun hnbk => False.elim (hnbk i rfl)⟩

private theorem encodeDirForAddrs_clear_session_foldl_for (P : PEParams) (myAddr peerAddr : Address)
    (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes) (hsess : st.session = some (x, g))
    (path : String) (hne : (Arm64.normalizePath path == Arm64.normalizePath (sessionFile peerAddr)) = false) :
    (encodeDirForAddrs P myAddr peerAddr st).foldl
      (fun acc f => if Arm64.normalizePath path == Arm64.normalizePath f.1 then some f.2 else acc) none =
    (encodeDirForAddrs P myAddr peerAddr { st with session := none }).foldl
      (fun acc f => if Arm64.normalizePath path == Arm64.normalizePath f.1 then some f.2 else acc) none := by
  unfold encodeDirForAddrs; simp only [hsess, List.append_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hne, Bool.false_eq_true, ↓reduceIte]

theorem partyInvFor_clear_same {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvFor interp P ks accepted p st d) :
    PartyInvFor interp P ks accepted p { st with session := none }
      (fun path => if samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) then none else d path) := by
  have hpeer := validCliAddress_of_peerOfPair hwf p
  let myAddr := addrOfPair ks.alice ks.aliceAddr ks.bobAddr p
  let peerAddr := peerOfPair ks.alice ks.aliceAddr ks.bobAddr p
  let st₀ : PqParty := { st with session := none }
  have hreg := regularFileList_encodeDirForAddrs_for P myAddr hpeer st
  have hreg₀ := regularFileList_encodeDirForAddrs_for P myAddr hpeer st₀
  have hsh : (Arm64.normalizePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p)).head? = some "sessions" := by
    unfold sessionPathOfPair; rw [normalizePath_sessionFile_of_valid hpeer]; rfl
  have hfold_ne : ∀ path, samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) = false →
      filesOf (encodeDirForAddrs P myAddr peerAddr st) path = filesOf (encodeDirForAddrs P myAddr peerAddr st₀) path := fun path hsp => by
    cases hsess : st.session with
    | none => cases st; cases hsess; rfl
    | some xg => rw [filesOf_eq_optFold hreg, filesOf_eq_optFold hreg₀]; exact encodeDirForAddrs_clear_session_foldl_for P myAddr peerAddr st xg.1 xg.2 hsess path hsp
  refine ⟨h.party_eq, h.me_eq, h.peerId_eq, h.signed_eq, h.oneTime_len, h.oneTime_entries,
    h.kyberOneTime_len, h.kyberOneTime_entries, h.kyberLastResort_inv, (fun _ _ hs => by cases hs), ⟨?_, ?_⟩, ?_⟩
  · intro path hpub hnbk
    cases hsp : samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) with
    | true =>
      simp only [hsp, ↓reduceIte]
      exact (filesOf_eq_none_of_forall_ne hreg₀ fun f hf heq =>
        encodeDirForAddrs_head_ne_sessions hpeer rfl hf (by rw [← heq, beq_iff_eq.mp hsp, hsh])).symm
    | false => simp only [hsp, Bool.false_eq_true, ↓reduceIte]; exact (h.dir_read_equiv.1 path hpub hnbk).trans (hfold_ne path hsp)
  · intro i
    have hsp : samePath (baseKeysFile i) (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) = false :=
      beq_false_of_ne fun heq => head_ne_sessions_of_dir_nat_suf "last-resort-kyber-pre-keys" ".base-keys" i.toNat
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by rw [show "last-resort-kyber-pre-keys" ++ "/" ++ toString i.toNat ++ ".base-keys" = baseKeysFile i from rfl, heq]; exact hsh)
    simp only [hsp, Bool.false_eq_true, ↓reduceIte]; rw [h.dir_read_equiv.2 i, hfold_ne (baseKeysFile i) hsp]
  · rcases hc : coinsOfParty ks p with ⟨coins, n⟩
    have hpm := h.public_matches; rw [hc] at hpm
    refine (partyPublicMatches_of_agree_public fun path hpub => ?_).mpr hpm
    have hph : (Arm64.normalizePath path).head? = some "public" := by
      unfold isPublicPath at hpub; cases hn : Arm64.normalizePath path with
      | nil => rw [hn] at hpub; cases hpub
      | cons hd tl => rw [hn] at hpub; split at hpub <;> simp_all
    have hsp : samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) = false :=
      beq_false_of_ne fun heq => by rw [heq, hsh] at hph; exact absurd (Option.some.inj hph) (by decide)
    simp [hsp]

theorem pqDirInvFor_clear {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {t : CliTurnKg} (p : Participant) (hinv : PqDirInvFor interp P ks t accepted) :
    PqDirInvFor interp P ks (t.clearSession ks p) accepted := by
  obtain ⟨⟨stA, hA⟩, ⟨stB, hB⟩, hother⟩ := hinv
  by_cases hpA : p = ks.alice
  · subst hpA; exact ⟨⟨_, by simpa [CliTurnKg.clearSession] using partyInvFor_clear_same hwf hA⟩,
      ⟨stB, by simpa [CliTurnKg.clearSession, hwf.1, hwf.1.symm] using hB⟩, fun q hqa hqb => by simp [CliTurnKg.clearSession, hqa, hother q hqa hqb]⟩
  · by_cases hpB : p = ks.bob
    · subst hpB
      refine ⟨⟨stA, by simpa [CliTurnKg.clearSession, hwf.1] using hA⟩, ⟨{ stB with session := none }, ?_⟩, fun q hqa hqb => by simp [CliTurnKg.clearSession, hqb, hother q hqa hqb]⟩
      unfold PqBobInvFor at hB ⊢; simp only [CliTurnKg.clearSession, ↓reduceIte]
      cases hbo : t.bobOff
      · rw [hbo] at hB; exact partyInvFor_clear_same hwf hB
      · rw [hbo] at hB; rcases hB with ⟨d₀, hB₀, hag⟩
        have hd_eq : (fun path => if samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) then none else t.dirs ks.bob path) =
            (fun path => if samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) then none else d₀ path) := by
          funext path; cases hsp : samePath path (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) with
          | true => simp
          | false => simp [hag path hsp]
        rw [hd_eq]; exact partyInvFor_clear_same hwf hB₀
    · refine ⟨⟨stA, by simpa [CliTurnKg.clearSession, Ne.symm hpA] using hA⟩,
        ⟨stB, by simpa [CliTurnKg.clearSession, hpB, Ne.symm hpB] using hB⟩, fun q hqa hqb => ?_⟩
      by_cases hqp : q = p
      · subst hqp; funext path; simp [CliTurnKg.clearSession, hother q hqa hqb, emptyDir]
      · simp [CliTurnKg.clearSession, hqp, hother q hqa hqb]

private theorem encodeKeygenOutFor_head_ne_sessions {W : PEParams} {P : Party} {addr : Address}
    {n : Nat} {t : List.Vector (BitVec 8) (CryptoVerification.SignalSession.keygenTapeLen n)}
    {f : String × HwBytes}
    (hf : f ∈ encodeKeygenOutFor W addr
      (pqKeygenModel W CryptoGames.XEdDSA.realXeddsaSignVec P n t).1
      (pqKeygenModel W CryptoGames.XEdDSA.realXeddsaSignVec P n t).2 t.toList) :
    (Arm64.normalizePath f.1).head? ≠ some "sessions" := by
  have hpub_ne : ∀ (a b : String), (Arm64.normalizePath (("public/" ++ a) ++ b)).head? ≠ some "sessions" := fun a b => by
    rw [String.append_assoc, Symbolic.Proofs.Keygen.PqPartyInvN.normalizePath_public_slash]; simp
  unfold encodeKeygenOutFor at hf; simp only [List.mem_append, List.mem_singleton, or_assoc] at hf
  rcases hf with rfl | hpriv | hpub
  · dsimp only; decide
  · unfold encodeDirForNoEmptyBaseKeys at hpriv
    have hpid : (pqKeygenModel W CryptoGames.XEdDSA.realXeddsaSignVec P n t).1.peerId = none := rfl
    have hsess : (pqKeygenModel W CryptoGames.XEdDSA.realXeddsaSignVec P n t).1.session = none := rfl
    simp only [hpid, hsess, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_flatten, or_assoc] at hpriv
    rcases hpriv with rfl | rfl | rfl | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ | ⟨⟨i, _⟩, _, rfl⟩ | ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hfl⟩
    · dsimp only; decide
    · dsimp only; decide
    · dsimp only; decide
    · simpa [signedPreKeyFile] using head_ne_sessions_of_dir_nat_suf "signed-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide)
    · simpa [oneTimePreKeyFile] using head_ne_sessions_of_dir_nat_suf "one-time-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide)
    · simpa [oneTimeKyberPreKeyFile] using head_ne_sessions_of_dir_nat_suf "one-time-kyber-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide)
    · rcases List.mem_cons.mp hfl with rfl | htail
      · simpa [lastResortKyberPreKeyFile] using head_ne_sessions_of_dir_nat_suf "last-resort-kyber-pre-keys" "" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide)
      · split at htail
        · cases htail
        · rw [List.mem_singleton] at htail; subst htail
          simpa [baseKeysFile] using head_ne_sessions_of_dir_nat_suf "last-resort-kyber-pre-keys" ".base-keys" i.toNat (by decide) (by decide) (by decide) (by decide) (by decide)
  · unfold encodePublicDir at hpub
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, or_assoc] at hpub
    rcases hpub with rfl | rfl | rfl | rfl | ⟨⟨_, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩
    · dsimp only; decide
    · dsimp only; decide
    · exact hpub_ne "signed-pre-keys/" _
    · exact hpub_ne "last-resort-kyber-pre-keys/" _
    · exact hpub_ne "one-time-pre-keys/" _
    · exact hpub_ne "one-time-kyber-pre-keys/" _

private theorem filesOf_eq_none_of_forall_head_ne {l : List (String × HwBytes)} {path : String}
    {hd : String} (hsh : (Arm64.normalizePath path).head? = some hd)
    (hl : ∀ f ∈ l, (Arm64.normalizePath f.1).head? ≠ some hd) : filesOf l path = none := by
  have hdir_pres : ∀ (prefs : List Arm64.FsPath) (acc : Arm64.FsState),
      (∀ bs, acc.files path ≠ some (.file bs)) →
      ∀ bs, (prefs.foldl (fun a pref => a.setEntry pref (some .dir)) acc).files path ≠ some (.file bs) := by
    intro prefs; induction prefs with
    | nil => exact fun _ ha => ha
    | cons pref prefs ih =>
      intro acc ha; refine ih _ fun bs' hEq' => ?_
      by_cases hp : Arm64.normalizePath path = pref
      · simp [Arm64.FsState.setEntry, Arm64.FsState.files, Arm64.FsState.getEntry, hp] at hEq'
      · have hbeq : (Arm64.normalizePath path == pref) = false := beq_false_of_ne hp
        simp only [Arm64.FsState.setEntry, Arm64.FsState.files, Arm64.FsState.getEntry, hbeq, Bool.false_eq_true, ↓reduceIte] at hEq'
        exact ha bs' (by simpa [Arm64.FsState.files, Arm64.FsState.getEntry] using hEq')
  have hstep : ∀ (fs : Arm64.FsState), (∀ bs, fs.files path ≠ some (.file bs)) →
      ∀ (xs : List (String × HwBytes)), (∀ f ∈ xs, (Arm64.normalizePath f.1).head? ≠ some hd) →
      ∀ bs, (xs.foldl (fun fs (p, bs) => (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile p (some (.file bs))) fs).files path ≠ some (.file bs) := by
    intro fs hfs xs; induction xs generalizing fs with
    | nil => exact fun _ => hfs
    | cons f xs ih =>
      intro hxs; refine ih _ (fun bs hEq => ?_) (fun g hg => hxs g (List.mem_cons_of_mem _ hg))
      have hne_path : Arm64.normalizePath f.1 ≠ Arm64.normalizePath path := fun heq => hxs f (List.mem_cons_self ..) (by rw [heq, hsh])
      exact hdir_pres _ fs hfs bs (by simpa [Arm64.FsState.setFile, Arm64.FsState.setEntry, Arm64.FsState.files, Arm64.FsState.getEntry, hne_path.symm] using hEq)
  unfold filesOf CryptoVerification.SignalSession.fsView; split
  · rfl
  · have hinit : ∀ bs, (initFsState { files := l }).files path ≠ some (.file bs) := by
      have h0 : ∀ bs, ({} : Arm64.FsState).files path ≠ some (.file bs) := fun bs hEq => by
        have hne2 : Arm64.normalizePath path ≠ [] := fun he => by rw [he] at hsh; cases hsh
        simp [Arm64.FsState.files, Arm64.FsState.getEntry, hne2] at hEq
      simpa [initFsState, Arm64.FsState.files, Arm64.FsState.getEntry, Arm64.FsState.setFd] using hstep {} h0 l hl
    cases h : (initFsState { files := l }).files path with | none => rfl | some e => cases e with | dir => rfl | file bs => exact False.elim (hinit bs h)

/-- Bootstrapping via `KeygenBoot` establishes both `PqDirInvFor` (with `accepted = []`) and empty
initial session records for every participant. -/
theorem pqDirInvFor_of_boot {Rel : Inputs → Option Outcome → Prop}
    (hmod : KeygenRunMatchesModel Rel) (interp : ExternInterpretation)
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks) (kb : KeygenBoot Rel ks) :
    PqDirInvFor interp realPEParams ks (CliTurnKg.init kb.initDirs) [] ∧
    ∀ p, (CliTurnKg.init kb.initDirs).records ks p = none := by
  obtain ⟨⟨stA, hA⟩, ⟨stB, hB⟩, hother⟩ := keygenBoot_establishes_pqDirInv hmod interp hcontracts hmatch ks hwf kb
  have hrawA := hmod .A ks.aliceAddr ks.nA ks.coinsA kb.inA kb.rawDirA hwf.2.1.1 hwf.2.2.1 hwf.2.2.2.2.1 kb.inputsA kb.runA
  have hrawB := hmod .B ks.bobAddr ks.nB ks.coinsB kb.inB kb.rawDirB hwf.2.1.2.1 hwf.2.2.2.1 hwf.2.2.2.2.2 kb.inputsB kb.runB
  have hrec_boot : ∀ (p : Participant) (P : Party) (myAddr peerAddr : Address) (n : Nat) (coins : HwBytes)
      (hlen : coins.length = CryptoVerification.SignalSession.keygenTapeLen n) (rawDir otherDir : DirectorySnapshot),
      DY.Libsignal.Composed.Refinement.Cli.ValidCliAddress peerAddr →
      peerOfPair ks.alice ks.aliceAddr ks.bobAddr p = peerAddr →
      (CliTurnKg.init kb.initDirs).dirs p = pinPeerIdentity peerAddr.name otherDir (scrubDir rawDir) →
      rawDir = filesOf (encodeKeygenOutFor realPEParams myAddr
        (pqKeygenModel realPEParams CryptoGames.XEdDSA.realXeddsaSignVec P n ⟨coins, hlen⟩).1
        (pqKeygenModel realPEParams CryptoGames.XEdDSA.realXeddsaSignVec P n ⟨coins, hlen⟩).2 coins) →
      (CliTurnKg.init kb.initDirs).records ks p = none := fun p P myAddr peerAddr n coins hlen rawDir otherDir hpv hpr hdir hraw => by
    have hsh : (Arm64.normalizePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p)).head? = some "sessions" := by
      unfold sessionPathOfPair; rw [hpr, normalizePath_sessionFile_of_valid hpv]; rfl
    have hnid : samePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) (identityFile peerAddr.name) = false :=
      beq_false_of_ne fun heq => by
        have hid : (Arm64.normalizePath (identityFile peerAddr.name)).head? = some "identities" := by rw [normalizePath_identityFile_of_valid hpv]; rfl
        rw [heq, hid] at hsh; exact absurd (Option.some.inj hsh) (by decide)
    have hscrub_none : scrubDir rawDir (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr p) = none := by
      unfold scrubDir; split
      · rfl
      · rw [hraw]; exact filesOf_eq_none_of_forall_head_ne hsh fun _ hf => encodeKeygenOutFor_head_ne_sessions hf
    unfold CliTurnKg.records; rw [hdir]; unfold pinPeerIdentity; simp [hnid, hscrub_none]
  have hrecA := hrec_boot ks.alice .A ks.aliceAddr ks.bobAddr ks.nA ks.coinsA hwf.2.2.2.2.1 kb.rawDirA (scrubDir kb.rawDirB)
    hwf.2.1.2.1 (by simp [peerOfPair]) (by simp [CliTurnKg.init, KeygenBoot.initDirs]) hrawA
  have hrecB := hrec_boot ks.bob .B ks.bobAddr ks.aliceAddr ks.nB ks.coinsB hwf.2.2.2.2.2 kb.rawDirB (scrubDir kb.rawDirA)
    hwf.2.1.1 (by simp [peerOfPair, hwf.1.symm]) (by simp [CliTurnKg.init, KeygenBoot.initDirs, hwf.1.symm]) hrawB
  have hB' : PartyInvN interp realPEParams ks [] ks.bob stB ((CliTurnKg.init kb.initDirs).dirs ks.bob) := by simpa [PqBobInvN, CliTurnKg.init] using hB
  have hstA_none : stA.session = none := by
    have hr := records_of_partyInvN hwf hA; rw [hrecA] at hr; cases hs : stA.session with | none => rfl | some _ => rw [hs] at hr; cases hr
  have hstB_none : stB.session = none := by
    have hr := records_of_partyInvN hwf hB'; rw [hrecB] at hr; cases hs : stB.session with | none => rfl | some _ => rw [hs] at hr; cases hr
  refine ⟨⟨⟨stA, partyInvFor_of_partyInvN_session_none hA hstA_none⟩,
    ⟨stB, by simpa [PqBobInvFor, CliTurnKg.init] using partyInvFor_of_partyInvN_session_none hB' hstB_none⟩, hother⟩, fun p => ?_⟩
  by_cases hpa : p = ks.alice
  · subst hpa; exact hrecA
  · by_cases hpb : p = ks.bob
    · subst hpb; exact hrecB
    · unfold CliTurnKg.records; rw [hother p hpa hpb]; rfl

theorem pqDirInvFor_after_reject {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {t : CliTurnKg} {c : CliCallKg} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hcode : code ≠ 0) (hparty : c.party = ks.alice ∨ c.party = ks.bob)
    (hinv : PqDirInvFor interp P ks t accepted)
    (hbo : DY.Libsignal.Composed.Refinement.Keygen.BobCallAllowedKg ks t c)
    (hdeq : DirReadEquiv (scrubDir files) (t.dirs c.party))
    (hpub : ∀ path, isPublicPath path = true → scrubDir files path = t.dirs c.party path) :
    PqDirInvFor interp P ks (t.after ks c code out files) accepted := by
  obtain ⟨⟨stA, hA⟩, ⟨stB, hB⟩, hother⟩ := hinv
  have hbo_eq : (t.after ks c code out files).bobOff = t.bobOff := by simp [CliTurnKg.after, hcode]
  have hupd : ∀ {p st d}, PartyInvFor interp P ks accepted p st d →
      DirReadEquiv (scrubDir files) d → (∀ path, isPublicPath path = true → scrubDir files path = d path) →
      PartyInvFor interp P ks accepted p st (scrubDir files) := fun hP hde hp =>
    ⟨hP.party_eq, hP.me_eq, hP.peerId_eq, hP.signed_eq, hP.oneTime_len, hP.oneTime_entries,
     hP.kyberOneTime_len, hP.kyberOneTime_entries, hP.kyberLastResort_inv, hP.session_reach,
     dirReadEquiv_trans hde hP.dir_read_equiv, by rcases hc : coinsOfParty ks _ with ⟨_, _⟩; have hpm := hP.public_matches; rw [hc] at hpm; exact (partyPublicMatches_of_agree_public hp).mpr hpm⟩
  by_cases hpA : c.party = ks.alice
  · exact ⟨⟨stA, by simpa [CliTurnKg.after, hpA] using hupd hA (hpA ▸ hdeq) (hpA ▸ hpub)⟩,
      ⟨stB, by rw [hbo_eq]; simpa [CliTurnKg.after, hpA, hwf.1.symm] using hB⟩,
      fun q hqa hqb => by simp [CliTurnKg.after, hpA, hqa, hother q hqa hqb]⟩
  · have hpB : c.party = ks.bob := hparty.resolve_left hpA
    have hboF : t.bobOff = false := by cases h : t.bobOff with | false => rfl | true => exact absurd hpB (hbo h)
    exact ⟨⟨stA, by simpa [CliTurnKg.after, hpB, hwf.1] using hA⟩,
      ⟨stB, by rw [hbo_eq, hboF]; unfold PqBobInvFor; simp only [Bool.false_eq_true, ↓reduceIte, CliTurnKg.after, hpB]; exact hupd (by simpa [PqBobInvFor, hboF] using hB) (hpB ▸ hdeq) (hpB ▸ hpub)⟩,
      fun q hqa hqb => by simp [CliTurnKg.after, hpB, hqb, hother q hqa hqb]⟩

/-- Address-parametric matching-session pre-key `recv` model on parsed `PreKeyFields`. -/
@[expose] def pqRecvMatchingFieldsModelFor (W : PEParams) (aA aB : Address) (st : PqParty)
    (x : RecordExtras) (g : GhostState HwBytes) (q : PreKeyFields) (rc : BitVec 256) :
    Option (Option (PqParty × HwBytes)) :=
  let idA : IdentityKey := ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩
  if !st.trusts idA then some none
  else if g.session.remoteIdentity ≠ some idA then some none
  else
    match SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
        ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) q.inner .preKey rc g.session with
    | (.ok pt, s) =>
      some (some ({ st with peerId := some idA, session := some (x, { g with session := s }) }, pt))
    | (.error .panic, _) => none
    | (.error _, _) => some none

/-- Post-boot CLI functional-correctness contract for `R` over arbitrary `ValidAddressPair aA aB`
and `FsReadEquiv` (discharged directly from Option-A `CliExtendedElfCorrect elf` +
`CliExtendedDirReadEquiv`). -/
structure PostBootCliCorrectFor (R : Inputs → Option Outcome → Prop) : Prop where
  init : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (X : UnreachedPqxdhPrimitives) (st : PqParty) (b : PreKeyBundleFields)
      (t : List.Vector (BitVec 8) initiateTapeLen)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → st.session = none →
    InputsFsValid i →
    i.argv = (pqInitInputsFor realPEParams aA aB st b t).argv →
    i.stdin = (pqInitInputsFor realPEParams aA aB st b t).stdin →
    FsReadEquiv (initFsState (cliProcessInputs (pqInitInputsFor realPEParams aA aB st b t)))
      (initFsState (cliProcessInputs i)) →
    R i (some (.exited code out files)) →
    OutcomeDirReadEquiv (filesOf (pqInitInputsFor realPEParams aA aB st b t).files)
      (filesOf i.files)
      (pqxdhExpectedOutcomeFor realPEParams aA aB
        (pqInitInputsFor realPEParams aA aB st b t) (pqInitModelFor X realPEParams st b t))
      (.exited code out files)
  send : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (m : HwBytes) (coins : List.Vector (BitVec 8) 64)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → m.length < 2 ^ 32 →
    InputsFsValid i →
    i.argv = (pqSendInputsFor realPEParams aA aB st m coins).argv →
    i.stdin = (pqSendInputsFor realPEParams aA aB st m coins).stdin →
    FsReadEquiv (initFsState (cliProcessInputs (pqSendInputsFor realPEParams aA aB st m coins)))
      (initFsState (cliProcessInputs i)) →
    R i (some (.exited code out files)) →
    OutcomeDirReadEquiv (filesOf (pqSendInputsFor realPEParams aA aB st m coins).files)
      (filesOf i.files)
      (if m.length > stdinCapBytes then
        .exited 2 [] (filesOf (pqSendInputsFor realPEParams aA aB st m coins).files)
       else if m.length > maxPlaintextBytes then
        .exited 1 [] (filesOf (pqSendInputsFor realPEParams aA aB st m coins).files)
       else
        pqxdhExpectedOutcomeFor realPEParams aA aB
          (pqSendInputsFor realPEParams aA aB st m coins)
          (pqSendModelFor realPEParams aA aB st m coins.toList))
      (.exited code out files)
  recvWhisper : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (body : HwBytes) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → body.length < 2 ^ 32 →
    InputsFsValid i →
    i.argv = (pqRecvInputsFor realPEParams aA aB st (wireWhisper :: body) rc).argv →
    i.stdin = (pqRecvInputsFor realPEParams aA aB st (wireWhisper :: body) rc).stdin →
    FsReadEquiv
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wireWhisper :: body) rc)))
      (initFsState (cliProcessInputs i)) →
    R i (some (.exited code out files)) →
    OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor realPEParams aA aB st (wireWhisper :: body) rc).files)
      (filesOf i.files)
      (if (wireWhisper :: body).length > stdinCapBytes then
        .exited 2 [] (filesOf (pqRecvInputsFor realPEParams aA aB st (wireWhisper :: body) rc).files)
       else
        pqxdhExpectedOutcomeFor realPEParams aA aB
          (pqRecvInputsFor realPEParams aA aB st (wireWhisper :: body) rc)
          (pqRecvWhisperModelFor realPEParams aA aB st body rc))
      (.exited code out files)
  recvOther : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (c : HwBytes) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → c.length < 2 ^ 32 →
    c.head? ≠ some wireWhisper → c.head? ≠ some wirePrekey →
    InputsFsValid i →
    i.argv = (pqRecvInputsFor realPEParams aA aB st c rc).argv →
    i.stdin = (pqRecvInputsFor realPEParams aA aB st c rc).stdin →
    FsReadEquiv
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st c rc)))
      (initFsState (cliProcessInputs i)) →
    R i (some (.exited code out files)) →
    OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor realPEParams aA aB st c rc).files)
      (filesOf i.files)
      (if c.length > stdinCapBytes then
        .exited 2 [] (filesOf (pqRecvInputsFor realPEParams aA aB st c rc).files)
       else
        .exited 1 [] (filesOf (pqRecvInputsFor realPEParams aA aB st c rc).files))
      (.exited code out files)
  recvOverStdinCap : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (body : HwBytes) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → (wirePrekey :: body).length < 2 ^ 32 →
    (wirePrekey :: body).length > stdinCapBytes →
    InputsFsValid i →
    i.argv = (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).argv →
    i.stdin = (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).stdin →
    FsReadEquiv
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc)))
      (initFsState (cliProcessInputs i)) →
    R i (some (.exited code out files)) →
    OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).files)
      (filesOf i.files)
      (.exited 2 [] (filesOf (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).files))
      (.exited code out files)
  recvPrekeyReject : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (body : HwBytes) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → body.length < 2 ^ 32 →
    (wirePrekey :: body).length ≤ stdinCapBytes →
    parsePreKey body = none →
    InputsFsValid i →
    i.argv = (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).argv →
    i.stdin = (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).stdin →
    FsReadEquiv
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc)))
      (initFsState (cliProcessInputs i)) →
    R i (some (.exited code out files)) →
    OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).files)
      (filesOf i.files)
      (.exited 1 [] (filesOf (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).files))
      (.exited code out files)
  recvPrekeyUntyped : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (body : HwBytes) (q : PreKeyFields) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → body.length < 2 ^ 32 →
    (wirePrekey :: body).length ≤ stdinCapBytes →
    parsePreKey body = some q → preKeyOfBody? body = none →
    (∀ x g, st.session = some (x, g) → ¬ PqFieldsMatch x g q) →
    InputsFsValid i →
    i.argv = (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).argv →
    i.stdin = (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).stdin →
    FsReadEquiv
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc)))
      (initFsState (cliProcessInputs i)) →
    R i (some (.exited code out files)) →
    OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).files)
      (filesOf i.files)
      (.exited 1 [] (filesOf (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).files))
      (.exited code out files)
  recvPrekeyMatching : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes)
      (body : HwBytes) (q : PreKeyFields) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → st.session = some (x, g) →
    body.length < 2 ^ 32 → (wirePrekey :: body).length ≤ stdinCapBytes →
    parsePreKey body = some q → PqFieldsMatch x g q →
    InputsFsValid i →
    i.argv = (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).argv →
    i.stdin = (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).stdin →
    FsReadEquiv
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc)))
      (initFsState (cliProcessInputs i)) →
    R i (some (.exited code out files)) →
    OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).files)
      (filesOf i.files)
      (pqxdhExpectedOutcomeFor realPEParams aA aB
        (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc)
        (pqRecvMatchingFieldsModelFor realPEParams aA aB st x g q rc))
      (.exited code out files)
  recvPrekeyParsed : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (X : UnreachedPqxdhPrimitives) (st : PqParty) (body : HwBytes)
      (m : PreKeyMessageFields) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → body.length < 2 ^ 32 →
    (wirePrekey :: body).length ≤ stdinCapBytes →
    preKeyOfBody? body = some m → m.inner.length + 2048 < 2 ^ 32 →
    (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
    InputsFsValid i →
    i.argv = (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).argv →
    i.stdin = (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).stdin →
    FsReadEquiv
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc)))
      (initFsState (cliProcessInputs i)) →
    R i (some (.exited code out files)) →
    OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).files)
      (filesOf i.files)
      (pqxdhExpectedOutcomeFor realPEParams aA aB
        (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc)
        (pqRecvPrekeyModelFor X realPEParams aA aB st m rc))
      (.exited code out files)
  recvPrekeyParsedNoMatch : ∀ (aA aB : Address) (_ : ValidAddressPair aA aB)
      (X : UnreachedPqxdhPrimitives) (st : PqParty) (x : RecordExtras) (g : GhostState HwBytes)
      (body : HwBytes) (m : PreKeyMessageFields) (rc : BitVec 256)
      (i : Inputs) (code : Nat) (out : HwBytes) (files : DirectorySnapshot),
    PqxdhPartyInSpecDomainFor realPEParams aA aB st → st.session = some (x, g) →
    body.length < 2 ^ 32 → (wirePrekey :: body).length ≤ stdinCapBytes →
    preKeyOfBody? body = some m → m.inner.length + 2048 < 2 ^ 32 →
    ¬ PqSessionMatches x g m →
    InputsFsValid i →
    i.argv = (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).argv →
    i.stdin = (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).stdin →
    FsReadEquiv
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc)))
      (initFsState (cliProcessInputs i)) →
    R i (some (.exited code out files)) →
    ∃ o₁,
      OutcomeMatchesModelExceptPathFor realPEParams aA aB
        (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc)
        (sessionFile (addrOfParty aA aB st.party.other))
        (pqRecvPrekeyModelFor X realPEParams aA aB { st with session := none } m rc) o₁ ∧
      NoMatchSessionFilePureFor X realPEParams aA aB st x g m rc o₁ ∧
      OutcomeDirReadEquiv
        (filesOf (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc).files)
        (filesOf i.files) o₁ (.exited code out files)

/-! ## 2. Universal `setupTraceN` Layout (`0 ≤ nA, nB ≤ 100`) and `gamma` Helpers -/

theorem step_le_next (s : Step) (tr : ExecTrace) : tr ≤ s.next tr :=
  ((reachability.step s.toInput).2.run tr).2.property

theorem runSteps_append : ∀ (xs ys : List Step) (tr : ExecTrace),
    runSteps (xs ++ ys) tr = runSteps ys (runSteps xs tr)
  | [], _, _ => rfl
  | s :: xs, ys, tr => runSteps_append xs ys (s.next tr)

theorem runSteps_le : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => Trace.le_refl tr
  | s :: ss, tr => Trace.le_trans _ _ _ (step_le_next s tr) (runSteps_le ss (s.next tr))

theorem at?_some_of_le {E : Type} [ExecTraceTypes.Has E] {t T : ExecTrace} (hle : t ≤ T)
    {j : Nat} {x : E} (h : (t.at? j : Option E) = some x) : (T.at? j : Option E) = some x := by
  have h' := Trace.at?_le (EntryT := E) t T j hle
  rwa [h] at h'

theorem lt_length_of_at?_some {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace}
    {j : Nat} {x : E} (h : (tr.at? j : Option E) = some x) : j < tr.length := by
  by_cases hlt : j < tr.length
  · exact hlt
  · simp [Trace.at?, hlt] at h

theorem stepIn_preCond_of (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) (h : c.PreCond x tr) :
    reachability.PreCond (stepIn c x) tr :=
  (inst.pf_pre x tr).mp h

theorem stepIn_next (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).2.val = ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

theorem stepIn_ok (c : ReachabilityConfig)
    [inst : ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).1.isSome = ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

private theorem at?_append_of_some {E₁ E₂ : Type} [ExecTraceTypes.Has E₁] [ExecTraceTypes.Has E₂]
    {tr : ExecTrace} {i : Nat} {x : E₁} (e : E₂)
    (h : (tr.at? i : Option E₁) = some x) :
    ((tr.append e).at? i : Option E₁) = some x :=
  at?_append_of_lt tr e (lt_length_of_at?_some h) |>.trans h

private theorem trace_le_append {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    tr ≤ tr.append e :=
  Trace.append_le tr e

private theorem le_append4 {E₁ E₂ E₃ E₄ : Type} [ExecTraceTypes.Has E₁] [ExecTraceTypes.Has E₂]
    [ExecTraceTypes.Has E₃] [ExecTraceTypes.Has E₄] (tr : ExecTrace) (e1 : E₁) (e2 : E₂) (e3 : E₃) (e4 : E₄) :
    tr ≤ (((tr.append e1).append e2).append e3).append e4 :=
  Trace.le_trans _ _ _ (trace_le_append _ _) (Trace.le_trans _ _ _ (trace_le_append _ _)
    (Trace.le_trans _ _ _ (trace_le_append _ _) (trace_le_append _ _)))

private theorem le_append6 {E₁ E₂ E₃ E₄ E₅ E₆ : Type} [ExecTraceTypes.Has E₁] [ExecTraceTypes.Has E₂]
    [ExecTraceTypes.Has E₃] [ExecTraceTypes.Has E₄] [ExecTraceTypes.Has E₅] [ExecTraceTypes.Has E₆]
    (tr : ExecTrace) (e1 : E₁) (e2 : E₂) (e3 : E₃) (e4 : E₄) (e5 : E₅) (e6 : E₆) :
    tr ≤ (((((tr.append e1).append e2).append e3).append e4).append e5).append e6 :=
  Trace.le_trans _ _ _ (le_append4 _ _ _ _ _) (Trace.le_trans _ _ _ (trace_le_append _ _) (trace_le_append _ _))

private theorem setupTr2_le_step {a b : Participant} : setupTr1 a ≤ setupTr2 a b :=
  Trace.le_trans _ _ _ (le_append4 _ _ _ _ _) (trace_le_append _ _)

private theorem setupTr1_entries (a : Participant) :
    (setupTr1 a).at? 0 = some (RndE 32) ∧
    (setupTr1 a).at? 1 = some (EvE (.IdentityRegistered a (DY.DiffieHellman.dhPk (randTerm 0 32)) (DY.Signature.vk (randTerm 0 32)) true)) ∧
    (setupTr1 a).at? 2 = some (NetE (DY.DiffieHellman.dhPk (randTerm 0 32))) ∧
    (setupTr1 a).at? 4 = some (StE a { kind := .identity, sk := randTerm 0 32 }) :=
  ⟨at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ (by simp [DY.Trace.length_eq_1]))))),
   at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ (by simp [DY.Trace.length_eq_1, DY.Trace.append_eq_1, DY.Trace.length_eq_2])))),
   at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ (by simp [DY.Trace.length_eq_1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]))),
   at?_append_eq _ _ (by simp [DY.Trace.length_eq_1, DY.Trace.append_eq_1, DY.Trace.length_eq_2])⟩

private theorem setupTr2_entries (a b : Participant) :
    (setupTr2 a b).at? 5 = some (RndE 32) ∧
    (setupTr2 a b).at? 6 = some (EvE (.IdentityRegistered b (DY.DiffieHellman.dhPk (randTerm 5 32)) (DY.Signature.vk (randTerm 5 32)) true)) ∧
    (setupTr2 a b).at? 7 = some (NetE (DY.DiffieHellman.dhPk (randTerm 5 32))) ∧
    (setupTr2 a b).at? 9 = some (StE b { kind := .identity, sk := randTerm 5 32 }) :=
  ⟨at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ (by simp [setupTr1, DY.Trace.length_eq_1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]))))),
   at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ (by simp [setupTr1, DY.Trace.length_eq_1, DY.Trace.append_eq_1, DY.Trace.length_eq_2])))),
   at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ (by simp [setupTr1, DY.Trace.length_eq_1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]))),
   at?_append_eq _ _ (by simp [setupTr1, DY.Trace.length_eq_1, DY.Trace.append_eq_1, DY.Trace.length_eq_2])⟩

private theorem runs_genSignedPrekey_full {tr : ExecTrace} {p : Participant} {hId : Nat}
    {ik : DY.Bytes} (hst : tr.at? hId = some (StE p { kind := .identity, sk := ik })) :
    ∃ tr', Runs (DY.Libsignal.PQXDH.genSignedPrekey p hId) tr (tr.length + 3) tr' ∧
      tr ≤ tr' ∧ tr'.length = tr.length + 6 ∧
      tr'.at? tr.length = some (RndE 32) ∧ tr'.at? (tr.length + 1) = some (RndE 64) ∧
      tr'.at? (tr.length + 3) = some (StE p { kind := .signedPrekey, sk := randTerm tr.length 32 }) ∧
      tr'.at? (tr.length + 4) = some (NetE (DY.DiffieHellman.dhPk (randTerm tr.length 32))) ∧
      tr'.at? (tr.length + 5) = some (NetE (DY.Signature.sign ik (randTerm (tr.length + 1) 64)
        (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm tr.length 32))))) := by
  let spk := randTerm tr.length 32; let pk := DY.DiffieHellman.dhPk spk
  let sig := DY.Signature.sign ik (randTerm (tr.length + 1) 64) (DY.Libsignal.PQXDH.encodeEC pk)
  refine ⟨((((((tr.append (RndE 32)).append (RndE 64)).append (EvE (.SignedPrekeyPublished p pk))).append (StE p { kind := .signedPrekey, sk := spk })).append (NetE pk)).append (NetE sig)),
    ?_, le_append6 .., by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2],
    at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ rfl))))),
    at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]))))),
    at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]))),
    at?_append_of_some _ (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])),
    at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])⟩
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  refine Runs.bind (Runs.getKey hst) (Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.genRand _ _) ?_))
  rw [show (tr.append (RndE 32)).length = tr.length + 1 by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]]
  refine Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.storeLocalState _ _ _) (Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.sendMessage _ _) ?_)))
  convert Runs.pure _ _ using 2; simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem runs_genPQPrekey_full {tr : ExecTrace} {p : Participant} {hId : Nat}
    {ik : DY.Bytes} (hst : tr.at? hId = some (StE p { kind := .identity, sk := ik })) :
    ∃ tr', Runs (DY.Libsignal.PQXDH.genPQPrekey p hId) tr (tr.length + 3) tr' ∧
      tr ≤ tr' ∧ tr'.length = tr.length + 6 ∧
      tr'.at? tr.length = some (RndE 64) ∧ tr'.at? (tr.length + 1) = some (RndE 64) ∧
      tr'.at? (tr.length + 3) = some (StE p { kind := .pqPrekey, sk := randTerm tr.length 64 }) ∧
      tr'.at? (tr.length + 4) = some (NetE (DY.PQKem.kemPk (randTerm tr.length 64))) ∧
      tr'.at? (tr.length + 5) = some (NetE (DY.Signature.sign ik (randTerm (tr.length + 1) 64)
        (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm tr.length 64))))) := by
  let pqsk := randTerm tr.length 64; let pqpk := DY.PQKem.kemPk pqsk
  let sig := DY.Signature.sign ik (randTerm (tr.length + 1) 64) (DY.Libsignal.PQXDH.encodeKEM pqpk)
  refine ⟨((((((tr.append (RndE 64)).append (RndE 64)).append (EvE (.PQPrekeyPublished p pqpk))).append (StE p { kind := .pqPrekey, sk := pqsk })).append (NetE pqpk)).append (NetE sig)),
    ?_, le_append6 .., by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2],
    at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ rfl))))),
    at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]))))),
    at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]))),
    at?_append_of_some _ (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])),
    at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])⟩
  unfold DY.Libsignal.PQXDH.genPQPrekey
  refine Runs.bind (Runs.getKey hst) (Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.genRand _ _) ?_))
  rw [show (tr.append (RndE 64)).length = tr.length + 1 by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]]
  refine Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.storeLocalState _ _ _) (Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.sendMessage _ _) ?_)))
  convert Runs.pure _ _ using 2; simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem runs_genOneTimePrekey_full (tr : ExecTrace) (p : Participant) :
    ∃ tr', Runs (DY.Libsignal.PQXDH.genOneTimePrekey p) tr (tr.length + 2) tr' ∧
      tr ≤ tr' ∧ tr'.length = tr.length + 4 ∧
      tr'.at? tr.length = some (RndE 32) ∧
      tr'.at? (tr.length + 2) = some (StE p { kind := .oneTimePrekey, sk := randTerm tr.length 32 }) ∧
      tr'.at? (tr.length + 3) = some (NetE (DY.DiffieHellman.dhPk (randTerm tr.length 32))) := by
  let opk := randTerm tr.length 32
  refine ⟨((((tr.append (RndE 32)).append (EvE (.OneTimePrekeyPublished p (DY.DiffieHellman.dhPk opk)))).append (StE p { kind := .oneTimePrekey, sk := opk })).append (NetE (DY.DiffieHellman.dhPk opk))),
    ?_, le_append4 .., by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2],
    at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ (at?_append_eq _ _ rfl))),
    at?_append_of_some _ (at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])),
    at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])⟩
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  refine Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.storeLocalState _ _ _) (Runs.bind (Runs.sendMessage _ _) ?_)))
  convert Runs.pure _ _ using 2; simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem runs_genPrekeyPairs_full {tr : ExecTrace} {p : Participant} {hId : Nat}
    {ik : DY.Bytes} (hst : tr.at? hId = some (StE p { kind := .identity, sk := ik })) :
    ∀ n : Nat, ∃ tr', Runs (genPrekeyPairs p hId n) tr () tr' ∧
      tr ≤ tr' ∧ tr'.length = tr.length + 10 * n ∧
      (∀ idx, idx < n →
        tr'.at? (tr.length + 10 * idx) = some (RndE 32) ∧
        tr'.at? (tr.length + 10 * idx + 2) = some (StE p { kind := .oneTimePrekey, sk := randTerm (tr.length + 10 * idx) 32 }) ∧
        tr'.at? (tr.length + 10 * idx + 3) = some (NetE (DY.DiffieHellman.dhPk (randTerm (tr.length + 10 * idx) 32))) ∧
        tr'.at? (tr.length + 10 * idx + 4) = some (RndE 64) ∧ tr'.at? (tr.length + 10 * idx + 5) = some (RndE 64) ∧
        tr'.at? (tr.length + 10 * idx + 7) = some (StE p { kind := .pqPrekey, sk := randTerm (tr.length + 10 * idx + 4) 64 }) ∧
        tr'.at? (tr.length + 10 * idx + 8) = some (NetE (DY.PQKem.kemPk (randTerm (tr.length + 10 * idx + 4) 64))) ∧
        tr'.at? (tr.length + 10 * idx + 9) = some (NetE (DY.Signature.sign ik (randTerm (tr.length + 10 * idx + 5) 64)
          (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm (tr.length + 10 * idx + 4) 64))))))
  | 0 => ⟨tr, Runs.pure () tr, Trace.le_refl tr, by omega, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨tr1, hr1, he1, hlen1, hent1⟩ := runs_genPrekeyPairs_full hst n
    obtain ⟨tr2, hr2, he2, hlen2, hrnd_opk, hst_opk, hnet_opk⟩ := runs_genOneTimePrekey_full tr1 p
    obtain ⟨tr3, hr3, he3, hlen3, hrnd_pq, hrnd_pqn, hst_pq, hnet_pq, hsig_pq⟩ :=
      runs_genPQPrekey_full (at?_some_of_le (Trace.le_trans _ _ _ he1 he2) hst)
    refine ⟨tr3, Runs.bind hr1 (Runs.bind hr2 (Runs.bind hr3 (Runs.pure () tr3))),
      Trace.le_trans _ _ _ he1 (Trace.le_trans _ _ _ he2 he3), by omega, fun idx hidx => ?_⟩
    by_cases hlt : idx < n
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hent1 idx hlt; have he23 := Trace.le_trans _ _ _ he2 he3
      exact ⟨at?_some_of_le he23 h1, at?_some_of_le he23 h2, at?_some_of_le he23 h3, at?_some_of_le he23 h4,
             at?_some_of_le he23 h5, at?_some_of_le he23 h6, at?_some_of_le he23 h7, at?_some_of_le he23 h8⟩
    · have hidx_eq : idx = n := by omega
      subst hidx_eq
      have h4 : tr2.length = tr.length + 10 * idx + 4 := by omega
      exact ⟨hlen1 ▸ at?_some_of_le he3 hrnd_opk, hlen1 ▸ at?_some_of_le he3 hst_opk, hlen1 ▸ at?_some_of_le he3 hnet_opk,
        h4 ▸ hrnd_pq, (show tr2.length + 1 = tr.length + 10 * idx + 5 by omega) ▸ hrnd_pqn,
        by rw [show tr2.length + 3 = tr.length + 10 * idx + 7 by omega, h4] at hst_pq; exact hst_pq,
        by rw [show tr2.length + 4 = tr.length + 10 * idx + 8 by omega, h4] at hnet_pq; exact hnet_pq,
        by rw [show tr2.length + 5 = tr.length + 10 * idx + 9 by omega, show tr2.length + 1 = tr.length + 10 * idx + 5 by omega, h4] at hsig_pq; exact hsig_pq⟩

abbrev RndEntry (sz : Nat) : DY.Random.ExecEntryT := ⟨sz⟩
abbrev PqEvEntry (e : PQXDHEvent) : DY.ProtocolEvent.ExecEntryT PQXDHEvent := ⟨e⟩
abbrev NetEntry (m : DY.Bytes) : DY.Network.ExecEntryT := ⟨m⟩
abbrev PqStEntry (p : Participant) (s : PQXDHState) :
    DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState) :=
  ⟨⟨p, s⟩⟩

/-- Complete Alice and Bob trace-entry layout of `setupTraceN ks` for arbitrary `0 ≤ nA, nB ≤ 100`. -/
structure SetupTraceNLayout (ks : KeygenSetup) : Prop where
  length_eq : (setupTraceN ks).length = 34 + 10 * ks.nB + 10 * ks.nA
  -- Alice identity (0..4)
  rnd_ikA : (setupTraceN ks).at? 0 = some (RndEntry 32)
  ev_ikA : (setupTraceN ks).at? 1 =
    some (PqEvEntry (.IdentityRegistered ks.alice (DY.DiffieHellman.dhPk (randTerm 0 32))
      (DY.Signature.vk (randTerm 0 32)) true))
  net_ikA : (setupTraceN ks).at? 2 = some (NetEntry (DY.DiffieHellman.dhPk (randTerm 0 32)))
  st_ikA : (setupTraceN ks).at? 4 = some (PqStEntry ks.alice { kind := .identity, sk := randTerm 0 32 })
  -- Bob identity (5..9)
  rnd_ikB : (setupTraceN ks).at? 5 = some (RndEntry 32)
  ev_ikB : (setupTraceN ks).at? 6 =
    some (PqEvEntry (.IdentityRegistered ks.bob (DY.DiffieHellman.dhPk (randTerm 5 32))
      (DY.Signature.vk (randTerm 5 32)) true))
  net_ikB : (setupTraceN ks).at? 7 = some (NetEntry (DY.DiffieHellman.dhPk (randTerm 5 32)))
  st_ikB : (setupTraceN ks).at? 9 = some (PqStEntry ks.bob { kind := .identity, sk := randTerm 5 32 })
  -- Bob SPK (10..15)
  rnd_spkB : (setupTraceN ks).at? 10 = some (RndEntry 32)
  rnd_spkNB : (setupTraceN ks).at? 11 = some (RndEntry 64)
  st_spkB : (setupTraceN ks).at? 13 =
    some (PqStEntry ks.bob { kind := .signedPrekey, sk := randTerm 10 32 })
  net_spkB : (setupTraceN ks).at? 14 = some (NetEntry (DY.DiffieHellman.dhPk (randTerm 10 32)))
  sig_spkB : (setupTraceN ks).at? 15 =
    some (NetEntry (DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
      (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)))))
  -- Bob LR-Kyber (16..21)
  rnd_lrB : (setupTraceN ks).at? 16 = some (RndEntry 64)
  rnd_lrNB : (setupTraceN ks).at? 17 = some (RndEntry 64)
  st_lrB : (setupTraceN ks).at? 19 =
    some (PqStEntry ks.bob { kind := .pqPrekey, sk := randTerm 16 64 })
  net_lrB : (setupTraceN ks).at? 20 = some (NetEntry (DY.PQKem.kemPk (randTerm 16 64)))
  sig_lrB : (setupTraceN ks).at? 21 =
    some (NetEntry (DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
      (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))))
  -- Bob `nB` OPK + OT-Kyber pairs (`22 + 10 * idx`)
  bob_pairs : ∀ idx, idx < ks.nB →
    (setupTraceN ks).at? (22 + 10 * idx) = some (RndEntry 32) ∧
    (setupTraceN ks).at? (24 + 10 * idx) =
      some (PqStEntry ks.bob { kind := .oneTimePrekey, sk := randTerm (22 + 10 * idx) 32 }) ∧
    (setupTraceN ks).at? (25 + 10 * idx) =
      some (NetEntry (DY.DiffieHellman.dhPk (randTerm (22 + 10 * idx) 32))) ∧
    (setupTraceN ks).at? (26 + 10 * idx) = some (RndEntry 64) ∧
    (setupTraceN ks).at? (27 + 10 * idx) = some (RndEntry 64) ∧
    (setupTraceN ks).at? (29 + 10 * idx) =
      some (PqStEntry ks.bob { kind := .pqPrekey, sk := randTerm (26 + 10 * idx) 64 }) ∧
    (setupTraceN ks).at? (30 + 10 * idx) =
      some (NetEntry (DY.PQKem.kemPk (randTerm (26 + 10 * idx) 64))) ∧
    (setupTraceN ks).at? (31 + 10 * idx) =
      some (NetEntry (DY.Signature.sign (randTerm 5 32) (randTerm (27 + 10 * idx) 64)
        (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm (26 + 10 * idx) 64)))))
  -- Alice SPK (`baseA := 22 + 10 * ks.nB`)
  rnd_spkA : (setupTraceN ks).at? (22 + 10 * ks.nB) = some (RndEntry 32)
  rnd_spkNA : (setupTraceN ks).at? (22 + 10 * ks.nB + 1) = some (RndEntry 64)
  st_spkA : (setupTraceN ks).at? (22 + 10 * ks.nB + 3) =
    some (PqStEntry ks.alice { kind := .signedPrekey, sk := randTerm (22 + 10 * ks.nB) 32 })
  net_spkA : (setupTraceN ks).at? (22 + 10 * ks.nB + 4) =
    some (NetEntry (DY.DiffieHellman.dhPk (randTerm (22 + 10 * ks.nB) 32)))
  -- Alice LR-Kyber (`baseA + 6`)
  rnd_lrA : (setupTraceN ks).at? (22 + 10 * ks.nB + 6) = some (RndEntry 64)
  rnd_lrNA : (setupTraceN ks).at? (22 + 10 * ks.nB + 7) = some (RndEntry 64)
  st_lrA : (setupTraceN ks).at? (22 + 10 * ks.nB + 9) =
    some (PqStEntry ks.alice { kind := .pqPrekey, sk := randTerm (22 + 10 * ks.nB + 6) 64 })
  net_lrA : (setupTraceN ks).at? (22 + 10 * ks.nB + 10) =
    some (NetEntry (DY.PQKem.kemPk (randTerm (22 + 10 * ks.nB + 6) 64)))
  -- Alice `nA` OPK + OT-Kyber pairs (`baseA + 12 + 10 * idx`)
  alice_pairs : ∀ idx, idx < ks.nA →
    let base := 22 + 10 * ks.nB + 12
    (setupTraceN ks).at? (base + 10 * idx) = some (RndEntry 32) ∧
    (setupTraceN ks).at? (base + 10 * idx + 2) =
      some (PqStEntry ks.alice { kind := .oneTimePrekey, sk := randTerm (base + 10 * idx) 32 }) ∧
    (setupTraceN ks).at? (base + 10 * idx + 3) =
      some (NetEntry (DY.DiffieHellman.dhPk (randTerm (base + 10 * idx) 32))) ∧
    (setupTraceN ks).at? (base + 10 * idx + 4) = some (RndEntry 64) ∧
    (setupTraceN ks).at? (base + 10 * idx + 5) = some (RndEntry 64) ∧
    (setupTraceN ks).at? (base + 10 * idx + 7) =
      some (PqStEntry ks.alice { kind := .pqPrekey, sk := randTerm (base + 10 * idx + 4) 64 }) ∧
    (setupTraceN ks).at? (base + 10 * idx + 8) =
      some (NetEntry (DY.PQKem.kemPk (randTerm (base + 10 * idx + 4) 64)))

/-- Proves the complete Alice and Bob `setupTraceN` layout for arbitrary `0 ≤ nA, nB ≤ 100`. -/
theorem setupTraceN_full_layout (ks : KeygenSetup) (hwf : KeygenSetupWF ks) :
    SetupTraceNLayout ks := by
  have he1 := setupTr1_entries ks.alice; have he2 := setupTr2_entries ks.alice ks.bob
  have hst4_2 := at?_some_of_le (setupTr2_le_step (b := ks.bob)) he1.2.2.2; have hst9_2 := he2.2.2.2
  obtain ⟨tr3, hr3, he3, hlen3, hrnd10, hrnd11, hst13, hnet14, hsig15⟩ := runs_genSignedPrekey_full hst9_2
  obtain ⟨tr4, hr4, he4, hlen4, hrnd16, hrnd17, hst19, hnet20, hsig21⟩ := runs_genPQPrekey_full (at?_some_of_le he3 hst9_2)
  obtain ⟨tr5, hr5, he5, hlen5, hent5⟩ := runs_genPrekeyPairs_full (at?_some_of_le (Trace.le_trans _ _ _ he3 he4) hst9_2) ks.nB
  have hst4_5 := at?_some_of_le (Trace.le_trans _ _ _ he3 (Trace.le_trans _ _ _ he4 he5)) hst4_2
  obtain ⟨tr6, hr6, he6, hlen6, hrndSA, hrndSNA, hstSA, hnetSA, _⟩ := runs_genSignedPrekey_full hst4_5
  obtain ⟨tr7, hr7, he7, hlen7, hrndLA, hrndLNA, hstLA, hnetLA, _⟩ := runs_genPQPrekey_full (at?_some_of_le he6 hst4_5)
  obtain ⟨tr8, hr8, he8, hlen8, hent8⟩ := runs_genPrekeyPairs_full (at?_some_of_le (Trace.le_trans _ _ _ he6 he7) hst4_5) ks.nA
  have hrun : Runs (setupActN ks.alice ks.bob ks.nA ks.nB) Trace.nil () tr8 :=
    Runs.bind (runs_registerIdentity_a ks.alice) (Runs.bind (runs_registerIdentity_b hwf.1)
      (Runs.bind hr3 (Runs.bind hr4 (Runs.bind hr5 (Runs.bind hr6 (Runs.bind hr7 hr8))))))
  have htr : tr8 = setupTraceN ks := hrun.2.symm; subst htr
  have he68 := Trace.le_trans _ _ _ he7 he8; have he58 := Trace.le_trans _ _ _ he6 he68
  have he48 := Trace.le_trans _ _ _ he5 he58; have he38 := Trace.le_trans _ _ _ he4 he48
  have he28 := Trace.le_trans _ _ _ he3 he38; have he18 := Trace.le_trans _ _ _ setupTr2_le_step he28
  have hlen2 : (setupTr2 ks.alice ks.bob).length = 10 := setupTr2_length ks.alice ks.bob
  have hlen3' : tr3.length = 16 := by omega
  have hlen4' : tr4.length = 22 := by omega
  have hlen5' : tr5.length = 22 + 10 * ks.nB := by omega
  have hlen6' : tr6.length = 22 + 10 * ks.nB + 6 := by omega
  have hlen7' : tr7.length = 22 + 10 * ks.nB + 12 := by omega
  rw [hlen2] at hrnd10 hrnd11 hst13 hnet14 hsig15; rw [hlen3'] at hrnd16 hrnd17 hst19 hnet20 hsig21
  rw [hlen4'] at hent5; rw [hlen5'] at hrndSA hrndSNA hstSA hnetSA
  rw [hlen6'] at hrndLA hrndLNA hstLA hnetLA; rw [hlen7'] at hent8
  exact
    { length_eq := by omega
      rnd_ikA := at?_some_of_le he18 he1.1, ev_ikA := at?_some_of_le he18 he1.2.1
      net_ikA := at?_some_of_le he18 he1.2.2.1, st_ikA := at?_some_of_le he18 he1.2.2.2
      rnd_ikB := at?_some_of_le he28 he2.1, ev_ikB := at?_some_of_le he28 he2.2.1
      net_ikB := at?_some_of_le he28 he2.2.2.1, st_ikB := at?_some_of_le he28 hst9_2
      rnd_spkB := at?_some_of_le he38 hrnd10, rnd_spkNB := at?_some_of_le he38 hrnd11
      st_spkB := at?_some_of_le he38 hst13, net_spkB := at?_some_of_le he38 hnet14, sig_spkB := at?_some_of_le he38 hsig15
      rnd_lrB := at?_some_of_le he48 hrnd16, rnd_lrNB := at?_some_of_le he48 hrnd17
      st_lrB := at?_some_of_le he48 hst19, net_lrB := at?_some_of_le he48 hnet20, sig_lrB := at?_some_of_le he48 hsig21
      bob_pairs := fun idx hidx => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hent5 idx hidx
        have ha4 : 22 + 10 * idx + 4 = 26 + 10 * idx := by omega
        have ha5 : 22 + 10 * idx + 5 = 27 + 10 * idx := by omega
        rw [show 22 + 10 * idx + 2 = 24 + 10 * idx by omega] at h2; rw [show 22 + 10 * idx + 3 = 25 + 10 * idx by omega] at h3
        rw [ha4] at h4; rw [ha5] at h5
        rw [show 22 + 10 * idx + 7 = 29 + 10 * idx by omega, ha4] at h6
        rw [show 22 + 10 * idx + 8 = 30 + 10 * idx by omega, ha4] at h7
        rw [show 22 + 10 * idx + 9 = 31 + 10 * idx by omega, ha4, ha5] at h8
        exact ⟨at?_some_of_le he58 h1, at?_some_of_le he58 h2, at?_some_of_le he58 h3, at?_some_of_le he58 h4,
               at?_some_of_le he58 h5, at?_some_of_le he58 h6, at?_some_of_le he58 h7, at?_some_of_le he58 h8⟩
      rnd_spkA := at?_some_of_le he68 hrndSA, rnd_spkNA := at?_some_of_le he68 hrndSNA
      st_spkA := at?_some_of_le he68 hstSA, net_spkA := at?_some_of_le he68 hnetSA
      rnd_lrA := at?_some_of_le he8 hrndLA, rnd_lrNA := at?_some_of_le he8 hrndLNA
      st_lrA := at?_some_of_le he8 hstLA, net_lrA := at?_some_of_le he8 hnetLA
      alice_pairs := fun idx hidx => let ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := hent8 idx hidx; ⟨h1, h2, h3, h4, h5, h6, h7⟩ }

theorem mem_setupRandomsAtN_of_at? {ks : KeygenSetup} {i sz : Nat}
    (hat : (setupTraceN ks).at? i = some (RndEntry sz)) :
    (i, sz) ∈ setupRandomsAtN ks := by
  unfold setupRandomsAtN
  refine List.mem_filterMap.mpr ⟨i, ?_, ?_⟩
  · unfold newIndices
    have hlt := lt_length_of_at?_some hat
    have hnil : (Trace.nil : ExecTrace).length = 0 := DY.Trace.length_eq_1
    rw [hnil]
    simpa [Nat.sub_zero] using List.mem_map.mpr ⟨i, List.mem_range.mpr hlt, Nat.zero_add i⟩
  · rw [hat]; rfl

theorem ghost_sigma_of_setup_rnd {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    (h : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs)
    {ts sz : Nat} (hat : (setupTraceN ks).at? ts = some (RndEntry sz)) :
    g.σ ts sz = ks.fresh ts sz :=
  h.2.1.1 (ts, sz) (mem_setupRandomsAtN_of_at? hat)

unseal DY.Bytes in
private instance subRandomSF (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    DY.Bytes.SubFunction (concretizeRandom g) (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _
    ⟨fun _ _ => by simp only [concretizeAll, allFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩

unseal DY.Bytes in
private instance subDhPkSF (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    DY.Bytes.SubFunction (concretizeDhPk interp) (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _
    ⟨fun _ _ => by simp only [concretizeAll, allFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩

unseal DY.Bytes in
private instance subKemPkSF (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    DY.Bytes.SubFunction (concretizeKemPk S) (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _
    ⟨fun _ _ => by
      simp only [concretizeAll, allFuns, kemFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩

unseal DY.Bytes in
private instance subLitSF (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    DY.Bytes.SubFunction concretizeLit (concretizeAll interp S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _
    ⟨fun _ _ => by
      simp only [concretizeAll, allFuns, litFuns, DY.Bytes.PartialFunction.combine_eq]; rfl⟩

theorem gamma_randTerm_pos (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (idx sz : Nat) (hsz : sz ≠ 0) :
    gamma interp S g (randTerm idx sz) = g.σ idx sz := by
  unfold gamma gamma' randTerm
  show ((({ timestamp := idx, size := sz } : DY.Random.Random DY.Bytes).pack).rec
    (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
  simp [concretizeRandom, hsz, DY.Libsignal.Composed.Refinement.node]

theorem gamma_dhPk_kg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (sk : DY.Bytes) :
    gamma interp S g (DY.DiffieHellman.dhPk sk) = pubBytes interp (gamma interp S g sk) := by
  unfold gamma gamma' DY.DiffieHellman.dhPk
  show ((({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g)]
  rfl

theorem gamma_kemPk_kg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (seed : DY.Bytes) :
    gamma interp S g (DY.PQKem.kemPk seed) = S.kemPk (gamma interp S g seed) := by
  unfold gamma gamma' DY.PQKem.kemPk
  show ((({ sk := seed } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll interp S g)]
  rfl

theorem gamma_litOf_kg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (b : HwBytes) :
    gamma interp S g (litOf b) = b := by
  unfold gamma gamma' litOf
  rw [DY.Bytes.rec_eq concretizeLit (concretizeAll interp S g)]
  exact DY.Libsignal.Refinement.ofByteArray_toByteArray b

theorem realOpaqueSem_kemPk_eq (interp : ExternInterpretation) (s : HwBytes) :
    (realOpaqueSem interp).kemPk s = (kyber1024KeyPair s).1 := by
  dsimp only [realOpaqueSem, realKemPk]

/-! ## 3. Core `ExplainsKeygen` & `¬ ReadCollisionKeygen` Step Algebra -/

/-- Initial ghost assigning `ks.fresh` to every `(ts, sz)` and `[]` to every `addr`. -/
@[expose] def initGhostKg (ks : KeygenSetup) : Ghost := ⟨ks.fresh, fun _ => []⟩

theorem explainsKeygen_nil
    {R : Inputs → Option Outcome → Prop}
    (hmod : KeygenRunMatchesModel R)
    (interp : ExternInterpretation)
    (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (kb : KeygenBoot R ks) :
    ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp)
      (initGhostKg ks) [] [] [] :=
  ⟨keygenBoot_publicMatches hmod interp hcontracts hmatch ks hwf kb,
   realOpaqueSem_ready interp hmatch ks hwf (initGhostKg ks) (fun _ _ => rfl),
   ⟨(fun _ hv => nomatch hv), (fun _ => Or.inl rfl), (fun _ hv => nomatch hv)⟩,
   ⟨setupRandomsN_length ks hwf, setupTraceN_reachable ks hwf, trivial,
     fun _ _ _ _ _ _ _ _ hi => by simp at hi⟩,
   .nil (fun _ hx => by cases hx)⟩

theorem not_readCollisionKeygen_nil {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss [] := by
  rintro ⟨evs₁, ev, evs₂, _, _, _, _, _, heq, _⟩
  cases evs₁ <;> cases heq

theorem stepsWF_append_iff : ∀ (xs ys : List Step) (tr : ExecTrace),
    StepsWF (xs ++ ys) tr ↔ StepsWF xs tr ∧ StepsWF ys (runSteps xs tr)
  | [], _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | _ :: xs, ys, tr => by
    constructor
    · rintro ⟨hpre, hloc, hrest⟩
      obtain ⟨h1, h2⟩ := (stepsWF_append_iff xs ys _).mp hrest
      exact ⟨⟨hpre, hloc, h1⟩, h2⟩
    · rintro ⟨⟨hpre, hloc, h1⟩, h2⟩
      exact ⟨hpre, hloc, (stepsWF_append_iff xs ys _).mpr ⟨h1, h2⟩⟩

theorem stepsStateFaithfulN_append_noLoad {ks : KeygenSetup} {ss extra : List Step}
    (hsf : StepsStateFaithfulN ks ss)
    (hno : ∀ s ∈ extra, s.stateLoad? = none) :
    StepsStateFaithfulN ks (ss ++ extra) := by
  intro i j si sj p k b hij hi hj hload hok hload'
  by_cases hjlt : j < ss.length
  · have hilt : i < ss.length := Nat.lt_trans hij hjlt
    rw [List.getElem?_append_left hilt] at hi
    rw [List.getElem?_append_left hjlt] at hj
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hok
    exact hsf i j si sj p k b hij hi hj hload hok hload'
  · have hjge : ss.length ≤ j := Nat.le_of_not_lt hjlt
    rw [List.getElem?_append_right hjge] at hj
    have hmem : sj ∈ extra := List.mem_of_getElem? hj
    rw [hno sj hmem] at hload'
    cases hload'

theorem modelRunWFN_append_noLoad {ks : KeygenSetup} {ss extra : List Step}
    (hm : ModelRunWFN ks ss)
    (hsteps : StepsWF extra (runTraceN ks ss))
    (hno : ∀ s ∈ extra, s.stateLoad? = none) :
    ModelRunWFN ks (ss ++ extra) :=
  ⟨hm.1, hm.2.1,
   (stepsWF_append_iff ss extra (setupTraceN ks)).mpr ⟨hm.2.2.1, hsteps⟩,
   stepsStateFaithfulN_append_noLoad hm.2.2.2 hno⟩

theorem ghostWFKeygen_append_nonRng {ks : KeygenSetup} {g : Ghost} {vis v : List VisEntry}
    (hg : GhostWFKeygen ks g vis)
    (hv : ∀ ve ∈ v, ve.kind ≠ .rng ∧ ve.kind ≠ .send) :
    GhostWFKeygen ks g (vis ++ v) := by
  refine ⟨fun w hw hwk => ?_, hg.2.1, fun w hw hwk => ?_⟩
  · rcases List.mem_append.mp hw with hw_vis | hw_v
    · exact hg.1 w hw_vis hwk
    · exact absurd hwk (hv w hw_v).1
  · rcases List.mem_append.mp hw with hw_vis | hw_v
    · exact hg.2.2 w hw_vis hwk
    · exact absurd hwk (hv w hw_v).2

theorem vis_ne_rng_send_leak (ts : List DY.Bytes) (l : VisByteLayout) (a : Option Nat) :
    ∀ ve ∈ [({ kind := .leak, terms := ts, layout := l, anchor := a } : VisEntry)],
      ve.kind ≠ .rng ∧ ve.kind ≠ .send := by
  intro ve hx
  rcases List.mem_singleton.mp hx with rfl
  dsimp only
  exact ⟨by decide, by decide⟩

theorem matchesEventsAtKeygen_snoc_run0 {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ev : RunEvent} (hrej : RunRejectedKg ev) :
    ∀ {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss (evs ++ [.run ev]) vis
  | initIds, bobBk, tr, ss, _, _, .nil hinv => by
    have h0 : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ [])
        [.run ev] [] :=
      .run0 hinv hrej (.nil (fun _ hx => nomatch hx))
    simpa only [List.append_nil, List.nil_append] using h0
  | _, _, _, _, _, _, .run1 hpre hrm hrest =>
    .run1 hpre hrm (matchesEventsAtKeygen_snoc_run0 hrej hrest)
  | _, _, _, _, _, _, .run0 hpre hrej₀ hrest =>
    .run0 hpre hrej₀ (matchesEventsAtKeygen_snoc_run0 hrej hrest)
  | _, _, _, _, _, _, .env hpre hem hrest =>
    .env hpre hem (matchesEventsAtKeygen_snoc_run0 hrej hrest)
  | _, _, _, _, _, _, .clear hrest =>
    .clear (matchesEventsAtKeygen_snoc_run0 hrej hrest)

theorem explainsKeygen_snoc_rejected_run {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    {ev : RunEvent}
    (h : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs)
    (hrej : RunRejectedKg ev) :
    ExplainsKeygen interp kemKeyGen ks kb S g ss vis (evs ++ [.run ev]) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, matchesEventsAtKeygen_snoc_run0 hrej h.2.2.2.2⟩

theorem not_readCollisionKeygen_snoc_rejected {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {evs : List CliEventKg} {ev : RunEvent}
    (hrej : RunRejectedKg ev)
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss (evs ++ [.run ev]) := by
  rintro ⟨evs₁, ev₀, evs₂, ss₁, ss₂, m, vis₁, out, heq, hss, hcmd, hexit, hme, hcol⟩
  cases hrev : evs₂.reverse with
  | nil =>
    have hnil : evs₂ = [] := List.reverse_eq_nil_iff.mp hrev
    subst hnil
    have hlast := List.append_inj_right' heq rfl
    injection hlast with hev_run
    injection hev_run with hev_eq
    subst hev_eq
    exact hrej out hexit
  | cons last init_rev =>
    have hevs2_eq : evs₂ = init_rev.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    rw [hevs2_eq] at heq
    have heq' : evs ++ [.run ev] = (evs₁ ++ .run ev₀ :: init_rev.reverse) ++ [last] := by
      simpa [List.append_assoc] using heq
    have hpre := List.append_inj_left' heq' rfl
    exact hnrc ⟨evs₁, ev₀, init_rev.reverse, ss₁, ss₂, m, vis₁, out, hpre, hss, hcmd, hexit, hme, hcol⟩

theorem matchesEventsAtKeygen_snoc_clear {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} (p : Participant) :
    ∀ {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss (evs ++ [.clear p]) vis
  | _, _, _, _, _, _, .nil hinv => .clear (.nil hinv)
  | _, _, _, _, _, _, .run1 hpre hrm hrest =>
    .run1 hpre hrm (matchesEventsAtKeygen_snoc_clear p hrest)
  | _, _, _, _, _, _, .run0 hpre hrej hrest =>
    .run0 hpre hrej (matchesEventsAtKeygen_snoc_clear p hrest)
  | _, _, _, _, _, _, .env hpre hem hrest =>
    .env hpre hem (matchesEventsAtKeygen_snoc_clear p hrest)
  | _, _, _, _, _, _, .clear hrest =>
    .clear (matchesEventsAtKeygen_snoc_clear p hrest)

theorem explainsKeygen_snoc_clear {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    (p : Participant)
    (h : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) :
    ExplainsKeygen interp kemKeyGen ks kb S g ss vis (evs ++ [.clear p]) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, matchesEventsAtKeygen_snoc_clear p h.2.2.2.2⟩

theorem matchesEventsAtKeygen_snoc_env_pre {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pre : List Step} {s : Step} {ev : EnvEvent} {v : List VisEntry}
    (hpre : ∀ x ∈ pre, x.cls = .invisible) :
    ∀ {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      EnvMatchesKeygen interp kemKeyGen ks S g (runSteps pre (runSteps ss tr)) s ev v →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ (pre ++ [s]))
        (evs ++ [.env ev]) (vis ++ v)
  | initIds, bobBk, tr, ss, _, _, .nil hinv, hem => by
    have hpre' : ∀ x ∈ ss ++ pre, x.cls = .invisible := fun x hx =>
      (List.mem_append.mp hx).elim (hinv x) (hpre x)
    have h0 : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr
        ((ss ++ pre) ++ s :: []) [.env ev] (v ++ []) :=
      .env hpre' (by simpa only [runSteps_append] using hem) (.nil (fun _ hx => nomatch hx))
    simpa only [List.append_assoc, List.append_nil, List.nil_append] using h0
  | _, _, _, _, _, _, .run1 hp hrm hrest, hem => by
    have ih := matchesEventsAtKeygen_snoc_env_pre hpre hrest
      (by simpa only [runSteps_append, runSteps] using hem)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.run1 hp hrm ih
  | _, _, _, _, _, _, .run0 hp hrej hrest, hem => by
    have ih := matchesEventsAtKeygen_snoc_env_pre hpre hrest
      (by simpa only [runSteps_append] using hem)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.run0 hp hrej ih
  | _, _, _, _, _, _, .env hp hem₀ hrest, hem => by
    have ih := matchesEventsAtKeygen_snoc_env_pre hpre hrest
      (by simpa only [runSteps_append, runSteps] using hem)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.env hp hem₀ ih
  | _, _, _, _, _, _, .clear hrest, hem =>
    .clear (matchesEventsAtKeygen_snoc_env_pre hpre hrest hem)

theorem explainsKeygen_snoc_env {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis v : List VisEntry} {evs : List CliEventKg}
    {s : Step} {ev : EnvEvent}
    (h : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs)
    (hpre : s.PreCond (runTraceN ks ss))
    (hlok : s.LocalOk (runTraceN ks ss))
    (hnoload : s.stateLoad? = none)
    (hv : ∀ ve ∈ v, ve.kind ≠ .rng ∧ ve.kind ≠ .send)
    (hem : EnvMatchesKeygen interp kemKeyGen ks S g (runTraceN ks ss) s ev v) :
    ExplainsKeygen interp kemKeyGen ks kb S g (ss ++ [s]) (vis ++ v) (evs ++ [.env ev]) :=
  ⟨h.1, h.2.1, ghostWFKeygen_append_nonRng h.2.2.1 hv,
    modelRunWFN_append_noLoad h.2.2.2.1 ⟨hpre, hlok, trivial⟩
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hnoload),
    matchesEventsAtKeygen_snoc_env_pre (pre := []) (fun _ hx => nomatch hx) h.2.2.2.2 hem⟩

private theorem stepReadsCollisionOnKeygen_cls_party {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {vis₁ : List VisEntry} {salts : List DY.Bytes}
    {inp : HwBytes} {m : Step}
    (h : StepReadsCollisionOnKeygen interp kemKeyGen ks S g tr vis₁ salts inp m) :
    m.cls = .party := by
  cases m <;> first | rfl | exact False.elim h

private theorem append_singleton_eq_append_cons {α : Type} {xs ys zs : List α} {a b : α}
    (heq : xs ++ [a] = ys ++ b :: zs) (hne : a ≠ b) :
    ∃ zs', zs = zs' ++ [a] ∧ xs = ys ++ b :: zs' := by
  induction zs using List.reverseRecOn with
  | nil =>
    have hab : [a] = [b] := List.append_inj_right' heq rfl
    injection hab with h'
    exact False.elim (hne h')
  | append_singleton zs' z _ =>
    have heq' : xs ++ [a] = (ys ++ b :: zs') ++ [z] := by simpa [List.append_assoc] using heq
    have haz : [a] = [z] := List.append_inj_right' heq' rfl
    injection haz with hza
    subst hza
    exact ⟨zs', rfl, List.append_inj_left' heq' rfl⟩

private theorem append_list_eq_append_cons_of_not_mem {α : Type} {xs ext ys zs : List α} {b : α}
    (heq : xs ++ ext = ys ++ b :: zs) (hnot : b ∉ ext) :
    ∃ zs', zs = zs' ++ ext ∧ xs = ys ++ b :: zs' := by
  induction ext using List.reverseRecOn generalizing zs with
  | nil => exact ⟨zs, by simp, by simpa using heq⟩
  | append_singleton ext' a ih =>
    have heq' : (xs ++ ext') ++ [a] = ys ++ b :: zs := by simpa [List.append_assoc] using heq
    have hne : a ≠ b := fun h => hnot (by subst h; simp)
    obtain ⟨zs₁, rfl, hxs⟩ := append_singleton_eq_append_cons heq' hne
    have hnot' : b ∉ ext' := fun h => hnot (List.mem_append_left _ h)
    obtain ⟨zs₂, rfl, rfl⟩ := ih hxs hnot'
    exact ⟨zs₂, by simp [List.append_assoc], rfl⟩

theorem not_readCollisionKeygen_snoc_clear {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {evs : List CliEventKg} (p : Participant)
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss (evs ++ [.clear p]) := by
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit, hm₁, hcol⟩
  obtain ⟨evs₂', _, rfl⟩ := append_singleton_eq_append_cons hevs (fun h => by cases h)
  exact hnrc ⟨evs₁, ev, evs₂', ss₁, ss₂, m, vis₁, out, rfl, hss, hcmd, hexit, hm₁, hcol⟩

theorem not_readCollisionKeygen_snoc_env_ext {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss ext : List Step} {evs : List CliEventKg} {e : EnvEvent}
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs)
    (hnonParty : ∀ x ∈ ext, x.cls ≠ .party) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g (ss ++ ext) (evs ++ [.env e]) := by
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, hcmd, hexit, hm₁, hcol⟩
  obtain ⟨evs₂', _, rfl⟩ := append_singleton_eq_append_cons hevs (fun h => by cases h)
  have hm_not_mem : m ∉ ext := fun hm =>
    hnonParty m hm (stepReadsCollisionOnKeygen_cls_party hcol)
  obtain ⟨ss₂', _, rfl⟩ := append_list_eq_append_cons_of_not_mem hss hm_not_mem
  exact hnrc ⟨evs₁, ev, evs₂', ss₁, ss₂', m, vis₁, out, rfl, rfl, hcmd, hexit, hm₁, hcol⟩

theorem invertsGuardedKeygen_prefix {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {evs more : List CliEventKg}
    (h : InvertsGuardedKeygen interp kemKeyGen ks (evs ++ more)) :
    InvertsGuardedKeygen interp kemKeyGen ks evs := by
  intro pre post e heq
  exact h pre (post ++ more) e (by rw [heq]; simp)

private theorem runSteps_reachable : ∀ (ss : List Step) {tr : ExecTrace},
    tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, htr, _ => htr
  | s :: ss, _, htr, ⟨hpre, _, hrest⟩ =>
    runSteps_reachable ss (Trace.Reachable.Step s.toInput hpre htr) hrest

/-- Every `ModelRunWFN` trace is reachable in `DY.Libsignal.Composed.reachability`
(unlocking `CREF/TR/G1/MacKdfSafeTR*` lemmas directly on `runTraceN ks ss`). -/
theorem modelRunWFN_reachable {ks : KeygenSetup} {ss : List Step} (h : ModelRunWFN ks ss) :
    (runTraceN ks ss).Reachable reachability :=
  runSteps_reachable ss h.2.1 h.2.2.1

/-- Inner `SignalMessage` bodies emitted by exit-0 `send` calls along `evs`. -/
@[expose] def sentBodiesKg : List CliEventKg → List HwBytes
  | [] => []
  | .run ev :: rest =>
    (match ev.exit, ev.cmd with
     | some (0, out), .send _ => (sentBodyKg out).toList
     | _, _ => []) ++ sentBodiesKg rest
  | .env _ :: rest => sentBodiesKg rest
  | .clear _ :: rest => sentBodiesKg rest

theorem sentBodiesKg_append : ∀ (evs₁ evs₂ : List CliEventKg),
    sentBodiesKg (evs₁ ++ evs₂) = sentBodiesKg evs₁ ++ sentBodiesKg evs₂
  | [], _ => rfl
  | .run ev :: rest, evs₂ => by
    simp only [List.cons_append, sentBodiesKg, sentBodiesKg_append rest evs₂, List.append_assoc]
  | .env _ :: rest, evs₂ => sentBodiesKg_append rest evs₂
  | .clear _ :: rest, evs₂ => sentBodiesKg_append rest evs₂

theorem sentBodiesKg_snoc_env (evs : List CliEventKg) (e : EnvEvent) :
    sentBodiesKg (evs ++ [.env e]) = sentBodiesKg evs := by
  rw [sentBodiesKg_append]; simp [sentBodiesKg]

theorem sentBodiesKg_snoc_clear (evs : List CliEventKg) (p : Participant) :
    sentBodiesKg (evs ++ [.clear p]) = sentBodiesKg evs := by
  rw [sentBodiesKg_append]; simp [sentBodiesKg]

theorem sentBodiesKg_snoc_run_rejected (evs : List CliEventKg) {ev : RunEvent}
    (hrej : RunRejectedKg ev) :
    sentBodiesKg (evs ++ [.run ev]) = sentBodiesKg evs := by
  rw [sentBodiesKg_append]
  have h0 : sentBodiesKg [.run ev] = [] := by
    unfold sentBodiesKg
    cases hex : ev.exit with
    | none => rfl
    | some p =>
      rcases p with ⟨code, out⟩
      cases code with
      | zero => exact False.elim (hrej out hex)
      | succ _ => simp [sentBodiesKg]
  rw [h0, List.append_nil]

/-- Updates `initIds` on exit-0 `init` events only (matching `.run1` vs `.run0` in
`MatchesEventsAtKeygen`). -/
@[expose] def nextBundleIdsOfEventKg (initIds : Option BundlePreKeyIdsKg) (ev : RunEvent) :
    Option BundlePreKeyIdsKg :=
  match ev.exit with
  | some (0, _) => nextBundleIdsKg initIds ev
  | _ => initIds

/-- Tracks the active `BundlePreKeyIdsKg` from `initIds` across a sequence of CLI events. -/
@[expose] def finalInitIdsKgFrom (initIds : Option BundlePreKeyIdsKg) :
    List CliEventKg → Option BundlePreKeyIdsKg
  | [] => initIds
  | .run ev :: rest => finalInitIdsKgFrom (nextBundleIdsOfEventKg initIds ev) rest
  | .env _ :: rest => finalInitIdsKgFrom initIds rest
  | .clear _ :: rest => finalInitIdsKgFrom initIds rest

/-- Active `BundlePreKeyIdsKg` after replaying `evs` from `none`. -/
@[expose] def finalInitIdsKg (evs : List CliEventKg) : Option BundlePreKeyIdsKg :=
  finalInitIdsKgFrom none evs

theorem nextBundleIdsOfEventKg_of_exit0 (initIds : Option BundlePreKeyIdsKg) {ev : RunEvent}
    {out : HwBytes} (hex : ev.exit = some (0, out)) :
    nextBundleIdsOfEventKg initIds ev = nextBundleIdsKg initIds ev := by
  simp [nextBundleIdsOfEventKg, hex]

theorem nextBundleIdsOfEventKg_of_rejected (initIds : Option BundlePreKeyIdsKg) {ev : RunEvent}
    (hrej : RunRejectedKg ev) :
    nextBundleIdsOfEventKg initIds ev = initIds := by
  unfold nextBundleIdsOfEventKg
  cases hex : ev.exit with
  | none => rfl
  | some p =>
    rcases p with ⟨code, out⟩
    cases code with
    | zero => exact False.elim (hrej out hex)
    | succ _ => rfl

theorem finalInitIdsKgFrom_append : ∀ (evs₁ evs₂ : List CliEventKg)
    (initIds : Option BundlePreKeyIdsKg),
    finalInitIdsKgFrom initIds (evs₁ ++ evs₂) =
      finalInitIdsKgFrom (finalInitIdsKgFrom initIds evs₁) evs₂
  | [], _, _ => rfl
  | .run ev :: rest, evs₂, initIds =>
    finalInitIdsKgFrom_append rest evs₂ (nextBundleIdsOfEventKg initIds ev)
  | .env _ :: rest, evs₂, initIds => finalInitIdsKgFrom_append rest evs₂ initIds
  | .clear _ :: rest, evs₂, initIds => finalInitIdsKgFrom_append rest evs₂ initIds

theorem finalInitIdsKg_snoc_env (evs : List CliEventKg) (e : EnvEvent) :
    finalInitIdsKg (evs ++ [.env e]) = finalInitIdsKg evs := by
  unfold finalInitIdsKg
  rw [finalInitIdsKgFrom_append]; rfl

theorem finalInitIdsKg_snoc_clear (evs : List CliEventKg) (p : Participant) :
    finalInitIdsKg (evs ++ [.clear p]) = finalInitIdsKg evs := by
  unfold finalInitIdsKg
  rw [finalInitIdsKgFrom_append]; rfl

theorem finalInitIdsKg_snoc_run (evs : List CliEventKg) (ev : RunEvent) :
    finalInitIdsKg (evs ++ [.run ev]) = nextBundleIdsOfEventKg (finalInitIdsKg evs) ev := by
  unfold finalInitIdsKg
  rw [finalInitIdsKgFrom_append]; rfl

theorem finalInitIdsKg_snoc_run_rejected (evs : List CliEventKg) {ev : RunEvent}
    (hrej : RunRejectedKg ev) :
    finalInitIdsKg (evs ++ [.run ev]) = finalInitIdsKg evs := by
  rw [finalInitIdsKg_snoc_run, nextBundleIdsOfEventKg_of_rejected _ hrej]

theorem nextBobBaseKeyKg_of_rejected (ks : KeygenSetup) (bobBk : Option HwBytes) {ev : RunEvent}
    (hrej : RunRejectedKg ev) :
    nextBobBaseKeyKg ks bobBk (.run ev) = bobBk := by
  unfold nextBobBaseKeyKg
  cases hex : ev.exit with
  | none => simp [hex]
  | some p =>
    rcases p with ⟨code, out⟩
    cases code with
    | zero => exact False.elim (hrej out hex)
    | succ _ => simp [hex]

theorem activeBobBaseKeyKg_append (ks : KeygenSetup) (evs₁ evs₂ : List CliEventKg) :
    activeBobBaseKeyKg ks (evs₁ ++ evs₂) =
      evs₂.foldl (nextBobBaseKeyKg ks) (activeBobBaseKeyKg ks evs₁) := by
  unfold activeBobBaseKeyKg
  exact List.foldl_append

theorem activeBobBaseKeyKg_snoc_env (ks : KeygenSetup) (evs : List CliEventKg) (e : EnvEvent) :
    activeBobBaseKeyKg ks (evs ++ [.env e]) = activeBobBaseKeyKg ks evs := by
  rw [activeBobBaseKeyKg_append]; rfl

theorem activeBobBaseKeyKg_snoc_clear (ks : KeygenSetup) (evs : List CliEventKg) (p : Participant) :
    activeBobBaseKeyKg ks (evs ++ [.clear p]) =
      if p = ks.bob then none else activeBobBaseKeyKg ks evs := by
  rw [activeBobBaseKeyKg_append]; rfl

theorem activeBobBaseKeyKg_snoc_run (ks : KeygenSetup) (evs : List CliEventKg) (ev : RunEvent) :
    activeBobBaseKeyKg ks (evs ++ [.run ev]) =
      nextBobBaseKeyKg ks (activeBobBaseKeyKg ks evs) (.run ev) := by
  rw [activeBobBaseKeyKg_append]; rfl

theorem activeBobBaseKeyKg_snoc_run_rejected (ks : KeygenSetup) (evs : List CliEventKg)
    {ev : RunEvent} (hrej : RunRejectedKg ev) :
    activeBobBaseKeyKg ks (evs ++ [.run ev]) = activeBobBaseKeyKg ks evs := by
  rw [activeBobBaseKeyKg_snoc_run, nextBobBaseKeyKg_of_rejected ks _ hrej]

/-- Appends an exit-0 party run `pre ++ [s]` matching `ev` at the end of `MatchesEventsAtKeygen`. -/
theorem matchesEventsAtKeygen_snoc_run1 {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pre : List Step} {s : Step} {ev : RunEvent} {v : List VisEntry}
    (hpre : ∀ x ∈ pre, x.cls = .invisible) :
    ∀ {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis →
      RunMatchesKeygen interp kemKeyGen ks S g (runSteps pre (runSteps ss tr)) s ev v
        (finalInitIdsKgFrom initIds evs) (evs.foldl (nextBobBaseKeyKg ks) bobBk) →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ (pre ++ [s]))
        (evs ++ [.run ev]) (vis ++ v)
  | initIds, bobBk, tr, ss, _, _, .nil hinv, hrm => by
    have hpre' : ∀ x ∈ ss ++ pre, x.cls = .invisible := fun x hx =>
      (List.mem_append.mp hx).elim (hinv x) (hpre x)
    have h0 : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr
        ((ss ++ pre) ++ s :: []) [.run ev] (v ++ []) :=
      .run1 hpre' (by simpa only [runSteps_append, finalInitIdsKgFrom, List.foldl_nil] using hrm)
        (.nil (fun _ hx => nomatch hx))
    simpa only [List.append_assoc, List.append_nil, List.nil_append] using h0
  | initIds, bobBk, _, _, _, _, .run1 hp hrm₀ hrest, hrm => by
    obtain ⟨out₀, hex₀⟩ := hrm₀.2.2.2.2.2.1
    have hnext := nextBundleIdsOfEventKg_of_exit0 initIds hex₀
    have ih := matchesEventsAtKeygen_snoc_run1 hpre hrest
      (by simpa only [runSteps_append, runSteps, finalInitIdsKgFrom, hnext, List.foldl_cons] using hrm)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.run1 hp hrm₀ ih
  | initIds, bobBk, _, _, _, _, .run0 hp hrej hrest, hrm => by
    have hnext := nextBundleIdsOfEventKg_of_rejected initIds hrej
    have hbk := nextBobBaseKeyKg_of_rejected ks bobBk hrej
    have ih := matchesEventsAtKeygen_snoc_run1 hpre hrest
      (by simpa only [runSteps_append, finalInitIdsKgFrom, hnext, List.foldl_cons, hbk] using hrm)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.run0 hp hrej ih
  | _, _, _, _, _, _, .env hp hem hrest, hrm => by
    have ih := matchesEventsAtKeygen_snoc_run1 hpre hrest
      (by simpa only [runSteps_append, runSteps, finalInitIdsKgFrom, List.foldl_cons,
        nextBobBaseKeyKg] using hrm)
    simpa only [List.append_assoc, List.cons_append] using MatchesEventsAtKeygen.env hp hem ih
  | _, _, _, _, _, _, .clear hrest, hrm =>
    .clear (matchesEventsAtKeygen_snoc_run1 hpre hrest
      (by simpa only [finalInitIdsKgFrom, List.foldl_cons] using hrm))

theorem matchesEventsAtKeygen_nil_inv {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
    {ss : List Step} {vis : List VisEntry}
    (h : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss [] vis) :
    (∀ x ∈ ss, x.cls = .invisible) ∧ vis = [] := by
  cases h with
  | nil hinv => exact ⟨hinv, rfl⟩

/-- Splits `MatchesEventsAtKeygen` along an event-list concatenation `evs₁ ++ evs₂`. -/
theorem matchesEventsAtKeygen_append_split {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} :
    ∀ (evs₁ evs₂ : List CliEventKg) {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
      {tr : ExecTrace} {ss : List Step} {vis : List VisEntry},
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss (evs₁ ++ evs₂) vis →
      ∃ ss₁ ss₂ vis₁ vis₂,
        ss = ss₁ ++ ss₂ ∧ vis = vis₁ ++ vis₂ ∧
        MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss₁ evs₁ vis₁ ∧
        MatchesEventsAtKeygen interp kemKeyGen ks S g (finalInitIdsKgFrom initIds evs₁)
          (evs₁.foldl (nextBobBaseKeyKg ks) bobBk) (runSteps ss₁ tr) ss₂ evs₂ vis₂
  | [], evs₂, initIds, bobBk, tr, ss, vis, hm =>
    ⟨[], ss, [], vis, rfl, rfl, .nil (fun _ hx => nomatch hx), hm⟩
  | e :: evs₁, evs₂, initIds, bobBk, tr, ss, vis, hm => by
    cases hm with
    | run1 hpre hrm hrest =>
      obtain ⟨out₀, hex₀⟩ := hrm.2.2.2.2.2.1
      have hnext := nextBundleIdsOfEventKg_of_exit0 initIds hex₀
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ :=
        matchesEventsAtKeygen_append_split evs₁ evs₂ hrest
      refine ⟨_ ++ _ :: ss₁, ss₂, _ ++ vis₁, vis₂,
        by simp [List.append_assoc], by simp [List.append_assoc],
        .run1 hpre hrm hm₁, ?_⟩
      simpa only [runSteps_append, runSteps, finalInitIdsKgFrom, hnext, List.foldl_cons] using hm₂
    | run0 hpre hrej hrest =>
      have hnext := nextBundleIdsOfEventKg_of_rejected initIds hrej
      have hbk := nextBobBaseKeyKg_of_rejected ks bobBk hrej
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ :=
        matchesEventsAtKeygen_append_split evs₁ evs₂ hrest
      refine ⟨_ ++ ss₁, ss₂, vis₁, vis₂,
        by simp [List.append_assoc], rfl,
        .run0 hpre hrej hm₁, ?_⟩
      simpa only [runSteps_append, finalInitIdsKgFrom, hnext, List.foldl_cons, hbk] using hm₂
    | env hpre hem hrest =>
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ :=
        matchesEventsAtKeygen_append_split evs₁ evs₂ hrest
      refine ⟨_ ++ _ :: ss₁, ss₂, _ ++ vis₁, vis₂,
        by simp [List.append_assoc], by simp [List.append_assoc],
        .env hpre hem hm₁, ?_⟩
      simpa only [runSteps_append, runSteps, finalInitIdsKgFrom, List.foldl_cons,
        nextBobBaseKeyKg] using hm₂
    | clear hrest =>
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ :=
        matchesEventsAtKeygen_append_split evs₁ evs₂ hrest
      exact ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, .clear hm₁, hm₂⟩

theorem matchesEventsAtKeygen_singleton_env_inv {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
    {ss : List Step} {e : EnvEvent} {vis : List VisEntry}
    (h : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss [.env e] vis) :
    ∃ pre s tail,
      ss = pre ++ s :: tail ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      (∀ x ∈ tail, x.cls = .invisible) ∧
      EnvMatchesKeygen interp kemKeyGen ks S g (runSteps pre tr) s e vis := by
  cases h with
  | env hpre hem hrest =>
    obtain ⟨htail, rfl⟩ := matchesEventsAtKeygen_nil_inv hrest
    exact ⟨_, _, _, rfl, hpre, htail, by simpa using hem⟩

theorem matchesEventsAtKeygen_singleton_clear_inv {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
    {ss : List Step} {p : Participant} {vis : List VisEntry}
    (h : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss [.clear p] vis) :
    (∀ x ∈ ss, x.cls = .invisible) ∧ vis = [] := by
  cases h with
  | clear hrest => exact matchesEventsAtKeygen_nil_inv hrest

theorem matchesEventsAtKeygen_singleton_run_inv {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
    {ss : List Step} {ev : RunEvent} {vis : List VisEntry}
    (h : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss [.run ev] vis) :
    (RunRejectedKg ev ∧ (∀ x ∈ ss, x.cls = .invisible) ∧ vis = []) ∨
    (∃ pre s tail,
      ss = pre ++ s :: tail ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      (∀ x ∈ tail, x.cls = .invisible) ∧
      RunMatchesKeygen interp kemKeyGen ks S g (runSteps pre tr) s ev vis initIds bobBk) := by
  cases h with
  | run0 hpre hrej hrest =>
    obtain ⟨htail, rfl⟩ := matchesEventsAtKeygen_nil_inv hrest
    exact Or.inl ⟨hrej, fun x hx => (List.mem_append.mp hx).elim (hpre x) (htail x), rfl⟩
  | run1 hpre hrm hrest =>
    obtain ⟨htail, rfl⟩ := matchesEventsAtKeygen_nil_inv hrest
    exact Or.inr ⟨_, _, _, rfl, hpre, htail, by simpa using hrm⟩

/-- Prefix projection of `ExplainsKeygen ∧ ¬ ReadCollisionKeygen` across any split. -/
theorem explainsKeygen_prefix_of_split {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss₁ ss₂ : List Step} {vis₁ vis₂ : List VisEntry}
    {evs₁ evs₂ : List CliEventKg}
    (hE : ExplainsKeygen interp kemKeyGen ks kb S g (ss₁ ++ ss₂) (vis₁ ++ vis₂) (evs₁ ++ evs₂))
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g (ss₁ ++ ss₂) (evs₁ ++ evs₂))
    (hm₁ : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss₁ evs₁ vis₁) :
    ExplainsKeygen interp kemKeyGen ks kb S g ss₁ vis₁ evs₁ ∧
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss₁ evs₁ := by
  refine ⟨⟨hE.1, hE.2.1, ?_, ?_, hm₁⟩, ?_⟩
  · refine ⟨fun v hv hvk ts n hn hmem =>
      hE.2.2.1.1 v (List.mem_append_left _ hv) hvk ts n hn hmem,
      hE.2.2.1.2.1,
      fun v hv hvk => hE.2.2.1.2.2 v (List.mem_append_left _ hv) hvk⟩
  · refine ⟨hE.2.2.2.1.1, hE.2.2.2.1.2.1,
      ((stepsWF_append_iff ss₁ ss₂ (setupTraceN ks)).mp hE.2.2.2.1.2.2.1).1, ?_⟩
    intro i j si sj p k b hij hi hj hload hok hload'
    have hilt : i < ss₁.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
    have hjlt : j < ss₁.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj; cases hj
    exact hE.2.2.2.1.2.2.2 i j si sj p k b hij
      (by rwa [List.getElem?_append_left hilt])
      (by rwa [List.getElem?_append_left hjlt])
      hload
      (by rwa [List.take_append_of_le_length (Nat.le_of_lt hilt)])
      hload'
  · rintro ⟨evs₁', ev, evs₂', ss₁', ss₂', m, vis₁', out, hevs, hss, hcmd, hexit, hm', hcol⟩
    exact hnrc ⟨evs₁', ev, evs₂' ++ evs₂, ss₁', ss₂' ++ ss₂, m, vis₁', out,
      by simp [hevs], by simp [hss],
      hcmd, hexit, hm', hcol⟩

/-! ## 4. Shared Coupling Invariants and Non-Session Preservation -/

/-- Links a participant's serialized session record `b` (either single-session `previous = []`
or quarantined `noMatchRecordBytes` with `previous ≠ []`) to its current symbolic `TRState`
snapshot on `tr`. -/
@[expose] def RecordEntryInvKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (p : Participant) (b : HwBytes) : Prop :=
  ∃ (rec : RecordRec) (st : TRState) (stateIdx : Nat),
    (b = recordBytes rec ∨
      ∃ rr : RecordRec, b = recordBytes rr ∧ rec = { rr with previous := [] }) ∧
    ((DY.PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 = some st ∧
    isCurrentSnapshot tr stateIdx = true ∧
    StateRel interp S g st rec ∧
    (∀ c ∈ rec.current.receiverChains, ∀ k ∈ c.messageKeys,
      ∃ pk rIdx srcIdx skIdx seed,
        tr.EventLoggedAt
          (TREvent.SkippedKeyStored (st.sessionInfo p) pk (UInt32.ofBitVec k.1) seed rIdx srcIdx)
          skIdx ∧
        !DY.Libsignal.TripleRatchet.skippedKeyUsedB tr skIdx ∧
        !DY.Libsignal.TripleRatchet.receiverKeyUsedB tr (st.sessionInfo p) seed
          (UInt32.ofBitVec k.1) rIdx ∧
        gamma interp S g seed = k.2 ∧
        c.senderRatchetKey = serializedKey (gamma interp S g pk) ∧
        (DY.Libsignal.TripleRatchet.findRecvChain st.toDRState.recv pk).isSome = true) ∧
    TRKeyShape interp S g st ∧
    ((rec.current.receiverChains.map ChainRec.senderRatchetKey).Nodup ∧
      (∀ c ∈ rec.current.receiverChains, (c.messageKeys.map Prod.fst).Nodup) ∧
      ∀ c ∈ rec.current.receiverChains, ∀ k ∈ c.messageKeys, ∃ ck, c.chainKey = some ck ∧ k.1 < ck.1)

/-- Per-explanation record-to-model coupling across all active session files in `t`. -/
@[expose] def TrRecordStateInvKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (t : CliTurnKg) : Prop :=
  ∀ p b, t.records ks p = some b →
    (p = ks.alice ∨ p = ks.bob) ∧ RecordEntryInvKg interp S g tr p b

/-- All `randTerm ts n` visible entries in `vis` have timestamps strictly below `tr.length`. -/
@[expose] def VisStampsLtKg (tr : ExecTrace) (vis : List VisEntry) : Prop :=
  ∀ v ∈ vis, ∀ ts n, randTerm ts n ∈ v.terms → ts < tr.length

/-- Send counter `ns` of every stored `TRState` on `tr` is bounded by `sent.length`. -/
@[expose] def TRNsBoundKg (tr : ExecTrace) (sent : List HwBytes) : Prop :=
  ∀ (p : Participant) (stateIdx : Nat) (st : TRState),
    ((DY.PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 = some st →
    st.ns.toNat ≤ sent.length

/-- Pre-key consumption and replay-log tracking on `tr` matching `RecvPrekeyN.BobRecvStepInvN`
plus Alice's never-used OPK invariant (quantified over `PqBobInvFor` so `bobOff = true` is covered). -/
structure PreKeyTrackKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace)
    (t : CliTurnKg) (accepted : List HwBytes) : Prop where
  lr_baseKeys_iff :
    ∀ bk : HwBytes, bk ∈ accepted ↔
      ∃ ek ∈ bobDoneLrBaseKeysKg tr, bk = ecKey (gamma interp S g ek)
  ot_kyber_fresh_of_unused :
    ∀ stB, PqBobInvFor interp realPEParams ks accepted t.bobOff stB (t.dirs ks.bob) →
    ∀ kidx, kidx < ks.nB →
      (∃ ky, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      DY.PQKem.kemPk (randTerm (26 + 10 * kidx) 64) ∉ bobDonePqPksKg tr
  bob_opk_unused_of_present :
    ∀ stB, PqBobInvFor interp realPEParams ks accepted t.bobOff stB (t.dirs ks.bob) →
    ∀ oidx, oidx < ks.nB →
      (∃ sk, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      opkUsedB tr ks.bob (DY.DiffieHellman.dhPk (randTerm (22 + 10 * oidx) 32)) = false
  alice_opk_unused :
    ∀ opk, opkUsedB tr ks.alice opk = false

/-- Steady-state canonical session record (`pendingPreKey = none`, `SpqrOooBounded`). -/
@[expose] def SteadyRecordCanonKg (bs : HwBytes) : Prop :=
  ∃ sess : Session (List (BitVec 8)),
    slots_RecordCanonical_Q slots_NonEmptyV1Q bs sess ∧
    slots_RecordInScopeP ⟨some sess⟩ ∧
    slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess⟩ ∧
    sess.state.remoteIdentity.isSome ∧
    bs.length < 2 ^ 62 ∧
    sess.pendingPreKey = none ∧
    bs.length < 2 ^ 32 - 2 ^ 20 ∧
    SpqrOooBounded sess.state.pqRatchetState

/-- Unacknowledged initiator pre-key session record coupled to `tr` and active `initIds`. -/
@[expose] def AliceInitPendingKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace)
    (initIds : Option BundlePreKeyIdsKg) (rec : HwBytes) : Prop :=
  ∃ (sess : Session (List (BitVec 8))) (sc : SenderChain) (remote : IdentityKey)
    (items : PendingPreKey) (kpk : PendingKyberPreKey) (st : TRState)
    (stateIdx ekIdx ctIdx : Nat) (ek ct : DY.Bytes),
    slots_RecordCanonical_Q slots_NonEmptyV1Q rec sess ∧
    slots_RecordInScopeP ⟨some sess⟩ ∧
    slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess⟩ ∧
    ((DY.PersistentLocalState.getLocalState ks.alice stateIdx : Traceful TRState).run tr).1 =
      some st ∧
    isCurrentSnapshot tr stateIdx = true ∧
    st.initiator = true ∧ st.peer = ks.bob ∧
    tr.getMessageSentAt ekIdx = some ek ∧
    tr.getMessageSentAt ctIdx = some ct ∧
    DY.Libsignal.Composed.Refinement.pendingPreKey tr stateIdx = some (ek, ct) ∧
    initIds = some (items.preKeyId, items.signedPreKeyId, kpk.preKeyId) ∧
    sess.localRegistrationId = keygenRegId ks.coinsA ∧
    sess.state.sessionVersion = 4#32 ∧
    sess.state.previousCounter = st.pn.toBitVec ∧
    sess.state.localIdentity.serialize = gamma interp S g st.myIk ∧
    sess.state.remoteIdentity = some remote ∧
    remote.serialize = gamma interp S g st.peerIk ∧
    sess.state.senderChain = some sc ∧
    sc.ratchetKey.publicKey.bytes.toList = gamma interp S g (DY.DiffieHellman.dhPk st.dhs) ∧
    keyToBytes32 sc.chainKey.key = gamma interp S g st.cks ∧
    sc.chainKey.index = st.ns.toBitVec ∧
    sess.pendingPreKey = some items ∧
    items.timestamp = 0#64 ∧
    items.baseKey.serialize = ecKey (gamma interp S g ek) ∧
    sess.pendingKyberPreKey = some kpk ∧
    kpk.ciphertext = kyberKey (gamma interp S g ct) ∧
    sess.state.pqRatchetState = gamma interp S g st.spqr ∧
    ∃ recR : RecordRec, rec = recordBytes recR ∧
      StateRel interp S g st recR ∧
      TRKeyShape interp S g st ∧
      (∀ c ∈ recR.current.receiverChains, c.messageKeys = []) ∧
      (recR.current.receiverChains.map ChainRec.senderRatchetKey).Nodup

/-- Active record canonicality: steady-state (with `pendingPreKey = none`), Alice pending pre-key,
or quarantined archived record. -/
@[expose] def RecordCanonOrPendingKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace)
    (initIds : Option BundlePreKeyIdsKg) (p : Participant) (b : HwBytes) : Prop :=
  ((b.length < 2 ^ 32 - 2 ^ 20 → SteadyRecordCanonKg b) ∧
    ∀ st stateIdx,
      ((DY.PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 = some st →
      isCurrentSnapshot tr stateIdx = true →
      DY.Libsignal.Composed.Refinement.pendingPreKey tr stateIdx = none) ∨
  (p = ks.alice ∧ AliceInitPendingKg interp ks S g tr initIds b) ∨
  (∃ rr : RecordRec, b = recordBytes rr ∧ rr.previous ≠ [] ∧
    ((recordBytes { rr with previous := [] }).length < 2 ^ 32 - 2 ^ 20 →
      SteadyRecordCanonKg (recordBytes { rr with previous := [] })))

/-- Bob's active session record `aliceBaseKey` matches some `ek ∈ sessionBaseKeys tr stateIdx` for
every current Bob snapshot on `tr` (valid for both LR-Kyber and OT-Kyber at arbitrary `nB`). -/
@[expose] def BobRecordBaseKeyInSessionKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (t : CliTurnKg) : Prop :=
  ∀ rr : RecordRec, t.records ks ks.bob = some (recordBytes rr) →
    ∀ (stateIdx : Nat) (st : TRState),
      ((DY.PersistentLocalState.getLocalState ks.bob stateIdx : Traceful TRState).run tr).1 =
        some st →
      isCurrentSnapshot tr stateIdx = true →
      ∃ ek ∈ sessionBaseKeys tr stateIdx,
        rr.current.aliceBaseKey = ecKey (gamma interp S g ek)

/-- Every `RecordRec` encoding of Bob's active session record has `pendingKyberPreKey = none`. -/
@[expose] def BobRecordKyberNoneKg (ks : KeygenSetup) (t : CliTurnKg) : Prop :=
  ∀ rr : RecordRec, t.records ks ks.bob = some (recordBytes rr) →
    rr.current.pendingKyberPreKey = none

/-- Every receiver chain of every available `TRState` on `tr` has a 32-byte concretized ratchet key. -/
@[expose] def RecvRkLensAllKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) : Prop :=
  ∀ st ∈ availableStatesKeygen ks tr, ∀ c ∈ st.recv,
    (gamma interp S g c.ratchetKey).length = 32

/-- Every receiver chain of every available `TRState` on `tr` has a non-low-order ratchet key. -/
@[expose] def RecvRkNotLowAllKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) : Prop :=
  ∀ st ∈ availableStatesKeygen ks tr, ∀ c ∈ st.recv,
    DY.X25519.isLowOrderKey ((gamma interp S g c.ratchetKey).map BitVec.toNat) = false

/-- Fresh-chain `SkippedKeyStored` installs on `tr` are byte-fresh against `st₀.recv`. -/
@[expose] def SkippedInstallByteFreshKg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) : Prop :=
  ∀ (s : DY.Libsignal.TripleRatchet.SessionInfo) (pk : DY.Bytes) (n : UInt32) (seed : DY.Bytes)
    (rIdx src i : Nat) (p₀ : Participant) (st₀ : TRState)
    (c₀ : DY.Libsignal.TripleRatchet.RecvChain),
    tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) i →
    (tr.at? src : Option TrStE) = some ⟨⟨p₀, st₀⟩⟩ →
    DY.Libsignal.TripleRatchet.recvChainFor st₀.toDRState pk = some (c₀, true) →
    ∀ c ∈ st₀.recv, gamma interp S g c.ratchetKey ≠ gamma interp S g pk

/-- Every available `TRState` on `tr` has `Nodup` concretized receiver ratchet keys. -/
@[expose] def RecvHistInvTRKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) : Prop :=
  ∀ st ∈ availableStatesKeygen ks tr,
    (st.recv.map fun c => gamma interp S g c.ratchetKey).Nodup

/-- Receiver-chain history invariants on `tr`. -/
@[expose] def CHistKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) : Prop :=
  RecvRkLensAllKg interp ks S g tr ∧
  RecvRkNotLowAllKg interp ks S g tr ∧
  SkippedInstallByteFreshKg interp S g tr ∧
  RecvHistInvTRKg interp ks S g tr

/-- Every stored `TRState` snapshot for `p` on `tr` has `st.initiator = decide (p = ks.alice)`. -/
@[expose] def RoleSnapshotsKg (ks : KeygenSetup) (tr : ExecTrace) : Prop :=
  ∀ (p : Participant) (st : TRState) (i : Nat),
    (tr.at? i : Option TrStE) = some ⟨⟨p, st⟩⟩ →
    st.initiator = decide (p = ks.alice)

/-- Per-explanation trace/record coupling invariant for any clean explanation `(g, ss, vis)`. -/
structure StepInvAtKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step)
    (t : CliTurnKg) (evs : List CliEventKg) (accepted : List HwBytes) : Prop where
  recInv : TrRecordStateInvKg interp ks S g (runTraceN ks ss) t
  recCanon : ∀ p b, t.records ks p = some b →
    RecordCanonOrPendingKg interp ks S g (runTraceN ks ss) (finalInitIdsKg evs) p b
  pkTrack : PreKeyTrackKg interp ks S g (runTraceN ks ss) t accepted
  bobBaseKey : BobRecordBaseKeyInSessionKg interp ks S g (runTraceN ks ss) t
  nsBound : TRNsBoundKg (runTraceN ks ss) t.sent
  chist : CHistKg interp ks S g (runTraceN ks ss)
  roles : RoleSnapshotsKg ks (runTraceN ks ss)

/-- Every exit-0 `.send` output recorded in `evs` fits below `2 ^ 64` bytes (matching legacy
`SrHonestVer.SendsFit` for `preKeySend_sentBody_strip_srhv` in `SlotRecvW` / `SlotRecvProm`). -/
@[expose] def SendsFitKg (evs : List CliEventKg) : Prop :=
  ∀ ev, CliEventKg.run ev ∈ evs → ∀ peer out,
    ev.cmd = .send peer → ev.exit = some (0, out) → out.length < 2 ^ 64

theorem sendsFitKg_nil : SendsFitKg [] := fun _ h => by cases h

theorem sendsFitKg_snoc_env {evs : List CliEventKg} (e : EnvEvent) (h : SendsFitKg evs) :
    SendsFitKg (evs ++ [.env e]) := by
  intro ev hmem peer out hcmd hex
  rcases List.mem_append.mp hmem with h1 | h2
  · exact h ev h1 peer out hcmd hex
  · cases List.mem_singleton.mp h2

theorem sendsFitKg_snoc_clear {evs : List CliEventKg} (p : Participant) (h : SendsFitKg evs) :
    SendsFitKg (evs ++ [.clear p]) := by
  intro ev hmem peer out hcmd hex
  rcases List.mem_append.mp hmem with h1 | h2
  · exact h ev h1 peer out hcmd hex
  · cases List.mem_singleton.mp h2

theorem sendsFitKg_snoc_run {evs : List CliEventKg} {ev : RunEvent}
    (h : SendsFitKg evs)
    (hcur : ∀ peer out, ev.cmd = .send peer → ev.exit = some (0, out) → out.length < 2 ^ 64) :
    SendsFitKg (evs ++ [.run ev]) := by
  intro ev' hmem peer out hcmd hex
  rcases List.mem_append.mp hmem with h1 | h2
  · exact h ev' h1 peer out hcmd hex
  · injection List.mem_singleton.mp h2 with heq
    subst heq
    exact hcur peer out hcmd hex

theorem sendsFitKg_snoc_run_rejected {evs : List CliEventKg} {ev : RunEvent}
    (hrej : RunRejectedKg ev) (h : SendsFitKg evs) :
    SendsFitKg (evs ++ [.run ev]) :=
  sendsFitKg_snoc_run h fun _ out _ hex => False.elim (hrej out hex)

theorem sendsFitKg_snoc_run_nonSend {evs : List CliEventKg} {ev : RunEvent}
    (hns : ∀ peer, ev.cmd ≠ .send peer) (h : SendsFitKg evs) :
    SendsFitKg (evs ++ [.run ev]) :=
  sendsFitKg_snoc_run h fun peer _ hcmd _ => False.elim (hns peer hcmd)

/-- Whole-turn induction invariant shared by all 5 CLI refinement slots (`SlotInit`, `SlotSend`,
`SlotRecvW`, `SlotRecvProm`, `RecvPrekeyN`) and assembly (`MilestoneN0`, `RefinementKeygen`). -/
structure StepInvKg {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (ks : KeygenSetup) (kb : KeygenBoot Rel ks)
    (t : CliTurnKg) (evs : List CliEventKg) (accepted : List HwBytes) : Prop where
  dirInv : PqDirInvFor interp realPEParams ks t accepted
  oooAll : COooAll (t.records ks)
  bobKyberNone : BobRecordKyberNoneKg ks t
  bobActiveBk :
    (t.records ks ks.bob = none → activeBobBaseKeyKg ks evs = none) ∧
    (∀ rr : RecordRec, t.records ks ks.bob = some (recordBytes rr) →
      activeBobBaseKeyKg ks evs = some rr.current.aliceBaseKey)
  sendsFit : SendsFitKg evs
  sentMatch : t.sent = sentBodiesKg evs
  witness : ∃ g ss vis,
    ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
    ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss evs
  clean : ∀ g ss vis,
    ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs →
    ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss evs →
    StepInvAtKg interp ks (realOpaqueSem interp) g ss t evs accepted

/-- Local copy of Triple Ratchet exposure-event predicate (avoids `public import` of `Leaks`). -/
@[expose] def IsTrExposureEvKg : TREvent → Prop
  | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs .. | .ExposedCKr .. | .ExposedMK ..
  | .ExposedSpqr .. => True
  | _ => False

/-- Entry appended by any environment or setup step: never a `TRState` snapshot, never a
non-exposure `TREvent`, never an `AliceDone`/`BobDone`/`OPKUsed` `PQXDHEvent`, and never a
`ComposedEvent`. -/
@[expose] def IsEnvAppendEntry (ent : ExecTrace.Entry) : Prop :=
  (TraceEntryHas.proj ent : Option TrStE) = none ∧
  (∀ ev : DY.ProtocolEvent.ExecEntryT TREvent,
    TraceEntryHas.proj ent = some ev → IsTrExposureEvKg ev.ev) ∧
  (∀ ev : DY.ProtocolEvent.ExecEntryT PQXDHEvent,
    TraceEntryHas.proj ent = some ev →
      (∀ b a ikB ikA spk pqpk opk ek ct keys,
        ev.ev ≠ .BobDone b a ikB ikA spk pqpk opk ek ct keys) ∧
      (∀ b opk, ev.ev ≠ .OPKUsed b opk) ∧
      (∀ a b ikA ikB spk pqpk opk ek ct keys,
        ev.ev ≠ .AliceDone a b ikA ikB spk pqpk opk ek ct keys)) ∧
  (TraceEntryHas.proj ent :
    Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.Composed.ComposedEvent)) = none

/-- Trace extension appending only `IsEnvAppendEntry` entries. -/
@[expose] def AppendsOnlyEnv (t t' : ExecTrace) : Prop :=
  t ≤ t' ∧ ∀ i (h : i < t'.length), t.length ≤ i → IsEnvAppendEntry (t'.at i h)

theorem AppendsOnlyEnv.refl (t : ExecTrace) : AppendsOnlyEnv t t :=
  ⟨Trace.le_refl t, fun _ h hi => by omega⟩

theorem AppendsOnlyEnv.trans {t₁ t₂ t₃ : ExecTrace}
    (h₁ : AppendsOnlyEnv t₁ t₂) (h₂ : AppendsOnlyEnv t₂ t₃) : AppendsOnlyEnv t₁ t₃ := by
  refine ⟨Trace.le_trans _ _ _ h₁.1 h₂.1, fun i hi hge => ?_⟩
  by_cases hlt : i < t₂.length
  · have hat : t₃.at i hi = t₂.at i hlt := (Trace.at_le _ _ i hlt h₂.1).symm
    rw [hat]
    exact h₁.2 i hlt hge
  · exact h₂.2 i hi (Nat.le_of_not_lt hlt)

private theorem AppendsOnlyEnv.toAppendsOnlyExposure {t t' : ExecTrace}
    (h : AppendsOnlyEnv t t') : AppendsOnlyExposure t t' :=
  ⟨h.1, fun i hi hge => ⟨(h.2 i hi hge).1, fun ev hev => by
    have hx := (h.2 i hi hge).2.1 ev hev
    cases h_ev : ev.ev <;> rw [h_ev] at hx <;> exact hx⟩⟩

private theorem appendsOnlyEnv_of_entry {E : Type} [ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E) (he : IsEnvAppendEntry (TraceEntryHas.inj e)) :
    AppendsOnlyEnv tr (tr.append e) := by
  refine ⟨trace_le_append tr e, fun i hi hge => ?_⟩
  have hlen : (tr.append e).length = tr.length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hieq : i = tr.length := by omega
  subst hieq
  have hat : (tr.append e).at tr.length hi = TraceEntryHas.inj e := by
    simp [DY.Trace.append_eq_1, DY.Trace.at_eq_2]
  rw [hat]
  exact he

private theorem appendsOnlyEnv_append_net (tr : ExecTrace) (m : DY.Bytes) :
    AppendsOnlyEnv tr (tr.append (NetE m)) :=
  appendsOnlyEnv_of_entry tr (NetE m) ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), rfl⟩

private theorem appendsOnlyEnv_append_pqEv (tr : ExecTrace) (ev : PQXDHEvent)
    (hnb : ∀ b a ikB ikA spk pqpk opk ek ct keys,
      ev ≠ .BobDone b a ikB ikA spk pqpk opk ek ct keys)
    (hno : ∀ b opk, ev ≠ .OPKUsed b opk)
    (hna : ∀ a b ikA ikB spk pqpk opk ek ct keys,
      ev ≠ .AliceDone a b ikA ikB spk pqpk opk ek ct keys) :
    AppendsOnlyEnv tr (tr.append (EvE ev)) := by
  refine appendsOnlyEnv_of_entry tr (EvE ev) ⟨rfl, (fun _ h => by cases h), ?_, rfl⟩
  intro ev' h
  rw [TraceEntryHas.inj_proj_eq] at h
  cases h
  exact ⟨hnb, hno, hna⟩

private theorem appendsOnlyEnv_append_trExp (tr : ExecTrace) (ev : TREvent)
    (hev : IsTrExposureEvKg ev) :
    AppendsOnlyEnv tr (tr.append (⟨ev⟩ : TrEvE)) := by
  refine appendsOnlyEnv_of_entry tr (⟨ev⟩ : TrEvE) ⟨rfl, ?_, (fun _ h => by cases h), rfl⟩
  intro ev' h
  rw [TraceEntryHas.inj_proj_eq] at h
  cases h
  exact hev

private theorem appendsOnlyEnv_append_rand (tr : ExecTrace) (n : Nat) :
    AppendsOnlyEnv tr (tr.append (RndE n)) :=
  appendsOnlyEnv_of_entry tr (RndE n) ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), rfl⟩

private theorem appendsOnlyEnv_append_pqSt (tr : ExecTrace) (p : Participant) (st : PQXDHState) :
    AppendsOnlyEnv tr (tr.append (⟨⟨p, st⟩⟩ : PqStE)) :=
  appendsOnlyEnv_of_entry tr (⟨⟨p, st⟩⟩ : PqStE)
    ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), rfl⟩

private theorem anyEventOnTrace_tr_eq_of_appendsOnlyExposure {t t' : ExecTrace}
    (h : AppendsOnlyExposure t t') {p : TREvent → Bool}
    (hp : ∀ ev, Symbolic.Swarm.CREF.TR.IsAnyExposureEv ev → p ev = false) :
    DY.Libsignal.TripleRatchet.anyEventOnTrace TREvent t' p =
      DY.Libsignal.TripleRatchet.anyEventOnTrace TREvent t p := by
  unfold DY.Libsignal.TripleRatchet.anyEventOnTrace
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, hi, hp'⟩
    by_cases hlt : i < t.length
    · refine ⟨i, hlt, ?_⟩
      have hat : (t'.at? i : Option TrEvE) = (t.at? i : Option TrEvE) := by
        simp [DY.Trace.at?, hi, hlt, (Trace.at_le _ _ i hlt h.1).symm]
      rwa [DY.Trace.getEventAt_eq_1, hat, ← DY.Trace.getEventAt_eq_1] at hp'
    · rw [DY.Trace.getEventAt_eq_1] at hp'
      have hat : (t'.at? i : Option TrEvE) = TraceEntryHas.proj (t'.at i hi) := by
        simp [DY.Trace.at?, hi]
      rw [hat] at hp'
      rcases hproj : (TraceEntryHas.proj (t'.at i hi) : Option TrEvE) with _ | ev
      · rw [hproj] at hp'; cases hp'
      · rw [hproj] at hp'
        have hexp := (h.2 i hi (Nat.le_of_not_lt hlt)).2 ev hproj
        dsimp only at hp'
        rw [hp ev.ev hexp] at hp'
        cases hp'
  · rintro ⟨i, hi, hp₀⟩
    have hi' : i < t'.length := Nat.lt_of_lt_of_le hi (Trace.length_le _ _ h.1)
    refine ⟨i, hi', ?_⟩
    have hat : (t'.at? i : Option TrEvE) = (t.at? i : Option TrEvE) := by
      simp [DY.Trace.at?, hi', hi, (Trace.at_le _ _ i hi h.1).symm]
    rwa [DY.Trace.getEventAt_eq_1, hat, ← DY.Trace.getEventAt_eq_1]

theorem recordEntryInvKg_of_appendsOnlyEnv {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {t t' : ExecTrace} {p : Participant} {b : HwBytes}
    (h : AppendsOnlyEnv t t')
    (hr : RecordEntryInvKg interp S g t p b) :
    RecordEntryInvKg interp S g t' p b := by
  have hExp := AppendsOnlyEnv.toAppendsOnlyExposure h
  obtain ⟨rec, st, stateIdx, hb, hget, hcurr, hsr, hkeys, hks, hnd⟩ := hr
  refine ⟨rec, st, stateIdx, hb,
    by rw [getLocalState_fst_of_appendsOnlyExposure hExp]; exact hget,
    by rw [isCurrentSnapshot_of_appendsOnlyExposure hExp]; exact hcurr, hsr, ?_, hks, hnd⟩
  intro c hc k hk
  obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hsu, hru, hgam, hsrk, hfind⟩ := hkeys c hc k hk
  have hlog' : t'.EventLoggedAt
      (TREvent.SkippedKeyStored (st.sessionInfo p) pk (UInt32.ofBitVec k.1) seed rIdx srcIdx)
      skIdx := by
    rw [DY.Trace.EventLoggedAt_eq_1] at hlog ⊢
    exact at?_some_of_le h.1 hlog
  have hsu' : DY.Libsignal.TripleRatchet.skippedKeyUsedB t' skIdx =
      DY.Libsignal.TripleRatchet.skippedKeyUsedB t skIdx := by
    unfold DY.Libsignal.TripleRatchet.skippedKeyUsedB
    exact anyEventOnTrace_tr_eq_of_appendsOnlyExposure hExp
      (fun ev hev => by cases ev <;> first | rfl | exact False.elim hev)
  have hru' : DY.Libsignal.TripleRatchet.receiverKeyUsedB t' (st.sessionInfo p) seed
      (UInt32.ofBitVec k.1) rIdx =
      DY.Libsignal.TripleRatchet.receiverKeyUsedB t (st.sessionInfo p) seed
        (UInt32.ofBitVec k.1) rIdx := by
    unfold DY.Libsignal.TripleRatchet.receiverKeyUsedB
    exact anyEventOnTrace_tr_eq_of_appendsOnlyExposure hExp
      (fun ev hev => by cases ev <;> first | rfl | exact False.elim hev)
  exact ⟨pk, rIdx, srcIdx, skIdx, seed, hlog', by rw [hsu']; exact hsu, by rw [hru']; exact hru,
    hgam, hsrk, hfind⟩

theorem trRecordStateInvKg_of_appendsOnlyEnv {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {t t' : ExecTrace} {turn : CliTurnKg}
    (h : AppendsOnlyEnv t t')
    (hr : TrRecordStateInvKg interp ks S g t turn) :
    TrRecordStateInvKg interp ks S g t' turn :=
  fun p b hb => ⟨(hr p b hb).1, recordEntryInvKg_of_appendsOnlyEnv h (hr p b hb).2⟩

theorem trNsBoundKg_of_appendsOnlyEnv {t t' : ExecTrace} {sent : List HwBytes}
    (h : AppendsOnlyEnv t t') (hb : TRNsBoundKg t sent) : TRNsBoundKg t' sent := by
  intro p idx st hget
  have hlt : idx < t'.length := by
    rw [getLocalState_fst] at hget
    cases hat : (t'.at? idx : Option TrStE) with
    | none => simp [hat] at hget
    | some _ => exact lt_length_of_at?_some hat
  have hlt0 : idx < t.length := by
    by_contra hge
    have hnone := (h.2 idx hlt (Nat.le_of_not_lt hge)).1
    rw [getLocalState_fst] at hget
    have hat : (t'.at? idx : Option TrStE) = none := by
      simp [DY.Trace.at?, hlt, hnone]
    simp [hat] at hget
  have hget0 : ((DY.PersistentLocalState.getLocalState p idx : Traceful TRState).run t).1 =
      some st := by
    rw [getLocalState_fst] at hget ⊢
    have hat : (t'.at? idx : Option TrStE) = (t.at? idx : Option TrStE) := by
      simp [DY.Trace.at?, hlt, hlt0, (Trace.at_le _ _ idx hlt0 h.1).symm]
    rwa [hat] at hget
  exact hb p idx st hget0

private theorem at?_eq_of_le_lt {E : Type} [ExecTraceTypes.Has E] {t t' : ExecTrace} (hle : t ≤ t')
    {i : Nat} (hi : i < t.length) : (t'.at? i : Option E) = (t.at? i : Option E) := by
  have hi' : i < t'.length := Nat.lt_of_lt_of_le hi (Trace.length_le _ _ hle)
  simp [DY.Trace.at?, hi', hi, (Trace.at_le _ _ i hi hle).symm]

private theorem opkUsedB_eq_of_appendsOnlyEnv {t t' : ExecTrace} (h : AppendsOnlyEnv t t')
    (b : Participant) (opk : DY.Bytes) : opkUsedB t' b opk = opkUsedB t b opk := by
  unfold opkUsedB DY.Libsignal.TripleRatchet.anyEventOnTrace
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor <;> rintro ⟨i, hi, hp⟩
  · by_cases hlt : i < t.length
    · exact ⟨i, hlt, by rwa [DY.Trace.getEventAt_eq_1, at?_eq_of_le_lt h.1 hlt, ← DY.Trace.getEventAt_eq_1] at hp⟩
    · rw [DY.Trace.getEventAt_eq_1, show (t'.at? i : Option PqEvE) = TraceEntryHas.proj (t'.at i hi) by simp [DY.Trace.at?, hi]] at hp
      rcases hproj : (TraceEntryHas.proj (t'.at i hi) : Option PqEvE) with _ | ev
      · rw [hproj] at hp; cases hp
      · rw [hproj] at hp; dsimp only at hp; have hno := ((h.2 i hi (Nat.le_of_not_lt hlt)).2.2.1 ev hproj).2.1
        cases hev : ev.ev with | OPKUsed b' o => exact False.elim (hno b' o hev) | _ => rw [hev] at hp; cases hp
  · exact ⟨i, Nat.lt_of_lt_of_le hi (Trace.length_le _ _ h.1),
      by rwa [DY.Trace.getEventAt_eq_1, at?_eq_of_le_lt h.1 hi, ← DY.Trace.getEventAt_eq_1]⟩

private theorem bobDone_filterMap_back {t t' : ExecTrace} (h : AppendsOnlyEnv t t') {α : Type}
    (f : Option PQXDHEvent → Option α) (hf0 : f none = none)
    (hf : ∀ ev, (∀ b a ikB ikA spk pqpk opk ek ct keys, ev ≠ .BobDone b a ikB ikA spk pqpk opk ek ct keys) → f (some ev) = none)
    {x : α} (hx : x ∈ (List.range t'.length).filterMap fun i => f (t'.getEventAt PQXDHEvent i)) :
    x ∈ (List.range t.length).filterMap fun i => f (t.getEventAt PQXDHEvent i) := by
  obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hx; have hi := List.mem_range.mp hi_mem
  by_cases hlt : i < t.length
  · refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hlt, ?_⟩
    rwa [DY.Trace.getEventAt_eq_1, at?_eq_of_le_lt h.1 hlt, ← DY.Trace.getEventAt_eq_1] at hi_eq
  · rw [DY.Trace.getEventAt_eq_1, show (t'.at? i : Option PqEvE) = TraceEntryHas.proj (t'.at i hi) by simp [DY.Trace.at?, hi]] at hi_eq
    rcases hproj : (TraceEntryHas.proj (t'.at i hi) : Option PqEvE) with _ | ev
    · rw [hproj] at hi_eq; dsimp only at hi_eq; rw [hf0] at hi_eq; cases hi_eq
    · rw [hproj] at hi_eq; dsimp only at hi_eq; rw [hf ev.ev ((h.2 i hi (Nat.le_of_not_lt hlt)).2.2.1 ev hproj).1] at hi_eq; cases hi_eq

private theorem bobDoneLrBaseKeysKg_mono {t t' : ExecTrace} (hle : t ≤ t') {ek : DY.Bytes}
    (hek : ek ∈ bobDoneLrBaseKeysKg t) : ek ∈ bobDoneLrBaseKeysKg t' := by
  unfold bobDoneLrBaseKeysKg at hek ⊢; obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hek
  have hi := List.mem_range.mp hi_mem
  refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_of_lt_of_le hi (Trace.length_le _ _ hle)), ?_⟩
  rwa [DY.Trace.getEventAt_eq_1, at?_eq_of_le_lt hle hi, ← DY.Trace.getEventAt_eq_1]

theorem preKeyTrackKg_of_appendsOnlyEnv {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {t t' : ExecTrace} {turn : CliTurnKg} {accepted : List HwBytes}
    (h : AppendsOnlyEnv t t') (ht : PreKeyTrackKg interp ks S g t turn accepted) :
    PreKeyTrackKg interp ks S g t' turn accepted where
  lr_baseKeys_iff := fun bk => ⟨fun hbk => let ⟨ek, hek, hbe⟩ := (ht.lr_baseKeys_iff bk).mp hbk; ⟨ek, bobDoneLrBaseKeysKg_mono h.1 hek, hbe⟩,
    fun ⟨ek, hek, hbe⟩ => (ht.lr_baseKeys_iff bk).mpr ⟨ek, bobDone_filterMap_back h
      (fun | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) => if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none | _ => none)
      rfl (fun ev hnb => by cases ev with | BobDone b a ikB ikA spk pqpk opk ek ct keys => exact absurd rfl (hnb b a ikB ikA spk pqpk opk ek ct keys) | _ => rfl) hek, hbe⟩⟩
  ot_kyber_fresh_of_unused := fun stB hB kidx hkidx hsome hmem =>
    ht.ot_kyber_fresh_of_unused stB hB kidx hkidx hsome (bobDone_filterMap_back h
      (fun | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk | _ => none)
      rfl (fun ev hnb => by cases ev with | BobDone b a ikB ikA spk pqpk opk ek ct keys => exact absurd rfl (hnb b a ikB ikA spk pqpk opk ek ct keys) | _ => rfl) hmem)
  bob_opk_unused_of_present := fun stB hB oidx hoidx hsome => by rw [opkUsedB_eq_of_appendsOnlyEnv h]; exact ht.bob_opk_unused_of_present stB hB oidx hoidx hsome
  alice_opk_unused := fun opk => by rw [opkUsedB_eq_of_appendsOnlyEnv h]; exact ht.alice_opk_unused opk

private theorem at?_stE_eq_of_appendsOnlyEnv {t t' : ExecTrace} (h : AppendsOnlyEnv t t') (i : Nat) :
    (t'.at? i : Option TrStE) = (t.at? i : Option TrStE) := by
  by_cases hi : i < t.length
  · exact at?_eq_of_le_lt h.1 hi
  · by_cases hi' : i < t'.length
    · simp [DY.Trace.at?, hi, hi', (h.2 i hi' (Nat.le_of_not_lt hi)).1]
    · simp [DY.Trace.at?, hi, hi']

private theorem getMessageSentAt_of_le {t t' : ExecTrace} (hle : t ≤ t') {i : Nat} {m : DY.Bytes}
    (h : t.getMessageSentAt i = some m) : t'.getMessageSentAt i = some m := by
  rw [DY.Trace.getMessageSentAt_eq_1] at h ⊢
  cases hat : (t.at? i : Option DY.Network.ExecEntryT) with
  | none => rw [hat] at h; cases h
  | some _ => rw [hat] at h; rw [at?_some_of_le hle hat]; exact h

private theorem isCurrentSnapshot_back_of_appendsOnlyEnv {t t' : ExecTrace} (h : AppendsOnlyEnv t t')
    {stateIdx : Nat} (hcurr : isCurrentSnapshot t' stateIdx = true) : isCurrentSnapshot t stateIdx = true :=
  (isCurrentSnapshot_of_appendsOnlyExposure (AppendsOnlyEnv.toAppendsOnlyExposure h) stateIdx).symm.trans hcurr

private theorem filterMap_findSome?_eq {α β γ : Type} (l : List α) (g₁ g₂ : α → Option β)
    (f : β → Option γ) (heq : ∀ a ∈ l, (g₁ a).bind f = (g₂ a).bind f) :
    (l.filterMap g₁).findSome? f = (l.filterMap g₂).findSome? f := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have hhead := heq a (List.mem_cons_self ..); have htl := ih fun x hx => heq x (List.mem_cons_of_mem _ hx)
    cases hg1 : g₁ a <;> cases hg2 : g₂ a <;> simp_all [List.findSome?_cons]

/-- `pendingPreKey` is preserved verbatim across every `AppendsOnlyEnv` trace extension. -/
theorem pendingPreKey_eq_of_appendsOnlyEnv {t t' : ExecTrace} (h : AppendsOnlyEnv t t') (stateIdx : Nat) :
    DY.Libsignal.Composed.Refinement.pendingPreKey t' stateIdx = DY.Libsignal.Composed.Refinement.pendingPreKey t stateIdx := by
  unfold DY.Libsignal.Composed.Refinement.pendingPreKey DY.ExecTrace.getLocalStateAt
  rw [at?_stE_eq_of_appendsOnlyEnv h stateIdx]
  cases hat : (t.at? stateIdx : Option TrStE) with
  | none => rfl
  | some ls =>
    dsimp only [Option.map_some]; have hidx_lt : stateIdx < t.length := lt_length_of_at?_some hat
    have hdec : DY.Libsignal.Composed.Refinement.sessionHasDecrypted t' (ls.st.state.sessionInfo ls.st.participant) stateIdx =
        DY.Libsignal.Composed.Refinement.sessionHasDecrypted t (ls.st.state.sessionInfo ls.st.participant) stateIdx := by
      unfold DY.Libsignal.Composed.Refinement.sessionHasDecrypted
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
      constructor <;> · rintro ⟨j, hj, hm⟩; refine ⟨j, hj, ?_⟩; have heq := at?_eq_of_le_lt (E := TrEvE) h.1 (Nat.lt_trans hj hidx_lt); first | rwa [DY.Trace.getEventAt_eq_1, heq, ← DY.Trace.getEventAt_eq_1] at hm | rwa [DY.Trace.getEventAt_eq_1, ← heq, ← DY.Trace.getEventAt_eq_1] at hm
    rw [hdec]; split
    · rfl
    · unfold DY.Libsignal.Composed.Refinement.sessionHandshakeEvents
      have hlen_le : t.length ≤ t'.length := Trace.length_le _ _ h.1
      rw [show List.range t'.length = List.range t.length ++ (List.range (t'.length - t.length)).map (t.length + ·) by rw [← List.range_add, Nat.add_sub_of_le hlen_le],
        List.filterMap_append, (List.filterMap_eq_nil_iff (l := (List.range (t'.length - t.length)).map (t.length + ·))).mpr (fun i hi => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
          have hilt : t.length + k < t'.length := by have := List.mem_range.mp hk; omega
          have hat_c : (t'.at? (t.length + k) : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.Composed.ComposedEvent)) = none := by
            simp [DY.Trace.at?, hilt, (h.2 _ hilt (Nat.le_add_right _ _)).2.2.2]
          simp [DY.Trace.getEventAt_eq_1, hat_c]), List.append_nil]
      refine filterMap_findSome?_eq (List.range t.length) _ _ _ fun i hi => ?_
      have hce : t'.getEventAt DY.Libsignal.Composed.ComposedEvent i = t.getEventAt DY.Libsignal.Composed.ComposedEvent i := by
        simp [DY.Trace.getEventAt_eq_1, at?_eq_of_le_lt h.1 (List.mem_range.mp hi)]
      rw [hce]; cases t.getEventAt DY.Libsignal.Composed.ComposedEvent i with
      | none => rfl
      | some ce => cases ce with | HandshakeSession s d =>
        dsimp only; split
        · by_cases hd : d < t.length
          · simp [DY.Trace.getEventAt_eq_1, at?_eq_of_le_lt h.1 hd]
          · rw [show t.getEventAt PQXDHEvent d = none by simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hd]]
            by_cases hd' : d < t'.length
            · rw [DY.Trace.getEventAt_eq_1, show (t'.at? d : Option PqEvE) = TraceEntryHas.proj (t'.at d hd') by simp [DY.Trace.at?, hd']]
              rcases hproj : (TraceEntryHas.proj (t'.at d hd') : Option PqEvE) with _ | ev
              · rfl
              · have hna := ((h.2 d hd' (Nat.le_of_not_lt hd)).2.2.1 ev hproj).2.2
                cases hev : ev.ev with | AliceDone a b ikA ikB spk pqpk opk ek ct keys => exact absurd hev (hna a b ikA ikB spk pqpk opk ek ct keys) | _ => simp [hev]
            · simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hd']
        · rfl

theorem aliceInitPendingKg_of_appendsOnlyEnv {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {t t' : ExecTrace}
    {initIds : Option BundlePreKeyIdsKg} {rec : HwBytes}
    (h : AppendsOnlyEnv t t') (ha : AliceInitPendingKg interp ks S g t initIds rec) :
    AliceInitPendingKg interp ks S g t' initIds rec := by
  have hExp := AppendsOnlyEnv.toAppendsOnlyExposure h
  obtain ⟨sess, sc, remote, items, kpk, st, stateIdx, ekIdx, ctIdx, ek, ct,
    h1, h2, h3, hget, hcurr, hinit, hpeer, hek, hct, hppk, rest⟩ := ha
  exact ⟨sess, sc, remote, items, kpk, st, stateIdx, ekIdx, ctIdx, ek, ct,
    h1, h2, h3,
    by rw [getLocalState_fst_of_appendsOnlyExposure hExp]; exact hget,
    by rw [isCurrentSnapshot_of_appendsOnlyExposure hExp]; exact hcurr, hinit, hpeer,
    getMessageSentAt_of_le h.1 hek, getMessageSentAt_of_le h.1 hct,
    by rw [pendingPreKey_eq_of_appendsOnlyEnv h]; exact hppk, rest⟩

theorem recordCanonOrPendingKg_of_appendsOnlyEnv {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {t t' : ExecTrace}
    {initIds : Option BundlePreKeyIdsKg} {p : Participant} {b : HwBytes}
    (h : AppendsOnlyEnv t t') (hc : RecordCanonOrPendingKg interp ks S g t initIds p b) :
    RecordCanonOrPendingKg interp ks S g t' initIds p b := by
  rcases hc with ⟨h1, hppk⟩ | ⟨hpa, h2⟩ | h3
  · refine Or.inl ⟨h1, fun st stateIdx hget hcurr => ?_⟩
    rw [pendingPreKey_eq_of_appendsOnlyEnv h]
    exact hppk st stateIdx
      (by rw [getLocalState_fst, ← at?_stE_eq_of_appendsOnlyEnv h, ← getLocalState_fst]; exact hget)
      (isCurrentSnapshot_back_of_appendsOnlyEnv h hcurr)
  · exact Or.inr (Or.inl ⟨hpa, aliceInitPendingKg_of_appendsOnlyEnv h h2⟩)
  · exact Or.inr (Or.inr h3)

/-- `sessionBaseKeys` is monotone under trace extension `t ≤ t'`. -/
theorem mem_sessionBaseKeys_of_le {t t' : ExecTrace} (hle : t ≤ t') {stateIdx : Nat}
    {ek : DY.Bytes} (h : ek ∈ sessionBaseKeys t stateIdx) :
    ek ∈ sessionBaseKeys t' stateIdx := by
  unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt at h ⊢
  cases hat : (t.at? stateIdx : Option TrStE) with
  | none => rw [hat] at h; cases h
  | some ls =>
    rw [hat] at h
    rw [at?_some_of_le hle hat]
    obtain ⟨ev, hev_mem, hev_eq⟩ := List.mem_filterMap.mp h
    refine List.mem_filterMap.mpr ⟨ev, ?_, hev_eq⟩
    unfold DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at hev_mem ⊢
    obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hev_mem
    have hi := List.mem_range.mp hi_mem
    have hi' : i < t'.length := Nat.lt_of_lt_of_le hi (Trace.length_le _ _ hle)
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi', ?_⟩
    rw [DY.Trace.getEventAt_eq_1] at hi_eq ⊢
    cases hc : (t.at? i : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.Composed.ComposedEvent)) with
    | none => rw [hc] at hi_eq; cases hi_eq
    | some ce =>
      rw [hc] at hi_eq
      rw [at?_some_of_le hle hc]
      rcases ce with ⟨⟨s, d⟩⟩
      dsimp only at hi_eq ⊢
      split at hi_eq
      · rename_i heqs
        simp only [heqs, ↓reduceIte]
        rw [DY.Trace.getEventAt_eq_1] at hi_eq ⊢
        cases hpq : (t.at? d : Option PqEvE) with
        | none => rw [hpq] at hi_eq; cases hi_eq
        | some pe =>
          rw [hpq] at hi_eq
          rw [at?_some_of_le hle hpq]
          exact hi_eq
      · cases hi_eq

/-- Every `ek ∈ sessionBaseKeys tr stateIdx` is recorded by some `BobDone` event in
`bobDoneBaseKeysKg tr` (gives `KnownBaseKeyOnKg` for both LR-Kyber and OT-Kyber at all `nB`). -/
theorem mem_bobDoneBaseKeysKg_of_sessionBaseKeys {tr : ExecTrace} {stateIdx : Nat}
    {ek : DY.Bytes} (h : ek ∈ sessionBaseKeys tr stateIdx) :
    ek ∈ bobDoneBaseKeysKg tr := by
  unfold sessionBaseKeys at h
  cases hls : tr.getLocalStateAt TRState stateIdx with
  | none => rw [hls] at h; cases h
  | some ls =>
    rw [hls] at h
    dsimp only at h
    obtain ⟨ev, hev_mem, hev_eq⟩ := List.mem_filterMap.mp h
    unfold DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at hev_mem
    obtain ⟨i, _, hi_eq⟩ := List.mem_filterMap.mp hev_mem
    cases hce : tr.getEventAt DY.Libsignal.Composed.ComposedEvent i with
    | none => rw [hce] at hi_eq; cases hi_eq
    | some ce =>
      rw [hce] at hi_eq
      cases ce with
      | HandshakeSession s d =>
        dsimp only at hi_eq
        split at hi_eq
        · have hd_lt : d < tr.length := by
            rw [DY.Trace.getEventAt_eq_1] at hi_eq
            cases hat : (tr.at? d : Option PqEvE) with
            | none => rw [hat] at hi_eq; cases hi_eq
            | some _ => exact lt_length_of_at?_some hat
          unfold bobDoneBaseKeysKg
          refine List.mem_filterMap.mpr ⟨d, List.mem_range.mpr hd_lt, ?_⟩
          rw [hi_eq]
          cases ev <;> simp_all
        · cases hi_eq

theorem bobRecordBaseKeyInSessionKg_of_appendsOnlyEnv {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {t t' : ExecTrace}
    {turn : CliTurnKg} (h : AppendsOnlyEnv t t')
    (hb : BobRecordBaseKeyInSessionKg interp ks S g t turn) :
    BobRecordBaseKeyInSessionKg interp ks S g t' turn := by
  intro rr hrr stateIdx st hget hcurr
  have hget0 : ((DY.PersistentLocalState.getLocalState ks.bob stateIdx : Traceful TRState).run t).1 =
      some st := by
    rw [getLocalState_fst, ← at?_stE_eq_of_appendsOnlyEnv h, ← getLocalState_fst]
    exact hget
  have hcurr0 : isCurrentSnapshot t stateIdx = true :=
    isCurrentSnapshot_back_of_appendsOnlyEnv h hcurr
  obtain ⟨ek, hek, heq⟩ := hb rr hrr stateIdx st hget0 hcurr0
  exact ⟨ek, mem_sessionBaseKeys_of_le h.1 hek, heq⟩

private theorem mem_availableStatesKeygen_of_appendsOnlyEnv {ks : KeygenSetup} {t t' : ExecTrace}
    (hle0 : setupTraceN ks ≤ t) (h : AppendsOnlyEnv t t') {st : TRState}
    (hst : st ∈ availableStatesKeygen ks t') : st ∈ availableStatesKeygen ks t := by
  unfold availableStatesKeygen storedStatesN DY.ExecTrace.getLocalStateAt at hst ⊢
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hls
  have hi_bounds : (setupTraceN ks).length ≤ i ∧ i < t'.length := by
    unfold newIndices at hi_mem
    rw [List.mem_range'_1] at hi_mem
    have hle' := Trace.length_le _ _ (Trace.le_trans _ _ _ hle0 h.1)
    exact ⟨hi_mem.1, by omega⟩
  rw [at?_stE_eq_of_appendsOnlyEnv h i] at hi_eq
  have hi_lt : i < t.length := by
    cases hat : (t.at? i : Option TrStE) with
    | none => rw [hat] at hi_eq; cases hi_eq
    | some _ => exact lt_length_of_at?_some hat
  refine List.mem_map.mpr ⟨ls, List.mem_filterMap.mpr ⟨i, ?_, hi_eq⟩, rfl⟩
  unfold newIndices
  rw [List.mem_range'_1]
  have hle_t := Trace.length_le _ _ hle0
  exact ⟨hi_bounds.1, by omega⟩

theorem cHistKg_of_appendsOnlyEnv {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {t t' : ExecTrace}
    (hle0 : setupTraceN ks ≤ t) (h : AppendsOnlyEnv t t')
    (hc : CHistKg interp ks S g t) : CHistKg interp ks S g t' := by
  refine ⟨fun st hst => hc.1 st (mem_availableStatesKeygen_of_appendsOnlyEnv hle0 h hst),
    fun st hst => hc.2.1 st (mem_availableStatesKeygen_of_appendsOnlyEnv hle0 h hst),
    ?_,
    fun st hst => hc.2.2.2 st (mem_availableStatesKeygen_of_appendsOnlyEnv hle0 h hst)⟩
  intro s pk n seed rIdx src i p₀ st₀ c₀ hlog hat hrc c hcmem
  rw [at?_stE_eq_of_appendsOnlyEnv h src] at hat
  have hlog0 : t.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) i := by
    rw [DY.Trace.EventLoggedAt_eq_1] at hlog ⊢
    have hi' : i < t'.length := lt_length_of_at?_some hlog
    by_cases hi : i < t.length
    · have heq : (t'.at? i : Option TrEvE) = (t.at? i : Option TrEvE) := by
        simp [DY.Trace.at?, hi', hi, (Trace.at_le _ _ i hi h.1).symm]
      rwa [heq] at hlog
    · have hat' : (t'.at? i : Option TrEvE) = TraceEntryHas.proj (t'.at i hi') := by
        simp [DY.Trace.at?, hi']
      rw [hat'] at hlog
      have hexp := (h.2 i hi' (Nat.le_of_not_lt hi)).2.1 _ hlog
      cases hexp
  exact hc.2.2.1 s pk n seed rIdx src i p₀ st₀ c₀ hlog0 hat hrc c hcmem

theorem roleSnapshotsKg_of_appendsOnlyEnv {ks : KeygenSetup} {t t' : ExecTrace}
    (h : AppendsOnlyEnv t t') (hr : RoleSnapshotsKg ks t) : RoleSnapshotsKg ks t' := by
  intro p st i hat
  rw [at?_stE_eq_of_appendsOnlyEnv h i] at hat
  exact hr p st i hat

/-- Every `AppendsOnlyEnv` extension preserves the entire `StepInvAtKg` bundle unchanged. -/
theorem stepInvAtKg_of_appendsOnlyEnv {interp : ExternInterpretation} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss ss' : List Step}
    {t : CliTurnKg} {evs evs' : List CliEventKg} {accepted : List HwBytes}
    (h : AppendsOnlyEnv (runTraceN ks ss) (runTraceN ks ss'))
    (hids : finalInitIdsKg evs' = finalInitIdsKg evs)
    (hi : StepInvAtKg interp ks S g ss t evs accepted) :
    StepInvAtKg interp ks S g ss' t evs' accepted where
  recInv := trRecordStateInvKg_of_appendsOnlyEnv h hi.recInv
  recCanon := fun p b hb => by
    rw [hids]
    exact recordCanonOrPendingKg_of_appendsOnlyEnv h (hi.recCanon p b hb)
  pkTrack := preKeyTrackKg_of_appendsOnlyEnv h hi.pkTrack
  bobBaseKey := bobRecordBaseKeyInSessionKg_of_appendsOnlyEnv h hi.bobBaseKey
  nsBound := trNsBoundKg_of_appendsOnlyEnv h hi.nsBound
  chist := cHistKg_of_appendsOnlyEnv (runSteps_le ss (setupTraceN ks)) h hi.chist
  roles := roleSnapshotsKg_of_appendsOnlyEnv h hi.roles

/-! ### Monadic `AppendsOnlyEnv` Algebra -/

private theorem appendsOnlyEnv_bind {α β : Type} (x : Traceful α) (f : α → Traceful β)
    (tr : ExecTrace)
    (hx : AppendsOnlyEnv tr (x.run tr).2.val)
    (hf : ∀ a tr', AppendsOnlyEnv tr' ((f a).run tr').2.val) :
    AppendsOnlyEnv tr ((x >>= f).run tr).2.val := by
  rw [Symbolic.Proofs.Swarm.SharedLowHelpers.run_bind_snd]
  cases (x.run tr).1 with
  | none => exact hx
  | some a => exact hx.trans (hf a _)

private theorem appendsOnlyEnv_pure {α : Type} (a : α) (tr : ExecTrace) :
    AppendsOnlyEnv tr ((pure a : Traceful α).run tr).2.val := by
  rw [Traceful.run_pure]; exact AppendsOnlyEnv.refl tr

private theorem appendsOnlyEnv_failure {α : Type} (tr : ExecTrace) :
    AppendsOnlyEnv tr ((failure : Traceful α).run tr).2.val := by
  rw [Traceful.run_failure]; exact AppendsOnlyEnv.refl tr

private theorem appendsOnlyEnv_guard (p : Prop) [Decidable p] (tr : ExecTrace) :
    AppendsOnlyEnv tr ((guard p : Traceful Unit).run tr).2.val := by
  unfold _root_.guard
  split
  · exact appendsOnlyEnv_pure () tr
  · exact appendsOnlyEnv_failure tr

private theorem appendsOnlyEnv_guardTrace (P : ExecTrace → Bool) (tr : ExecTrace) :
    AppendsOnlyEnv tr ((DY.Libsignal.TripleRatchet.guardTrace P).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.guardTrace
  rw [Traceful.run_mk]
  split <;> exact AppendsOnlyEnv.refl tr

private theorem appendsOnlyEnv_getEntry {E : Type} [ExecTraceTypes.Has E] (i : Nat) (tr : ExecTrace) :
    AppendsOnlyEnv tr ((DY.getEntry i : Traceful E).run tr).2.val := by
  rw [DY.getEntry_eq_1, Traceful.run_mk]
  exact AppendsOnlyEnv.refl tr

private theorem appendsOnlyEnv_receiveMessage (i : Nat) (tr : ExecTrace) :
    AppendsOnlyEnv tr ((DY.Network.receiveMessage i).run tr).2.val := by
  rw [DY.Network.receiveMessage_eq_1]
  exact appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_getEntry i tr) fun _ _ => appendsOnlyEnv_pure _ _

private theorem appendsOnlyEnv_getLocalState {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    (p : Participant) (i : Nat) (tr : ExecTrace) :
    AppendsOnlyEnv tr ((DY.PersistentLocalState.getLocalState p i : Traceful S).run tr).2.val := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1]
  exact appendsOnlyEnv_bind _ _ _
    (appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_getEntry i tr) fun _ _ => appendsOnlyEnv_pure _ _)
    fun _ _ => appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_guard _ _) fun _ _ => appendsOnlyEnv_pure _ _

private theorem appendsOnlyEnv_getKey (p : Participant) (i : Nat) (k : DY.Libsignal.PQXDH.KeyKind)
    (tr : ExecTrace) :
    AppendsOnlyEnv tr ((DY.Libsignal.PQXDH.getKey p i k).run tr).2.val := by
  unfold DY.Libsignal.PQXDH.getKey
  exact appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_getLocalState p i tr)
    fun _ _ => appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_guard _ _) fun _ _ => appendsOnlyEnv_pure _ _

private theorem appendsOnlyEnv_liftErr {α : Type} (e : DY.Err α) (tr : ExecTrace) :
    AppendsOnlyEnv tr ((monadLift e : Traceful α).run tr).2.val := by
  cases e <;> simp only [monadLift, MonadLift.monadLift, Traceful.run_mk] <;>
    exact AppendsOnlyEnv.refl tr

private theorem appendsOnlyEnv_genRand (sz : Nat) (tr : ExecTrace) :
    AppendsOnlyEnv tr ((DY.Random.genRand sz).run tr).2.val := by
  rw [DY.Random.genRand_eq_1]
  refine appendsOnlyEnv_bind _ _ _ ?_ fun _ _ => appendsOnlyEnv_pure _ _
  rw [DY.appendEntry_eq_1, Traceful.run_mk]
  exact appendsOnlyEnv_append_rand tr sz

private theorem appendsOnlyEnv_sendMessage (m : DY.Bytes) (tr : ExecTrace) :
    AppendsOnlyEnv tr ((DY.Network.sendMessage m).run tr).2.val := by
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk]
  exact appendsOnlyEnv_append_net tr m

private theorem appendsOnlyEnv_logPQEv (ev : PQXDHEvent)
    (hnb : ∀ b a ikB ikA spk pqpk opk ek ct keys,
      ev ≠ .BobDone b a ikB ikA spk pqpk opk ek ct keys)
    (hno : ∀ b opk, ev ≠ .OPKUsed b opk)
    (hna : ∀ a b ikA ikB spk pqpk opk ek ct keys,
      ev ≠ .AliceDone a b ikA ikB spk pqpk opk ek ct keys) (tr : ExecTrace) :
    AppendsOnlyEnv tr ((DY.ProtocolEvent.logEvent ev).run tr).2.val := by
  rw [DY.ProtocolEvent.logEvent_eq_1]
  refine appendsOnlyEnv_bind _ _ _ ?_ fun _ _ => appendsOnlyEnv_pure _ _
  rw [DY.appendEntry_eq_1, Traceful.run_mk]
  exact appendsOnlyEnv_append_pqEv tr ev hnb hno hna

private theorem appendsOnlyEnv_logTRExp (ev : TREvent)
    (hev : IsTrExposureEvKg ev) (tr : ExecTrace) :
    AppendsOnlyEnv tr ((DY.ProtocolEvent.logEvent ev).run tr).2.val := by
  rw [DY.ProtocolEvent.logEvent_eq_1]
  refine appendsOnlyEnv_bind _ _ _ ?_ fun _ _ => appendsOnlyEnv_pure _ _
  rw [DY.appendEntry_eq_1, Traceful.run_mk]
  exact appendsOnlyEnv_append_trExp tr ev hev

private theorem appendsOnlyEnv_storePqState (p : Participant) (st : PQXDHState) (tr : ExecTrace) :
    AppendsOnlyEnv tr ((DY.PersistentLocalState.storeLocalState p st).run tr).2.val := by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, Traceful.run_mk]
  exact appendsOnlyEnv_append_pqSt tr p st

/-- Every invisible step list (`Step.network` only) satisfies `AppendsOnlyEnv`. -/
theorem appendsOnlyEnv_of_all_invisible : ∀ (pre : List Step) (tr : ExecTrace),
    (∀ s ∈ pre, s.cls = .invisible) → AppendsOnlyEnv tr (runSteps pre tr)
  | [], tr, _ => AppendsOnlyEnv.refl tr
  | s :: pre, tr, hinv => by
    have hs : s.cls = .invisible := hinv s (List.mem_cons_self ..)
    have hstep : AppendsOnlyEnv tr (s.next tr) := by
      cases s with
      | network msg =>
        unfold Step.next Step.toInput
        rw [stepIn_next DY.Network.reachability msg tr]
        exact appendsOnlyEnv_sendMessage msg tr
      | _ => cases hs
    exact hstep.trans (appendsOnlyEnv_of_all_invisible pre (s.next tr)
      fun x hx => hinv x (List.mem_cons_of_mem _ hx))

local macro "app_env_tac" : tactic => `(tactic| repeat first
  | trivial
  | (intro _ _ _ _ _ _ _ _ _ _ h; cases h)
  | (intro _ _ h; cases h)
  | exact appendsOnlyEnv_sendMessage _ _
  | exact appendsOnlyEnv_storePqState _ _ _
  | exact appendsOnlyEnv_pure _ _
  | exact appendsOnlyEnv_failure _
  | refine appendsOnlyEnv_logPQEv _ ?_ ?_ ?_ _
  | refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_getLocalState _ _ _) fun _ _ => ?_
  | refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_getKey _ _ _ _) fun _ _ => ?_
  | refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_getEntry _ _) fun _ _ => ?_
  | refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_receiveMessage _ _) fun _ _ => ?_
  | refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_guardTrace _ _) fun _ _ => ?_
  | refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_genRand _ _) fun _ _ => ?_
  | refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_sendMessage _ _) fun _ _ => ?_
  | refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_storePqState _ _ _) fun _ _ => ?_
  | refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_liftErr _ _) fun _ _ => ?_
  | refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_logTRExp _ ?_ _) fun _ _ => ?_
  | refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_logPQEv _ ?_ ?_ ?_ _) fun _ _ => ?_)

/-- Every step matching an `EnvEvent` via `EnvMatchesKeygen` satisfies `AppendsOnlyEnv`. -/
theorem appendsOnlyEnv_of_envMatchesKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {s : Step} {e : EnvEvent} {v : List VisEntry}
    (hem : EnvMatchesKeygen interp kemKeyGen ks S g tr s e v) : AppendsOnlyEnv tr (s.next tr) := by
  have hstep : ∀ (c : ReachabilityConfig) [ReachabilityConfig.HasStep c reachability] (x : c.Input),
      s.toInput = stepIn c x → AppendsOnlyEnv tr ((c.step x).2.run tr).2.val → AppendsOnlyEnv tr (s.next tr) :=
    fun c _ x h hs => by unfold Step.next; rw [h, stepIn_next c x tr]; exact hs
  cases e with
  | leak _ _ =>
    obtain ⟨_, hleak, _⟩ := hem
    cases s with
    | exposeKey me stH kc =>
      apply hstep DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stH, kc) rfl
      dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability, ReachabilityConfig.make]; unfold DY.Libsignal.TripleRatchet.exposeKey
      refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_getLocalState me stH tr) fun st tr1 => ?_
      cases kc with
      | ckr pk => dsimp only; cases DY.Libsignal.TripleRatchet.findRecvChain st.recv pk <;> (dsimp only; app_env_tac)
      | _ => dsimp only; app_env_tac
    | exposeSpqr me stH =>
      apply hstep DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stH) rfl
      dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability, ReachabilityConfig.make]; unfold DY.Libsignal.TripleRatchet.exposeSpqr; app_env_tac
    | exposeSkipped skIdx =>
      apply hstep DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx rfl
      dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability, ReachabilityConfig.make]; unfold DY.Libsignal.TripleRatchet.exposeSkipped
      refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_getEntry skIdx tr) fun e tr1 => ?_
      cases e.ev <;> app_env_tac
    | compromiseIK q stH =>
      apply hstep DY.Libsignal.PQXDH.compromiseIK.reachability (q, stH) rfl
      dsimp only [DY.Libsignal.PQXDH.compromiseIK.reachability, ReachabilityConfig.make]; unfold DY.Libsignal.PQXDH.compromiseIK; app_env_tac
    | compromiseSPK b stH =>
      apply hstep DY.Libsignal.PQXDH.compromiseSPK.reachability (b, stH) rfl
      dsimp only [DY.Libsignal.PQXDH.compromiseSPK.reachability, ReachabilityConfig.make]; unfold DY.Libsignal.PQXDH.compromiseSPK; app_env_tac
    | compromisePQSPK b stH =>
      apply hstep DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, stH) rfl
      dsimp only [DY.Libsignal.PQXDH.compromisePQSPK.reachability, ReachabilityConfig.make]; unfold DY.Libsignal.PQXDH.compromisePQSPK; app_env_tac
    | compromiseOPK b stH =>
      apply hstep DY.Libsignal.PQXDH.compromiseOPK.reachability (b, stH) rfl
      dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability, ReachabilityConfig.make]; unfold DY.Libsignal.PQXDH.compromiseOPK; app_env_tac
    | _ => exact False.elim hleak
  | breakDH =>
    obtain ⟨rfl, _⟩ := hem; apply hstep DY.Libsignal.PQXDH.breakDH.reachability () rfl
    dsimp only [DY.Libsignal.PQXDH.breakDH.reachability, ReachabilityConfig.make]; app_env_tac
  | breakKEM =>
    obtain ⟨rfl, _⟩ := hem; apply hstep DY.Libsignal.PQXDH.breakKEM.reachability () rfl
    dsimp only [DY.Libsignal.PQXDH.breakKEM.reachability, ReachabilityConfig.make]; app_env_tac
  | invertDH _ _ =>
    obtain ⟨h, rfl, _⟩ := hem; apply hstep DY.Libsignal.PQXDH.invertDH.reachability h rfl
    dsimp only [DY.Libsignal.PQXDH.invertDH.reachability, ReachabilityConfig.make]; unfold DY.Libsignal.PQXDH.invertDH
    refine appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_guardTrace _ tr) fun _ tr1 =>
      appendsOnlyEnv_bind _ _ _ (appendsOnlyEnv_receiveMessage h tr1) fun pk tr2 => ?_
    cases DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key pk) <;> app_env_tac
  | invertKEM _ _ =>
    obtain ⟨h, rfl, _⟩ := hem; apply hstep DY.Libsignal.PQXDH.invertKEM.reachability h rfl
    dsimp only [DY.Libsignal.PQXDH.invertKEM.reachability, ReachabilityConfig.make]; unfold DY.Libsignal.PQXDH.invertKEM; app_env_tac
  | registerCorrupt _ _ => exact False.elim hem

/-- Clean split of any explanation of `evs ++ [.env e]` into a clean prefix explaining `evs` plus
an `AppendsOnlyEnv` trace extension. -/
theorem matchesEventsKeygen_snoc_env_split {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg} {e : EnvEvent}
    (hE : ExplainsKeygen interp kemKeyGen ks kb S g ss vis (evs ++ [.env e]))
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss (evs ++ [.env e])) :
    ∃ ss₁ vis₁, ExplainsKeygen interp kemKeyGen ks kb S g ss₁ vis₁ evs ∧
      ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss₁ evs ∧
      AppendsOnlyEnv (runTraceN ks ss₁) (runTraceN ks ss) := by
  obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ := matchesEventsAtKeygen_append_split evs [.env e] hE.2.2.2.2
  obtain ⟨hE₁, hnrc₁⟩ := explainsKeygen_prefix_of_split hE hnrc hm₁
  obtain ⟨pre, s, tail, rfl, hpre, htail, hem⟩ := matchesEventsAtKeygen_singleton_env_inv hm₂
  refine ⟨ss₁, vis₁, hE₁, hnrc₁, ?_⟩
  unfold runTraceN; rw [runSteps_append, runSteps_append, runSteps]
  exact ((appendsOnlyEnv_of_all_invisible pre _ hpre).trans (appendsOnlyEnv_of_envMatchesKeygen hem)).trans
    (appendsOnlyEnv_of_all_invisible tail _ htail)

/-- Clean split of any explanation of `evs ++ [.clear p]` into a clean prefix explaining `evs` plus
an `AppendsOnlyEnv` trace extension. -/
theorem matchesEventsKeygen_snoc_clear_split {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg} {p : Participant}
    (hE : ExplainsKeygen interp kemKeyGen ks kb S g ss vis (evs ++ [.clear p]))
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss (evs ++ [.clear p])) :
    ∃ ss₁ vis₁, ExplainsKeygen interp kemKeyGen ks kb S g ss₁ vis₁ evs ∧
      ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss₁ evs ∧
      AppendsOnlyEnv (runTraceN ks ss₁) (runTraceN ks ss) := by
  obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ := matchesEventsAtKeygen_append_split evs [.clear p] hE.2.2.2.2
  obtain ⟨hE₁, hnrc₁⟩ := explainsKeygen_prefix_of_split hE hnrc hm₁
  obtain ⟨hinv, _⟩ := matchesEventsAtKeygen_singleton_clear_inv hm₂
  exact ⟨ss₁, vis₁, hE₁, hnrc₁, by unfold runTraceN; rw [runSteps_append]; exact appendsOnlyEnv_of_all_invisible ss₂ _ hinv⟩

/-- Clean split of any explanation of `evs ++ [.run ev]` for a rejected run (`RunRejectedKg ev`)
into a clean prefix explaining `evs` plus an `AppendsOnlyEnv` trace extension. -/
theorem matchesEventsKeygen_snoc_run0_split {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg} {ev : RunEvent}
    (hrej : RunRejectedKg ev)
    (hE : ExplainsKeygen interp kemKeyGen ks kb S g ss vis (evs ++ [.run ev]))
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss (evs ++ [.run ev])) :
    ∃ ss₁ vis₁, ExplainsKeygen interp kemKeyGen ks kb S g ss₁ vis₁ evs ∧
      ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss₁ evs ∧
      AppendsOnlyEnv (runTraceN ks ss₁) (runTraceN ks ss) := by
  obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ := matchesEventsAtKeygen_append_split evs [.run ev] hE.2.2.2.2
  obtain ⟨hE₁, hnrc₁⟩ := explainsKeygen_prefix_of_split hE hnrc hm₁
  rcases matchesEventsAtKeygen_singleton_run_inv hm₂ with ⟨_, hinv, _⟩ | ⟨_, _, _, _, _, _, hrm⟩
  · exact ⟨ss₁, vis₁, hE₁, hnrc₁, by unfold runTraceN; rw [runSteps_append]; exact appendsOnlyEnv_of_all_invisible ss₂ _ hinv⟩
  · obtain ⟨out, hex⟩ := hrm.2.2.2.2.2.1; exact False.elim (hrej out hex)

/-- Clean split of any explanation of `evs ++ [.run ev]` for an exit-0 run (`ev.exit = some (0, out)`)
into a clean prefix `(g, ss₁, vis₁)`, invisible `pre`/`tail`, and the matching party step `s`. -/
theorem matchesEventsKeygen_snoc_run1_split {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg} {ev : RunEvent}
    {out : HwBytes} (hex : ev.exit = some (0, out))
    (hE : ExplainsKeygen interp kemKeyGen ks kb S g ss vis (evs ++ [.run ev]))
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss (evs ++ [.run ev])) :
    ∃ ss₁ pre s tail vis₁ vis₂,
      ss = ss₁ ++ pre ++ s :: tail ∧ vis = vis₁ ++ vis₂ ∧
      ExplainsKeygen interp kemKeyGen ks kb S g ss₁ vis₁ evs ∧
      ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss₁ evs ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧ (∀ x ∈ tail, x.cls = .invisible) ∧
      RunMatchesKeygen interp kemKeyGen ks S g (runTraceN ks (ss₁ ++ pre)) s ev vis₂
        (finalInitIdsKg evs) (activeBobBaseKeyKg ks evs) := by
  obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ := matchesEventsAtKeygen_append_split evs [.run ev] hE.2.2.2.2
  obtain ⟨hE₁, hnrc₁⟩ := explainsKeygen_prefix_of_split hE hnrc hm₁
  rcases matchesEventsAtKeygen_singleton_run_inv hm₂ with ⟨hrej, _, _⟩ | ⟨pre, s, tail, rfl, hpre, htail, hrm⟩
  · exact False.elim (hrej out hex)
  · exact ⟨ss₁, pre, s, tail, vis₁, vis₂, by simp [List.append_assoc], rfl, hE₁, hnrc₁, hpre, htail,
      by simpa only [runTraceN, runSteps_append, finalInitIdsKg, activeBobBaseKeyKg] using hrm⟩

private theorem appendsOnlyEnv_setupTraceN (ks : KeygenSetup) : AppendsOnlyEnv Trace.nil (setupTraceN ks) := by
  have hreg : ∀ p tr, AppendsOnlyEnv tr ((DY.Libsignal.PQXDH.registerIdentity p).run tr).2.val := fun p tr => by unfold DY.Libsignal.PQXDH.registerIdentity; app_env_tac
  have hspk : ∀ p hId tr, AppendsOnlyEnv tr ((DY.Libsignal.PQXDH.genSignedPrekey p hId).run tr).2.val := fun p hId tr => by unfold DY.Libsignal.PQXDH.genSignedPrekey; app_env_tac
  have hpq : ∀ p hId tr, AppendsOnlyEnv tr ((DY.Libsignal.PQXDH.genPQPrekey p hId).run tr).2.val := fun p hId tr => by unfold DY.Libsignal.PQXDH.genPQPrekey; app_env_tac
  have hopk : ∀ p tr, AppendsOnlyEnv tr ((DY.Libsignal.PQXDH.genOneTimePrekey p).run tr).2.val := fun p tr => by unfold DY.Libsignal.PQXDH.genOneTimePrekey; app_env_tac
  have hpairs : ∀ p hId n tr, AppendsOnlyEnv tr ((genPrekeyPairs p hId n).run tr).2.val := fun p hId n => by
    induction n with
    | zero => intro tr; exact appendsOnlyEnv_pure () tr
    | succ n ih => intro tr; unfold genPrekeyPairs; exact appendsOnlyEnv_bind _ _ _ (ih tr) fun _ t1 => appendsOnlyEnv_bind _ _ _ (hopk p t1) fun _ t2 => appendsOnlyEnv_bind _ _ _ (hpq p hId t2) fun _ t3 => appendsOnlyEnv_pure () t3
  unfold setupTraceN setupActN
  exact appendsOnlyEnv_bind _ _ _ (hreg _ _) fun hA t1 => appendsOnlyEnv_bind _ _ _ (hreg _ t1) fun hB t2 =>
    appendsOnlyEnv_bind _ _ _ (hspk _ hB t2) fun _ t3 => appendsOnlyEnv_bind _ _ _ (hpq _ hB t3) fun _ t4 =>
    appendsOnlyEnv_bind _ _ _ (hpairs _ hB _ t4) fun _ t5 => appendsOnlyEnv_bind _ _ _ (hspk _ hA t5) fun _ t6 =>
    appendsOnlyEnv_bind _ _ _ (hpq _ hA t6) fun _ t7 => hpairs _ hA _ t7

/-- Base `StepInvAtKg` on the initial boot trace (any `ss` matching `evs = []` consists purely of
invisible `.network` steps, so `AppendsOnlyEnv Trace.nil (runTraceN ks ss)` holds). -/
theorem stepInvAtKg_of_empty {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hrec0 : ∀ p, (CliTurnKg.init kb.initDirs).records ks p = none)
    (hE : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis []) :
    StepInvAtKg interp ks (realOpaqueSem interp) g ss (CliTurnKg.init kb.initDirs) [] [] := by
  have happ : AppendsOnlyEnv Trace.nil (runTraceN ks ss) :=
    (appendsOnlyEnv_setupTraceN ks).trans (appendsOnlyEnv_of_all_invisible ss _ (matchesEventsAtKeygen_nil_inv hE.2.2.2.2).1)
  have hnil_at : ∀ i, ((Trace.nil : ExecTrace).at? i : Option TrStE) = none := fun i => by simp [DY.Trace.at?, DY.Trace.length_eq_1]
  have hnil_opk : ∀ p opk, opkUsedB Trace.nil p opk = false := fun p opk => by simp [opkUsedB, DY.Libsignal.TripleRatchet.anyEventOnTrace, DY.Trace.length_eq_1]
  have havail : ∀ st ∈ availableStatesKeygen ks (runTraceN ks ss), False := fun st hst => by
    unfold availableStatesKeygen storedStatesN DY.ExecTrace.getLocalStateAt at hst
    obtain ⟨ls, hls, _⟩ := List.mem_map.mp hst; obtain ⟨i, _, hi_eq⟩ := List.mem_filterMap.mp hls
    rw [at?_stE_eq_of_appendsOnlyEnv happ i, hnil_at] at hi_eq; cases hi_eq
  exact
    { recInv := fun p _ hb => by rw [hrec0 p] at hb; cases hb
      recCanon := fun p _ hb => by rw [hrec0 p] at hb; cases hb
      pkTrack :=
        { lr_baseKeys_iff := fun _ => ⟨(fun h => nomatch h), fun ⟨ek, hek, _⟩ => by
            have := bobDone_filterMap_back happ (fun | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) => if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none | _ => none)
              rfl (fun ev hnb => by cases ev with | BobDone b a ikB ikA spk pqpk opk ek ct keys => exact absurd rfl (hnb b a ikB ikA spk pqpk opk ek ct keys) | _ => rfl) hek
            simp [DY.Trace.length_eq_1] at this⟩
          ot_kyber_fresh_of_unused := fun _ _ _ _ _ hmem => by
            have := bobDone_filterMap_back happ (fun | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk | _ => none)
              rfl (fun ev hnb => by cases ev with | BobDone b a ikB ikA spk pqpk opk ek ct keys => exact absurd rfl (hnb b a ikB ikA spk pqpk opk ek ct keys) | _ => rfl) hmem
            simp [DY.Trace.length_eq_1] at this
          bob_opk_unused_of_present := fun _ _ _ _ _ => by rw [opkUsedB_eq_of_appendsOnlyEnv happ, hnil_opk]
          alice_opk_unused := fun _ => by rw [opkUsedB_eq_of_appendsOnlyEnv happ, hnil_opk] }
      bobBaseKey := fun _ hrr => by rw [hrec0 ks.bob] at hrr; cases hrr
      nsBound := fun _ idx _ hget => by rw [getLocalState_fst, at?_stE_eq_of_appendsOnlyEnv happ idx, hnil_at] at hget; cases hget
      chist := ⟨fun st hst => False.elim (havail st hst), fun st hst => False.elim (havail st hst),
        (fun _ _ _ _ _ src _ _ _ _ _ hat => by rw [at?_stE_eq_of_appendsOnlyEnv happ src, hnil_at] at hat; cases hat),
        fun st hst => False.elim (havail st hst)⟩
      roles := fun _ _ i hat => by rw [at?_stE_eq_of_appendsOnlyEnv happ i, hnil_at] at hat; cases hat }

/-! ## 5. Universal Break / Invert Step Extensions (`0 ≤ nA, nB ≤ 100`) -/

private theorem getMessageSentAt_of_at? {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : (tr.at? i : Option DY.Network.ExecEntryT) = some (NetE b)) : tr.getMessageSentAt i = some b := by
  simp only [DY.Trace.getMessageSentAt_eq_1, h]

private theorem pqEventB_mono {t T : ExecTrace} {p : PQXDHEvent → Bool} (hle : t ≤ T)
    (h : DY.Libsignal.TripleRatchet.anyEventOnTrace PQXDHEvent t p = true) :
    DY.Libsignal.TripleRatchet.anyEventOnTrace PQXDHEvent T p = true := by
  unfold DY.Libsignal.TripleRatchet.anyEventOnTrace at h ⊢
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h; rw [DY.Trace.getEventAt_eq_1] at hi
  cases hat : (t.at? i : Option PqEvE) with
  | none => rw [hat] at hi; cases hi
  | some _ => rw [hat] at hi; have hatT := at?_some_of_le hle hat; refine List.any_eq_true.mpr ⟨i, List.mem_range.mpr (lt_length_of_at?_some hatT), ?_⟩; rw [DY.Trace.getEventAt_eq_1, hatT]; exact hi

private theorem next_breakDH_kg (tr : ExecTrace) : Step.breakDH.next tr = tr.append (EvE .BrokenDH) := by
  unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.breakDH.reachability () tr]; exact (Runs.logEvent tr .BrokenDH).2

private theorem next_breakKEM_kg (tr : ExecTrace) : Step.breakKEM.next tr = tr.append (EvE .BrokenKEM) := by
  unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.breakKEM.reachability () tr]; exact (Runs.logEvent tr .BrokenKEM).2

private theorem next_network_kg (msg : DY.Bytes) (tr : ExecTrace) : (Step.network msg).next tr = tr.append (NetE msg) := by
  unfold Step.next Step.toInput; rw [stepIn_next DY.Network.reachability msg tr]
  dsimp only [DY.Network.reachability]; rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk]

private theorem brokenEvent_of_matchesEventsKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (envEv : EnvEvent) (p : PQXDHEvent → Bool)
    (hstep : ∀ t s v, EnvMatchesKeygen interp kemKeyGen ks S g t s envEv v → DY.Libsignal.TripleRatchet.anyEventOnTrace PQXDHEvent (s.next t) p = true)
    (hme : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hmem : CliEventKg.env envEv ∈ evs) :
    DY.Libsignal.TripleRatchet.anyEventOnTrace PQXDHEvent (runSteps ss tr) p = true := by
  induction hme with
  | nil _ => cases hmem
  | run1 _ _ _ ih => exact (List.mem_cons.mp hmem).elim (fun h => nomatch h) fun h => by simpa only [runSteps_append, runSteps] using ih h
  | run0 _ _ _ ih => exact (List.mem_cons.mp hmem).elim (fun h => nomatch h) fun h => by simpa only [runSteps_append] using ih h
  | @env _ _ tr₀ pre s ss' ev _ _ _ _ hem _ ih =>
    rcases List.mem_cons.mp hmem with h | h
    · injection h with hev; subst hev
      simpa only [runSteps_append, runSteps] using pqEventB_mono (runSteps_le ss' (s.next (runSteps pre tr₀))) (hstep _ _ _ hem)
    · simpa only [runSteps_append, runSteps] using ih h
  | clear _ ih => exact (List.mem_cons.mp hmem).elim (fun h => nomatch h) ih

private theorem brokenDHB_of_matchesEventsKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hme : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hmem : CliEventKg.env .breakDH ∈ evs) : DY.Libsignal.PQXDH.brokenDHB (runSteps ss tr) = true :=
  brokenEvent_of_matchesEventsKeygen .breakDH _ (fun t s _ ⟨hs, _⟩ => by
    subst hs; rw [next_breakDH_kg]; unfold DY.Libsignal.TripleRatchet.anyEventOnTrace
    have hat := at?_append_self t (EvE .BrokenDH)
    exact List.any_eq_true.mpr ⟨t.length, List.mem_range.mpr (lt_length_of_at?_some hat), by rw [DY.Trace.getEventAt_eq_1, hat]⟩) hme hmem

private theorem brokenKEMB_of_matchesEventsKeygen {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
    {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hme : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hmem : CliEventKg.env .breakKEM ∈ evs) : DY.Libsignal.PQXDH.brokenKEMB (runSteps ss tr) = true :=
  brokenEvent_of_matchesEventsKeygen .breakKEM _ (fun t s _ ⟨hs, _⟩ => by
    subst hs; rw [next_breakKEM_kg]; unfold DY.Libsignal.TripleRatchet.anyEventOnTrace
    have hat := at?_append_self t (EvE .BrokenKEM)
    exact List.any_eq_true.mpr ⟨t.length, List.mem_range.mpr (lt_length_of_at?_some hat), by rw [DY.Trace.getEventAt_eq_1, hat]⟩) hme hmem

private theorem lastSent_append_net (tr : ExecTrace) (msg : DY.Bytes) :
    lastSent tr (tr.append (NetE msg)) = some msg := by
  unfold lastSent
  have hlen : (tr.append (NetE msg)).length = tr.length + 1 := by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h), hlen, Nat.add_sub_cancel]
  exact getMessageSentAt_of_at? (at?_append_self tr (NetE msg))

private theorem runs_receiveMessage {tr : ExecTrace} {i : Nat} {msg : DY.Bytes}
    (h : (tr.at? i : Option DY.Network.ExecEntryT) = some (NetE msg)) : Runs (DY.Network.receiveMessage i) tr msg tr :=
  ⟨by simp [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure, h],
   by simp [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure, h]⟩

private theorem step_invertKEM_ok_and_next {tr : ExecTrace} {pkIdx : Nat} {sk : DY.Bytes}
    (hbr : DY.Libsignal.PQXDH.brokenKEMB tr = true)
    (hpk : (tr.at? pkIdx : Option DY.Network.ExecEntryT) = some (NetE (DY.PQKem.kemPk sk))) :
    (Step.invertKEM pkIdx).ok tr = true ∧ (Step.invertKEM pkIdx).next tr = tr.append (NetE sk) := by
  have hsk : DY.PQKem.invertKemPublicKey (DY.PQKem.kemPk sk) = some sk := by simp [DY.PQKem.invertKemPublicKey, DY.PQKem.kemPk, DY.BytesView.view_pack]
  have hrun : Runs (DY.Libsignal.PQXDH.invertKEM pkIdx) tr tr.length (tr.append (NetE sk)) :=
    Runs.bind (⟨by simp [DY.Libsignal.TripleRatchet.guardTrace, Traceful.run_mk, hbr], by simp [DY.Libsignal.TripleRatchet.guardTrace, Traceful.run_mk, hbr]⟩ : Runs (DY.Libsignal.TripleRatchet.guardTrace DY.Libsignal.PQXDH.brokenKEMB) tr () tr)
      (Runs.bind (runs_receiveMessage hpk) (Runs.bind (⟨by simp [liftM, monadLift, MonadLift.monadLift, hsk, Traceful.run_mk], by simp [liftM, monadLift, MonadLift.monadLift, hsk, Traceful.run_mk]⟩ : Runs (liftM (DY.PQKem.invertKemPublicKey (DY.PQKem.kemPk sk))) tr sk tr) (Runs.sendMessage tr sk)))
  exact ⟨by unfold Step.ok Step.toInput; rw [stepIn_ok DY.Libsignal.PQXDH.invertKEM.reachability pkIdx tr]; change ((DY.Libsignal.PQXDH.invertKEM pkIdx).run tr).1.isSome = true; rw [hrun.1]; rfl,
         by unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.invertKEM.reachability pkIdx tr]; exact hrun.2⟩

private theorem step_invertDH_ok_and_next {tr : ExecTrace} {pkIdx : Nat} {sk : DY.Bytes}
    (hbr : DY.Libsignal.PQXDH.brokenDHB tr = true)
    (hpk : (tr.at? pkIdx : Option DY.Network.ExecEntryT) = some (NetE (DY.DiffieHellman.dhPk sk))) :
    (Step.invertDH pkIdx).ok tr = true ∧ (Step.invertDH pkIdx).next tr = tr.append (NetE sk) := by
  have hsk : DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk sk)) = some sk := by
    have hnorm : DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk sk) = DY.DiffieHellman.dhPk sk := by
      unfold DY.X25519.normalizeX25519Key; dsimp only [DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk]
      rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF]
    rw [hnorm]; simp only [DY.Libsignal.PQXDH.extractDhSecretKey, DY.DiffieHellman.dhPk, DY.BytesView.view_pack]
  have hrun : Runs (DY.Libsignal.PQXDH.invertDH pkIdx) tr tr.length (tr.append (NetE sk)) := by
    unfold DY.Libsignal.PQXDH.invertDH
    refine Runs.bind (⟨by simp [DY.Libsignal.TripleRatchet.guardTrace, Traceful.run_mk, hbr], by simp [DY.Libsignal.TripleRatchet.guardTrace, Traceful.run_mk, hbr]⟩ : Runs (DY.Libsignal.TripleRatchet.guardTrace DY.Libsignal.PQXDH.brokenDHB) tr () tr) (Runs.bind (runs_receiveMessage hpk) ?_)
    rw [hsk]; exact Runs.sendMessage tr sk
  exact ⟨by unfold Step.ok Step.toInput; rw [stepIn_ok DY.Libsignal.PQXDH.invertDH.reachability pkIdx tr]; change ((DY.Libsignal.PQXDH.invertDH pkIdx).run tr).1.isSome = true; rw [hrun.1]; rfl,
         by unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.invertDH.reachability pkIdx tr]; exact hrun.2⟩

theorem explainsKeygen_snoc_breakDH {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    (h : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) :
    ExplainsKeygen interp kemKeyGen ks kb S g (ss ++ [.breakDH]) vis (evs ++ [.env .breakDH]) ∧
      AppendsOnlyEnv (runTraceN ks ss) (runTraceN ks (ss ++ [.breakDH])) :=
  ⟨by simpa only [List.append_nil] using explainsKeygen_snoc_env (s := .breakDH) (ev := .breakDH) (v := []) h
        (stepIn_preCond_of DY.Libsignal.PQXDH.breakDH.reachability () _ trivial) trivial rfl (fun _ hx => nomatch hx) ⟨rfl, rfl⟩,
   by unfold runTraceN; rw [runSteps_append, runSteps, runSteps, next_breakDH_kg]
      exact appendsOnlyEnv_append_pqEv _ .BrokenDH (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)⟩

theorem explainsKeygen_snoc_breakKEM {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    (h : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) :
    ExplainsKeygen interp kemKeyGen ks kb S g (ss ++ [.breakKEM]) vis (evs ++ [.env .breakKEM]) ∧
      AppendsOnlyEnv (runTraceN ks ss) (runTraceN ks (ss ++ [.breakKEM])) :=
  ⟨by simpa only [List.append_nil] using explainsKeygen_snoc_env (s := .breakKEM) (ev := .breakKEM) (v := []) h
        (stepIn_preCond_of DY.Libsignal.PQXDH.breakKEM.reachability () _ trivial) trivial rfl (fun _ hx => nomatch hx) ⟨rfl, rfl⟩,
   by unfold runTraceN; rw [runSteps_append, runSteps, runSteps, next_breakKEM_kg]
      exact appendsOnlyEnv_append_pqEv _ .BrokenKEM (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)⟩

/-- Every guarded `invertDH pk sk` event (all setup and post-boot DH secrets for all `nA, nB`)
extends `ExplainsKeygen` while appending only `NetE` entries and zero new random terms. -/
theorem explainsKeygen_snoc_invertDH {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    {pk sk : HwBytes}
    (h : ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs)
    (hinv : InvertsGuardedKeygen interp kemKeyGen ks (evs ++ [.env (.invertDH pk sk)])) :
    ∃ ext v, (∀ x ∈ ext, x.cls ≠ .party) ∧ (∀ ts n, randTerm ts n ∉ v.terms) ∧
      AppendsOnlyEnv (runTraceN ks ss) (runTraceN ks (ss ++ ext)) ∧
      ExplainsKeygen interp kemKeyGen ks kb S g (ss ++ ext) (vis ++ [v]) (evs ++ [.env (.invertDH pk sk)]) := by
  obtain ⟨hbrMem, _, hpk_def⟩ := hinv evs [] (.invertDH pk sk) rfl
  let tr := runTraceN ks ss; let pkTerm : DY.Bytes := DY.DiffieHellman.dhPk (litOf sk)
  let s_net : Step := .network pkTerm; let tr₁ : ExecTrace := s_net.next tr
  let s_inv : Step := .invertDH tr.length; let v_inv : VisEntry := ⟨.leak, [litOf sk], .leakRecord, none⟩
  have htr₁ : tr₁ = tr.append (NetE pkTerm) := next_network_kg pkTerm tr
  have hnet_pre : s_net.PreCond tr := stepIn_preCond_of DY.Network.reachability pkTerm tr
    (DY.DiffieHellman.attacker_knows_dhPk (litOf sk) tr (DY.Literal.attacker_knows_literalToBytes _ tr))
  have hat_pk : (tr₁.at? tr.length : Option DY.Network.ExecEntryT) = some (NetE pkTerm) := by rw [htr₁]; exact at?_append_self tr (NetE pkTerm)
  obtain ⟨hok, hnext⟩ := step_invertDH_ok_and_next (pqEventB_mono (step_le_next s_net tr) (brokenDHB_of_matchesEventsKeygen h.2.2.2.2 hbrMem)) hat_pk
  have hmsg_pk : (tr₁.getMessageSentAt tr.length).map (gamma interp S g) = some pk := by
    rw [getMessageSentAt_of_at? hat_pk, Option.map_some, gamma_dhPk_kg, gamma_litOf_kg, hpk_def]
  have hem : EnvMatchesKeygen interp kemKeyGen ks S g (runSteps [s_net] tr) s_inv (.invertDH pk sk) [v_inv] :=
    ⟨tr.length, rfl, hok, hmsg_pk,
      (by unfold invertEntryKg; rw [show runSteps [s_net] tr = tr₁ from rfl, show s_inv.next tr₁ = tr₁.append (NetE (litOf sk)) from hnext, lastSent_append_net]; rfl),
      v_inv, rfl, rfl, litOf sk, rfl, Or.inl (gamma_litOf_kg interp S g sk).symm⟩
  refine ⟨[s_net] ++ [s_inv], v_inv,
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx <;> [exact DY.Libsignal.Composed.Refinement.StepClass.noConfusion; (rw [List.mem_singleton.mp hx]; exact DY.Libsignal.Composed.Refinement.StepClass.noConfusion)]),
    (fun ts n hm => by have hv := congrArg (fun b : DY.Bytes => b.view? DY.Random.Random) (List.mem_singleton.mp hm); unfold randTerm litOf at hv; rw [DY.BytesView.view_pack, DY.BytesView.view?_pack_eq_none DY.Random.Random] at hv; cases hv),
    (by change AppendsOnlyEnv tr (runSteps (ss ++ ([s_net] ++ [s_inv])) (setupTraceN ks)); rw [runSteps_append]; change AppendsOnlyEnv tr (s_inv.next tr₁); rw [hnext, next_network_kg]; exact (appendsOnlyEnv_append_net tr pkTerm).trans (appendsOnlyEnv_append_net _ (litOf sk))),
    h.1, h.2.1, ghostWFKeygen_append_nonRng h.2.2.1 (vis_ne_rng_send_leak _ _ _),
    modelRunWFN_append_noLoad h.2.2.2.1 ((stepsWF_append_iff [s_net] [s_inv] tr).mpr ⟨⟨hnet_pre, trivial, trivial⟩, stepIn_preCond_of DY.Libsignal.PQXDH.invertDH.reachability tr.length tr₁ trivial, trivial, trivial⟩)
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx <;> [rfl; (rw [List.mem_singleton.mp hx]; rfl)]),
    matchesEventsAtKeygen_snoc_env_pre (fun x hx => by rw [List.mem_singleton.mp hx]; rfl) h.2.2.2.2 hem⟩

private theorem ks_fresh_kem_bob_lr (ks : KeygenSetup) : ks.fresh 16 64 = keygenLrKyberSeed ks.coinsB := rfl
private theorem ks_fresh_kem_bob_ot (ks : KeygenSetup) {idx : Nat} (hidx : idx < ks.nB) :
    ks.fresh (26 + 10 * idx) 64 = keygenOtKyberSeed ks.coinsB idx := by
  unfold KeygenSetup.fresh; dsimp only
  repeat first | rw [ite_eq_right_iff.mpr fun h => by omega] | rw [ite_eq_left_iff.mpr fun h => by omega]
  congr 1; omega
private theorem ks_fresh_kem_alice_lr (ks : KeygenSetup) :
    ks.fresh (22 + 10 * ks.nB + 6) 64 = keygenLrKyberSeed ks.coinsA := by
  unfold KeygenSetup.fresh; dsimp only
  repeat first | rw [ite_eq_right_iff.mpr fun h => by omega] | rw [ite_eq_left_iff.mpr fun h => by omega]
private theorem ks_fresh_kem_alice_ot (ks : KeygenSetup) {idx : Nat} :
    ks.fresh (22 + 10 * ks.nB + 12 + 10 * idx + 4) 64 = keygenOtKyberSeed ks.coinsA idx := by
  unfold KeygenSetup.fresh; dsimp only
  repeat first | rw [ite_eq_right_iff.mpr fun h => by omega] | rw [ite_eq_left_iff.mpr fun h => by omega]
  congr 1; omega
private theorem ks_fresh_spk_alice (ks : KeygenSetup) :
    ks.fresh (22 + 10 * ks.nB) 32 = keygenSpkSec ks.coinsA := by
  unfold KeygenSetup.fresh; dsimp only
  repeat first | rw [ite_eq_right_iff.mpr fun h => by omega] | rw [ite_eq_left_iff.mpr fun h => by omega]
private theorem ks_fresh_opk_bob (ks : KeygenSetup) {idx : Nat} (hidx : idx < ks.nB) :
    ks.fresh (22 + 10 * idx) 32 = keygenOpkSec ks.coinsB idx := by
  unfold KeygenSetup.fresh; dsimp only
  repeat first | rw [ite_eq_right_iff.mpr fun h => by omega] | rw [ite_eq_left_iff.mpr fun h => by omega]
  congr 1; omega
private theorem ks_fresh_opk_alice (ks : KeygenSetup) {idx : Nat} :
    ks.fresh (22 + 10 * ks.nB + 12 + 10 * idx) 32 = keygenOpkSec ks.coinsA idx := by
  unfold KeygenSetup.fresh; dsimp only
  repeat first | rw [ite_eq_right_iff.mpr fun h => by omega] | rw [ite_eq_left_iff.mpr fun h => by omega]
  congr 1; omega

private theorem randTerm_ts_eq {ts₁ ts₂ sz₁ sz₂ : Nat} (h : randTerm ts₁ sz₁ = randTerm ts₂ sz₂) : ts₁ = ts₂ := by
  have hv := congrArg (fun b => b.view? DY.Random.Random) h
  unfold randTerm at hv; rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
  exact congrArg DY.Random.Random.timestamp (Option.some.inj hv)

private theorem finish_invertKEM_at {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    {pk sk seed : HwBytes} {netIdx ts : Nat}
    (h : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hbr : DY.Libsignal.PQXDH.brokenKEMB (runSteps ss (setupTraceN ks)) = true)
    (hrnd : (setupTraceN ks).at? ts = some (RndE 64))
    (hnet : (setupTraceN ks).at? netIdx = some (NetE (DY.PQKem.kemPk (randTerm ts 64))))
    (hfresh : ks.fresh ts 64 = seed) (hpk_def : pk = (kyber1024KeyPair seed).1)
    (hsk_def : sk = kyberKey (kyber1024KeyPair seed).2) :
    ∃ s v, s.cls ≠ .party ∧ (∀ ts' n', randTerm ts' n' ∈ v.terms → ts' < (runTraceN ks (ss ++ [s])).length) ∧
      AppendsOnlyEnv (runTraceN ks ss) (runTraceN ks (ss ++ [s])) ∧
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g (ss ++ [s]) (vis ++ [v]) (evs ++ [.env (.invertKEM pk sk)]) := by
  have hle : setupTraceN ks ≤ runTraceN ks ss := runSteps_le ss (setupTraceN ks)
  have hpk := at?_some_of_le hle hnet; obtain ⟨hok, hnext⟩ := step_invertKEM_ok_and_next hbr hpk
  have hγ : gamma interp (realOpaqueSem interp) g (randTerm ts 64) = seed := by
    rw [gamma_randTerm_pos _ _ _ ts 64 (by decide), ghost_sigma_of_setup_rnd h hrnd, hfresh]
  have happ : AppendsOnlyEnv (runTraceN ks ss) (runTraceN ks (ss ++ [.invertKEM netIdx])) := by
    unfold runTraceN; rw [runSteps_append, runSteps, runSteps, hnext]; exact appendsOnlyEnv_append_net _ _
  refine ⟨.invertKEM netIdx, ⟨.leak, [randTerm ts 64], .leakPq true, none⟩,
    DY.Libsignal.Composed.Refinement.StepClass.noConfusion,
    fun ts' n' hm => by rw [randTerm_ts_eq (List.mem_singleton.mp hm)]; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (lt_length_of_at?_some hrnd) (Trace.length_le _ _ hle)) (Trace.length_le _ _ happ.1),
    happ, explainsKeygen_snoc_env h (stepIn_preCond_of DY.Libsignal.PQXDH.invertKEM.reachability netIdx _ trivial) trivial rfl (vis_ne_rng_send_leak _ _ _)
      ⟨netIdx, rfl, hok, by rw [getMessageSentAt_of_at? hpk, Option.map_some, gamma_kemPk_kg, hγ, realOpaqueSem_kemPk_eq, hpk_def],
       by unfold invertEntryKg runTraceN; rw [hnext, lastSent_append_net]; rfl, _, rfl, rfl, randTerm ts 64, rfl, by rw [hγ, hsk_def]⟩⟩

/-- Every guarded `invertKEM pk sk` event across all `2 + ks.nA + ks.nB` Kyber keys extends
`ExplainsKeygen` for arbitrary `0 ≤ nA, nB ≤ 100`. -/
theorem explainsKeygen_snoc_invertKEM {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg} {pk sk : HwBytes}
    (hwf : KeygenSetupWF ks)
    (h : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hinv : InvertsGuardedKeygen interp kyber1024KeyPair ks (evs ++ [.env (.invertKEM pk sk)])) :
    ∃ s v, s.cls ≠ .party ∧ (∀ ts' n', randTerm ts' n' ∈ v.terms → ts' < (runTraceN ks (ss ++ [s])).length) ∧
      AppendsOnlyEnv (runTraceN ks ss) (runTraceN ks (ss ++ [s])) ∧
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g (ss ++ [s]) (vis ++ [v]) (evs ++ [.env (.invertKEM pk sk)]) := by
  obtain ⟨hbrMem, seed, hseedMem, hpk_def, hsk_def⟩ := hinv evs [] (.invertKEM pk sk) rfl
  have hbr := brokenKEMB_of_matchesEventsKeygen h.2.2.2.2 hbrMem; have hlay := setupTraceN_full_layout ks hwf
  unfold allKeygenKemSeeds partyKemSeeds at hseedMem
  rcases List.mem_append.mp hseedMem with hA | hB
  · rcases List.mem_cons.mp hA with rfl | hAot
    · exact finish_invertKEM_at h hbr hlay.rnd_lrA hlay.net_lrA (ks_fresh_kem_alice_lr ks) hpk_def hsk_def
    · obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.mp hAot; obtain ⟨_, _, _, hrnd, _, _, hnet⟩ := hlay.alice_pairs idx (List.mem_range.mp hidx_mem)
      exact finish_invertKEM_at h hbr hrnd hnet (ks_fresh_kem_alice_ot ks) hpk_def hsk_def
  · rcases List.mem_cons.mp hB with rfl | hBot
    · exact finish_invertKEM_at h hbr hlay.rnd_lrB hlay.net_lrB (ks_fresh_kem_bob_lr ks) hpk_def hsk_def
    · obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.mp hBot; have hidx := List.mem_range.mp hidx_mem
      obtain ⟨_, _, _, hrnd, _, _, hnet, _⟩ := hlay.bob_pairs idx hidx
      exact finish_invertKEM_at h hbr hrnd hnet (ks_fresh_kem_bob_ot ks hidx) hpk_def hsk_def

/-- Unified break/invert extension preserving `ExplainsKeygen`, `¬ ReadCollisionKeygen`,
and `AppendsOnlyEnv`. -/
theorem explainsKeygen_snoc_breakInvert {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg} {e : EnvEvent}
    (hwf : KeygenSetupWF ks) (hbi : e.IsBreakInvert)
    (h : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hnrc : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss evs)
    (hinv : InvertsGuardedKeygen interp kyber1024KeyPair ks (evs ++ [.env e])) :
    ∃ ss' vis', AppendsOnlyEnv (runTraceN ks ss) (runTraceN ks ss') ∧
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss' vis' (evs ++ [.env e]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss' (evs ++ [.env e]) := by
  cases e with
  | breakDH => obtain ⟨h', happ⟩ := explainsKeygen_snoc_breakDH h; exact ⟨ss ++ [.breakDH], vis, happ, h', not_readCollisionKeygen_snoc_env_ext hnrc (fun x hx => by rw [List.mem_singleton.mp hx]; decide)⟩
  | breakKEM => obtain ⟨h', happ⟩ := explainsKeygen_snoc_breakKEM h; exact ⟨ss ++ [.breakKEM], vis, happ, h', not_readCollisionKeygen_snoc_env_ext hnrc (fun x hx => by rw [List.mem_singleton.mp hx]; decide)⟩
  | invertDH _ _ => obtain ⟨ext, v, hnp, _, happ, h'⟩ := explainsKeygen_snoc_invertDH h hinv; exact ⟨ss ++ ext, vis ++ [v], happ, h', not_readCollisionKeygen_snoc_env_ext hnrc hnp⟩
  | invertKEM _ _ => obtain ⟨s, v, hnp, _, happ, h'⟩ := explainsKeygen_snoc_invertKEM hwf h hinv; exact ⟨ss ++ [s], vis ++ [v], happ, h', not_readCollisionKeygen_snoc_env_ext hnrc (fun x hx => by rw [List.mem_singleton.mp hx]; exact hnp)⟩
  | leak _ _ | registerCorrupt _ _ => exact hbi.elim

/-! ## 6. Universal Pre-Key & Session-Record Leak Extensions (`LeaksFromKeygen`, `0 ≤ nA, nB ≤ 100`) -/

private theorem exposures_append_pqEv_net (tr : ExecTrace) (ev : PQXDHEvent) (sk : DY.Bytes) :
    let tr' := (tr.append (EvE ev)).append (NetE sk)
    exposures tr tr' = (match ev with
      | .CompromisedIK .. | .CompromisedSPK .. | .CompromisedOPK .. => [⟨.leak, [sk], .leakPq false, some tr.length⟩]
      | .CompromisedPQSPK .. => [⟨.leak, [sk], .leakPq true, some tr.length⟩]
      | _ => []) := by
  intro tr'
  have hlen1 : (tr.append (EvE ev)).length = tr.length + 1 := by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have h0_pq : (tr'.at? tr.length : Option PqEvE) = some (EvE ev) := at?_append_of_some (NetE sk) (at?_append_self tr (EvE ev))
  have h0_tr : (tr'.at? tr.length : Option TrEvE) = none := by rw [at?_append_of_lt _ (NetE sk) (by omega)]; exact at?_append_eq_of_proj tr (EvE ev) rfl none rfl
  have h1_net : (tr'.at? (tr.length + 1) : Option DY.Network.ExecEntryT) = some (NetE sk) := at?_append_eq _ (NetE sk) hlen1.symm
  have h1_pq : (tr'.at? (tr.length + 1) : Option PqEvE) = none := at?_append_eq_of_proj _ (NetE sk) hlen1.symm none rfl
  have h1_tr : (tr'.at? (tr.length + 1) : Option TrEvE) = none := at?_append_eq_of_proj _ (NetE sk) hlen1.symm none rfl
  unfold exposures; rw [Symbolic.Swarm.CREF.TR.newIndices_append_pair]
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt, trExposureAt, DY.Trace.getEventAt_eq_1,
    h0_pq, h0_tr, h1_pq, h1_tr, getMessageSentAt_of_at? h1_net]
  cases ev <;> simp

private theorem stepView_compromise_of_next {s : Step} {tr : ExecTrace} {ev : PQXDHEvent} {sk : DY.Bytes}
    (hnext : s.next tr = (tr.append (EvE ev)).append (NetE sk))
    (hs_view : stepView s tr false = exposures tr (s.next tr)) :
    stepView s tr false = (match ev with
      | .CompromisedIK .. | .CompromisedSPK .. | .CompromisedOPK .. => [⟨.leak, [sk], .leakPq false, some tr.length⟩]
      | .CompromisedPQSPK .. => [⟨.leak, [sk], .leakPq true, some tr.length⟩]
      | _ => []) := by
  cases ev <;> (dsimp only; rw [hs_view, hnext]; exact exposures_append_pqEv_net tr _ sk)

private theorem next_compromiseIK_of_at? {tr : ExecTrace} {p : Participant} {idx : Nat} {sk : DY.Bytes}
    (hst : tr.at? idx = some (StE p { kind := .identity, sk })) :
    (Step.compromiseIK p idx).next tr = (tr.append (EvE (.CompromisedIK p (DY.DiffieHellman.dhPk sk)))).append (NetE sk) := by
  unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.compromiseIK.reachability (p, idx) tr]
  exact (Runs.bind (Runs.getKey hst) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _))).2

private theorem next_compromiseSPK_of_at? {tr : ExecTrace} {b : Participant} {idx : Nat} {sk : DY.Bytes}
    (hst : tr.at? idx = some (StE b { kind := .signedPrekey, sk })) :
    (Step.compromiseSPK b idx).next tr = (tr.append (EvE (.CompromisedSPK b (DY.DiffieHellman.dhPk sk)))).append (NetE sk) := by
  unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.compromiseSPK.reachability (b, idx) tr]
  exact (Runs.bind (Runs.getKey hst) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _))).2

private theorem next_compromisePQSPK_of_at? {tr : ExecTrace} {b : Participant} {idx : Nat} {sk : DY.Bytes}
    (hst : tr.at? idx = some (StE b { kind := .pqPrekey, sk })) :
    (Step.compromisePQSPK b idx).next tr = (tr.append (EvE (.CompromisedPQSPK b (DY.PQKem.kemPk sk)))).append (NetE sk) := by
  unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.compromisePQSPK.reachability (b, idx) tr]
  exact (Runs.bind (Runs.getKey hst) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _))).2

private theorem next_compromiseOPK_of_at? {tr : ExecTrace} {b : Participant} {idx : Nat} {sk : DY.Bytes}
    (hst : tr.at? idx = some (StE b { kind := .oneTimePrekey, sk }))
    (hunused : opkUsedB tr b (DY.DiffieHellman.dhPk sk) = false) :
    (Step.compromiseOPK b idx).next tr = (tr.append (EvE (.CompromisedOPK b (DY.DiffieHellman.dhPk sk)))).append (NetE sk) := by
  unfold Step.next Step.toInput; rw [stepIn_next DY.Libsignal.PQXDH.compromiseOPK.reachability (b, idx) tr]
  exact (Runs.bind (Runs.getKey hst) (Runs.bind (⟨by simp [DY.Libsignal.TripleRatchet.guardTrace, Traceful.run_mk, hunused], by simp [DY.Libsignal.TripleRatchet.guardTrace, Traceful.run_mk, hunused]⟩ : Runs (DY.Libsignal.TripleRatchet.guardTrace (fun tr => !opkUsedB tr b (DY.DiffieHellman.dhPk sk))) tr () tr) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _)))).2

private theorem samePath_dir_nat_session_bob {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    (d : String) (hd1 : '/' ∉ d.toList) (hd2 : d.isEmpty = false) (hd3 : (d != ".") = true)
    (hne : d ≠ "sessions") (n : Nat) :
    samePath (d ++ "/" ++ toString n) (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) = false := by
  unfold samePath sessionPathOfPair; rw [show peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob = ks.aliceAddr by simp [peerOfPair, hwf.1.symm]]
  rw [show Arm64.normalizePath (d ++ "/" ++ toString n) = [d, toString n] by simpa using normalizePath_dir_nat_suf (d := d) (suf := "") n hd1 hd2 hd3 (by decide), normalizePath_sessionFile_of_valid hwf.2.1.1]
  exact beq_false_of_ne fun h => hne (List.cons.inj h).1

/-- Bob's OPK slot `k` is populated in `stX` iff its directory file in `dX` is non-empty. -/
theorem bob_opk_present_iff_nonempty {interp : ExternInterpretation} {ks : KeygenSetup}
    {accepted : List HwBytes} {bo : Bool} {stX : PqParty} {dX : DirectorySnapshot} {k : Nat}
    (hwf : KeygenSetupWF ks) (hkn : k < ks.nB)
    (hX : PqBobInvFor interp realPEParams ks accepted bo stX dX) :
    (∃ sk, stX.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), some sk)) ↔
      ((dX (oneTimePreKeyFile (BitVec.ofNat 32 (k + 1)))).getD []).isEmpty = false := by
  have haux : ∀ dY, PartyInvFor interp realPEParams ks accepted ks.bob stX dY →
      ((∃ sk, stX.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), some sk)) ↔ ((dY (oneTimePreKeyFile (BitVec.ofNat 32 (k + 1)))).getD []).isEmpty = false) := fun dY hY => by
    have hpeer := validCliAddress_of_peerOfPair hwf ks.bob
    obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvFor_keys_nodup hwf hY
    have hnd := encodeDirForAddrs_norm_nodup realPEParams (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) hpeer stX hsig hot hkot hklr
    have hreg := regularFileList_encodeDirForAddrs_for realPEParams (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) hpeer stX
    have hoh : (Arm64.normalizePath (oneTimePreKeyFile (BitVec.ofNat 32 (k + 1)))).head? = some "one-time-pre-keys" := by
      simpa [oneTimePreKeyFile] using head_norm_dir_nat_suf "one-time-pre-keys" "" (BitVec.ofNat 32 (k + 1)).toNat (by decide) (by decide) (by decide) (by decide)
    have hdeq := hY.dir_read_equiv.1 _ (isPublicPath_false_of_head_ne hoh (by decide)) (not_isBaseKeysPath_of_head_ne hoh (by decide))
    have hot_e := hY.oneTime_entries; simp only [coinsOfParty, hwf.1.symm, ↓reduceIte] at hot_e
    rcases hot_e k hkn with hs | hn
    · have hval := filesOf_eq_some_of_mem_nodup hreg hnd (by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inr ⟨_, List.mem_of_getElem? hs, rfl⟩))) rfl
      rw [hdeq, hval]; exact ⟨fun _ => by simp [Symbolic.Swarm.CREF.Cli.oneTimeRecordBytes_ne_nil], fun _ => ⟨_, hs⟩⟩
    · have hval := filesOf_eq_some_of_mem_nodup hreg hnd (by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inr ⟨_, List.mem_of_getElem? hn, rfl⟩))) rfl
      rw [hdeq, hval]; exact ⟨fun ⟨_, hsk⟩ => (by rw [hn] at hsk; cases hsk), fun hne => by simp at hne⟩
  unfold PqBobInvFor at hX; split at hX
  · obtain ⟨d₀, hX₀, hsame⟩ := hX; rw [hsame _ (show samePath (oneTimePreKeyFile _) _ = false from samePath_dir_nat_session_bob hwf "one-time-pre-keys" (by decide) (by decide) (by decide) (by decide) _)]; exact haux d₀ hX₀
  · exact haux dX hX

/-- Bob's OT-Kyber slot `k` is populated in `stX` iff its directory file in `dX` is non-empty. -/
theorem bob_ot_kyber_present_iff_nonempty {interp : ExternInterpretation} {ks : KeygenSetup}
    {accepted : List HwBytes} {bo : Bool} {stX : PqParty} {dX : DirectorySnapshot} {k : Nat}
    (hwf : KeygenSetupWF ks) (hkn : k < ks.nB)
    (hX : PqBobInvFor interp realPEParams ks accepted bo stX dX) :
    (∃ ky, stX.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), some ky)) ↔
      ((dX (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).getD []).isEmpty = false := by
  have haux : ∀ dY, PartyInvFor interp realPEParams ks accepted ks.bob stX dY →
      ((∃ ky, stX.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), some ky)) ↔ ((dY (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).getD []).isEmpty = false) := fun dY hY => by
    have hpeer := validCliAddress_of_peerOfPair hwf ks.bob
    obtain ⟨hsig, hot, hkot, hklr⟩ := partyInvFor_keys_nodup hwf hY
    have hnd := encodeDirForAddrs_norm_nodup realPEParams (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) hpeer stX hsig hot hkot hklr
    have hreg := regularFileList_encodeDirForAddrs_for realPEParams (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) hpeer stX
    have hkh : (Arm64.normalizePath (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2)))).head? = some "one-time-kyber-pre-keys" := by
      simpa [oneTimeKyberPreKeyFile] using head_norm_dir_nat_suf "one-time-kyber-pre-keys" "" (BitVec.ofNat 32 (k + 2)).toNat (by decide) (by decide) (by decide) (by decide)
    have hdeq := hY.dir_read_equiv.1 _ (isPublicPath_false_of_head_ne hkh (by decide)) (not_isBaseKeysPath_of_head_ne hkh (by decide))
    have hkot_e := hY.kyberOneTime_entries; simp only [coinsOfParty, hwf.1.symm, ↓reduceIte] at hkot_e
    rcases hkot_e k hkn with hks | hknone
    · have hval := filesOf_eq_some_of_mem_nodup hreg hnd (by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨_, List.mem_of_getElem? hks, rfl⟩)) rfl
      rw [hdeq, hval]; exact ⟨fun _ => by simp [Symbolic.Proofs.Keygen.PqPartyInvN.kyberRecordBytes_ne_nil], fun _ => ⟨_, hks⟩⟩
    · have hval := filesOf_eq_some_of_mem_nodup hreg hnd (by unfold encodeDirForAddrs; simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨_, List.mem_of_getElem? hknone, rfl⟩)) rfl
      rw [hdeq, hval]; exact ⟨fun ⟨_, hky⟩ => (by rw [hknone] at hky; cases hky), fun hne => by simp at hne⟩
  unfold PqBobInvFor at hX; split at hX
  · obtain ⟨d₀, hX₀, hsame⟩ := hX; rw [hsame _ (show samePath (oneTimeKyberPreKeyFile _) _ = false from samePath_dir_nat_session_bob hwf "one-time-kyber-pre-keys" (by decide) (by decide) (by decide) (by decide) _)]; exact haux d₀ hX₀
  · exact haux dX hX

private theorem finish_pq_compromise_step {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    {p : Participant} {k : HwBytes} {ts sz : Nat} {isPq : Bool} {ev : PQXDHEvent} (s : Step)
    (h : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hcls : s.cls = .env) (hleak : DY.Libsignal.Composed.Refinement.Keygen.IsLeakKg s)
    (hparty : ∀ q, s.party? = some q → q = p) (hpre : s.PreCond (runTraceN ks ss))
    (hlok : s.LocalOk (runTraceN ks ss)) (hnload : s.stateLoad? = none)
    (hrnd : (setupTraceN ks).at? ts = some (RndE sz))
    (hnext : s.next (runTraceN ks ss) = ((runTraceN ks ss).append (EvE ev)).append (NetE (randTerm ts sz)))
    (hev_ok : (∀ b a ikB ikA spk pqpk opk ek ct keys, ev ≠ .BobDone b a ikB ikA spk pqpk opk ek ct keys) ∧
      (∀ b opk, ev ≠ .OPKUsed b opk) ∧ (∀ a b ikA ikB spk pqpk opk ek ct keys, ev ≠ .AliceDone a b ikA ikB spk pqpk opk ek ct keys))
    (hview : stepView s (runTraceN ks ss) false = [⟨.leak, [randTerm ts sz], .leakPq isPq, some (runTraceN ks ss).length⟩])
    (hmatch : if isPq then k = kyberKey (kyber1024KeyPair (gamma interp (realOpaqueSem interp) g (randTerm ts sz))).2
      else k = gamma interp (realOpaqueSem interp) g (randTerm ts sz) ∨
        k = DY.Libsignal.Composed.Refinement.clamp (gamma interp (realOpaqueSem interp) g (randTerm ts sz))) :
    ∃ s' v, s'.cls ≠ .party ∧ VisStampsLtKg (runTraceN ks (ss ++ [s'])) [v] ∧
      AppendsOnlyEnv (runTraceN ks ss) (runTraceN ks (ss ++ [s'])) ∧
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g (ss ++ [s']) (vis ++ [v]) (evs ++ [.env (.leak p k)]) := by
  have happ : AppendsOnlyEnv (runTraceN ks ss) (runTraceN ks (ss ++ [s])) := by
    rw [show runTraceN ks (ss ++ [s]) = s.next (runTraceN ks ss) by unfold runTraceN; rw [runSteps_append, runSteps, runSteps], hnext]
    exact (appendsOnlyEnv_append_pqEv _ ev hev_ok.1 hev_ok.2.1 hev_ok.2.2).trans (appendsOnlyEnv_append_net _ _)
  have hts_lt : ts < (runTraceN ks (ss ++ [s])).length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (lt_length_of_at?_some hrnd) (Trace.length_le _ _ (runSteps_le ss (setupTraceN ks)))) (Trace.length_le _ _ happ.1)
  refine ⟨s, ⟨.leak, [randTerm ts sz], .leakPq isPq, some (runTraceN ks ss).length⟩, (by rw [hcls]; decide),
    (fun ve hve ts' n' hm => by rw [List.mem_singleton.mp hve] at hm; rw [randTerm_ts_eq (List.mem_singleton.mp hm)]; exact hts_lt),
    happ, explainsKeygen_snoc_env h hpre hlok hnload (vis_ne_rng_send_leak _ _ _) ⟨hcls, hleak, hparty, hview.symm, _, rfl, rfl, ?_⟩⟩
  cases isPq <;> exact ⟨randTerm ts sz, rfl, hmatch⟩

/-- Every `PartyPreKeyInDir` setup-key leak across all `0 ≤ nA, nB ≤ 100` (Alice & Bob IK, SPK,
LR-Kyber, OPKs, and OT-Kybers) extends `ExplainsKeygen`. -/
theorem explainsKeygen_snoc_prekey_leak {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    {t : CliTurnKg} {accepted : List HwBytes} {p : Participant} {k : HwBytes}
    (hwf : KeygenSetupWF ks) (hdir : PqDirInvFor interp realPEParams ks t accepted)
    (h : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hpk_track : PreKeyTrackKg interp ks (realOpaqueSem interp) g (runTraceN ks ss) t accepted)
    (hpre : (p = ks.alice ∧ PartyPreKeyInDir kyber1024KeyPair ks.coinsA ks.nA (t.dirs ks.alice) k) ∨
      (p = ks.bob ∧ PartyPreKeyInDir kyber1024KeyPair ks.coinsB ks.nB (t.dirs ks.bob) k)) :
    ∃ s v, s.cls ≠ .party ∧ VisStampsLtKg (runTraceN ks (ss ++ [s])) [v] ∧
      AppendsOnlyEnv (runTraceN ks ss) (runTraceN ks (ss ++ [s])) ∧
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g (ss ++ [s]) (vis ++ [v]) (evs ++ [.env (.leak p k)]) := by
  have hle : setupTraceN ks ≤ runTraceN ks ss := runSteps_le ss (setupTraceN ks)
  have hlay := setupTraceN_full_layout ks hwf
  have hγ_of : ∀ {ts sz : Nat} {val : HwBytes}, sz ≠ 0 → (setupTraceN ks).at? ts = some (RndE sz) → ks.fresh ts sz = val →
      gamma interp (realOpaqueSem interp) g (randTerm ts sz) = val := fun {ts sz _} hsz hrnd hfr => by
    rw [gamma_randTerm_pos _ _ _ ts sz hsz, ghost_sigma_of_setup_rnd h hrnd, hfr]
  rcases hpre with ⟨rfl, hpreA⟩ | ⟨rfl, hpreB⟩
  · rcases hpreA with rfl | rfl | rfl | ⟨idx, hidx, _, rfl⟩ | ⟨idx, hidx, _, rfl⟩
    · have hnext := next_compromiseIK_of_at? (at?_some_of_le hle hlay.st_ikA)
      exact finish_pq_compromise_step (.compromiseIK ks.alice 4) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
        (stepIn_preCond_of DY.Libsignal.PQXDH.compromiseIK.reachability _ _ trivial) trivial rfl hlay.rnd_ikA hnext
        ⟨(fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc)⟩
        (stepView_compromise_of_next hnext (by simp [stepView])) (Or.inl (hγ_of (by decide) hlay.rnd_ikA rfl).symm)
    · have hnext := next_compromiseSPK_of_at? (at?_some_of_le hle hlay.st_spkA)
      exact finish_pq_compromise_step (.compromiseSPK ks.alice (22 + 10 * ks.nB + 3)) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
        (stepIn_preCond_of DY.Libsignal.PQXDH.compromiseSPK.reachability _ _ trivial) trivial rfl hlay.rnd_spkA hnext
        ⟨(fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc)⟩
        (stepView_compromise_of_next hnext (by simp [stepView])) (Or.inl (hγ_of (by decide) hlay.rnd_spkA (ks_fresh_spk_alice ks)).symm)
    · have hnext := next_compromisePQSPK_of_at? (at?_some_of_le hle hlay.st_lrA)
      exact finish_pq_compromise_step (.compromisePQSPK ks.alice (22 + 10 * ks.nB + 9)) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
        (stepIn_preCond_of DY.Libsignal.PQXDH.compromisePQSPK.reachability _ _ trivial) trivial rfl hlay.rnd_lrA hnext
        ⟨(fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc)⟩
        (stepView_compromise_of_next hnext (by simp [stepView])) (by simp [hγ_of (by decide) hlay.rnd_lrA (ks_fresh_kem_alice_lr ks)])
    · obtain ⟨hrnd, hst, _⟩ := hlay.alice_pairs idx hidx
      have hnext := next_compromiseOPK_of_at? (at?_some_of_le hle hst) (hpk_track.alice_opk_unused _)
      exact finish_pq_compromise_step (.compromiseOPK ks.alice (22 + 10 * ks.nB + 12 + 10 * idx + 2)) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
        (stepIn_preCond_of DY.Libsignal.PQXDH.compromiseOPK.reachability _ _ trivial) trivial rfl hrnd hnext
        ⟨(fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc)⟩
        (stepView_compromise_of_next hnext (by simp [stepView])) (Or.inl (hγ_of (by decide) hrnd (ks_fresh_opk_alice ks)).symm)
    · obtain ⟨_, _, _, hrnd, _, hst, _⟩ := hlay.alice_pairs idx hidx
      have hnext := next_compromisePQSPK_of_at? (at?_some_of_le hle hst)
      exact finish_pq_compromise_step (.compromisePQSPK ks.alice (22 + 10 * ks.nB + 12 + 10 * idx + 7)) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
        (stepIn_preCond_of DY.Libsignal.PQXDH.compromisePQSPK.reachability _ _ trivial) trivial rfl hrnd hnext
        ⟨(fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc)⟩
        (stepView_compromise_of_next hnext (by simp [stepView])) (by simp [hγ_of (by decide) hrnd (ks_fresh_kem_alice_ot ks)])
  · rcases hpreB with rfl | rfl | rfl | ⟨idx, hidx, hne, rfl⟩ | ⟨idx, hidx, _, rfl⟩
    · have hnext := next_compromiseIK_of_at? (at?_some_of_le hle hlay.st_ikB)
      exact finish_pq_compromise_step (.compromiseIK ks.bob 9) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
        (stepIn_preCond_of DY.Libsignal.PQXDH.compromiseIK.reachability _ _ trivial) trivial rfl hlay.rnd_ikB hnext
        ⟨(fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc)⟩
        (stepView_compromise_of_next hnext (by simp [stepView])) (Or.inl (hγ_of (by decide) hlay.rnd_ikB rfl).symm)
    · have hnext := next_compromiseSPK_of_at? (at?_some_of_le hle hlay.st_spkB)
      exact finish_pq_compromise_step (.compromiseSPK ks.bob 13) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
        (stepIn_preCond_of DY.Libsignal.PQXDH.compromiseSPK.reachability _ _ trivial) trivial rfl hlay.rnd_spkB hnext
        ⟨(fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc)⟩
        (stepView_compromise_of_next hnext (by simp [stepView])) (Or.inl (hγ_of (by decide) hlay.rnd_spkB rfl).symm)
    · have hnext := next_compromisePQSPK_of_at? (at?_some_of_le hle hlay.st_lrB)
      exact finish_pq_compromise_step (.compromisePQSPK ks.bob 19) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
        (stepIn_preCond_of DY.Libsignal.PQXDH.compromisePQSPK.reachability _ _ trivial) trivial rfl hlay.rnd_lrB hnext
        ⟨(fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc)⟩
        (stepView_compromise_of_next hnext (by simp [stepView])) (by simp [hγ_of (by decide) hlay.rnd_lrB (ks_fresh_kem_bob_lr ks)])
    · obtain ⟨stB, hB⟩ := hdir.2.1; obtain ⟨hrnd, hst, _⟩ := hlay.bob_pairs idx hidx
      have hnext := next_compromiseOPK_of_at? (at?_some_of_le hle hst)
        (hpk_track.bob_opk_unused_of_present stB hB idx hidx ((bob_opk_present_iff_nonempty hwf hidx hB).mpr hne))
      exact finish_pq_compromise_step (.compromiseOPK ks.bob (24 + 10 * idx)) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
        (stepIn_preCond_of DY.Libsignal.PQXDH.compromiseOPK.reachability _ _ trivial) trivial rfl hrnd hnext
        ⟨(fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc)⟩
        (stepView_compromise_of_next hnext (by simp [stepView])) (Or.inl (hγ_of (by decide) hrnd (ks_fresh_opk_bob ks hidx)).symm)
    · obtain ⟨_, _, _, hrnd, _, hst, _⟩ := hlay.bob_pairs idx hidx
      have hnext := next_compromisePQSPK_of_at? (at?_some_of_le hle hst)
      exact finish_pq_compromise_step (.compromisePQSPK ks.bob (29 + 10 * idx)) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
        (stepIn_preCond_of DY.Libsignal.PQXDH.compromisePQSPK.reachability _ _ trivial) trivial rfl hrnd hnext
        ⟨(fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc), (fun _ _ _ _ _ _ _ _ _ _ hc => nomatch hc)⟩
        (stepView_compromise_of_next hnext (by simp [stepView])) (by simp [hγ_of (by decide) hrnd (ks_fresh_kem_bob_ot ks hidx)])

private theorem find?_eq_some_of_mem_nodup_kg {α β : Type} (f : α → β) :
    ∀ {l : List α} {a : α} (p : α → Bool), (l.map f).Nodup → a ∈ l → p a = true → (∀ x, p x = true → f x = f a) → l.find? p = some a
  | [], _, _, _, hmem, _, _ => nomatch hmem
  | x :: xs, a, p, hnd, hmem, hpa, hpf => by
    have hnd' := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [List.find?, hpa]
    · cases hpx : p x with
      | true => exact False.elim (hnd'.1 (hpf x hpx ▸ List.mem_map_of_mem hmem'))
      | false => simp only [List.find?, hpx]; exact find?_eq_some_of_mem_nodup_kg f p hnd'.2 hmem' hpa hpf

private theorem finish_record_leak_step {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    {p : Participant} {k : HwBytes} (s : Step) {u : DY.Bytes}
    (h : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hcls : s.cls = .env) (hleak : DY.Libsignal.Composed.Refinement.Keygen.IsLeakKg s)
    (hpty : ∀ q, s.party? = some q → q = p) (hpre : s.PreCond (runTraceN ks ss))
    (hlok : s.LocalOk (runTraceN ks ss)) (hnoload : s.stateLoad? = none)
    (hsv : stepView s (runTraceN ks ss) false = [⟨.leak, [u], .leakRecord, some (runTraceN ks ss).length⟩])
    (hmatch : k = gamma interp (realOpaqueSem interp) g u ∨ k = DY.Libsignal.Composed.Refinement.clamp (gamma interp (realOpaqueSem interp) g u)) :
    ∃ s' v, s'.cls ≠ .party ∧ ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g (ss ++ [s']) (vis ++ [v]) (evs ++ [.env (.leak p k)]) :=
  ⟨s, ⟨.leak, [u], .leakRecord, some (runTraceN ks ss).length⟩, by rw [hcls]; decide,
   explainsKeygen_snoc_env h hpre hlok hnoload (vis_ne_rng_send_leak [u] .leakRecord (some (runTraceN ks ss).length))
     ⟨hcls, hleak, hpty, hsv.symm, _, rfl, rfl, u, rfl, hmatch⟩⟩

/-- Every active session-record secret leak (`KeyInRecord rec_env k`, whether steady-state,
Alice pending, or quarantined `previous ≠ []`) extends `ExplainsKeygen` via
`exposeKey` / `exposeSpqr` / `exposeSkipped`. -/
theorem explainsKeygen_snoc_record_leak {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    {t : CliTurnKg} {p : Participant} {rec_env : RecordRec} {k : HwBytes}
    (h : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hrecInv : TrRecordStateInvKg interp ks (realOpaqueSem interp) g (runTraceN ks ss) t)
    (hp : t.records ks p = some (recordBytes rec_env)) (hk_rec : KeyInRecord rec_env k) :
    ∃ s v, s.cls ≠ .party ∧ ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g (ss ++ [s]) (vis ++ [v]) (evs ++ [.env (.leak p k)]) := by
  obtain ⟨_, rec, st, stateIdx, hrec_eq, hget, hcurr, hsr, hkeys, _, hnd⟩ := hrecInv p (recordBytes rec_env) hp
  have hkey : KeyInRecord rec k := hrec_eq.elim (fun heq => keyInRecord_of_recordBytes_eq heq hk_rec)
    (fun ⟨_, heq, hrec⟩ => by rw [hrec]; simpa [KeyInRecord] using keyInRecord_of_recordBytes_eq heq hk_rec)
  have hrk_eq : rec.current.rootKey = gamma interp (realOpaqueSem interp) g st.rk := by simpa [eraseSkipped, eraseUnmodelled, sessionOf] using congrArg SessionRec.rootKey hsr.2
  have hsc_eq : rec.current.senderChain = (sessionOf interp (gamma interp (realOpaqueSem interp) g) st).senderChain := by simpa [eraseSkipped, eraseUnmodelled] using congrArg SessionRec.senderChain hsr.2
  have hrc_eq : rec.current.receiverChains.map (fun c => { c with messageKeys := [] }) = (sessionOf interp (gamma interp (realOpaqueSem interp) g) st).receiverChains := by simpa [eraseSkipped, eraseUnmodelled] using congrArg SessionRec.receiverChains hsr.2
  have hpq_eq : rec.current.pqRatchetState = gamma interp (realOpaqueSem interp) g st.spqr := by simpa [eraseSkipped, eraseUnmodelled, sessionOf] using congrArg SessionRec.pqRatchetState hsr.2
  have hsv_ek : ∀ kc, stepView (.exposeKey p stateIdx kc) (runTraceN ks ss) false = DY.Libsignal.Composed.Refinement.Move.vis (.exposeKey p stateIdx kc) (runTraceN ks ss) := fun kc => by
    unfold stepView DY.Libsignal.Composed.Refinement.Move.vis; simp only [List.filter_nil, ite_self, List.nil_append]; rw [exposeKey_next_eq]; rfl
  rcases hkey with rfl | ⟨sc, hsc, rfl | ⟨ck, hck, rfl⟩⟩ | ⟨rc, hrc, ⟨hne, _⟩ | ⟨ck, hck, rfl⟩ | ⟨mk, hmk, rfl⟩⟩ | rfl
  · exact finish_record_leak_step (.exposeKey p stateIdx .rk) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
      (stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeKey.reachability (p, stateIdx, .rk) _ trivial) hcurr rfl
      ((hsv_ek .rk).trans (visOf_exposeKey_rk hget)) (Or.inl hrk_eq)
  · rw [hsc_eq] at hsc; injection hsc with hsc'; subst hsc'
    exact finish_record_leak_step (.exposeKey p stateIdx .dhs) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
      (stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeKey.reachability (p, stateIdx, .dhs) _ trivial) hcurr rfl
      ((hsv_ek .dhs).trans (visOf_exposeKey_dhs hget)) (Or.inr rfl)
  · rw [hsc_eq] at hsc; injection hsc with hsc'; subst hsc'; injection hck with hck'; subst hck'
    exact finish_record_leak_step (.exposeKey p stateIdx .cks) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
      (stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeKey.reachability (p, stateIdx, .cks) _ trivial) hcurr rfl
      ((hsv_ek .cks).trans (visOf_exposeKey_cks hget)) (Or.inl rfl)
  · have hm : { rc with messageKeys := [] } ∈ (sessionOf interp (gamma interp (realOpaqueSem interp) g) st).receiverChains := hrc_eq ▸ List.mem_map.mpr ⟨rc, hrc, rfl⟩
    obtain ⟨_, _, hc₀⟩ := List.mem_map.mp hm; exact absurd (congrArg ChainRec.senderRatchetKeyPrivate hc₀).symm hne
  · have hm : { rc with messageKeys := [] } ∈ (sessionOf interp (gamma interp (realOpaqueSem interp) g) st).receiverChains := hrc_eq ▸ List.mem_map.mpr ⟨rc, hrc, rfl⟩
    obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := List.mem_map.mp hm
    have hck_eq : rc.chainKey = some (c₀.index.toBitVec, gamma interp (realOpaqueSem interp) g c₀.chainKey) := (congrArg ChainRec.chainKey hc₀_eq).symm
    rw [hck_eq] at hck; injection hck with hck'; subst hck'
    have hnd_recv : (st.recv.map fun c => serializedKey (gamma interp (realOpaqueSem interp) g c.ratchetKey)).Nodup := by
      have h1 := congrArg (List.map ChainRec.senderRatchetKey) hrc_eq.symm
      rw [List.map_map] at h1; dsimp only [sessionOf] at h1; rw [List.map_map] at h1; exact h1 ▸ hnd.1
    have hfind := find?_eq_some_of_mem_nodup_kg (fun c => serializedKey (gamma interp (realOpaqueSem interp) g c.ratchetKey))
      (·.ratchetKey == c₀.ratchetKey) hnd_recv hc₀_mem (beq_self_eq_true _) (fun _ hy => by rw [beq_iff_eq.mp hy])
    exact finish_record_leak_step (.exposeKey p stateIdx (.ckr c₀.ratchetKey)) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
      (stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeKey.reachability (p, stateIdx, .ckr c₀.ratchetKey) _ trivial) hcurr rfl
      ((hsv_ek (.ckr c₀.ratchetKey)).trans (visOf_exposeKey_ckr hget hfind)) (Or.inl rfl)
  · obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, _, hru, hgam, _, hfind_pk⟩ := hkeys rc hrc mk hmk
    rw [DY.Trace.EventLoggedAt_eq_1] at hlog
    have hat_st : ((runTraceN ks ss).at? stateIdx : Option TrStE) = some ⟨⟨p, st⟩⟩ := by
      have hg := hget; rw [getLocalState_fst] at hg
      rcases hat : ((runTraceN ks ss).at? stateIdx : Option TrStE) with _ | ⟨⟨q, st'⟩⟩
      · simp [hat] at hg
      · simp only [hat] at hg; by_cases hqp : q = p <;> [subst hqp; simp [hqp] at hg]
        simp only [↓reduceIte, Option.some.injEq] at hg; subst hg; rfl
    have hlok_sk : (Step.exposeSkipped skIdx).LocalOk (runTraceN ks ss) := by
      show DY.Libsignal.TripleRatchet.isSkippedChainCurrent (runTraceN ks ss) skIdx = true
      unfold DY.Libsignal.TripleRatchet.isSkippedChainCurrent; rw [DY.Trace.getEventAt_eq_1, hlog]; dsimp only
      refine List.any_eq_true.mpr ⟨stateIdx, List.mem_range.mpr (lt_length_of_at?_some hat_st), ?_⟩
      rw [hcurr, hat_st]; simp [show (st.sessionInfo p).me = p from rfl, hfind_pk]
    exact finish_record_leak_step (.exposeSkipped skIdx) h rfl trivial (fun _ hq => by cases hq)
      (stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx _ trivial) hlok_sk rfl
      (Eq.trans (by unfold stepView DY.Libsignal.Composed.Refinement.Move.vis; simp only [List.filter_nil, ite_self, List.nil_append]; rw [exposeSkipped_next_eq]; rfl :
          stepView (.exposeSkipped skIdx) (runTraceN ks ss) false = DY.Libsignal.Composed.Refinement.Move.vis (.exposeSkipped skIdx) (runTraceN ks ss))
        (visOf_exposeSkipped hlog hru))
      (Or.inl hgam.symm)
  · exact finish_record_leak_step (.exposeSpqr p stateIdx) h rfl trivial (fun _ hq => (Option.some.inj hq).symm)
      (stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeSpqr.reachability (p, stateIdx) _ trivial) hcurr rfl
      (Eq.trans (by unfold stepView DY.Libsignal.Composed.Refinement.Move.vis; simp only [List.filter_nil, ite_self, List.nil_append]; rw [exposeSpqr_next_eq]; rfl :
          stepView (.exposeSpqr p stateIdx) (runTraceN ks ss) false = DY.Libsignal.Composed.Refinement.Move.vis (.exposeSpqr p stateIdx) (runTraceN ks ss))
        (visOf_exposeSpqr hget))
      (Or.inl hpq_eq)

/-- Single `KeyInDirKeygen` leak (pre-key or session-record secret) extends `ExplainsKeygen` and
preserves `¬ ReadCollisionKeygen`. -/
theorem explainsKeygen_snoc_leak {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEventKg}
    {t : CliTurnKg} {accepted : List HwBytes} {p : Participant} {k : HwBytes}
    (hwf : KeygenSetupWF ks) (hdir : PqDirInvFor interp realPEParams ks t accepted)
    (hrecInv : TrRecordStateInvKg interp ks (realOpaqueSem interp) g (runTraceN ks ss) t)
    (hpk_track : PreKeyTrackKg interp ks (realOpaqueSem interp) g (runTraceN ks ss) t accepted)
    (h : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs)
    (hnrc : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss evs)
    (hkey : KeyInDirKeygen kyber1024KeyPair ks t p k) :
    ∃ ss' vis', ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss' vis' (evs ++ [.env (.leak p k)]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss' (evs ++ [.env (.leak p k)]) := by
  have hwrap : ∀ {s v}, s.cls ≠ .party →
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g (ss ++ [s]) (vis ++ [v]) (evs ++ [.env (.leak p k)]) →
      ∃ ss' vis', ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss' vis' (evs ++ [.env (.leak p k)]) ∧
        ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss' (evs ++ [.env (.leak p k)]) :=
    fun hnp hE' => ⟨ss ++ [_], vis ++ [_], hE', not_readCollisionKeygen_snoc_env_ext hnrc fun x hx => by rw [List.mem_singleton.mp hx]; exact hnp⟩
  rcases hkey with hpreA | hpreB | ⟨rec_env, hp, hk_rec⟩
  · obtain ⟨_, _, hnp, _, _, hE'⟩ := explainsKeygen_snoc_prekey_leak hwf hdir h hpk_track (Or.inl hpreA); exact hwrap hnp hE'
  · obtain ⟨_, _, hnp, _, _, hE'⟩ := explainsKeygen_snoc_prekey_leak hwf hdir h hpk_track (Or.inr hpreB); exact hwrap hnp hE'
  · obtain ⟨_, _, hnp, hE'⟩ := explainsKeygen_snoc_record_leak h hrecInv hp hk_rec; exact hwrap hnp hE'

/-! ## 7. Universal `StepInvKg` Transitions (`init`, `clear`, `breakInvert`, `leaks`, `reject`, `abort`) -/

/-- Bootstrapping via `KeygenBoot` establishes the initial `StepInvKg` at `evs = []`. -/
theorem stepInvKg_init {Rel : Inputs → Option Outcome → Prop}
    (hmod : KeygenRunMatchesModel Rel) (interp : ExternInterpretation)
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks) (kb : KeygenBoot Rel ks) :
    StepInvKg interp ks kb (CliTurnKg.init kb.initDirs) [] [] :=
  let ⟨hdir, hrec0⟩ := pqDirInvFor_of_boot hmod interp hcontracts hmatch ks hwf kb
  { dirInv := hdir, oooAll := fun p _ hr => by rw [hrec0 p] at hr; cases hr
    bobKyberNone := fun _ hr => by rw [hrec0 ks.bob] at hr; cases hr
    bobActiveBk := ⟨fun _ => rfl, fun _ hr => by rw [hrec0 ks.bob] at hr; cases hr⟩
    sendsFit := sendsFitKg_nil, sentMatch := rfl
    witness := ⟨initGhostKg ks, [], [], explainsKeygen_nil hmod interp hcontracts hmatch ks hwf kb, not_readCollisionKeygen_nil⟩
    clean := fun _ _ _ hE _ => stepInvAtKg_of_empty hrec0 hE }

/-- Session deletion (`CliTurnKg.clearSession`) preserves `StepInvKg` while emitting `.clear p`. -/
theorem stepInvKg_clear {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    (hwf : KeygenSetupWF ks) (p : Participant)
    (hinv : StepInvKg interp ks kb t evs accepted) :
    StepInvKg interp ks kb (t.clearSession ks p) (evs ++ [.clear p]) accepted := by
  have hrec_sub : ∀ q b, (t.clearSession ks p).records ks q = some b → t.records ks q = some b := fun q b hb => by
    unfold CliTurnKg.records at hb ⊢; unfold CliTurnKg.clearSession at hb
    by_cases hqp : q = p
    · subst hqp; simp [samePath] at hb
    · simpa [hqp] using hb
  have hbob_inv_pres : ∀ stB, PqBobInvFor interp realPEParams ks accepted (t.clearSession ks p).bobOff stB ((t.clearSession ks p).dirs ks.bob) →
      ∃ stB', PqBobInvFor interp realPEParams ks accepted t.bobOff stB' (t.dirs ks.bob) ∧
        stB'.oneTime = stB.oneTime ∧ stB'.kyberOneTime = stB.kyberOneTime := fun stB hB' => by
    obtain ⟨stB₀, hB₀⟩ := hinv.dirInv.2.1
    have hbob_list_eq : ∀ {α : Type} (l0 l1 : List (BitVec 32 × Option α)) (f : Nat → BitVec 32) (g : Nat → α),
        l0.length = ks.nB → l1.length = ks.nB →
        (∀ k < ks.nB, l0[k]? = some (f k, some (g k)) ∨ l0[k]? = some (f k, none)) →
        (∀ k < ks.nB, l1[k]? = some (f k, some (g k)) ∨ l1[k]? = some (f k, none)) →
        (∀ k < ks.nB, (∃ v, l0[k]? = some (f k, some v)) ↔ (∃ v, l1[k]? = some (f k, some v))) → l0 = l1 :=
      fun l0 l1 f g hl0 hl1 he0 he1 hiff => List.ext_getElem (by omega) fun k hk0 hk1 => by
        have hkn : k < ks.nB := by omega
        rcases he0 k hkn with h0 | h0 <;> rcases he1 k hkn with h1 | h1
        · rw [List.getElem?_eq_getElem hk0] at h0; rw [List.getElem?_eq_getElem hk1] at h1; exact (Option.some.inj h0).trans (Option.some.inj h1).symm
        · obtain ⟨_, hv⟩ := (hiff k hkn).mp ⟨_, h0⟩; rw [h1] at hv; cases hv
        · obtain ⟨_, hv⟩ := (hiff k hkn).mpr ⟨_, h1⟩; rw [h0] at hv; cases hv
        · rw [List.getElem?_eq_getElem hk0] at h0; rw [List.getElem?_eq_getElem hk1] at h1; exact (Option.some.inj h0).trans (Option.some.inj h1).symm
    have hcb : coinsOfParty ks ks.bob = (ks.coinsB, ks.nB) := Symbolic.Proofs.Keygen.PqPartyInvN.coinsOfParty_bob hwf.1
    have hlen_ot : ∀ {bo st d}, PqBobInvFor interp realPEParams ks accepted bo st d → st.oneTime.length = ks.nB := fun hX => by
      unfold PqBobInvFor at hX; split at hX
      · obtain ⟨_, h0, _⟩ := hX; have h1 := h0.oneTime_len; rwa [hcb] at h1
      · have h1 := hX.oneTime_len; rwa [hcb] at h1
    have hlen_kot : ∀ {bo st d}, PqBobInvFor interp realPEParams ks accepted bo st d → st.kyberOneTime.length = ks.nB := fun hX => by
      unfold PqBobInvFor at hX; split at hX
      · obtain ⟨_, h0, _⟩ := hX; have h1 := h0.kyberOneTime_len; rwa [hcb] at h1
      · have h1 := hX.kyberOneTime_len; rwa [hcb] at h1
    have hent_ot : ∀ {bo st d}, PqBobInvFor interp realPEParams ks accepted bo st d → ∀ k < ks.nB,
        st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec ks.coinsB k))) ∨ st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), none) := fun hX => by
      unfold PqBobInvFor at hX; split at hX
      · obtain ⟨_, h0, _⟩ := hX; have h1 := h0.oneTime_entries; rwa [hcb] at h1
      · have h1 := hX.oneTime_entries; rwa [hcb] at h1
    have hent_kot : ∀ {bo st d}, PqBobInvFor interp realPEParams ks accepted bo st d → ∀ k < ks.nB,
        st.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), some (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB k) (keygenOtKyberNonce ks.coinsB k))) ∨
        st.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), none) := fun hX => by
      unfold PqBobInvFor at hX; split at hX
      · obtain ⟨_, h0, _⟩ := hX; have h1 := h0.kyberOneTime_entries; rwa [hcb] at h1
      · have h1 := hX.kyberOneTime_entries; rwa [hcb] at h1
    refine ⟨stB₀, hB₀, hbob_list_eq _ _ _ _ (hlen_ot hB₀) (hlen_ot hB') (hent_ot hB₀) (hent_ot hB') fun k hkn => ?_,
      hbob_list_eq _ _ _ _ (hlen_kot hB₀) (hlen_kot hB') (hent_kot hB₀) (hent_kot hB') fun k hkn => ?_⟩
    · have hf : (t.clearSession ks p).dirs ks.bob (oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) = t.dirs ks.bob (oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) := by
        unfold CliTurnKg.clearSession; by_cases hbp : ks.bob = p <;> [subst hbp; simp [hbp]]
        simp [show samePath (oneTimePreKeyFile _) _ = false from samePath_dir_nat_session_bob hwf "one-time-pre-keys" (by decide) (by decide) (by decide) (by decide) _]
      exact (bob_opk_present_iff_nonempty hwf hkn hB₀).trans (by rw [← hf]; exact (bob_opk_present_iff_nonempty hwf hkn hB').symm)
    · have hf : (t.clearSession ks p).dirs ks.bob (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) = t.dirs ks.bob (oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) := by
        unfold CliTurnKg.clearSession; by_cases hbp : ks.bob = p <;> [subst hbp; simp [hbp]]
        simp [show samePath (oneTimeKyberPreKeyFile _) _ = false from samePath_dir_nat_session_bob hwf "one-time-kyber-pre-keys" (by decide) (by decide) (by decide) (by decide) _]
      exact (bob_ot_kyber_present_iff_nonempty hwf hkn hB₀).trans (by rw [← hf]; exact (bob_ot_kyber_present_iff_nonempty hwf hkn hB').symm)
  exact
    { dirInv := pqDirInvFor_clear hwf p hinv.dirInv
      oooAll := fun q rec hr => hinv.oooAll q rec (hrec_sub q rec hr)
      bobKyberNone := fun rr hr => hinv.bobKyberNone rr (hrec_sub ks.bob (recordBytes rr) hr)
      bobActiveBk := by
        rw [activeBobBaseKeyKg_snoc_clear]; by_cases hpb : p = ks.bob
        · subst hpb; simp only [↓reduceIte]
          have hnone : (t.clearSession ks ks.bob).records ks ks.bob = none := by unfold CliTurnKg.records CliTurnKg.clearSession; simp [samePath]
          exact ⟨fun _ => trivial, fun _ hr => by rw [hnone] at hr; cases hr⟩
        · simp only [hpb, ↓reduceIte, show (t.clearSession ks p).records ks ks.bob = t.records ks ks.bob by unfold CliTurnKg.records CliTurnKg.clearSession; simp [Ne.symm hpb]]
          exact hinv.bobActiveBk
      sendsFit := sendsFitKg_snoc_clear p hinv.sendsFit
      sentMatch := by rw [sentBodiesKg_snoc_clear]; exact hinv.sentMatch
      witness := let ⟨g, ss, vis, hE, hnrc⟩ := hinv.witness; ⟨g, ss, vis, explainsKeygen_snoc_clear p hE, not_readCollisionKeygen_snoc_clear p hnrc⟩
      clean := fun g ss vis hE hnrc => by
        obtain ⟨ss₁, vis₁, hE₁, hnrc₁, happ⟩ := matchesEventsKeygen_snoc_clear_split hE hnrc
        have hi := stepInvAtKg_of_appendsOnlyEnv happ (finalInitIdsKg_snoc_clear evs p) (hinv.clean g ss₁ vis₁ hE₁ hnrc₁)
        exact
          { recInv := fun q b hb => hi.recInv q b (hrec_sub q b hb), recCanon := fun q b hb => hi.recCanon q b (hrec_sub q b hb)
            pkTrack := ⟨hi.pkTrack.lr_baseKeys_iff,
              fun stB hB' kidx hkidx hsome => let ⟨stB', hB₀, _, hkot_eq⟩ := hbob_inv_pres stB hB'; hi.pkTrack.ot_kyber_fresh_of_unused stB' hB₀ kidx hkidx (hkot_eq ▸ hsome),
              fun stB hB' oidx hoidx hsome => let ⟨stB', hB₀, hot_eq, _⟩ := hbob_inv_pres stB hB'; hi.pkTrack.bob_opk_unused_of_present stB' hB₀ oidx hoidx (hot_eq ▸ hsome),
              hi.pkTrack.alice_opk_unused⟩
            bobBaseKey := fun rr hrr => hi.bobBaseKey rr (hrec_sub ks.bob (recordBytes rr) hrr)
            nsBound := hi.nsBound, chist := hi.chist, roles := hi.roles } }

/-- Any guarded `breakDH` / `breakKEM` / `invertDH` / `invertKEM` event preserves `StepInvKg`. -/
theorem stepInvKg_breakInvert {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes} {e : EnvEvent}
    (hwf : KeygenSetupWF ks) (hbi : e.IsBreakInvert)
    (hinvG : InvertsGuardedKeygen interp kyber1024KeyPair ks (evs ++ [.env e]))
    (hinv : StepInvKg interp ks kb t evs accepted) :
    StepInvKg interp ks kb t (evs ++ [.env e]) accepted where
  dirInv := hinv.dirInv
  oooAll := hinv.oooAll
  bobKyberNone := hinv.bobKyberNone
  bobActiveBk := by rw [activeBobBaseKeyKg_snoc_env]; exact hinv.bobActiveBk
  sendsFit := sendsFitKg_snoc_env e hinv.sendsFit
  sentMatch := by rw [sentBodiesKg_snoc_env]; exact hinv.sentMatch
  witness := let ⟨g, ss, vis, hE, hnrc⟩ := hinv.witness; let ⟨ss', vis', _, hE', hnrc'⟩ := explainsKeygen_snoc_breakInvert hwf hbi hE hnrc hinvG; ⟨g, ss', vis', hE', hnrc'⟩
  clean := fun g ss vis hE hnrc =>
    let ⟨ss₁, vis₁, hE₁, hnrc₁, happ⟩ := matchesEventsKeygen_snoc_env_split hE hnrc
    stepInvAtKg_of_appendsOnlyEnv happ (finalInitIdsKg_snoc_env evs e) (hinv.clean g ss₁ vis₁ hE₁ hnrc₁)

/-- Any list of `LeaksFromKeygen` directory leaks (pre-keys + active session records) preserves
`StepInvKg`. -/
theorem stepInvKg_leaks {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {accepted : List HwBytes} (hwf : KeygenSetupWF ks) :
    ∀ {leaks evs : List CliEventKg}, LeaksFromKeygen kyber1024KeyPair ks t leaks →
      StepInvKg interp ks kb t evs accepted → StepInvKg interp ks kb t (evs ++ leaks) accepted
  | [], _, _, hinv => by simpa using hinv
  | e :: leaks, evs, hleaks, hinv => by
    obtain ⟨p, k, hkey, rfl⟩ := hleaks e (List.mem_cons_self ..)
    have hstep : StepInvKg interp ks kb t (evs ++ [.env (.leak p k)]) accepted :=
      { dirInv := hinv.dirInv, oooAll := hinv.oooAll, bobKyberNone := hinv.bobKyberNone
        bobActiveBk := by rw [activeBobBaseKeyKg_snoc_env]; exact hinv.bobActiveBk
        sendsFit := sendsFitKg_snoc_env (.leak p k) hinv.sendsFit
        sentMatch := by rw [sentBodiesKg_snoc_env]; exact hinv.sentMatch
        witness := let ⟨g, ss, vis, hE, hnrc⟩ := hinv.witness; let hi := hinv.clean g ss vis hE hnrc
          let ⟨ss', vis', hE', hnrc'⟩ := explainsKeygen_snoc_leak hwf hinv.dirInv hi.recInv hi.pkTrack hE hnrc hkey; ⟨g, ss', vis', hE', hnrc'⟩
        clean := fun g ss vis hE hnrc =>
          let ⟨ss₁, vis₁, hE₁, hnrc₁, happ⟩ := matchesEventsKeygen_snoc_env_split hE hnrc
          stepInvAtKg_of_appendsOnlyEnv happ (finalInitIdsKg_snoc_env evs (.leak p k)) (hinv.clean g ss₁ vis₁ hE₁ hnrc₁) }
    have hrec := stepInvKg_leaks hwf (evs := evs ++ [.env (.leak p k)]) (fun e' he' => hleaks e' (List.mem_cons_of_mem _ he')) hstep
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrec

/-- Any rejected (non-zero exit code) call preserving the caller's directory up to `DirReadEquiv`
and `public/*` agreement preserves `StepInvKg`. -/
theorem stepInvKg_rejected_run {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hwf : KeygenSetupWF ks) (hcode : code ≠ 0) (hparty : c.party = ks.alice ∨ c.party = ks.bob)
    (hbo : DY.Libsignal.Composed.Refinement.Keygen.BobCallAllowedKg ks t c)
    (hdeq : DirReadEquiv (scrubDir files) (t.dirs c.party))
    (hpub : ∀ path, isPublicPath path = true → scrubDir files path = t.dirs c.party path)
    (hinv : StepInvKg interp ks kb t evs accepted) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c (some (code, out)))]) accepted := by
  have hrej : RunRejectedKg (DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c (some (code, out))) :=
    fun _ h => hcode (Prod.mk.inj (Option.some.inj h)).1
  have hsent_eq : (t.after ks c code out files).sent = t.sent := by unfold CliTurnKg.after; cases code with | zero => exact absurd rfl hcode | succ _ => simp
  have hbo_eq : (t.after ks c code out files).bobOff = t.bobOff := by simp [CliTurnKg.after, hcode]
  have hrec_eq : ∀ q, (t.after ks c code out files).records ks q = t.records ks q := fun q => by
    unfold CliTurnKg.records CliTurnKg.after; by_cases hqc : q = c.party
    · subst hqc; simp only [↓reduceIte]
      have hsh : (Arm64.normalizePath (sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr c.party)).head? = some "sessions" := by
        unfold sessionPathOfPair; rw [normalizePath_sessionFile_of_valid (validCliAddress_of_peerOfPair hwf c.party)]; rfl
      rw [hdeq.1 _ (isPublicPath_false_of_head_ne hsh (by decide)) (not_isBaseKeysPath_of_head_ne hsh (by decide))]
    · simp [hqc]
  have hbob_dir_equiv : ∀ stB, PqBobInvFor interp realPEParams ks accepted (t.after ks c code out files).bobOff stB ((t.after ks c code out files).dirs ks.bob) →
      PqBobInvFor interp realPEParams ks accepted t.bobOff stB (t.dirs ks.bob) := fun stB hB' => by
    rw [hbo_eq] at hB'; by_cases hcb : c.party = ks.bob
    · have hboF : t.bobOff = false := by cases h : t.bobOff with | false => rfl | true => exact absurd hcb (hbo h)
      rw [hboF] at hB' ⊢; unfold PqBobInvFor at hB' ⊢; simp only [Bool.false_eq_true, ↓reduceIte, CliTurnKg.after, hcb] at hB' ⊢
      exact ⟨hB'.party_eq, hB'.me_eq, hB'.peerId_eq, hB'.signed_eq, hB'.oneTime_len, hB'.oneTime_entries,
        hB'.kyberOneTime_len, hB'.kyberOneTime_entries, hB'.kyberLastResort_inv, hB'.session_reach,
        dirReadEquiv_trans (dirReadEquiv_symm (hcb ▸ hdeq)) hB'.dir_read_equiv,
        by rcases hc : coinsOfParty ks ks.bob with ⟨_, _⟩; have hpm := hB'.public_matches; rw [hc] at hpm; exact (partyPublicMatches_of_agree_public fun path hp => ((hcb ▸ hpub) path hp).symm).mpr hpm⟩
    · simpa [CliTurnKg.after, Ne.symm hcb] using hB'
  exact
    { dirInv := pqDirInvFor_after_reject hwf hcode hparty hinv.dirInv hbo hdeq hpub
      oooAll := fun q rec hr => hinv.oooAll q rec (by rwa [hrec_eq] at hr)
      bobKyberNone := fun rr hr => hinv.bobKyberNone rr (by rwa [hrec_eq] at hr)
      bobActiveBk := by rw [hrec_eq ks.bob, activeBobBaseKeyKg_snoc_run_rejected ks evs hrej]; exact hinv.bobActiveBk
      sendsFit := sendsFitKg_snoc_run_rejected hrej hinv.sendsFit
      sentMatch := by rw [hsent_eq, sentBodiesKg_snoc_run_rejected _ hrej]; exact hinv.sentMatch
      witness := let ⟨g, ss, vis, hE, hnrc⟩ := hinv.witness; ⟨g, ss, vis, explainsKeygen_snoc_rejected_run hE hrej, not_readCollisionKeygen_snoc_rejected hrej hnrc⟩
      clean := fun g ss vis hE hnrc =>
        let ⟨ss₁, vis₁, hE₁, hnrc₁, happ⟩ := matchesEventsKeygen_snoc_run0_split hrej hE hnrc
        let hi := stepInvAtKg_of_appendsOnlyEnv happ (finalInitIdsKg_snoc_run_rejected evs hrej) (hinv.clean g ss₁ vis₁ hE₁ hnrc₁)
        { recInv := fun q b hb => hi.recInv q b (by rwa [hrec_eq] at hb), recCanon := fun q b hb => hi.recCanon q b (by rwa [hrec_eq] at hb)
          pkTrack := ⟨hi.pkTrack.lr_baseKeys_iff, fun stB hB' => hi.pkTrack.ot_kyber_fresh_of_unused stB (hbob_dir_equiv stB hB'),
            fun stB hB' => hi.pkTrack.bob_opk_unused_of_present stB (hbob_dir_equiv stB hB'), hi.pkTrack.alice_opk_unused⟩
          bobBaseKey := fun rr hrr => hi.bobBaseKey rr (by rwa [hrec_eq] at hrr)
          nsBound := by rw [hsent_eq]; exact hi.nsBound, chist := hi.chist, roles := hi.roles } }

/-- Every `InputsForKg` for a valid call (`dir = bundleDir` on `.init`) satisfies `InputsFsValid`. -/
theorem inputsFsValid_of_inputsForKg {c : CliCallKg} {d : DirectorySnapshot} {i : Inputs}
    (hin : DY.Libsignal.Composed.Refinement.Keygen.InputsForKg c d i)
    (hdir_init : ∀ peer dir, c.cmd = .init peer dir → dir = CryptoVerification.SignalSession.bundleDir) :
    InputsFsValid i :=
  ⟨by rw [hin.2.1]; cases hcmd : c.cmd with | init peer dir => rw [hdir_init peer dir hcmd]; dsimp only; decide | _ => dsimp only; decide,
   by rw [List.any_eq_false]; rintro ⟨p, bs⟩ hf; obtain ⟨_, _, hsl, hdd, hlen⟩ := hin.2.2.2.2 (p, bs) hf; simp [hsl, hdd, hlen]⟩

/-- Aborted call (`exit = none`, `.stop` branch of `CliTracesKeygen`) extends the clean witness. -/
theorem stepInvKg_aborted_run {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes} {c : CliCallKg}
    (hinv : StepInvKg interp ks kb t evs accepted) :
    ∃ g ss vis, ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis
        (evs ++ [.run (DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c none)]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss
        (evs ++ [.run (DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c none)]) :=
  let ⟨g, ss, vis, hE, hnrc⟩ := hinv.witness
  let hrej : RunRejectedKg (DY.Libsignal.Composed.Refinement.Keygen.runEventOfKg c none) := fun _ h => nomatch h
  ⟨g, ss, vis, explainsKeygen_snoc_rejected_run hE hrej, not_readCollisionKeygen_snoc_rejected hrej hnrc⟩

end Symbolic.Proofs.Keygen.SlotEnv
