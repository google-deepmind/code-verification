/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ReadableCommon
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
import Computational.Proofs.E2E.ComposedBinaryLinkV1
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import Computational.Proofs.LibsignalCli.CliCapsCompleteness
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.Entry.CliPqDirRoundtrip
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeKeygenDirBase
import Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun
import Computational.Proofs.LibsignalCli.PqFirstMessageSpqr
import Computational.Proofs.SpecLemmas.Game.StatementPq
import Computational.Proofs.SpecLemmas.SignalSession.CliElfRunLemmas
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256
import LibsignalBinary.UntrustedSpecs.Crypto.X25519
import LibsignalBinary.UntrustedSpecs.SignalSession.PqClosure
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure

/-!
# Process-Boundary Well-Behavedness & Honest Roundtrip (`ProcessWellBehaved`)

**Checked by Lean.** Derives the L4-decoupled `CliProcessWellBehaved elf` property from whole-ELF
functional correctness `CliPqxdhElfCorrect elf` (`0 sorry`, `std3`-only):
1. `keygenTotal`: every `keygen <P> <n>` (`n ≤ 100`) exits `0` with empty `stdout`/`stderr`, up to
   `SampleNTT` seed divergence;
2. `gameTraceSilentAndTotal`: every trace in the support of `cliPqxdhExpFlaggedWithKeygen` satisfies
   `CliRunCallSilentAndTotal (cliRun elf) i` on every call (enforcing `cliRun elf i ≠ none`,
   `OutcomeMatchesProcess`, silence on `stderr`, empty `stdout` on non-zero exits and `keygen`/`init`
   calls, and zero OOM/faults), unless some call hits an excused `SampleNTT` abort;
3. `honestRoundtrip`: the 5-call honest flow `keygen A → keygen B → init A → send A m → recv B = m`
   exits `0` and recovers `m` verbatim (up to `SampleNTT` divergence and Kyber-1024 decapsulation
   failure).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.ProcessWellBehaved

open Arm64.Process (ElfImage)
open Computational.Proofs.LibsignalCli.CliCapsCompleteness (
  honest_send_ciphertext_le_stdinCap publicBundleOf_files_le_fileCap
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519RealizesDh_realCrypto)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (realX25519_canon_base)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realScalarAdd_len realXeddsaSign_correct
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (CliSpecDirReadEquivTotal)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA (
  bhDecodePreKeyMsgE_eq_some_imp_kg bhDecodePreKeyMsgE_wirePrekey_kg vecU8_u8Vec_of_len
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeKeygenDirBase (
  IsKeygenFsKey KeygenDirInv KgSpecDom NoBundleFiles cliKeygenAfter_of_nonZero_outcome
  cliKeygenAfter_of_pqStep copyPublicBundle_keygen_eq_publicBundleOf dirReadEquiv_append_right
  encodeDir_noBundle encodeKeygenOut_paths_eq filesOf_append_kg_right filesOf_eq_last_kg
  filesOf_eq_of_norm_eq filesOf_hit_kg filesOf_miss_kg filesOf_of_not_isKeygenFsKey
  fsReadEquiv_of_dirReadEquiv_kg
  inputsFsValid_of_keygenDir isKeygenFsKey_cliKeygenPartyPaths isKeygenFsKey_encodeDir
  isKeygenFsKey_encodeKeygenOut keygenDirInv_after_keygen keygenDirInv_dirA_init
  keygenDirInv_initPeer keygenDirLookup_readBack_encodeKeygenOut keygenRun_via_hDir
  norm_addressFile norm_baseKeysFile norm_coinsFile norm_identityFile_party
  norm_identityKeyPairFile norm_lastResortKyberPreKeyFile norm_oneTimeKyberPreKeyFile
  norm_oneTimePreKeyFile norm_publicIdentityKeyFile norm_publicLastResortKyberPreKeyFile
  norm_publicOneTimeKyberPreKeyFile norm_publicOneTimePreKeyFile norm_publicRegistrationIdFile
  norm_publicSignedPreKeyFile norm_registrationIdFile norm_sessionFile_party norm_signedPreKeyFile
  partyPaths_noBundle pqKeygenModel_pubIdentityKey_mem toString_nat_inj
)
open Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun (
  cliPqxdhExpFlaggedWithKeygen_agree cliSpecDirReadEquiv_patchRunWithKeygen
  cliSpecPq_patchRunWithKeygen cliSpecPqxdhKeygen_patchRunWithKeygen patchRunWithKeygen
  patchRunWithKeygen_eq_of_not
)
open Computational.Proofs.SpecLemmas.SignalSession.CliElfRunLemmas (
  cliReachesSampleNttStuck_imp_keygen
)
open CryptoVerification.E2E (
  BHDrvMode Bytes CliGameAdversary CliKeygenExcusedAbort KeygenCliDriverState KeygenCliDrvMT
  KeygenCliPartyState PEParams PEParamsWithKeygen PreKeyBundleFields PreKeyMessageFields
  ResponderPreKeySecrets SMSchemeRM SetupMatchesKeygen UnreachedPqxdhPrimitives acceptInput
  allTestedSessionsFresh appendInitiateTape bhAlignTransForBob bhDecodePreKeyMsgE
  bhExpectedPreKeyMsg bhNoExtWithSpqr bhPartneredInnerBytes bhSmDefaultWithSpqr blockLevelPrims
  challRM cliDrvImplKeygenM cliDrvKeygenAcceptNoOpkM cliDrvKeygenAcceptOpkM cliDrvKeygenInitiateM
  cliDrvKeygenKiM cliDrvKeygenStartM cliDrvSMKeygenM cliGameSmSpec cliGameSpec cliKeygenAfter
  cliKeygenAllPaths cliKeygenConfigSpkS cliKeygenDirInputs cliKeygenInitInp cliKeygenInitM
  cliKeygenInputs cliKeygenLenOk cliKeygenPartyPaths cliKeygenReadBack cliKeygenReceiveM
  cliKeygenRecvM cliKeygenRunLogged cliKeygenSchemeM cliKeygenSendM cliKeygenTapeLen
  cliOracleImplRM cliPqxdhExpFlaggedWithKeygen cliRunStdSMKeygenM cliStepLocalSMKeygenM
  copyPublicBundle deliverRM djbKey encodeRecordUnderExtras fitVec honestBundle initiateInput
  initiateKemCoins initiateState initiateTapeLen initiatorRecordExtras injectRM keyPairOf
  keygenDirLookup keygenDriverSomeInstanceWon keygenDrvGuard keygenDrvMirror keygenPartyAddress
  keygenPrivIdentitySk? keygenPrivLastResortKyberSk? keygenPrivOneTimePreKeySk?
  keygenPrivSignedPreKeySk? keygenPubIdentityKey? keygenPubLastResortKyber?
  keygenPubOneTimePreKey? keygenPubRegId? keygenPubSignedPreKey? kyberKey
  liftQueryImplStateT2 liftStateT modelPrims modelPrimsWithKeygen
  modelPrims_x25519_base_ne_zero_of_libX25519Rel ofU8 partyAddressName
  pksmRejectedAt_of_bhMalformedPreKeyForBob pqxdhFirstMessageRoundtrip_proof pqxdhSessionParams
  pqxdhSpqrSession realUnreachedPrims recvPrekeyModel recvPrekeyState rootCreateChain_honest
  runCliKeygenDriverLogged sendWireModel sendWirePending shortCiphertext toU8 transmitRM u8Vec
  u8Vec_vecU8 vecU8 vecU8_length wirePrekey wireWhisper x25519_ne_zero_of_libX25519Rel
)
open CryptoVerification.E2E.Abstract (keygenPrimitives realMathOracles)
open CryptoVerification.LibsignalCli.Readable (
  CliProcessWellBehaved CliRunCallSilentAndTotal keygenLastResortSeed
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (coinBytes coinBytes_length)
open CryptoVerification.LibsignalTripleRatchetRepr (utf8)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure)
open CryptoVerification.SignalSession (
  CliPqxdhElfCorrect CliReachesSampleNttStuckKeygen CliRun CliSpecPqxdh CliSpecPqxdhKeygen Cmd
  DirReadEquiv FsReadEquiv Inputs InputsFsValid Outcome OutcomeDirReadEquiv PqKyberKey PqParty
  PqSessionMatches PqStep PublicBundle addressFile baseKeysBytes baseKeysFile bundleDir
  cliProcessInputs cliRun coinsFile encodeDir encodeKeygenOut encodeRecordX_isEmpty_eq_false
  fileCapBytes filesOf identityFile identityKeyPairFile isPublicPath keygenTapeLen
  kyberRecordBytes lastResortKyberPreKeyFile lastResortUses le32 markKyberUsed maxPlaintextBytes
  msgTypePreKey observe oneTimeKyberPreKeyFile oneTimePreKeyFile oneTimeRecordBytes partyAddress
  partyDirs pqInitInputs pqInitModel pqInputs pqKeygenExpectedOutcome pqKeygenInputs pqKeygenModel
  pqRecvInputs pqRecvPrekeyModel pqRecvWhisperModel pqSendInputs pqSendModel pqxdhExpectedOutcome
  pqxdhSessionDecryptModel preKeysNamedBy publicBundleOf publicIdentityKeyFile
  publicLastResortKyberPreKeyFile publicOneTimePreKeyFile publicRegistrationIdFile
  publicSignedPreKeyFile realPEParams realPEParamsWithKeygen registrationIdFile removeOpk
  sessionFile signedPreKeyFile signedRecordBytes stdinCapBytes stride4Bytes64 textBytes
)
open CryptoVerification.SignalSession.FirstMessage (
  spqrPq_firstMessage_send_recv spqrPq_sendPanics_false_of_send_some
)
open LibsignalBinary.UntrustedSpecs.Crypto.Aes256 (aes256Dec_aes256Enc)
open LibsignalBinary.UntrustedSpecs.Crypto.X25519 (x25519Ref_comm)
open LibsignalBinary.UntrustedSpecs.SignalSession (
  tryDecryptFromRecord_sessionVersion_remoteIdentity
)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.LibsignalSession (
  GhostState IdentityKey KeyPair MessageType Mut OutgoingTripleRatchet PublicKey SessionState
  SignalMessage currentVersion djbType initializeInitiatorSession
)
open _root_.CryptoGames.MLKEM (kyber1024KemKeyGen kyber1024KeyPair toByteVec)
open _root_.CryptoGames.RFC7748 (x25519DecT x25519EncT x25519PubFromSecretRef x25519Ref)
open _root_.CryptoGames.Ratchet (clampScalar keyToBytesVec32 padOrTruncatePlain)
open _root_.CryptoGames.SM (GameState corrR)
open _root_.CryptoGames.XEdDSA (realXeddsaPrims realXeddsaSign realXeddsaSignVec)
open _root_.OracleComp (prEvent_pos_iff)

/-! ## 1. Process-Specific Directory & Bundle Helpers -/

private theorem publicBundleOf_files_props (b : PreKeyBundleFields) :
    (∀ f ∈ (publicBundleOf b).files bundleDir, IsKeygenFsKey (Arm64.normalizePath f.1)) ∧
    (∀ f ∈ (publicBundleOf b).files bundleDir,
      Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false ∧
      f.2.length ≤ fileCapBytes) ∧
    (∀ f ∈ (publicBundleOf b).files bundleDir, isPublicPath f.1 = false) := by
  have hcap := (publicBundleOf_files_le_fileCap b bundleDir).1
  have hmem : ∀ f ∈ (publicBundleOf b).files bundleDir,
      IsKeygenFsKey (Arm64.normalizePath f.1) ∧ Arm64.hasLeadingSlash f.1 = false ∧
      Arm64.hasDotDot f.1 = false ∧ isPublicPath f.1 = false := by
    have hok : ∀ name ∈ ["identity-key", "registration-id", "signed-pre-key", "kyber-pre-key", "one-time-pre-key"],
        let p := bundleDir ++ "/" ++ name
        IsKeygenFsKey (Arm64.normalizePath p) ∧ Arm64.hasLeadingSlash p = false ∧
        Arm64.hasDotDot p = false ∧ isPublicPath p = false := fun name hn => by
      refine ⟨Or.inr (Or.inl ⟨"bundle", name, ?_, ?_⟩), ?_, ?_, ?_⟩
      all_goals rcases by simpa using hn with rfl | rfl | rfl | rfl | rfl
      all_goals decide
    intro f hf
    unfold PublicBundle.files publicBundleOf bundleDir at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl | rfl | rfl) | hopk
    · exact hok "identity-key" (by decide)
    · exact hok "registration-id" (by decide)
    · exact hok "signed-pre-key" (by decide)
    · exact hok "kyber-pre-key" (by decide)
    · cases hb : b.opk with
      | none => simp [hb] at hopk
      | some _ =>
          simp only [hb, Option.map_some, List.mem_singleton] at hopk
          exact hopk ▸ hok "one-time-pre-key" (by decide)
  exact ⟨fun f hf => (hmem f hf).1,
    fun f hf => ⟨(hmem f hf).2.1, (hmem f hf).2.2.1, (hcap f.1 f.2 hf).2⟩,
    fun f hf => (hmem f hf).2.2.2⟩

private theorem isKeygenFsKey_coinsFile : IsKeygenFsKey (Arm64.normalizePath coinsFile) := by
  refine Or.inl ⟨"coins", norm_coinsFile, ?_⟩
  decide

private theorem filesOf_append_nonPublic_eq {dir extra : List (String × List (BitVec 8))}
    {coins : List (BitVec 8)}
    (hkeysD : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hkeysE : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hnpubE : ∀ f ∈ extra, isPublicPath f.1 = false)
    {p : String} (hp : isPublicPath p = true) :
    filesOf (dir ++ extra ++ [(coinsFile, coins)]) p = filesOf dir p := by
  have hkeysEC : ∀ f ∈ extra ++ [(coinsFile, coins)], IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf =>
    (List.mem_append.mp hf).elim (hkeysE f) fun h =>
      (List.mem_singleton.mp h) ▸ isKeygenFsKey_coinsFile
  rw [List.append_assoc]
  by_cases hkg : IsKeygenFsKey (Arm64.normalizePath p)
  · refine filesOf_append_kg_right dir (extra ++ [(coinsFile, coins)]) p hkg hkeysEC fun f hf heq => ?_
    unfold isPublicPath at hp
    rcases List.mem_append.mp hf with h1 | h2
    · have hf_np := hnpubE f h1
      unfold isPublicPath at hf_np
      rw [heq] at hp
      simp [hp] at hf_np
    · rw [List.mem_singleton.mp h2, norm_coinsFile] at heq
      rw [heq] at hp
      cases hp
  · rw [filesOf_of_not_isKeygenFsKey _ p
        (fun f hf => (List.mem_append.mp hf).elim (hkeysD f) (hkeysEC f)) hkg,
      filesOf_of_not_isKeygenFsKey _ p hkeysD hkg]

private theorem keygenDirLookup_pubId {P : Party} {n : Nat} (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let r := pqKeygenModel realPEParams realXeddsaSignVec P n t
    keygenDirLookup
      (cliKeygenReadBack (cliKeygenAllPaths n) (filesOf (encodeKeygenOut realPEParams r.1 r.2 t.toList)))
      publicIdentityKeyFile =
      some (djbKey (keyPairOf realPEParams.C r.1.me.idPriv).publicKey.bytes) :=
  keygenDirLookup_readBack_encodeKeygenOut realPEParams realXeddsaSignVec P hn t
    (by simp [cliKeygenAllPaths]) (pqKeygenModel_pubIdentityKey_mem realPEParams realXeddsaSignVec P n t)

private theorem fsReadEquiv_keygenDir {W : PEParams} {P : Party} {n : Nat}
    {st : PqParty} {dir extra : List (String × List (BitVec 8))}
    {cmd : Cmd} {coins stdin : List (BitVec 8)} {i₁ : Inputs}
    (hInv : KeygenDirInv W P n st dir)
    (hdirs : i₁.dirs = (cliKeygenDirInputs dir cmd extra coins stdin).dirs)
    (hcmd : ∀ a d, cmd = .init a d → d = bundleDir)
    (hfiles : i₁.files = encodeDir W st ++ extra ++ [(coinsFile, coins)])
    (hextra_kg : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hextra_load : ∀ f ∈ extra,
      Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false ∧ f.2.length ≤ fileCapBytes)
    (hextra_nbun : i₁.dirs = partyDirs → NoBundleFiles extra)
    (hcoins : coins.length ≤ fileCapBytes) :
    let i₂ := cliKeygenDirInputs dir cmd extra coins stdin
    InputsFsValid i₂ ∧
    FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs i₁))
      (Arm64.Process.initFsState (cliProcessInputs i₂)) := by
  obtain ⟨_, _, hmem_dir, hdreq⟩ := hInv
  have hdirs_shape : i₁.dirs = partyDirs ∨ i₁.dirs = partyDirs ++ [bundleDir] := by
    rw [hdirs]
    cases hc : cmd with
    | init a d => exact Or.inr (by simp [cliKeygenDirInputs, hcmd a d hc])
    | _ => exact Or.inl (by simp [cliKeygenDirInputs])
  have hkeys_dir : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => isKeygenFsKey_cliKeygenPartyPaths P n f.1 (hmem_dir f hf).1
  have hkeys_ec : ∀ f ∈ extra ++ [(coinsFile, coins)], IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf =>
    (List.mem_append.mp hf).elim (hextra_kg f) fun h =>
      (List.mem_singleton.mp h) ▸ isKeygenFsKey_coinsFile
  have hnb_app : ∀ {l : List (String × List (BitVec 8))},
      NoBundleFiles l → NoBundleFiles extra → NoBundleFiles (l ++ extra ++ [(coinsFile, coins)]) :=
    fun hl he f hf a h => by
      simp only [List.mem_append, List.mem_singleton] at hf
      rcases hf with (h1 | h2) | rfl
      · exact hl f h1 a h
      · exact he f h2 a h
      · simp [norm_coinsFile] at h
  refine ⟨inputsFsValid_of_keygenDir hmem_dir hextra_load hcmd hcoins,
    fsReadEquiv_of_dirReadEquiv_kg hdirs hdirs_shape ?_ ?_
      (fun hpd => ⟨hfiles ▸ hnb_app (encodeDir_noBundle W st) (hextra_nbun hpd),
        hnb_app (partyPaths_noBundle P n fun x hx => (hmem_dir x hx).1) (hextra_nbun hpd)⟩) ?_⟩
  · rw [hfiles, List.append_assoc]
    exact fun f hf => (List.mem_append.mp hf).elim (isKeygenFsKey_encodeDir W st f) (hkeys_ec f)
  · change ∀ f ∈ dir ++ extra ++ _, _
    rw [List.append_assoc]
    exact fun f hf => (List.mem_append.mp hf).elim (hkeys_dir f) (hkeys_ec f)
  · rw [hfiles, List.append_assoc]
    change DirReadEquiv (filesOf (encodeDir W st ++ _)) (filesOf (dir ++ extra ++ _))
    rw [List.append_assoc]
    exact dirReadEquiv_append_right (isKeygenFsKey_encodeDir W st) hkeys_dir hkeys_ec hdreq

/-! ## 2. Clause 2: `gameTraceSilentAndTotal` -/

private abbrev LogM := WriterT (List Inputs) ProbComp
private abbrev S2M (σ τ : Type) := StateT σ (StateT τ LogM)

private abbrev padRecv (ℓ : Nat) (r : Option (KeygenCliPartyState × Nat × Nat × Bytes)) :=
  r.map fun x => (x.1, x.2.1, x.2.2.1, padOrTruncatePlain ℓ x.2.2.2)

/-- Monadic support invariant for `WriterT (List Inputs) ProbComp`: every trace in the support
satisfies postcondition `P` and calls `run₀` only on inputs satisfying
`CliRunCallSilentAndTotal run₀ i`. -/
private def LogTotal {α : Type} (run₀ : CliRun) (P : α → Prop) (m : LogM α) : Prop :=
  ∀ z ∈ support (WriterT.run m), P z.1 ∧ ∀ i ∈ z.2, CliRunCallSilentAndTotal run₀ i

private theorem LogTotal.pure {α : Type} {run₀ : CliRun} {P : α → Prop} {a : α} (ha : P a) :
    LogTotal run₀ P (Pure.pure a : LogM α) := fun _ hz => by
  rw [show WriterT.run (Pure.pure a : LogM α) = Pure.pure (a, []) from rfl,
    support_pure, Set.mem_singleton_iff] at hz
  exact hz ▸ ⟨ha, fun _ h => nomatch h⟩

private theorem LogTotal.bind {α β : Type} {run₀ : CliRun} {P : α → Prop} {Q : β → Prop}
    {m : LogM α} {f : α → LogM β}
    (hm : LogTotal run₀ P m) (hf : ∀ a, P a → LogTotal run₀ Q (f a)) :
    LogTotal run₀ Q (m >>= f) := fun _ hz => by
  rw [WriterT.run_bind, mem_support_bind_iff] at hz
  rcases hz with ⟨⟨a, w₁⟩, h1, h2⟩
  rw [support_map, Set.mem_image] at h2
  rcases h2 with ⟨⟨b, w₂⟩, h2', rfl⟩
  obtain ⟨ha, hw₁⟩ := hm (a, w₁) h1
  obtain ⟨hb, hw₂⟩ := hf a ha (b, w₂) h2'
  exact ⟨hb, fun i hi => (List.mem_append.mp hi).elim (hw₁ i) (hw₂ i)⟩

private theorem LogTotal.liftM {α : Type} {run₀ : CliRun} {P : α → Prop} {p : ProbComp α}
    (hp : ∀ a ∈ support p, P a) :
    LogTotal run₀ P (MonadLift.monadLift p : LogM α) := fun _ hz => by
  rw [show WriterT.run (MonadLift.monadLift p : LogM α) =
    (fun a => (a, ([] : List Inputs))) <$> p from rfl, support_map, Set.mem_image] at hz
  rcases hz with ⟨a, ha, rfl⟩
  exact ⟨hp a ha, fun _ h => nomatch h⟩

private theorem LogTotal.runLogged {run₀ : CliRun} {P : Option Outcome → Prop}
    {i : Inputs} (hsil : CliRunCallSilentAndTotal run₀ i) (hp : P (run₀ i)) :
    LogTotal run₀ P (cliKeygenRunLogged run₀ i) := fun _ hz => by
  have hrun : WriterT.run (cliKeygenRunLogged run₀ i) =
      (Pure.pure (run₀ i, [i]) : ProbComp (Option Outcome × List Inputs)) := by
    unfold cliKeygenRunLogged
    rw [WriterT.run_bind]
    change (Pure.pure (PUnit.unit, [i]) >>= fun x => (fun y => (y.1, x.2 ++ y.2)) <$> Pure.pure (run₀ i, [])) = _
    simp [map_pure]
  rw [hrun, support_pure, Set.mem_singleton_iff] at hz
  exact hz ▸ ⟨hp, fun j hj => (List.mem_singleton.mp hj) ▸ hsil⟩

private def S2Total {σ τ α : Type} (run₀ : CliRun) (Inv : σ → Prop) (m : S2M σ τ α) : Prop :=
  ∀ ds st, Inv ds → LogTotal run₀ (fun r => Inv r.1.2) ((m.run ds).run st)

private theorem S2Total.pure {σ τ α : Type} {run₀ : CliRun} {Inv : σ → Prop} (a : α) :
    S2Total run₀ Inv (Pure.pure a : S2M σ τ α) :=
  fun _ _ h => LogTotal.pure h

private theorem S2Total.bind {σ τ α β : Type} {run₀ : CliRun} {Inv : σ → Prop}
    {m : S2M σ τ α} {f : α → S2M σ τ β}
    (hm : S2Total run₀ Inv m) (hf : ∀ a, S2Total run₀ Inv (f a)) :
    S2Total run₀ Inv (m >>= f) := fun ds st h => by
  simp only [StateT.run_bind]
  exact LogTotal.bind (hm ds st h) fun ⟨⟨a, ds'⟩, st'⟩ h' => hf a ds' st' h'

private theorem S2Total.get_bind {σ τ α : Type} {run₀ : CliRun} {Inv : σ → Prop}
    {f : σ → S2M σ τ α} (hf : ∀ ds, Inv ds → S2Total run₀ Inv (f ds)) :
    S2Total run₀ Inv (MonadState.get >>= f) := fun ds st hInv => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  exact hf ds hInv ds st hInv

private theorem S2Total.liftGet {σ τ : Type} {run₀ : CliRun} {Inv : σ → Prop} :
    S2Total run₀ Inv (StateT.lift (get : StateT τ LogM τ) : S2M σ τ τ) :=
  fun _ _ h => LogTotal.pure h

private theorem S2Total.liftSet {σ τ : Type} {run₀ : CliRun} {Inv : σ → Prop} (st' : τ) :
    S2Total run₀ Inv (StateT.lift (set st' : StateT τ LogM PUnit) : S2M σ τ PUnit) :=
  fun _ _ h => LogTotal.pure h

private theorem S2Total.modify {σ τ : Type} {run₀ : CliRun} {Inv : σ → Prop}
    (f : σ → σ) (hf : ∀ ds, Inv ds → Inv (f ds)) :
    S2Total run₀ Inv (modify f : S2M σ τ PUnit) :=
  fun ds _ h => LogTotal.pure (hf ds h)

private theorem S2Total.ite {σ τ α : Type} {run₀ : CliRun} {Inv : σ → Prop}
    {c : Bool} {m₁ m₂ : S2M σ τ α}
    (h1 : c = true → S2Total run₀ Inv m₁) (h2 : ¬c = true → S2Total run₀ Inv m₂) :
    S2Total run₀ Inv (if c = true then m₁ else m₂) := by
  split_ifs with hc
  · exact h1 hc
  · exact h2 hc

private theorem S2Total.lift_prob {σ τ α : Type} {run₀ : CliRun} {Inv : σ → Prop} (p : ProbComp α) :
    S2Total run₀ Inv (StateT.lift (liftM p : StateT τ LogM α) : S2M σ τ α) := fun _ st h => by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure]
  change LogTotal run₀ _ (((MonadLift.monadLift p : LogM α) >>= fun a => Pure.pure (a, st)) >>= _)
  simp only [bind_assoc, pure_bind]
  exact LogTotal.bind (LogTotal.liftM (P := fun _ => True) fun _ _ => trivial) fun _ _ =>
    LogTotal.pure (P := fun r : (α × σ) × τ => Inv r.1.2) h

private theorem S2Total.lift_liftStateT {σ τ α : Type} {run₀ : CliRun} {Inv : σ → Prop}
    (m : StateT τ ProbComp α) :
    S2Total run₀ Inv (StateT.lift (liftStateT m) : S2M σ τ α) := fun _ _ h => by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure]
  exact LogTotal.bind (LogTotal.liftM (P := fun _ => True) fun _ _ => trivial) fun _ _ =>
    LogTotal.pure (P := fun r : (α × σ) × τ => Inv r.1.2) h

private theorem S2Total.bind_lift2 {σ τ α β : Type} {run₀ : CliRun} {Inv : σ → Prop} {P : α → Prop}
    {m : LogM α} (hm : LogTotal run₀ P m) {f : α → S2M σ τ β}
    (hf : ∀ a, P a → S2Total run₀ Inv (f a)) :
    S2Total run₀ Inv (StateT.lift (StateT.lift m) >>= f) := fun ds st hInv => by
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  exact LogTotal.bind hm fun a ha => hf a ha ds st hInv

private theorem S2Total.simulateQ {ι σ τ α : Type} {spec : OracleSpec ι}
    {run₀ : CliRun} {Inv : σ → Prop}
    (impl : QueryImpl spec (S2M σ τ)) (himpl : ∀ q, S2Total run₀ Inv (impl q))
    (oa : OracleComp spec α) :
    S2Total run₀ Inv (_root_.simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact fun _ _ hInv => LogTotal.pure hInv
  | query_bind q k ih =>
      intro ds st hInv
      rw [show ((_root_.simulateQ impl (liftM (OracleSpec.query q) >>= k)).run ds).run st =
        ((impl q).run ds).run st >>= fun ((a, ds'), st') => ((_root_.simulateQ impl (k a)).run ds').run st' by
        simp [simulateQ_bind, simulateQ_query, StateT.run_bind]]
      exact LogTotal.bind (himpl q ds st hInv) fun ⟨⟨a, ds'⟩, st'⟩ hInv' => ih a ds' st' hInv'

private theorem sessionVersion_of_tryDecrypt {W : PEParams} {addrs : Option Bytes}
    {msg : SignalMessage} {mt : MessageType} {rc : BitVec 256}
    {s s' : SessionState Bytes} {pt : Bytes}
    (hd : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W) addrs msg mt rc s = (.ok pt, s')) :
    s'.sessionVersion = s.sessionVersion :=
  (congrArg (fun x => x.2.sessionVersion) hd).symm.trans
    (tryDecryptFromRecord_sessionVersion_remoteIdentity W.C (pqxdhSpqrSession W) addrs msg mt rc s).1

private def PartyTotInv (P : Party) (n : Nat) (ekAPk : SignalPqxdh.Bytes) (s : KeygenCliPartyState) : Prop :=
  s.bin.party = P ∧
  s.paths = cliKeygenPartyPaths P n ∧
  ∃ st : PqParty,
    KeygenDirInv realPEParams P n st s.dir ∧
    (st.session = none → lastResortUses st = 0) ∧
    lastResortUses st ≤ 1 ∧
    (P = .B → s.bin.bytes.isEmpty = true → st.session = none) ∧
    (P = .B → ∀ x g, st.session = some (x, g) →
      x.aliceBaseKey = djbKey (u8Vec 32 ekAPk) ∧ g.session.sessionVersion = 4)

private def TotalInv (S : SignalPqxdh.Setup) (l : Nat) (ds : KeygenCliDriverState S l) : Prop :=
  (∀ u dir_u, (u, dir_u) ∈ ds.prinDirs →
    ∃ t : List.Vector (BitVec 8) (keygenTapeLen S.N_opk),
      let r := pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk t
      dir_u = cliKeygenReadBack (cliKeygenAllPaths S.N_opk)
        (filesOf (encodeKeygenOut realPEParams r.1 r.2 t.toList))) ∧
  (∀ bi ∈ ds.insts, ∀ gs, bi.gs = some gs →
    PartyTotInv .A S.N_opk bi.hdr.ekAPk (gs.st .A) ∧
    PartyTotInv .B S.N_opk bi.hdr.ekAPk (gs.st .B))

/-- Universal single-CLI-call step lemma covering `init`, `send`, and `recv`: discharges
`CliRunCallSilentAndTotal` and classifies `cliKeygenAfter` in both error and success outcomes. -/
private theorem cliKeygenStep_after {run₀ : CliRun} {X : UnreachedPqxdhPrimitives} {P : Party} {n : Nat}
    (hn : n ≤ 100) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    {st : PqParty} {dir extra : List (String × List (BitVec 8))}
    {cmd : Cmd} {coins stdin : List (BitVec 8)} {i₁ : Inputs}
    (hInv : KeygenDirInv realPEParams P n st dir)
    (hDom : KgSpecDom realPEParams i₁)
    (hargv : i₁.argv = cmd.argv) (hstdin : i₁.stdin = stdin)
    (hdirs : i₁.dirs = (cliKeygenDirInputs dir cmd extra coins stdin).dirs)
    (hcmd : ∀ a d, cmd = .init a d → d = bundleDir)
    (hfiles : i₁.files = encodeDir realPEParams st ++ extra ++ [(coinsFile, coins)])
    (hextra_kg : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1))
    (hextra_load : ∀ f ∈ extra,
      Arm64.hasLeadingSlash f.1 = false ∧ Arm64.hasDotDot f.1 = false ∧ f.2.length ≤ fileCapBytes)
    (hextra_npub : ∀ f ∈ extra, isPublicPath f.1 = false)
    (hextra_nbun : i₁.dirs = partyDirs → NoBundleFiles extra)
    (hcoins : coins.length ≤ fileCapBytes)
    (capFail : Bool) (modRes : Option (Option (PqParty × List (BitVec 8))))
    (hspec : run₀ i₁ =
      if capFail then some (.exited 2 [] (filesOf i₁.files))
      else some (pqxdhExpectedOutcome realPEParams i₁ modRes))
    (hInitOut : ∀ c out fs,
      pqxdhExpectedOutcome realPEParams i₁ modRes = .exited c out fs →
      (cliKeygenDirInputs dir cmd extra coins stdin).argv.head? = some "keygen" ∨
        (cliKeygenDirInputs dir cmd extra coins stdin).argv.head? = some "init" →
      out = [])
    (hOk : ∀ st' out', capFail = false → modRes = some (some (st', out')) →
      PqStep X realPEParams st st' ∧ lastResortUses st' ≤ 50000) :
    let i₂ := cliKeygenDirInputs dir cmd extra coins stdin
    ∃ o₂, run₀ i₂ = some o₂ ∧ CliRunCallSilentAndTotal run₀ i₂ ∧
      ((capFail = true ∨ modRes.join = none) →
        cliKeygenAfter P (cliKeygenPartyPaths P n) (some o₂) = none) ∧
      (∀ st' out', capFail = false → modRes = some (some (st', out')) →
        ∃ dir' x' g', st'.session = some (x', g') ∧
          cliKeygenAfter P (cliKeygenPartyPaths P n) (some o₂) =
            some (dir', encodeRecordUnderExtras (fun _ => x') g', out') ∧
          KeygenDirInv realPEParams P n st' dir') := by
  set i₂ := cliKeygenDirInputs dir cmd extra coins stdin
  obtain ⟨o₁, o₂, ho₁, ho₂, hODRE⟩ := keygenRun_via_hDir hDir hInv hDom hargv hstdin hdirs hcmd hfiles
    hextra_kg hextra_load hextra_nbun hcoins
  have ho₁_eq : o₁ =
      if capFail then .exited 2 [] (filesOf i₁.files)
      else pqxdhExpectedOutcome realPEParams i₁ modRes := by
    have h1 := ho₁.symm.trans hspec
    cases capFail
    all_goals exact Option.some.inj h1
  have hsil : CliRunCallSilentAndTotal run₀ i₂ := by
    unfold CliRunCallSilentAndTotal
    rw [ho₂]
    cases o₁ with
    | aborted =>
        cases o₂ with
        | aborted => trivial
        | exited _ _ _ => cases hODRE
    | exited c₁ out₁ fs₁ =>
        cases o₂ with
        | aborted => cases hODRE
        | exited c₂ out₂ fs₂ =>
            obtain ⟨rfl, rfl, _, _⟩ := hODRE
            cases capFail with
            | true =>
                cases ho₁_eq
                exact ⟨fun _ => rfl, fun _ => rfl⟩
            | false =>
                refine ⟨fun hc' => ?_, hInitOut c₁ out₁ fs₁ ho₁_eq.symm⟩
                rcases modRes with _ | (_ | ⟨_, _⟩)
                all_goals simp only [pqxdhExpectedOutcome, observe, Option.map_none, Option.map_some] at ho₁_eq
                all_goals cases ho₁_eq
                · rfl
                · exact absurd rfl hc'
  have hkeys₁ : ∀ f ∈ i₁.files, IsKeygenFsKey (Arm64.normalizePath f.1) := fun f hf => by
    rw [hfiles] at hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with (h1 | h2) | rfl
    · exact isKeygenFsKey_encodeDir realPEParams st f h1
    · exact hextra_kg f h2
    · exact isKeygenFsKey_coinsFile
  have hkeysD : ∀ f ∈ dir, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => isKeygenFsKey_cliKeygenPartyPaths P n f.1 (hInv.2.2.1 f hf).1
  refine ⟨o₂, ho₂, hsil, fun hfail => ?_, fun st' out' hcap hmod => ?_⟩
  · refine cliKeygenAfter_of_nonZero_outcome (P := P) (n := n) (ho₁_eq ▸ hODRE) fun out fs h0 => ?_
    cases hcap : capFail with
    | true =>
        rw [hcap] at h0
        cases h0
    | false =>
        rw [hcap] at h0 hfail
        rcases hmod : modRes with _ | (_ | _)
        case some.some => simp [hmod] at hfail
        all_goals
          rw [hmod] at h0
          cases h0
  · rw [hcap, hmod] at ho₁_eq
    simp only [Bool.false_eq_true, ↓reduceIte, pqxdhExpectedOutcome, observe, Option.map_some] at ho₁_eq
    obtain ⟨hstep, hlr'⟩ := hOk st' out' hcap hmod
    exact cliKeygenAfter_of_pqStep (i₁ := i₁) (i₂ := i₂) hn hInv hstep hlr' hkeys₁
      (fun p hp => filesOf_append_nonPublic_eq hkeysD hextra_kg hextra_npub hp) (ho₁_eq ▸ hODRE)

private theorem logTotal_cliKeygenSendM {run₀ : CliRun} {X : UnreachedPqxdhPrimitives} {n ℓ : Nat}
    {P : Party} {ekAPk : SignalPqxdh.Bytes}
    (hn : n ≤ 100) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (hℓ : ℓ < 10 ^ 6) (hSpec : CliSpecPqxdh run₀ X realPEParams)
    {s : KeygenCliPartyState} (hs : PartyTotInv P n ekAPk s) (m : Plain ℓ) (rs : BitVec 512) :
    LogTotal run₀ (fun out => PartyTotInv P n ekAPk out.1)
      (cliKeygenSendM (cliKeygenRunLogged run₀) s m.toList rs) := by
  obtain ⟨hparty, hpaths, st, hInv, hlr0, hlr1, hempB, hbob⟩ := hs
  let rVec : List.Vector (BitVec 8) 64 := ⟨coinBytes rs, coinBytes_length rs⟩
  have hmlen := m.toList_length
  have hmlt : m.toList.length < 2 ^ 32 := by omega
  have hspec_eq := (hSpec st hInv.2.1).2.1 m.toList rVec hmlt
  simp only [show ¬ (m.toList.length > stdinCapBytes) by
      unfold stdinCapBytes
      omega,
    show ¬ (m.toList.length > maxPlaintextBytes) by
      unfold maxPlaintextBytes
      omega, ↓reduceIte] at hspec_eq
  have hSendPres : ∀ st' out, pqSendModel realPEParams st m.toList rVec.toList = some (some (st', out)) →
      lastResortUses st' = lastResortUses st ∧
      (∀ x g, st'.session = some (x, g) →
        ∃ g₀, st.session = some (x, g₀) ∧ g.session.sessionVersion = g₀.session.sessionVersion) := fun st' out h => by
    unfold pqSendModel at h
    rcases hs0 : st.session with _ | ⟨x, g⟩
    · simp [hs0] at h
    rcases he : SessionState.messageEncrypt realPEParams.C protoSignalCodec (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).sendAddrs g.party) m.toList rVec.toList g.session with ⟨e | msg, s'⟩
    · simp only [hs0, he] at h
      cases e
      all_goals simp at h
    rcases hr : g.session.remoteIdentity with _ | k
    · simp [hs0, he, hr] at h
    simp only [hs0, he, hr] at h
    split_ifs at h
    · simp at h
    all_goals
      rcases Prod.mk.inj (Option.some.inj (Option.some.inj h)) with ⟨rfl, _⟩
      refine ⟨rfl, fun _ _ h' => ?_⟩
      rcases Option.some.inj h' with ⟨rfl, rfl⟩
      refine ⟨g, rfl, ?_⟩
      unfold SessionState.messageEncrypt at he
      rcases hf : Mut.exec OutgoingTripleRatchet.fromSessionState g.session with ⟨_ | o, _⟩
      · simp [hf] at he
      rcases he2 : Mut.exec
          (OutgoingTripleRatchet.encrypt realPEParams.C protoSignalCodec (pqxdhSpqrSession realPEParams) m.toList
            (g.session.encryptAddresses ((pqxdhSessionParams realPEParams).sendAddrs g.party)) rVec.toList) o
        with ⟨_ | _, _⟩
      · simp [hf, he2] at he
      simp only [hf, he2, Prod.mk.injEq, Except.ok.injEq] at he
      rcases he with ⟨-, rfl⟩
      unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState at hf
      dsimp only [Mut.exec, ExceptT.run, StateT.run,
        bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind, pure, ExceptT.pure,
        get, getThe, MonadStateOf.get, StateT.get, modifyGet, MonadStateOf.modifyGet,
        ExceptT.lift, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
        liftM, Functor.map, StateT.map] at hf
      cases hsc : g.session.senderChain with
      | none => simp [hsc, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, Pure.pure, StateT.pure] at hf
      | some sc =>
        simp only [hsc, StateT.bind, StateT.map, StateT.modifyGet, StateT.get,
          ExceptT.bindCont, pure_bind] at hf
        split_ifs at hf
        · simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, Pure.pure, StateT.pure,
            StateT.bind, ExceptT.bindCont] at hf
          cases hf
        · cases hrem : g.session.remoteIdentity with
          | none => simp [hrem, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, Pure.pure, StateT.pure] at hf
          | some rem =>
            simp only [hrem, StateT.pure, Pure.pure, Prod.mk.injEq, Except.ok.injEq] at hf
            exact hf.2 ▸ rfl
  obtain ⟨o₂, ho₂, hsil, hnone, hsome⟩ := cliKeygenStep_after (X := X) hn hDir
    (cmd := .send (keygenPartyAddress s.bin.party.other)) (extra := []) (coins := coinBytes rs)
    (stdin := m.toList) (i₁ := pqSendInputs realPEParams st m.toList rVec) hInv
    ⟨st, hInv.2.1, Or.inr (Or.inl ⟨m.toList, rVec, hmlt, rfl⟩)⟩
    (by simp [pqSendInputs, pqInputs, hInv.1.1, hparty, keygenPartyAddress, partyAddress])
    rfl rfl (fun _ _ h => nomatch h) rfl (by simp) (by simp) (by simp) (fun _ => by simp [NoBundleFiles])
    (by
      rw [coinBytes_length]
      decide) false (pqSendModel realPEParams st m.toList rVec.toList)
    hspec_eq (fun _ _ _ _ h => by simp [cliKeygenDirInputs, Cmd.argv] at h)
    fun st' wire _ hmod => by
      have hlr_eq := (hSendPres st' wire hmod).1
      refine ⟨PqStep.send m.toList rVec st' wire hmlt hmod, ?_⟩
      omega
  unfold cliKeygenSendM
  rw [map_eq_pure_bind]
  refine LogTotal.bind (LogTotal.runLogged (P := fun out => out = some o₂) hsil ho₂) fun out hout =>
    LogTotal.pure ?_
  rw [hout, hparty, hpaths]
  rcases hmod : pqSendModel realPEParams st m.toList rVec.toList with _ | (_ | ⟨st', wire⟩)
  case some.some =>
    obtain ⟨hlr_eq, hsess_pres⟩ := hSendPres st' wire hmod
    obtain ⟨dir', x', g', hs', hafter, hInv'⟩ := hsome st' wire rfl hmod
    rw [hafter]
    refine ⟨rfl, rfl, st', hInv', fun h' => ?_, ?_, fun _ he => ?_, fun hB x g hg => ?_⟩
    · simp [hs'] at h'
    · omega
    · simp [encodeRecordX_isEmpty_eq_false] at he
    · obtain ⟨g₀, hg₀, hv⟩ := hsess_pres x g hg
      obtain ⟨hb1, hb2⟩ := hbob hB x g₀ hg₀
      exact ⟨hb1, hv.trans hb2⟩
  all_goals
    rw [hnone (Or.inr (by simp [hmod]))]
    exact ⟨hparty, hpaths, st, hInv, hlr0, hlr1, hempB, hbob⟩

private theorem logTotal_cliKeygenRecvM_core {run₀ : CliRun} {X : UnreachedPqxdhPrimitives} {n ℓ : Nat}
    {P : Party} {ekAPk : SignalPqxdh.Bytes}
    {st : PqParty} {s : KeygenCliPartyState} {c : Bytes} {rc : BitVec 256}
    (hn : n ≤ 100) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (hparty : s.bin.party = P) (hpaths : s.paths = cliKeygenPartyPaths P n)
    (hInv : KeygenDirInv realPEParams P n st s.dir)
    (hDom : KgSpecDom realPEParams (pqRecvInputs realPEParams st c rc))
    (modRes : Option (Option (PqParty × List (BitVec 8))))
    (hspec : run₀ (pqRecvInputs realPEParams st c rc) =
      if c.length > stdinCapBytes then some (.exited 2 [] (filesOf (pqRecvInputs realPEParams st c rc).files))
      else some (pqxdhExpectedOutcome realPEParams (pqRecvInputs realPEParams st c rc) modRes))
    (hOk : ∀ st' pt, modRes = some (some (st', pt)) →
      PqStep X realPEParams st st' ∧
      lastResortUses st' ≤ 1 ∧
      (P = .B → ∀ x g, st'.session = some (x, g) →
        x.aliceBaseKey = djbKey (u8Vec 32 ekAPk) ∧ g.session.sessionVersion = 4)) :
    LogTotal run₀ (fun opt => ∀ res, opt = some res → PartyTotInv P n ekAPk res.1)
      (padRecv ℓ <$> cliKeygenRecvM (cliKeygenRunLogged run₀) s c rc) := by
  obtain ⟨o₂, ho₂, hsil, hnone, hsome⟩ := cliKeygenStep_after (X := X) hn hDir
    (cmd := .recv (keygenPartyAddress s.bin.party.other)) (extra := []) (coins := keyToBytes32 rc)
    (stdin := c) (i₁ := pqRecvInputs realPEParams st c rc) hInv hDom
    (by simp [pqRecvInputs, pqInputs, hInv.1.1, hparty, keygenPartyAddress, partyAddress])
    rfl rfl (fun _ _ h => nomatch h) rfl (by simp) (by simp) (by simp) (fun _ => by simp [NoBundleFiles])
    (by simp [keyToBytes32, fileCapBytes]) (decide (c.length > stdinCapBytes)) modRes
    (by simpa only [decide_eq_true_eq] using hspec)
    (fun _ _ _ _ h => by simp [cliKeygenDirInputs, Cmd.argv] at h)
    fun st' pt _ hmod => by
      have ⟨hstep, hlr', _⟩ := hOk st' pt hmod
      refine ⟨hstep, ?_⟩
      omega
  unfold cliKeygenRecvM
  rw [map_eq_pure_bind, map_eq_pure_bind, bind_assoc]
  refine LogTotal.bind (LogTotal.runLogged (P := fun out => out = some o₂) hsil ho₂) fun out hout => ?_
  simp only [pure_bind]
  refine LogTotal.pure ?_
  rw [hout, hparty, hpaths]
  have hNoneRes : cliKeygenAfter P (cliKeygenPartyPaths P n) (some o₂) = none →
      ∀ (f : _ → KeygenCliPartyState × Nat × Nat × Bytes) res,
        padRecv ℓ ((cliKeygenAfter P (cliKeygenPartyPaths P n) (some o₂)).map f) = some res →
        PartyTotInv P n ekAPk res.1 := fun h _ _ hres => by
    rw [h] at hres
    cases hres
  cases hcap : decide (c.length > stdinCapBytes) with
  | true => exact hNoneRes (hnone (Or.inl hcap)) _
  | false =>
      rcases hmod : modRes with _ | (_ | ⟨st', pt⟩)
      case some.some =>
        obtain ⟨_, hlr', hbob'⟩ := hOk st' pt hmod
        obtain ⟨dir', x', g', hs', hafter, hInv'⟩ := hsome st' pt hcap hmod
        rw [hafter]
        intro res hres
        simp only [padRecv, Option.map_some, Option.some.injEq] at hres
        split at hres
        all_goals
          subst hres
          refine ⟨rfl, rfl, st', hInv', fun h' => ?_, hlr', fun _ he => ?_, hbob'⟩
          · simp [hs'] at h'
          · simp [encodeRecordX_isEmpty_eq_false] at he
      all_goals exact hNoneRes (hnone (Or.inr (by simp [hmod]))) _

private theorem logTotal_cliKeygenReceiveM {run₀ : CliRun} {X : UnreachedPqxdhPrimitives} {n ℓ : Nat}
    {P : Party}
    (hn : n ≤ 100) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr)
    {s : KeygenCliPartyState} (hs : PartyTotInv P n hdr.ekAPk s) (c : Bytes) (rc : BitVec 256) :
    LogTotal run₀ (fun opt => ∀ res, opt = some res → PartyTotInv P n hdr.ekAPk res.1)
      (cliKeygenReceiveM (cliKeygenRunLogged run₀) ℓ regIdA hdr s c rc) := by
  obtain ⟨hparty, hpaths, st, hInv, hlr0, hlr1, hempB, hbob⟩ := hs
  have hcall_whisper : c.head? = some wireWhisper → c.length < 2 ^ 32 →
      LogTotal run₀ (fun opt => ∀ res, opt = some res → PartyTotInv P n hdr.ekAPk res.1)
        (padRecv ℓ <$> cliKeygenRecvM (cliKeygenRunLogged run₀) s c rc) := by
    intro hw hshort
    rcases c with _ | ⟨hd, tl⟩
    · cases hw
    obtain rfl := Option.some.inj hw
    have hblt : tl.length < 2 ^ 32 := by
      simp only [List.length_cons] at hshort
      omega
    refine logTotal_cliKeygenRecvM_core (X := X) hn hDir hparty hpaths hInv
      ⟨st, hInv.2.1, Or.inr (Or.inr (Or.inl ⟨tl, rc, hblt, rfl⟩))⟩
      (pqRecvWhisperModel realPEParams st tl rc)
      ((hSpec st hInv.2.1).2.2.1 tl rc hblt) fun st' pt hmod => ?_
    have hstep := PqStep.recvWhisper (X := X) tl rc st' pt hblt hmod
    unfold pqRecvWhisperModel pqxdhSessionDecryptModel at hmod
    rcases hs0 : st.session with _ | ⟨x₀, g₀⟩
    · simp [hs0] at hmod
    rcases ht : SignalMessage.tryFrom protoSignalCodec tl with _ | msg
    · simp [hs0, ht] at hmod
    rcases hd' : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).expectedAddrs g₀.party) msg .whisper rc g₀.session with ⟨e | pt', s'⟩
    · simp only [hs0, ht, hd'] at hmod
      cases e
      all_goals simp at hmod
    rcases hr : s'.remoteIdentity with _ | k
    · simp [hs0, ht, hd', hr] at hmod
    simp only [hs0, ht, hd', hr] at hmod
    split_ifs at hmod
    · simp at hmod
    rcases Prod.mk.inj (Option.some.inj (Option.some.inj hmod)) with ⟨rfl, _⟩
    refine ⟨hstep, hlr1, fun hB x g hg => ?_⟩
    rcases Option.some.inj hg with ⟨rfl, rfl⟩
    obtain ⟨hb1, hb2⟩ := hbob hB x₀ g₀ hs0
    exact ⟨hb1, (sessionVersion_of_tryDecrypt hd').trans hb2⟩
  have hcall_nonZero : KgSpecDom realPEParams (pqRecvInputs realPEParams st c rc) →
      (run₀ (pqRecvInputs realPEParams st c rc) =
        if c.length > stdinCapBytes then some (.exited 2 [] (filesOf (pqRecvInputs realPEParams st c rc).files))
        else some (.exited 1 [] (filesOf (pqRecvInputs realPEParams st c rc).files))) →
      LogTotal run₀ (fun opt => ∀ res, opt = some res → PartyTotInv P n hdr.ekAPk res.1)
        (padRecv ℓ <$> cliKeygenRecvM (cliKeygenRunLogged run₀) s c rc) := fun hDom hsp =>
    logTotal_cliKeygenRecvM_core (X := X) hn hDir hparty hpaths hInv hDom (some none) hsp fun _ _ h => nomatch h
  unfold cliKeygenReceiveM
  by_cases hlen : cliKeygenLenOk c = true
  · simp only [hlen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hshort : c.length < 2 ^ 32 := by
      unfold cliKeygenLenOk shortCiphertext at hlen
      exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hlen).1
    cases hP : s.bin.party with
    | A =>
        have hPA : P = .A := hparty.symm.trans hP
        subst hPA
        by_cases hpre : (c.head? == some msgTypePreKey) = true
        · simp only [hpre, ↓reduceIte]
          exact LogTotal.pure (fun _ h => nomatch h)
        · simp only [hpre, Bool.false_eq_true, ↓reduceIte]
          have hnp : c.head? ≠ some wirePrekey := fun h => hpre (beq_iff_eq.mpr h)
          by_cases hw : c.head? = some wireWhisper
          · exact hcall_whisper hw hshort
          · exact hcall_nonZero
              ⟨st, hInv.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rc, hshort, hw, hnp, rfl⟩))))⟩
              ((hSpec st hInv.2.1).2.2.2.2.1 c rc hshort hw hnp)
    | B =>
        have hPB : P = .B := hparty.symm.trans hP
        subst hPB
        cases hdec : bhDecodePreKeyMsgE c with
        | none =>
            dsimp only
            split_ifs with hmal h1 h2
            · obtain ⟨body, hc_eq, hrej⟩ := pksmRejectedAt_of_bhMalformedPreKeyForBob (st := st)
                hmal (fun he => hempB rfl (by simpa using he)) (fun _ => hbob rfl)
              have hblt : body.length < 2 ^ 32 := by
                rw [hc_eq] at hshort
                simp at hshort
                omega
              exact hcall_nonZero
                ⟨st, hInv.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨body, rc, hblt, hrej, hc_eq.symm ▸ rfl⟩))))⟩
                (hc_eq ▸ (hSpec st hInv.2.1).2.2.2.2.2 body rc hblt hrej)
            · exact LogTotal.pure (fun _ h => nomatch h)
            · exact hcall_whisper (beq_iff_eq.mp h2) hshort
            · exact LogTotal.pure (fun _ h => nomatch h)
        | some m =>
            dsimp only
            have hm_c : c = wirePrekey :: m.bytes := (bhDecodePreKeyMsgE_eq_some_imp_kg hdec).1
            have hm_len : m.inner.length + 2048 < 2 ^ 32 := by
              unfold cliKeygenLenOk at hlen
              rw [hdec] at hlen
              exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hlen).2
            have hcall_prekey : m.baseKey = u8Vec 32 hdr.ekAPk →
                LogTotal run₀ (fun opt => ∀ res, opt = some res → PartyTotInv .B n hdr.ekAPk res.1)
                  (padRecv ℓ <$> cliKeygenRecvM (cliKeygenRunLogged run₀) s c rc) := fun hbk => by
              have hmatch : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m := fun x g hs =>
                let ⟨hb1, hb2⟩ := hbob rfl x g hs
                ⟨hb1.trans (congrArg djbKey hbk.symm), hb2⟩
              rw [hm_c]
              refine logTotal_cliKeygenRecvM_core (X := X) hn hDir hparty hpaths hInv
                ⟨st, hInv.2.1, Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rc, hm_len, hmatch, rfl⟩)))⟩
                (pqRecvPrekeyModel X realPEParams st m rc)
                ((hSpec st hInv.2.1).2.2.2.1 m rc hm_len hmatch) fun st' pt hmod => ?_
              have hstep := PqStep.recvPrekey m rc st' pt hm_len hmatch hmod
              unfold pqRecvPrekeyModel at hmod
              rcases htf : SignalMessage.tryFrom protoSignalCodec m.inner with _ | inner
              · simp [htf] at hmod
              simp only [htf] at hmod
              split_ifs at hmod
              · simp at hmod
              rcases hs0 : st.session with _ | ⟨x₀, g₀⟩
              · simp only [hs0] at hmod
                rcases hpk : preKeysNamedBy st m with _ | k
                · simp [hpk] at hmod
                rcases hr : recvPrekeyState X realPEParams st.party st.me k m rc with _ | _ | ⟨x, g, pt'⟩
                · simp [hpk, hr] at hmod
                · simp [hpk, hr] at hmod
                rcases hmk : markKyberUsed st m with _ | st1
                · simp [hpk, hr, hmk] at hmod
                simp only [hpk, hr, hmk, Option.some.injEq, Prod.mk.injEq] at hmod
                rcases hmod with ⟨rfl, -⟩
                have hlr_rm : lastResortUses
                    { removeOpk st1 m with
                      peerId := some ⟨⟨m.idPub⟩⟩
                      session := some (x, g) } = lastResortUses st1 := by
                  unfold removeOpk
                  cases m.opkId
                  all_goals rfl
                have hsum_le : ∀ (l : List (BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32)))
                    (k : BitVec 32) (u : BitVec 32 × List.Vector (BitVec 8) 32), (l.map Prod.fst).Nodup →
                    ((l.map fun (i, kk, s) => if i = k then (i, kk, s ++ [u]) else (i, kk, s)).map
                        (fun x => x.2.2.length)).sum ≤ (l.map (fun x => x.2.2.length)).sum + 1 := fun l k u => by
                  induction l with
                  | nil => exact fun _ => Nat.zero_le _
                  | cons hd tl ih =>
                    intro hnd_l
                    rcases hd with ⟨i, kk, s⟩
                    rw [List.map_cons, List.nodup_cons] at hnd_l
                    simp only [List.map_cons, List.sum_cons]
                    by_cases hik : i = k
                    · subst hik
                      simp only [↓reduceIte]
                      rw [List.map_congr_left (g := id) fun x hx => by
                        have hne : x.1 ≠ i := fun h => hnd_l.1 (List.mem_map.mpr ⟨x, hx, h⟩)
                        simp [hne], List.map_id]
                      simp only [List.length_append, List.length_singleton]
                      omega
                    · simp only [hik, ↓reduceIte]
                      exact Nat.add_le_add_left (ih hnd_l.2) s.length
                have hlr_mk : lastResortUses st1 ≤ lastResortUses st + 1 := by
                  unfold markKyberUsed at hmk
                  split at hmk
                  · exact Option.some.inj hmk ▸ Nat.le_succ _
                  · split at hmk
                    · cases hmk
                    · split_ifs at hmk
                      exact Option.some.inj hmk ▸ hsum_le st.kyberLastResort m.kpkId (m.spkId, m.baseKey)
                        hInv.2.1.2.2.2.2.2
                have hlr0' := hlr0 hs0
                refine ⟨hstep, ?_, fun _ x' g' h' => ?_⟩
                · rw [hlr_rm]
                  omega
                rcases Option.some.inj h' with ⟨rfl, rfl⟩
                unfold recvPrekeyState at hr
                simp only [htf] at hr
                split_ifs at hr
                · cases hr
                rcases hacc : SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams)
                    (acceptInput realPEParams st.me k m) with _ | dk
                · simp [hacc] at hr
                simp only [hacc] at hr
                split at hr
                · rename_i pt'' s' hd
                  simp only [Option.some.injEq, Prod.mk.injEq] at hr
                  rcases hr with ⟨rfl, rfl, -⟩
                  exact ⟨congrArg djbKey hbk, sessionVersion_of_tryDecrypt hd⟩
                · cases hr
                · cases hr
              · simp only [hs0] at hmod
                split_ifs at hmod
                · cases hmod
                · rcases hd : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
                      ((pqxdhSessionParams realPEParams).expectedAddrs g₀.party) inner .preKey rc g₀.session
                    with ⟨e | pt', s'⟩
                  · rw [hd] at hmod
                    cases e
                    all_goals simp at hmod
                  simp only [hd, Option.some.injEq, Prod.mk.injEq] at hmod
                  rcases hmod with ⟨rfl, -⟩
                  refine ⟨hstep, hlr1, fun _ x g hg => ?_⟩
                  rcases Option.some.inj hg with ⟨rfl, rfl⟩
                  obtain ⟨hb1, hb2⟩ := hbob rfl x₀ g₀ hs0
                  exact ⟨hb1, (sessionVersion_of_tryDecrypt hd).trans hb2⟩
                · cases hmod
            split_ifs with h1 h2 h3
            · have heq_c : c = wirePrekey :: (bhExpectedPreKeyMsg regIdA hdr m.inner).bytes := eq_of_beq h2
              rw [heq_c, bhDecodePreKeyMsgE_wirePrekey_kg] at hdec
              exact hcall_prekey (Option.some.inj hdec ▸ rfl)
            · exact LogTotal.pure (fun _ h => nomatch h)
            · have hek : vecU8 m.baseKey = hdr.ekAPk :=
                congrArg SignalPqxdh.HandshakeHdr.ekAPk (eq_of_beq h3)
              exact hcall_prekey (by rw [← hek, u8Vec_vecU8])
            · exact LogTotal.pure (fun _ h => nomatch h)
  · simp only [Bool.not_eq_true] at hlen
    simp only [hlen, Bool.not_false, ↓reduceIte]
    exact LogTotal.pure (fun _ h => nomatch h)

private theorem logTotal_cliOracleImplRM {run₀ : CliRun} {X : UnreachedPqxdhPrimitives} {n ℓ qep : Nat} {Pt : Type}
    (hn : n ≤ 100) (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (hℓ : ℓ < 10 ^ 6) (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr)
    (gs : GameState KeygenCliPartyState (Plain ℓ) Bytes)
    (hA : PartyTotInv .A n hdr.ekAPk (gs.st .A))
    (hB : PartyTotInv .B n hdr.ekAPk (gs.st .B))
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) :
    let scheme := cliKeygenSchemeM (cliKeygenRunLogged run₀) ℓ regIdA hdr (gs.st .A) (gs.st .B)
    let cfg := cliKeygenConfigSpkS (Msg := Plain ℓ) decT encT
    LogTotal run₀ (fun r => PartyTotInv .A n hdr.ekAPk (r.2.st .A) ∧ PartyTotInv .B n hdr.ekAPk (r.2.st .B))
      ((cliOracleImplRM KeygenCliPartyState.bin scheme (2 + 1) qep cfg q).run gs) := by
  let PInv {α : Type} : α × GameState KeygenCliPartyState (Plain ℓ) Bytes → Prop :=
    fun r => PartyTotInv .A n hdr.ekAPk (r.2.st .A) ∧ PartyTotInv .B n hdr.ekAPk (r.2.st .B)
  have hP_inv : ∀ P : Party, PartyTotInv P n hdr.ekAPk (gs.st P) := fun P => by
    cases P
    · exact hA
    · exact hB
  have hupd_st : ∀ {s s' : GameState KeygenCliPartyState (Plain ℓ) Bytes} {P : Party} {st' : KeygenCliPartyState},
      s'.st = Function.update s.st P st' →
      PartyTotInv .A n hdr.ekAPk (s.st .A) → PartyTotInv .B n hdr.ekAPk (s.st .B) →
      PartyTotInv P n hdr.ekAPk st' →
      PartyTotInv .A n hdr.ekAPk (s'.st .A) ∧ PartyTotInv .B n hdr.ekAPk (s'.st .B) := fun {_ _ P _} hst ha hb hp => by
    rw [hst]
    cases P
    · refine ⟨?_, ?_⟩
      · simpa [Function.update] using hp
      · simpa [Function.update] using hb
    · refine ⟨?_, ?_⟩
      · simpa [Function.update] using ha
      · simpa [Function.update] using hp
  have hep_st : ∀ (s s₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes) (P : Party) (bad : Bool),
      s.epMgmt (2 + 1) qep P bad = some s₁ → s₁.st = s.st := fun s s₁ P bad h => by
    unfold GameState.epMgmt at h
    split_ifs at h
    all_goals simp at h
    all_goals exact h ▸ rfl
  have hsend_step : ∀ (P : Party) (s₁ : GameState KeygenCliPartyState (Plain ℓ) Bytes)
      (m : Plain ℓ) (rs : BitVec 512) (isChall : Bool), s₁.st = gs.st →
      LogTotal run₀ PInv
        (cliKeygenSendM (cliKeygenRunLogged run₀) (s₁.st P) m.toList rs >>= fun out =>
          Pure.pure (some out.2, s₁.record (2 + 1) P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isChall)) :=
    fun P s₁ m rs _ hst =>
      LogTotal.bind (logTotal_cliKeygenSendM hn hDir hℓ hSpec (hst ▸ hP_inv P) m rs) fun _ hout =>
        LogTotal.pure (hupd_st rfl (hst ▸ hA) (hst ▸ hB) hout)
  have hrecv_bind : ∀ {α : Type} (P : Party) (c : Bytes)
      (k : Option (KeygenCliPartyState × Nat × Nat × Plain ℓ) →
        LogM (α × GameState KeygenCliPartyState (Plain ℓ) Bytes)),
      (∀ opt, (∀ res, opt = some res → PartyTotInv P n hdr.ekAPk res.1) → LogTotal run₀ PInv (k opt)) →
      LogTotal run₀ PInv
        ((MonadLift.monadLift ($ᵗ BitVec 256) : LogM (BitVec 256)) >>= fun rc =>
          cliKeygenReceiveM (cliKeygenRunLogged run₀) ℓ regIdA hdr (gs.st P) c rc >>= k) := fun P c k hk =>
    LogTotal.bind (LogTotal.liftM (P := fun _ => True) fun _ _ => trivial) fun rc _ =>
      LogTotal.bind (logTotal_cliKeygenReceiveM hn hDir hSpec regIdA hdr (hP_inv P) c rc) hk
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · -- transmitRM
    dsimp only [cliOracleImplRM, QueryImpl.add_apply, transmitRM]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · exact LogTotal.pure ⟨hA, hB⟩
    · exact LogTotal.pure ⟨hA, hB⟩
    · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine LogTotal.bind (LogTotal.liftM (P := fun _ => True) fun _ _ => trivial) fun x _ => ?_
      cases hep : gs.epMgmt (2 + 1) qep P x.2 with
      | none => exact LogTotal.pure ⟨hA, hB⟩
      | some s₁ =>
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
          exact hsend_step P s₁ m x.1 false (hep_st gs s₁ P x.2 hep)
  · -- challRM
    dsimp only [cliOracleImplRM, QueryImpl.add_apply, challRM]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · exact LogTotal.pure ⟨hA, hB⟩
    · exact LogTotal.pure ⟨hA, hB⟩
    all_goals
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine LogTotal.bind (LogTotal.liftM (P := fun _ => True) fun _ _ => trivial) fun x _ => ?_
      cases hep : gs.epMgmt (2 + 1) qep P x.2 with
      | none => exact LogTotal.pure ⟨hA, hB⟩
      | some s₁ =>
          by_cases hch : (!(s₁.safeCh (2 + 1) P) ||
              !(cliKeygenConfigSpkS (Msg := Plain ℓ) decT encT).base.challAllowedIn (s₁.epoch P)) = true
          · simp only [hch, ↓reduceIte, StateT.run_pure]
            exact LogTotal.pure ⟨hA, hB⟩
          · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
              StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
            exact hsend_step P s₁ _ x.1 true (hep_st gs s₁ P x.2 hep)
  · -- deliverRM
    dsimp only [cliOracleImplRM, QueryImpl.add_apply, deliverRM]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · exact LogTotal.pure ⟨hA, hB⟩
    cases gs.inTransit P.other c with
    | none => exact LogTotal.pure ⟨hA, hB⟩
    | some _ =>
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        refine hrecv_bind P c _ fun opt hopt => ?_
        rcases opt with _ | ⟨_, _, _, _⟩
        all_goals
          dsimp only
          split_ifs
          all_goals
            simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
            first
            | exact LogTotal.pure ⟨hA, hB⟩
            | exact LogTotal.pure (hupd_st rfl hA hB (hopt _ rfl))
  · -- injectRM
    dsimp only [cliOracleImplRM, QueryImpl.add_apply, injectRM]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · exact LogTotal.pure ⟨hA, hB⟩
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine hrecv_bind P c _ fun opt hopt => ?_
    rcases opt with _ | ⟨_, _, _, _⟩
    · exact LogTotal.pure ⟨hA, hB⟩
    · dsimp only
      split_ifs
      all_goals
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        first
        | exact LogTotal.pure ⟨hA, hB⟩
        | exact LogTotal.pure (hupd_st rfl hA hB (hopt _ rfl))
  · -- corrR
    dsimp only [cliOracleImplRM, QueryImpl.add_apply, liftStateT]
    refine LogTotal.liftM fun ⟨_, gs'⟩ hmem => ?_
    change (_, gs') ∈ support ((Option.map KeygenCliPartyState.bin <$> corrR _ P).run gs) at hmem
    rw [StateT.run_map, support_map, Set.mem_image] at hmem
    rcases hmem with ⟨⟨_, gs''⟩, h1, h2⟩
    injection h2 with _ hgs_eq
    subst hgs_eq
    unfold corrR at h1
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
    split_ifs at h1
    all_goals simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
    all_goals exact h1.2 ▸ ⟨hA, hB⟩

private theorem s2Total_cliDrvKeygenStartM {run₀ : CliRun}
    {X : UnreachedPqxdhPrimitives} {S : SignalPqxdh.Setup} {ℓ : Nat}
    (hNopk : S.N_opk ≤ 100)
    (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (P : SignalPqxdh.Primitives) (mode : BHDrvMode S) (sid : SignalPqxdh.SessionId S) :
    S2Total run₀ (TotalInv S ℓ) (cliDrvKeygenStartM S ℓ P (cliKeygenRunLogged run₀) mode sid) := by
  unfold cliDrvKeygenStartM
  refine S2Total.get_bind fun ds hInv => ?_
  cases keygenDrvGuard ds sid
  · exact S2Total.pure _
  rename_i g
  rcases g with ⟨hdr, bnd, u_resp, j_resp⟩
  dsimp only
  refine S2Total.bind S2Total.liftGet fun st0 =>
    S2Total.bind (S2Total.lift_prob _) fun ⟨resp1, st1⟩ => ?_
  cases resp1
  all_goals try exact S2Total.pure _
  dsimp only
  refine S2Total.bind (S2Total.lift_prob _) fun ⟨resp2, st⟩ => ?_
  cases resp2
  all_goals try exact S2Total.pure _
  rename_i spkSk
  dsimp only
  refine S2Total.bind (S2Total.lift_prob _) fun t_dr => ?_
  cases ds.initTapes.find? (fun x => x.1 == sid)
  · exact S2Total.pure _
  rename_i initRec
  rcases initRec with ⟨_, u_init, _, t_init⟩
  dsimp only
  cases hA_find : ds.prinDirs.find? (fun x => x.1 == u_init)
  · exact S2Total.pure _
  rename_i pA
  rcases pA with ⟨uA', dirA_raw⟩
  dsimp only
  cases hB_find : ds.prinDirs.find? (fun x => x.1 == u_resp)
  · exact S2Total.pure _
  rename_i pB
  rcases pB with ⟨uB', dirB_raw⟩
  dsimp only
  refine S2Total.ite (fun _ => S2Total.pure _) fun _ => ?_
  cases ds.prinRegIds.find? (fun x => x.1 == u_init)
  · exact S2Total.pure _
  dsimp only
  cases ds.prinRegIds.find? (fun x => x.1 == u_resp)
  · exact S2Total.pure _
  dsimp only
  cases hikA : keygenDirLookup dirA_raw publicIdentityKeyFile
  · exact S2Total.pure _
  rename_i ikA_pubFile
  dsimp only
  cases hikB : keygenDirLookup dirB_raw publicIdentityKeyFile
  · exact S2Total.pure _
  rename_i ikB_pubFile
  dsimp only
  cases keygenPubSignedPreKey? dirB_raw
  · exact S2Total.pure _
  rename_i spkTriple
  dsimp only
  cases hcb : copyPublicBundle dirB_raw hdr.opkId?
  · exact S2Total.pure _
  rename_i bundleFiles
  dsimp only
  obtain ⟨tA, htA⟩ := hInv.1 uA' dirA_raw (List.mem_of_find?_eq_some hA_find)
  obtain ⟨tB, htB⟩ := hInv.1 uB' dirB_raw (List.mem_of_find?_eq_some hB_find)
  set rA := pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tA
  set rB := pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tB
  have hikA_eq : ikA_pubFile = djbKey (keyPairOf realPEParams.C rA.1.me.idPriv).publicKey.bytes :=
    Option.some.inj ((htA ▸ hikA).symm.trans (keygenDirLookup_pubId hNopk tA))
  have hikB_eq : ikB_pubFile = djbKey (keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes :=
    Option.some.inj ((htB ▸ hikB).symm.trans (keygenDirLookup_pubId hNopk tB))
  obtain ⟨opkIdx?, hopk_eq⟩ : ∃ opkIdx? : Option (Fin S.N_opk),
      (opkIdx?.map fun o => UInt32.ofNat (o.val + 1)) = hdr.opkId? := by
    have hcbB := htB ▸ hcb
    cases hoid : hdr.opkId? with
    | none => exact ⟨none, rfl⟩
    | some id =>
        rw [hoid] at hcbB
        unfold copyPublicBundle at hcbB
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcbB
        rcases hcbB with ⟨_, _, _, _, _, _, _, _, _, h5, _⟩
        rcases Option.map_eq_some_iff.mp h5 with ⟨e, hf, -⟩
        have hmem_rb := List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
        have heq_p : e.1 = publicOneTimePreKeyFile id.toBitVec := beq_iff_eq.mp (by simpa using List.find?_some hf)
        rw [cliKeygenReadBack, List.mem_filterMap] at hmem_rb
        rcases hmem_rb with ⟨q, hq, hmap⟩
        rcases Option.map_eq_some_iff.mp hmap with ⟨_, _, he_eq⟩
        have hqp : q = publicOneTimePreKeyFile id.toBitVec := (congrArg Prod.fst he_eq).trans heq_p
        subst hqp
        unfold cliKeygenAllPaths at hq
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with (((((ha | hb) | hc) | hd) | he) | hg)
        · rcases ha with h | h | h | h | h | h
          all_goals
            have := congrArg Arm64.normalizePath h
            simp [norm_publicOneTimePreKeyFile, norm_addressFile, norm_identityKeyPairFile,
              norm_registrationIdFile, norm_signedPreKeyFile, norm_lastResortKyberPreKeyFile,
              norm_baseKeysFile] at this
        · rcases List.mem_map.mp hb with ⟨_, _, h⟩
          have := congrArg Arm64.normalizePath h
          simp [norm_publicOneTimePreKeyFile, norm_oneTimePreKeyFile] at this
        · rcases List.mem_map.mp hc with ⟨_, _, h⟩
          have := congrArg Arm64.normalizePath h
          simp [norm_publicOneTimePreKeyFile, norm_oneTimeKyberPreKeyFile] at this
        · rcases hd with h | h | h | h
          all_goals
            have := congrArg Arm64.normalizePath h
            simp [norm_publicOneTimePreKeyFile, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
              norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile] at this
        · rcases List.mem_map.mp he with ⟨k, hk, h⟩
          have hk_lt : k < S.N_opk := List.mem_range.mp hk
          have hn' := congrArg Arm64.normalizePath h
          simp only [norm_publicOneTimePreKeyFile, List.cons.injEq, true_and, and_true] at hn'
          have hnat := toString_nat_inj hn'
          simp only [BitVec.toNat_ofNat] at hnat
          rw [Nat.mod_eq_of_lt (by omega)] at hnat
          refine ⟨some ⟨k, hk_lt⟩, congrArg some (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ?_))⟩
          change (BitVec.ofNat 32 (k + 1)).toNat = id.toBitVec.toNat
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hnat]
        · rcases List.mem_map.mp hg with ⟨_, _, h⟩
          have := congrArg Arm64.normalizePath h
          simp [norm_publicOneTimePreKeyFile, norm_publicOneTimeKyberPreKeyFile] at this
  obtain ⟨spkB, hspkB⟩ : ∃ spkB, rB.1.signed = [(1#32, spkB)] := ⟨_, rfl⟩
  obtain ⟨klrB, hklrB⟩ : ∃ klrB, rB.1.kyberLastResort = [(1#32, klrB, [])] := ⟨_, rfl⟩
  let bB : PreKeyBundleFields :=
    { idPub := (keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes
      regId := rB.1.me.regId
      spkId := 1#32
      spkPub := (keyPairOf realPEParams.C spkB.priv).publicKey.bytes
      spkSig := spkB.sig
      kpkId := 1#32
      kpkPub := klrB.pub
      kpkSig := klrB.sig
      opk := opkIdx?.map fun o =>
        let opkSk := clampScalar (toByteVec 32 ((tB.toList.drop (452 + 352 * o.val)).take 32))
        (BitVec.ofNat 32 (o.val + 1), (keyPairOf realPEParams.C opkSk).publicKey.bytes) }
  have hbundle_eq : bundleFiles = (publicBundleOf bB).files bundleDir := by
    have hcb2 := copyPublicBundle_keygen_eq_publicBundleOf
      realPEParams realXeddsaSignVec .B hNopk tB hspkB hklrB opkIdx?
    rw [hopk_eq] at hcb2
    exact Option.some.inj ((htB ▸ hcb).symm.trans hcb2)
  have hInvA_raw : KeygenDirInv realPEParams .B S.N_opk rA.1 dirA_raw := by
    rw [htA]
    exact keygenDirInv_after_keygen realPEParams realXeddsaSignVec .B hNopk tA
  have hInvB_raw : KeygenDirInv realPEParams .B S.N_opk rB.1 dirB_raw := by
    rw [htB]
    exact keygenDirInv_after_keygen realPEParams realXeddsaSignVec .B hNopk tB
  have hInvA0 := keygenDirInv_dirA_init hInvA_raw rfl rfl
    (fun f hf => by
      rw [htA, cliKeygenReadBack, List.mem_filterMap] at hf
      rcases hf with ⟨q, hq, hmap⟩
      rcases Option.map_eq_some_iff.mp hmap with ⟨_, _, rfl⟩
      exact hq)
    (keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes
  have hInvB0 := keygenDirInv_initPeer .B hInvB_raw rfl rfl (fun h => nomatch h)
    (keyPairOf realPEParams.C rA.1.me.idPriv).publicKey.bytes
  set stA0_pq : PqParty :=
    { rA.1 with
      party := .A
      peerId := some ⟨⟨(keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes⟩⟩ }
  set stB0_pq : PqParty :=
    { rB.1 with
      party := .B
      peerId := some ⟨⟨(keyPairOf realPEParams.C rA.1.me.idPriv).publicKey.bytes⟩⟩ }
  set dirA_init := dirA_raw.filter (·.1 != addressFile) ++
    [(addressFile, utf8 (keygenPartyAddress .A).text),
     (identityFile (partyAddressName .B), ikB_pubFile)]
  have hInvA0' : KeygenDirInv realPEParams .A S.N_opk stA0_pq dirA_init := by
    simpa [dirA_init, hikB_eq, utf8, textBytes] using hInvA0
  let tFull := appendInitiateTape t_init t_dr
  obtain ⟨hB_kg, hB_load, hB_npub⟩ := publicBundleOf_files_props bB
  have hlrA1_of_mod : ∀ stA1 out1,
      pqInitModel X realPEParams stA0_pq bB tFull = some (some (stA1, out1)) →
      lastResortUses stA1 = 0 := fun stA1 out1 hmod => by
    unfold pqInitModel at hmod
    split_ifs at hmod
    · cases hmod
    · rcases hi : initiateState X realPEParams stA0_pq.party stA0_pq.me bB tFull with _ | ⟨x, g⟩
      · simp [hi] at hmod
      · simp only [hi] at hmod
        exact (Prod.mk.inj (Option.some.inj (Option.some.inj hmod))).1 ▸ rfl
  obtain ⟨o₂, ho₂, hsil, hnone, hsome⟩ := cliKeygenStep_after (X := X) hNopk hDir
    (cmd := .init (keygenPartyAddress .B) bundleDir) (extra := bundleFiles)
    (coins := tFull.toList) (stdin := []) (i₁ := pqInitInputs realPEParams stA0_pq bB tFull) hInvA0'
    ⟨stA0_pq, hInvA0'.2.1, Or.inl ⟨rfl, bB, tFull, rfl⟩⟩
    (by simp [pqInitInputs, pqInputs, stA0_pq, keygenPartyAddress, partyAddress])
    rfl rfl (fun _ _ h => (Cmd.init.inj h).2.symm)
    (by simp [pqInitInputs, pqInputs, hbundle_eq])
    (hbundle_eq ▸ hB_kg) (hbundle_eq ▸ hB_load) (hbundle_eq ▸ hB_npub)
    (fun hpd => by simp [pqInitInputs, pqInputs] at hpd)
    (by
      rw [tFull.toList_length]
      decide) false
    (pqInitModel X realPEParams stA0_pq bB tFull) ((hSpec stA0_pq hInvA0'.2.1).1 bB tFull rfl)
    (fun _ _ _ h _ => by
      unfold pqInitModel at h
      split_ifs at h
      · cases h
        rfl
      · cases hi : initiateState X realPEParams stA0_pq.party stA0_pq.me bB tFull
        all_goals rw [hi] at h
        all_goals cases h
        all_goals rfl)
    fun stA1 out1 _ hmod => by
      refine ⟨PqStep.init bB tFull stA1 out1 rfl hmod, ?_⟩
      rw [hlrA1_of_mod stA1 out1 hmod]
      omega
  have hInitLog : LogTotal run₀
      (fun opt => ∀ stA0, opt = some stA0 → PartyTotInv .A S.N_opk hdr.ekAPk stA0)
      (cliKeygenInitM (cliKeygenRunLogged run₀) (cliKeygenPartyPaths .A S.N_opk) dirA_init
        bundleFiles (u8Vec 32 spkTriple.2.1) tFull) := by
    unfold cliKeygenInitM
    rw [map_eq_pure_bind]
    refine LogTotal.bind (LogTotal.runLogged (P := fun out => out = some o₂) hsil ho₂) fun out hout =>
      LogTotal.pure ?_
    rw [hout]
    rcases hmod : pqInitModel X realPEParams stA0_pq bB tFull with _ | (_ | ⟨stA1, out1⟩)
    case some.some =>
      obtain ⟨dirA1, xA1, gA1, hsA1, hafter, hInvA1⟩ := hsome stA1 out1 rfl hmod
      rw [hafter]
      rintro _ ⟨rfl⟩
      have hlrA1 := hlrA1_of_mod stA1 out1 hmod
      refine ⟨rfl, rfl, stA1, hInvA1, fun _ => hlrA1, ?_, (fun h => nomatch h), (fun h => nomatch h)⟩
      omega
    all_goals
      rw [hnone (Or.inr (by simp [hmod]))]
      exact fun _ h => nomatch h
  refine S2Total.bind_lift2 hInitLog fun opt hopt => ?_
  cases opt with
  | none => exact S2Total.pure _
  | some stA0 =>
      dsimp only
      refine S2Total.bind (S2Total.liftSet _) fun _ =>
        S2Total.bind (fun _ _ _ => LogTotal.pure ?_) fun _ => S2Total.pure _
      refine ⟨hInv.1, fun bi hbi gs hgs => ?_⟩
      rcases List.mem_append.mp hbi with hbi_old | hbi_new
      · exact hInv.2 bi hbi_old gs hgs
      · obtain rfl := List.mem_singleton.mp hbi_new
        cases hmode : mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk with
        | none => simp [hmode] at hgs
        | some bch =>
            simp only [hmode, Option.map_some, Option.some.injEq] at hgs
            subst hgs
            have hlrB0 : lastResortUses stB0_pq = 0 := by simp [lastResortUses, stB0_pq, hklrB]
            refine ⟨hopt stA0 rfl,
              ⟨rfl, rfl, stB0_pq, ?_, fun _ => hlrB0, ?_, fun _ _ => rfl, fun _ _ _ h => nomatch h⟩⟩
            · dsimp only [cliKeygenSchemeM, SMSchemeRM.initState]
              simpa [hikA_eq] using hInvB0
            · omega

private theorem modelPrims_realPEParamsWithKeygen_eq :
    modelPrims (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams =
      modelPrims (realUnreachedPrims kyber1024KemKeyGen) realPEParams := rfl

private theorem vecU8_realXeddsaSignVec (sk : List.Vector (BitVec 8) 32) (msg : List (BitVec 8))
    (r : List.Vector (BitVec 8) 64) :
    vecU8 (realXeddsaSignVec sk msg r) = realXeddsaSign (vecU8 sk) (toU8 msg) (vecU8 r) := by
  unfold realXeddsaSignVec
  refine vecU8_u8Vec_of_len ?_
  have hcomp : ∀ pt, (realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b, (realXeddsaPrims.scalarAdd a b).length = 32 := realScalarAdd_len
  unfold realXeddsaSign
  dsimp only
  simp [hcomp, hadd]

attribute [local irreducible] kyber1024KeyPair kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  x25519Ref x25519PubFromSecretRef
  realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  toByteVec fitVec

private theorem s2Total_cliDrvImplKeygenM {run₀ : CliRun}
    {X : UnreachedPqxdhPrimitives} {S : SignalPqxdh.Setup} {ℓ qep : Nat} {Pt : Type}
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    (hSpec : CliSpecPqxdh run₀ X realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (P : SignalPqxdh.Primitives) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (mode : BHDrvMode S) (q : (cliGameSpec S ℓ (BitVec 512)).Domain) :
    S2Total run₀ (TotalInv S ℓ)
      (cliDrvImplKeygenM (M := LogM) S ℓ P (cliKeygenRunLogged run₀)
        qep decT encT (liftQueryImplStateT2 (m := ProbComp) (n := LogM) bhNoExtWithSpqr) mode q) := by
  have hNopk : S.N_opk ≤ 100 := hSetup.2.2
  have hpure : ∀ {α : Type} (a : α),
      S2Total run₀ (TotalInv S ℓ) (pure a : KeygenCliDrvMT S ℓ LogM α) := S2Total.pure
  have hget : ∀ {α : Type} {f : KeygenCliDriverState S ℓ → KeygenCliDrvMT S ℓ LogM α},
      (∀ ds, TotalInv S ℓ ds → S2Total run₀ (TotalInv S ℓ) (f ds)) →
      S2Total run₀ (TotalInv S ℓ) (get >>= f) := S2Total.get_bind
  have hlget : ∀ {α : Type} {f : SignalPqxdh.KeyIndState S → KeygenCliDrvMT S ℓ LogM α},
      (∀ st, S2Total run₀ (TotalInv S ℓ) (f st)) →
      S2Total run₀ (TotalInv S ℓ) (StateT.lift get >>= f) := S2Total.bind S2Total.liftGet
  have hlset : ∀ {α : Type} (st : SignalPqxdh.KeyIndState S) {f : PUnit → KeygenCliDrvMT S ℓ LogM α},
      (∀ u, S2Total run₀ (TotalInv S ℓ) (f u)) →
      S2Total run₀ (TotalInv S ℓ) (StateT.lift (set st) >>= f) := fun st => S2Total.bind (S2Total.liftSet st)
  have hlprob : ∀ {α β : Type} (p : ProbComp α) {f : α → KeygenCliDrvMT S ℓ LogM β},
      (∀ a, S2Total run₀ (TotalInv S ℓ) (f a)) →
      S2Total run₀ (TotalInv S ℓ) (StateT.lift (liftM p) >>= f) := fun p => S2Total.bind (S2Total.lift_prob p)
  have hlst : ∀ {α β : Type} (m : StateT (SignalPqxdh.KeyIndState S) ProbComp α)
      {f : α → KeygenCliDrvMT S ℓ LogM β},
      (∀ a, S2Total run₀ (TotalInv S ℓ) (f a)) →
      S2Total run₀ (TotalInv S ℓ) (StateT.lift (liftStateT m) >>= f) :=
    fun m => S2Total.bind (S2Total.lift_liftStateT m)
  have hmir : ∀ {α : Type} (m : KeygenCliDrvMT S ℓ LogM α)
      (f : α → KeygenCliDriverState S ℓ → KeygenCliDriverState S ℓ),
      S2Total run₀ (TotalInv S ℓ) m → (∀ r ds, TotalInv S ℓ ds → TotalInv S ℓ (f r ds)) →
      S2Total run₀ (TotalInv S ℓ) (do
        let r ← m
        modify (f r)
        pure r) := fun _ f hm hf =>
    S2Total.bind hm fun r => S2Total.bind (S2Total.modify (f r) (hf r)) fun _ => S2Total.pure _
  have hite : ∀ {α : Type} {c : Bool} {m₁ m₂ : KeygenCliDrvMT S ℓ LogM α},
      (c = true → S2Total run₀ (TotalInv S ℓ) m₁) →
      (¬c = true → S2Total run₀ (TotalInv S ℓ) m₂) →
      S2Total run₀ (TotalInv S ℓ) (if c = true then m₁ else m₂) := S2Total.ite
  rcases q with ((qu | qki) | qctl) | ⟨i, sq⟩
  · -- unifSpec
    unfold cliDrvImplKeygenM
    simp only [QueryImpl.add_apply, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply]
    exact S2Total.lift_prob _
  · -- KeyInd
    unfold cliDrvImplKeygenM
    simp only [QueryImpl.add_apply, cliDrvKeygenKiM]
    cases qki with
    | initPrin u =>
        refine S2Total.bind S2Total.liftGet fun st =>
          S2Total.ite (fun _ => S2Total.pure _) fun _ =>
          S2Total.bind (S2Total.lift_prob _) fun tape => ?_
        have hkg := hKg .B S.N_opk hNopk tape
        have hsil : CliRunCallSilentAndTotal run₀ (cliKeygenInputs (keygenPartyAddress .B) S.N_opk tape) := by
          change CliRunCallSilentAndTotal run₀ (pqKeygenInputs .B S.N_opk tape)
          unfold CliRunCallSilentAndTotal
          rw [hkg]
          simp [pqKeygenExpectedOutcome]
        refine S2Total.bind_lift2
          (LogTotal.runLogged (P := fun out => out = some _) hsil hkg) fun out hout => ?_
        rw [hout]
        dsimp only [pqKeygenExpectedOutcome]
        have hkg_body : ∀ dir_u : List (String × List (BitVec 8)),
            dir_u = cliKeygenReadBack (cliKeygenAllPaths S.N_opk)
              (filesOf (encodeKeygenOut realPEParams
                (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tape).1
                (pqKeygenModel realPEParams realXeddsaSignVec .B S.N_opk tape).2 tape.toList)) →
            S2Total run₀ (TotalInv S ℓ) ((do
              let some ikPk := keygenPubIdentityKey? dir_u
                | pure SignalPqxdh.KeyIndResponse.noneResp
              let some regId := keygenPubRegId? dir_u
                | pure SignalPqxdh.KeyIndResponse.noneResp
              let some ikSk := keygenPrivIdentitySk? dir_u
                | pure SignalPqxdh.KeyIndResponse.noneResp
              let entry : SignalPqxdh.PrincipalEntry :=
                { secIKA0 := ikSk
                  ikAPk := ikPk
                  secIKAsign := ikSk
                  ikSignPk := ikPk
                  corrupted := false }
              StateT.lift (set { st with principals := (u.val, entry) :: st.principals })
              modify fun ds =>
                { keygenDrvMirror ds (.initPrin u) (.initPrinResp ikPk ikPk) with
                  prinDirs := (u, dir_u) :: ds.prinDirs
                  prinRegIds := (u, regId) :: ds.prinRegIds }
              pure (.initPrinResp ikPk ikPk)) :
                KeygenCliDrvMT S ℓ LogM SignalPqxdh.KeyIndResponse) := by
          intro dir_u hdir_eq
          cases keygenPubIdentityKey? dir_u with
          | none => exact S2Total.pure _
          | some ikPk =>
              dsimp only
              cases keygenPubRegId? dir_u with
              | none => exact S2Total.pure _
              | some regId =>
                  dsimp only
                  cases keygenPrivIdentitySk? dir_u with
                  | none => exact S2Total.pure _
                  | some ikSk =>
                      dsimp only
                      refine S2Total.bind (S2Total.liftSet _) fun _ =>
                        S2Total.bind (S2Total.modify _ fun ds hInv => ?_) fun _ => S2Total.pure _
                      refine ⟨fun u' dir' hm => ?_, hInv.2⟩
                      rcases List.mem_cons.mp hm with h1 | h2
                      · rcases Prod.mk.inj h1 with ⟨_, rfl⟩
                        exact ⟨tape, hdir_eq⟩
                      · exact hInv.1 u' dir' h2
        exact hkg_body _ rfl
    | testSession _ | revealDhSecrets => exact hpure _
    | registerKey _ | revealSpkSk _ _ | revealSessionKey _ =>
        exact hmir _ _ (S2Total.lift_liftStateT _) fun _ _ h => h
    | corruptIK _ =>
        exact hget fun _ _ => hite (fun _ => hpure _) fun _ =>
          hmir _ _ (S2Total.lift_liftStateT _) fun _ _ h => h
    | roQuery _ => exact hlget fun _ => hlprob _ fun _ => hlset _ fun _ => hpure _
    | genSPK u _ =>
        refine hlget fun st => hite (fun _ => hpure _) fun _ => ?_
        cases st.principals.find? (fun p => p.1 == u.val) with
        | none => exact hpure _
        | some p1 =>
            rcases p1 with ⟨_, _⟩
            dsimp only
            refine hget fun ds _ => ?_
            cases ds.prinDirs.find? (fun p => p.1 == u) with
            | none => exact hpure _
            | some p2 =>
                rcases p2 with ⟨_, dir_u⟩
                dsimp only
                cases keygenPubSignedPreKey? dir_u with
                | none => exact hpure _
                | some p3 =>
                    rcases p3 with ⟨_, _, _⟩
                    dsimp only
                    cases keygenPubLastResortKyber? dir_u with
                    | none => exact hpure _
                    | some p4 =>
                        rcases p4 with ⟨_, _, _⟩
                        dsimp only
                        cases keygenPrivSignedPreKeySk? dir_u with
                        | none => exact hpure _
                        | some _ =>
                            dsimp only
                            cases keygenPrivLastResortKyberSk? dir_u with
                            | none => exact hpure _
                            | some _ =>
                                exact hlset _ fun _ =>
                                  S2Total.bind (S2Total.modify _ fun _ h => h) fun _ => hpure _
    | genOPK u _ o =>
        refine hlget fun _ => hite (fun _ => hpure _) fun _ => hget fun ds _ => ?_
        cases ds.prinDirs.find? (fun p => p.1 == u) with
        | none => exact hpure _
        | some p1 =>
            rcases p1 with ⟨_, dir_u⟩
            dsimp only
            cases keygenPubOneTimePreKey? dir_u (o.val + 1) with
            | none => exact hpure _
            | some p2 =>
                rcases p2 with ⟨_, _⟩
                dsimp only
                cases keygenPrivOneTimePreKeySk? dir_u (o.val + 1) with
                | none => exact hpure _
                | some _ =>
                    exact hlset _ fun _ =>
                      S2Total.bind (S2Total.modify _ fun _ h => h) fun _ => hpure _
    | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
        refine hget fun _ _ => hite (fun _ => hpure _) fun _ => hmir _ _ ?_ fun _ _ h => h
        unfold cliDrvKeygenInitiateM
        refine hlget fun _ => hite (fun _ => hpure _) fun _ => ?_
        split
        · refine hite (fun _ => hpure _) fun _ => hite (fun _ => hpure _) fun _ =>
            hlprob _ fun _ => hite (fun _ => hpure _) fun _ => ?_
          split
          · refine hlprob _ fun ⟨_, _⟩ => ?_
            dsimp only
            split
            all_goals
              refine S2Total.bind ?_ fun _ => hlset _ fun _ =>
                S2Total.bind (S2Total.modify _ fun _ h => h) fun _ => ?_
              · first
                | exact hpure _
                | exact S2Total.lift_prob _
              · split
                all_goals exact hpure _
          · exact hpure _
        · exact hpure _
    | acceptOPK k j o hdr =>
        refine hget fun _ _ => hite (fun _ => hpure _) fun _ => hmir _ _ ?_ fun _ _ h => h
        dsimp only [cliDrvKeygenAcceptOpkM]
        refine hlget fun st => hite (fun _ => hpure _) fun _ => hite (fun _ => hpure _) fun _ =>
          hite (fun _ => hpure _) fun _ => ?_
        cases st.principals.find? (fun p => p.1 == k.val) with
        | none => exact hpure _
        | some p1 =>
            rcases p1 with ⟨_, _⟩
            dsimp only
            cases st.spkBundles.find? (fun p => p.1 == (k.val, j.val)) with
            | none => exact hpure _
            | some p2 =>
                rcases p2 with ⟨_, bEntry⟩
                dsimp only
                cases st.opkEntries.find? (fun p => p.1 == (k.val, j.val, o.val)) with
                | none => exact hpure _
                | some p3 =>
                    rcases p3 with ⟨_, _⟩
                    dsimp only
                    refine hite (fun _ => hpure _) fun _ => ?_
                    cases SignalPqxdh.Model.acceptKeys P _ with
                    | none => exact hpure _
                    | some _ =>
                        dsimp only
                        cases P.kemDecaps bEntry.pqspkSk hdr.kemCt with
                        | none => exact hpure _
                        | some _ =>
                            dsimp only
                            refine hlprob _ fun ⟨_, _⟩ => hlset _ fun _ => hlst _ fun _ => ?_
                            cases SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk with
                            | none => exact hpure _
                            | some _ => exact hpure _
    | acceptNoOPK k j _ hdr =>
        refine hget fun _ _ => hite (fun _ => hpure _) fun _ => hmir _ _ ?_ fun _ _ h => h
        dsimp only [cliDrvKeygenAcceptNoOpkM]
        refine hlget fun st => hite (fun _ => hpure _) fun _ => hite (fun _ => hpure _) fun _ =>
          hite (fun _ => hpure _) fun _ => ?_
        cases st.principals.find? (fun p => p.1 == k.val) with
        | none => exact hpure _
        | some p1 =>
            rcases p1 with ⟨_, _⟩
            dsimp only
            cases st.spkBundles.find? (fun p => p.1 == (k.val, j.val)) with
            | none => exact hpure _
            | some p2 =>
                rcases p2 with ⟨_, bEntry⟩
                dsimp only
                cases SignalPqxdh.Model.acceptKeys P _ with
                | none => exact hpure _
                | some _ =>
                    dsimp only
                    cases P.kemDecaps bEntry.pqspkSk hdr.kemCt with
                    | none => exact hpure _
                    | some _ =>
                        dsimp only
                        refine hlprob _ fun ⟨_, _⟩ => hlset _ fun _ => hlst _ fun _ => ?_
                        cases SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk with
                        | none => exact hpure _
                        | some _ => exact hpure _
  · -- startDR
    cases qctl with
    | startDR sid => exact s2Total_cliDrvKeygenStartM hNopk hSpec hDir P mode sid
  · -- SM
    unfold cliDrvImplKeygenM
    simp only [QueryImpl.add_apply, cliDrvSMKeygenM]
    refine S2Total.get_bind fun ds hInv => S2Total.ite (fun _ => S2Total.pure _) fun _ => ?_
    cases hi : ds.insts[i]?
    · exact S2Total.pure _
    rename_i bi
    cases ds.instMeta[i]?
    · exact S2Total.pure _
    rename_i im
    dsimp only
    refine S2Total.ite (fun _ => S2Total.bind (fun _ _ _ => LogTotal.pure hInv) fun _ => S2Total.pure _)
      fun _ => ?_
    cases hgs : bi.gs with
    | none =>
        refine S2Total.bind (fun ds' st' hInv' => by
          change LogTotal run₀ (fun r => TotalInv S ℓ r.1.2)
            (MonadLift.monadLift
              (Pure.pure ((bhSmDefaultWithSpqr sq, ds'), st') : ProbComp _) : LogM _)
          exact LogTotal.liftM fun r hr => by
            rw [support_pure, Set.mem_singleton_iff] at hr
            exact hr ▸ hInv') fun _ => S2Total.bind (fun _ _ _ => LogTotal.pure hInv) fun _ => S2Total.pure _
    | some gs =>
        dsimp only
        obtain ⟨hA, hB⟩ := hInv.2 bi (List.mem_of_getElem? hi) gs hgs
        have hRunStd : ∀ sq',
            S2Total run₀ (TotalInv S ℓ)
              (cliRunStdSMKeygenM S ℓ (cliKeygenRunLogged run₀) qep decT encT ds i bi im gs sq') := fun sq' => by
          unfold cliRunStdSMKeygenM
          set gsIn := match sq' with
            | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c gs
            | _ => gs
          have hgsIn_st : gsIn.st = gs.st := by
            dsimp only [gsIn]
            split
            all_goals try rfl
            unfold bhAlignTransForBob
            split_ifs
            · rfl
            · cases bhPartneredInnerBytes true bi.regIdA bi.hdr _
              all_goals rfl
          have hOr : LogTotal run₀
              (fun r => PartyTotInv .A S.N_opk bi.hdr.ekAPk (r.2.st .A) ∧
                PartyTotInv .B S.N_opk bi.hdr.ekAPk (r.2.st .B))
              ((cliOracleImplRM KeygenCliPartyState.bin
                  (cliKeygenSchemeM (cliKeygenRunLogged run₀) ℓ bi.regIdA bi.hdr (gs.st .A) (gs.st .B))
                  (2 + 1) qep (cliKeygenConfigSpkS decT encT) sq').run gsIn) := by
            rw [show cliKeygenSchemeM (cliKeygenRunLogged run₀) ℓ bi.regIdA bi.hdr (gs.st .A) (gs.st .B) =
              cliKeygenSchemeM (cliKeygenRunLogged run₀) ℓ bi.regIdA bi.hdr (gsIn.st .A) (gsIn.st .B) by rw [hgsIn_st]]
            exact logTotal_cliOracleImplRM hNopk hDir hℓ hSpec decT encT bi.regIdA bi.hdr gsIn
              (hgsIn_st ▸ hA) (hgsIn_st ▸ hB) sq'
          refine S2Total.bind_lift2 hOr fun ⟨rOut, gsOut⟩ ⟨hA_out, hB_out⟩ =>
            S2Total.bind (fun _ _ _ => LogTotal.pure ?_) fun _ => S2Total.pure _
          refine ⟨hInv.1, fun bi' hbi' gs' hgs' => ?_⟩
          rcases List.mem_or_eq_of_mem_set hbi' with hbi_old | rfl
          · exact hInv.2 bi' hbi_old gs' hgs'
          · simp only [Option.some.injEq] at hgs'
            subst hgs'
            dsimp only
            split
            all_goals try split
            all_goals exact ⟨hA_out, hB_out⟩
        unfold cliStepLocalSMKeygenM
        rcases sq with ((q3 | ⟨P', c⟩) | ⟨P', c⟩) | P'
        · exact hRunStd (.inl (.inl (.inl q3)))
        · cases P'
          all_goals
            dsimp only
            exact S2Total.ite (fun _ => S2Total.pure _) (fun _ => hRunStd _)
        · cases P' with
          | A =>
              dsimp only
              exact S2Total.ite (fun _ => S2Total.pure _) (fun _ => hRunStd _)
          | B =>
              dsimp only
              exact S2Total.ite (fun _ => S2Total.bind (hRunStd _) fun _ => S2Total.pure _) fun _ =>
                S2Total.ite (fun _ => S2Total.pure _) fun _ =>
                  S2Total.ite (fun _ => S2Total.pure _) (fun _ => hRunStd _)
        · exact hRunStd (.inr P')

private theorem gameTraceSilentAndTotal_of_elfCorrect {elf : ElfImage}
    (hCorr : CliPqxdhElfCorrect elf) :
    ∀ (S : SignalPqxdh.Setup) (ℓ qep : ℕ) (A : CliGameAdversary S ℓ (BitVec 512)),
      SetupMatchesKeygen S →
      ℓ < 10 ^ 6 →
      ∀ z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
          realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A),
        (∃ i ∈ z.2, CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i) ∨
          ∀ i ∈ z.2, CliRunCallSilentAndTotal (cliRun elf) i := by
  intro S ℓ qep A hSetup hℓ z hz
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  let exc := CliReachesSampleNttStuckKeygen elf
  let bad := CliKeygenExcusedAbort exc (cliRun elf)
  let run₀ := patchRunWithKeygen exc (cliRun elf) X realPEParams
  have hSpec : CliSpecPqxdh run₀ X realPEParams :=
    cliSpecPq_patchRunWithKeygen (fun _ h => cliReachesSampleNttStuck_imp_keygen h) (hCorr X).1
  have hKg : CliSpecPqxdhKeygen run₀ realPEParams :=
    cliSpecPqxdhKeygen_patchRunWithKeygen (hCorr X).2.2.1
  have hDir : CliSpecDirReadEquivTotal run₀ realPEParams :=
    cliSpecDirReadEquiv_patchRunWithKeygen (fun _ h => cliReachesSampleNttStuck_imp_keygen h)
      (hCorr X).1 (hCorr X).2.2.2
  have hSuppTot : ∀ z₀ ∈ support (cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A),
      ∀ i ∈ z₀.2, CliRunCallSilentAndTotal run₀ i := by
    have hlog : LogTotal run₀ (fun _ => True) (do
        let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
        let b ← liftM ($ᵗ Bool : ProbComp Bool)
        let ((b', ds), st) ←
          (runCliKeygenDriverLogged S ℓ P run₀ qep x25519DecT x25519EncT bhNoExtWithSpqr
            (fun _ _ _ _ _ => some b) A).run (SignalPqxdh.KeyIndState.empty S true)
        if !allTestedSessionsFresh P st then liftM ($ᵗ Bool : ProbComp Bool)
        else return (b' == b || keygenDriverSomeInstanceWon ds b)) := by
      refine LogTotal.bind (LogTotal.liftM (P := fun _ => True) (fun _ _ => trivial)) fun b _ => ?_
      have hdrv := S2Total.simulateQ
        (cliDrvImplKeygenM S ℓ (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen)
          (cliKeygenRunLogged run₀) qep x25519DecT x25519EncT
          (liftQueryImplStateT2 (n := LogM) bhNoExtWithSpqr) (fun _ _ _ _ _ => some b))
        (s2Total_cliDrvImplKeygenM hSetup hℓ hSpec hKg hDir _ x25519DecT x25519EncT _)
        A.run {} (SignalPqxdh.KeyIndState.empty S true) ⟨by simp, by simp⟩
      refine LogTotal.bind hdrv fun ⟨⟨b', ds⟩, st⟩ _ => ?_
      dsimp only
      split_ifs
      · exact LogTotal.liftM (fun _ _ => trivial)
      · exact LogTotal.pure trivial
    exact fun z₀ hz₀ => (hlog z₀ hz₀).2
  by_cases hbad : ∃ i ∈ z.2, bad i
  · exact Or.inl hbad
  · right
    set exp := cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A
    have hpos : Pr{let z' ← exp}[z' = z ∧ ¬ (∃ i ∈ z'.2, bad i)] ≠ 0 := by
      rw [prEvent_congr _ _ _ fun z' => ⟨And.left, fun h => ⟨h, h ▸ hbad⟩⟩]
      exact ne_of_gt ((prEvent_pos_iff _ _).mpr ⟨z, hz, rfl⟩)
    rw [cliPqxdhExpFlaggedWithKeygen_agree S realMathOracles realPEParamsWithKeygen ℓ qep
          x25519DecT x25519EncT A (fun i hi => (patchRunWithKeygen_eq_of_not hi).symm)
          (fun z' => z' = z)] at hpos
    obtain ⟨z', hz', rfl, _⟩ := (prEvent_pos_iff _ _).mp (pos_iff_ne_zero.mpr hpos)
    intro i hi
    have hnb : ¬ bad i := fun hb => hbad ⟨i, hi, hb⟩
    have htot := hSuppTot z' hz' i hi
    unfold CliRunCallSilentAndTotal at htot ⊢
    rwa [← patchRunWithKeygen_eq_of_not hnb]

/-! ## 3. Clause 3: `honestRoundtrip` -/

private theorem peParams_kemSwap_eq (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (enc : List.Vector (BitVec 8) 1568 → List.Vector (BitVec 8) 32 →
      List.Vector (BitVec 8) 1568 × List.Vector (BitVec 8) 32)
    (dec : List.Vector (BitVec 8) 3168 → List.Vector (BitVec 8) 1568 → List.Vector (BitVec 8) 32) :
    let W' : PEParams :=
      { C := W.C
        Q :=
          { F512 := W.Q.F512
            encaps := enc
            decaps := dec
            K := W.Q.K } }
    pqxdhSpqrSession W' = pqxdhSpqrSession W ∧
    pqxdhSessionParams W' = pqxdhSessionParams W ∧
    (∀ me b t, initiateInput W' me b t = initiateInput W me b t) ∧
    (∀ me k m, acceptInput W' me k m = acceptInput W me k m) ∧
    (modelPrims X W').sigVerify = (modelPrims X W).sigVerify ∧
    (modelPrims X W').x25519 = (modelPrims X W).x25519 ∧
    (modelPrims X W').x25519Base = (modelPrims X W).x25519Base ∧
    (modelPrims X W').hkdfDerive96 = (modelPrims X W).hkdfDerive96 ∧
    (modelPrims X W').isCanonical = (modelPrims X W).isCanonical ∧
    (∀ pk, SignalPqxdh.isCanonicalRef (modelPrims X W') pk = (modelPrims X W).isCanonical pk) ∧
    (∀ b : PreKeyBundleFields, b.signaturesVerify X W' = b.signaturesVerify X W) := by
  intro W'
  have hsha256 : ∀ {P₁ P₂ : SignalPqxdh.Primitives},
      P₁.sha256Compress = P₂.sha256Compress → SignalPqxdh.sha256Ref P₁ = SignalPqxdh.sha256Ref P₂ := fun h => by
    funext m
    unfold SignalPqxdh.sha256Ref SignalPqxdh.sha256Step
    rw [h]
  have hsha512 : ∀ {P₁ P₂ : SignalPqxdh.Primitives},
      P₁.sha512Compress = P₂.sha512Compress → SignalPqxdh.sha512Ref P₁ = SignalPqxdh.sha512Ref P₂ := fun h => by
    funext m
    unfold SignalPqxdh.sha512Ref SignalPqxdh.sha512Step
    rw [h]
  have hhkdf : ∀ {P₁ P₂ : SignalPqxdh.Primitives},
      P₁.sha256Compress = P₂.sha256Compress →
      SignalPqxdh.hkdfDerive96Ref P₁ = SignalPqxdh.hkdfDerive96Ref P₂ := fun h => by
    funext s
    unfold SignalPqxdh.hkdfDerive96Ref SignalPqxdh.hkdfExpand96Ref SignalPqxdh.hkdfExtractRef SignalPqxdh.hmacSha256Ref
    rw [hsha256 h]
  have hcan : ∀ {P₁ P₂ : SignalPqxdh.Primitives},
      P₁.montToEd = P₂.montToEd → P₁.isTorsionFree = P₂.isTorsionFree →
      SignalPqxdh.isCanonicalRef P₁ = SignalPqxdh.isCanonicalRef P₂ := fun h1 h2 => by
    funext pk
    unfold SignalPqxdh.isCanonicalRef
    rw [h1, h2]
  have hsig : ∀ {P₁ P₂ : SignalPqxdh.Primitives},
      P₁.montToEd = P₂.montToEd → P₁.compress = P₂.compress → P₁.edNeg = P₂.edNeg →
      P₁.scalarFromWide = P₂.scalarFromWide → P₁.sha512 = P₂.sha512 →
      P₁.scalarFromBytesModOrder = P₂.scalarFromBytesModOrder →
      P₁.doubleScalarMulBasepoint = P₂.doubleScalarMulBasepoint →
      SignalPqxdh.xeddsaVerifyRef P₁ = SignalPqxdh.xeddsaVerifyRef P₂ := fun h1 h2 h3 h4 h5 h6 h7 => by
    funext pk m sig
    unfold SignalPqxdh.xeddsaVerifyRef
    rw [h1, h2, h3, h4, h5, h6, h7]
  have hsig_eq : (modelPrims X W').sigVerify = (modelPrims X W).sigVerify :=
    hsig rfl rfl rfl rfl (hsha512 rfl) rfl rfl
  have hcan_eq : (modelPrims X W').isCanonical = (modelPrims X W).isCanonical := hcan rfl rfl
  have hcanref : SignalPqxdh.isCanonicalRef (modelPrims X W') = (modelPrims X W').isCanonical :=
    (fun (B : SignalPqxdh.Primitives) (f : SignalPqxdh.Bytes → SignalPqxdh.Bytes) =>
      let B1 : SignalPqxdh.Primitives := { B with sha512 := f }
      let M : SignalPqxdh.Primitives :=
        { B1 with
          sigVerify := SignalPqxdh.xeddsaVerifyRef B1
          isCanonical := SignalPqxdh.isCanonicalRef B1
          hkdfDerive96 := SignalPqxdh.hkdfDerive96Ref B1
          rootCreateChain := SignalPqxdh.rootCreateChainRef B1
          chainKdfSeed := SignalPqxdh.chainKdfSeedRef B1
          chainKdfNext := SignalPqxdh.chainKdfNextRef B1
          deriveMsgKeys := SignalPqxdh.deriveMsgKeysRef B1
          aeadEnc := SignalPqxdh.aes256CbcHmacEncRef B1
          aeadDec := SignalPqxdh.aes256CbcHmacDecRef B1 }
      (hcan (P₁ := M) (P₂ := B1) rfl rfl : SignalPqxdh.isCanonicalRef M = M.isCanonical))
      (blockLevelPrims X W') (SignalPqxdh.sha512Ref (blockLevelPrims X W'))
  have hinit_eq : ∀ me b t, initiateInput W' me b t = initiateInput W me b t := fun _ _ _ => rfl
  refine ⟨rfl, rfl, hinit_eq, fun _ _ _ => rfl, hsig_eq, rfl, rfl, hhkdf rfl, hcan_eq,
    fun pk => congrFun (hcanref.trans hcan_eq) pk,
    fun b => ?_⟩
  unfold PreKeyBundleFields.signaturesVerify
  rw [hsig_eq, hinit_eq]

private theorem honestFirstMsg_models
    (X : UnreachedPqxdhPrimitives)
    (stA0 stB0 : PqParty) (spkPriv : List.Vector (BitVec 8) 32)
    (spkSig : List.Vector (BitVec 8) 64)
    (klrPub : List.Vector (BitVec 8) 1568) (klrSec : List.Vector (BitVec 8) 3168)
    (klrSig : List.Vector (BitVec 8) 64)
    (tInit : List.Vector (BitVec 8) initiateTapeLen)
    (rSend : List.Vector (BitVec 8) 64) (rc : BitVec 256) (m : List (BitVec 8))
    (hm_len : m.length < 10 ^ 6)
    (hpA : stA0.party = .A) (hpB : stB0.party = .B)
    (hpeerA : stA0.peerId = some ⟨⟨(keyPairOf realPEParams.C stB0.me.idPriv).publicKey.bytes⟩⟩)
    (hpeerB : stB0.peerId = some ⟨⟨(keyPairOf realPEParams.C stA0.me.idPriv).publicKey.bytes⟩⟩)
    (hsessB : stB0.session = none)
    (hkotB : stB0.kyberOneTime = [])
    (hspkB : stB0.signed = [(1#32, ⟨spkPriv, spkSig, 0#64⟩)])
    (hklrB : stB0.kyberLastResort = [(1#32, ⟨klrPub, klrSec, klrSig, 0#64⟩, [])])
    (hsigs : (honestBundle realPEParams.C stB0.me
        { spkId := 1#32
          spkPriv := spkPriv
          kpkId := 1#32
          kpkPub := klrPub
          kpkSec := klrSec
          opk := none } spkSig klrSig).signaturesVerify X realPEParams = true) :
    let kB : ResponderPreKeySecrets :=
      { spkId := 1#32
        spkPriv := spkPriv
        kpkId := 1#32
        kpkPub := klrPub
        kpkSec := klrSec
        opk := none }
    let bB := honestBundle realPEParams.C stB0.me kB spkSig klrSig
    ∃ (stA1 stA2 : PqParty) (preMsg : PreKeyMessageFields),
      pqInitModel X realPEParams stA0 bB tInit = some (some (stA1, [])) ∧
      stA1.kyberLastResort = stA0.kyberLastResort ∧
      stA1.party = .A ∧
      pqSendModel realPEParams stA1 m rSend.toList = some (some (stA2, wirePrekey :: preMsg.bytes)) ∧
      preMsg.inner.length + 2048 < 2 ^ 32 ∧
      (realPEParams.Q.decaps kB.kpkSec (realPEParams.Q.encaps kB.kpkPub (initiateKemCoins tInit)).1 =
          (realPEParams.Q.encaps kB.kpkPub (initiateKemCoins tInit)).2 →
        ∃ stB1, pqRecvPrekeyModel X realPEParams stB0 preMsg rc = some (some (stB1, m))) := by
  intro kB bB
  set P := modelPrims X realPEParams
  set inp := initiateInput realPEParams stA0.me bB tInit
  set ct0 := (realPEParams.Q.encaps kB.kpkPub (initiateKemCoins tInit)).1
  set ss0 := (realPEParams.Q.encaps kB.kpkPub (initiateKemCoins tInit)).2
  let W' : PEParams :=
    { C := realPEParams.C
      Q :=
        { F512 := realPEParams.Q.F512
          encaps := fun _ _ => (ct0, ss0)
          decaps := fun _ _ => ss0
          K := realPEParams.Q.K } }
  obtain ⟨hspqr_eq, hsp_eq, hinit_in_eq, hacc_in_eq, hsig_eq, hx_eq, hxb_eq, hhkdf_eq,
    hcan_eq, hcanref_eq, hsigs_eq⟩ := peParams_kemSwap_eq X realPEParams (fun _ _ => (ct0, ss0)) (fun _ _ => ss0)
  have hsigs' := (Bool.and_eq_true _ _).mp hsigs
  have hXnz := fun a b => x25519_ne_zero_of_libX25519Rel x25519RealizesDh_realCrypto a b
  have henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins = some (vecU8 ss0, vecU8 ct0) := by
    dsimp only [P, inp, initiateInput, bB, honestBundle, kB, modelPrims, blockLevelPrims, ss0, ct0]
    simp only [vecU8_length, SignalPqxdh.kyberPkLen, beq_self_eq_true, ↓reduceIte, u8Vec_vecU8]
  have henc_W' : (modelPrims X W').kemEncaps inp.bundle.pqspkB inp.kemCoins = some (vecU8 ss0, vecU8 ct0) := by
    dsimp only [W', inp, initiateInput, bB, honestBundle, kB, modelPrims, blockLevelPrims, ss0, ct0]
    simp only [vecU8_length, SignalPqxdh.kyberPkLen, beq_self_eq_true, ↓reduceIte]
  have hIK_ex : ∃ dk hdr,
      SignalPqxdh.Model.initiateKeys P inp = some (dk, hdr) ∧
      hdr.kemCt = vecU8 ct0 ∧
      SignalPqxdh.Model.initiateKeys (modelPrims X W') (initiateInput W' stA0.me bB tInit) = some (dk, hdr) := by
    have hnz : ∀ (a : List UInt8) (b : List.Vector (BitVec 8) 32),
        (P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) != List.replicate 32 0) = true := fun a b => by
      have hb : vecU8 (realPEParams.C.pubKey (clampScalar b)) = P.x25519Base (vecU8 b) := by
        dsimp only [P, modelPrims, blockLevelPrims]
        rw [u8Vec_vecU8]
      rw [hb]
      exact bne_iff_ne.mpr (modelPrims_x25519_base_ne_zero_of_libX25519Rel X realPEParams
        x25519RealizesDh_realCrypto a (vecU8 b))
    have hsig1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB) inp.bundle.spkSig = true := hsigs'.1
    have hsig2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB) inp.bundle.pqspkSig = true :=
      hsigs'.2
    have hdh1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true := hnz inp.ikASk spkPriv
    have hdh2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true := hnz inp.ekASk stB0.me.idPriv
    have hdh3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true := hnz inp.ekASk spkPriv
    unfold SignalPqxdh.Model.initiateKeys
    simp only [bind, Option.bind, guard, Pure.pure,
      show initiateInput W' stA0.me bB tInit = inp from hinit_in_eq stA0.me bB tInit,
      show (modelPrims X W').sigVerify = P.sigVerify from hsig_eq,
      show (modelPrims X W').x25519 = P.x25519 from hx_eq,
      show (modelPrims X W').x25519Base = P.x25519Base from hxb_eq,
      show (modelPrims X W').hkdfDerive96 = P.hkdfDerive96 from hhkdf_eq,
      show inp.trustedPeer = true from rfl,
      hsig1, hsig2, henc, henc_W', hdh1, hdh2, hdh3,
      show SignalPqxdh.dhOptNonZero (Option.map (fun x => P.x25519 inp.ekASk x.2) inp.bundle.opkB?) = true from rfl,
      ↓reduceIte]
    exact ⟨_, _, rfl, rfl, rfl⟩
  obtain ⟨dk, hdr, hIK, hhdr_ct, hIK_W'⟩ := hIK_ex
  set rk0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey)
  set ck0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey)
  set pqr0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey)
  set coinsA := CryptoGames.HKDF.bytesToKey32 ((tInit.toList.drop 160).take 32)
  set ephA := KeyPair.generate realPEParams.C coinsA
  obtain ⟨_, _, _, _, hSpqrSend, _, _⟩ := spqrPq_firstMessage_send_recv realPEParams pqr0 rSend
  set stA_pq0 := (pqxdhSpqrSession realPEParams).init .a2b pqr0
  set pA := CryptoGames.Ratchet.rootKdf realPEParams.C.F rk0
    (realPEParams.C.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 coinsA))
      (realPEParams.C.pubKey (clampScalar spkPriv))).toList
  set idA_key : IdentityKey := ⟨(keyPairOf realPEParams.C stA0.me.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨bB.idPub⟩⟩
  set sA0 := (((SessionState.new currentVersion idA_key idB_key pA.1
    stA_pq0).addReceiverChain ⟨bB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
    ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
  let xA := initiatorRecordExtras stA0.me bB ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt)
  let gA : GhostState Bytes := ⟨.A, sA0, 0, [0]⟩
  have hinitState : initiateState X realPEParams .A stA0.me bB tInit = some (xA, gA) := by
    unfold initiateState
    rw [hIK]
    dsimp only [initializeInitiatorSession, KeyPair.generate, bB, honestBundle, kB, keyPairOf, pA]
    rw [rootCreateChain_honest realPEParams.C hXnz rk0 (keyToBytesVec32 coinsA) spkPriv]
    rfl
  have hinitState_W' : initiateState X W' .A stA0.me bB tInit = some (xA, gA) := by
    unfold initiateState at hinitState ⊢
    rw [hIK_W', show W'.C = realPEParams.C from rfl, hspqr_eq]
    rwa [hIK] at hinitState
  set stA1 : PqParty :=
    { stA0 with
      peerId := some idB_key
      session := some (xA, gA) }
  have hInitMod : pqInitModel X realPEParams stA0 bB tInit = some (some (stA1, [])) := by
    unfold pqInitModel
    rw [show stA0.trusts idB_key = true by simp [PqParty.trusts, hpeerA, idB_key, bB, honestBundle]]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hpA, hinitState]
    dsimp only
    rw [← hpA]
  have hEnc_ex : ∃ msg sA1, SessionState.messageEncrypt realPEParams.C protoSignalCodec
      (pqxdhSpqrSession realPEParams) ((pqxdhSessionParams realPEParams).sendAddrs .A) m rSend.toList sA0 =
      (.ok msg, sA1) := by
    have hFrom : Mut.exec OutgoingTripleRatchet.fromSessionState sA0 =
        (.ok ⟨ephA, ⟨pA.2, 0#32⟩, 0, stA_pq0, currentVersion, idA_key, idB_key⟩,
         { sA0 with pqRatchetState := [] }) := rfl
    unfold SessionState.messageEncrypt
    rw [hFrom]
    dsimp only [OutgoingTripleRatchet.encrypt, Mut.exec,
      ExceptT.run, StateT.run, Id.run, monadLift, MonadLift.monadLift,
      MonadLiftT.monadLift, liftM, ExceptT.lift, Functor.map, StateT.map,
      bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
      pure, Pure.pure, ExceptT.pure, StateT.bind, StateT.pure,
      get, getThe, MonadStateOf.get, StateT.get]
    simp only [spqrPq_sendPanics_false_of_send_some realPEParams stA_pq0 rSend.toList hSpqrSend,
      Bool.false_eq_true, ↓reduceIte]
    rw [hSpqrSend]
    exact ⟨_, _, rfl⟩
  obtain ⟨msg, sA1, hEnc⟩ := hEnc_ex
  let preMsg0 : PreKeyMessageFields :=
    { regId := stA0.me.regId
      opkId := none
      spkId := 1#32
      kpkId := 1#32
      kyberCt := u8Vec 1568 hdr.kemCt
      baseKey := u8Vec 32 hdr.ekAPk
      idPub := (keyPairOf realPEParams.C stA0.me.idPriv).publicKey.bytes
      inner := msg.serialized }
  set stA2 : PqParty :=
    { stA1 with
      peerId := some idB_key
      session := some (xA, { gA with session := sA1 }) }
  have hSendMod : pqSendModel realPEParams stA1 m rSend.toList = some (some (stA2, wirePrekey :: preMsg0.bytes)) := by
    unfold pqSendModel
    rw [show stA1.session = some (xA, gA) from rfl]
    dsimp only
    rw [hEnc]
    dsimp only
    rw [show gA.session.remoteIdentity = some idB_key from rfl]
    dsimp only
    rw [show stA1.trusts idB_key = true by simp [stA1, PqParty.trusts]]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show gA.session.pendingPreKey = true from rfl]
    rfl
  have hSendWire : sendWireModel W' xA gA m rSend.toList =
      some (some (encodeRecordUnderExtras (fun _ => xA) { gA with session := sA1 }, wirePrekey :: preMsg0.bytes)) := by
    unfold sendWireModel
    rw [show gA.session.pendingPreKey = true from rfl]
    dsimp only [sendWirePending]
    rw [show W'.C = realPEParams.C from rfl, hspqr_eq, hsp_eq, hEnc]
    rfl
  have hCanon : ∀ a, SignalPqxdh.isCanonicalRef (modelPrims X W') (vecU8 (W'.C.pubKey (clampScalar a))) = true :=
    fun a => by
      rw [hcanref_eq]
      have h := realX25519_canon_base X (vecU8 a) (vecU8_length a)
      have hbase : (modelPrims X realPEParams).x25519Base (vecU8 a) = vecU8 (W'.C.pubKey (clampScalar a)) := by
        change vecU8 (realPEParams.C.pubKey (clampScalar (u8Vec 32 (vecU8 a)))) = _
        rw [u8Vec_vecU8]
      rwa [hbase] at h
  obtain ⟨preMsg, hwire_eq, hinner_lt, hrecv_W'⟩ := pqxdhFirstMessageRoundtrip_proof X W'
    stA0.me stB0.me kB spkSig klrSig tInit rSend rc m xA gA _ _
    (fun a b => x25519Ref_comm (clampScalar a) (clampScalar b)) hXnz (fun _ => rfl) hCanon aes256Dec_aes256Enc
    (by omega) ((hsigs_eq bB).symm ▸ hsigs) hinitState_W' hSendWire
  have hpm_eq : preMsg0 = preMsg := Option.some.inj (by
    rw [← bhDecodePreKeyMsgE_wirePrekey_kg preMsg0, hwire_eq, bhDecodePreKeyMsgE_wirePrekey_kg])
  subst hpm_eq
  refine ⟨stA1, stA2, preMsg0, hInitMod, rfl, hpA, hSendMod, hinner_lt, fun hKyber1 => ?_⟩
  unfold recvPrekeyModel at hrecv_W'
  rcases hrecW : recvPrekeyState X W' .B stB0.me kB preMsg0 rc with _ | (_ | ⟨xB, gB, pt⟩)
  · simp [hrecW] at hrecv_W'
  · simp [hrecW] at hrecv_W'
  simp only [hrecW, Option.map_some, Option.some.injEq] at hrecv_W'
  have hpt_eq : pt = m := List.append_cancel_left hrecv_W'
  subst hpt_eq
  have hdec_real : P.kemDecaps (acceptInput realPEParams stB0.me kB preMsg0).pqspkBSk
      (acceptInput realPEParams stB0.me kB preMsg0).hdr.kemCt = some (vecU8 ss0) := by
    dsimp only [P, acceptInput, preMsg0, modelPrims, blockLevelPrims]
    rw [hhdr_ct, u8Vec_vecU8]
    simp only [vecU8_length, SignalPqxdh.kyberCtLen, beq_self_eq_true, ↓reduceIte, u8Vec_vecU8, hKyber1]
  have hdec_W' : (modelPrims X W').kemDecaps (acceptInput W' stB0.me kB preMsg0).pqspkBSk
      (acceptInput W' stB0.me kB preMsg0).hdr.kemCt = some (vecU8 ss0) := by
    dsimp only [W', acceptInput, preMsg0, modelPrims, blockLevelPrims]
    simp only [vecU8_length, SignalPqxdh.kyberCtLen, beq_self_eq_true, ↓reduceIte]
  have hrecReal : recvPrekeyState X realPEParams .B stB0.me kB preMsg0 rc = some (some (xB, gB, pt)) := by
    rw [← hrecW]
    unfold recvPrekeyState
    have hAccEq : SignalPqxdh.Model.acceptKeys P (acceptInput realPEParams stB0.me kB preMsg0) =
        SignalPqxdh.Model.acceptKeys (modelPrims X W') (acceptInput W' stB0.me kB preMsg0) := by
      unfold SignalPqxdh.Model.acceptKeys
      rw [hdec_real, hdec_W', hacc_in_eq, hcan_eq, hx_eq, hhkdf_eq]
    rw [hAccEq, show W'.C = realPEParams.C from rfl, hspqr_eq, hsp_eq]
  rcases htf : SignalMessage.tryFrom protoSignalCodec preMsg0.inner with _ | inner
  · unfold recvPrekeyState at hrecReal
    simp [htf] at hrecReal
  obtain ⟨st1, hmk⟩ : ∃ st1, markKyberUsed stB0 preMsg0 = some st1 := by
    simp [markKyberUsed, hkotB, hklrB, preMsg0, fileCapBytes]
  unfold pqRecvPrekeyModel
  rw [htf]
  dsimp only
  rw [show stB0.trusts ⟨⟨preMsg0.idPub⟩⟩ = true by simp [PqParty.trusts, hpeerB, idA_key, preMsg0]]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsessB,
    show preKeysNamedBy stB0 preMsg0 = some kB by simp [preKeysNamedBy, hspkB, hkotB, hklrB, preMsg0, kB],
    hpB, hrecReal, hmk]
  exact ⟨_, rfl⟩

private theorem keygenDirInv_initPeerA (tA : List.Vector (BitVec 8) (cliKeygenTapeLen 0))
    (peerPub : List.Vector (BitVec 8) 32)
    (dirA : List (String × List (BitVec 8)))
    (hInv : KeygenDirInv realPEParams .A 0
      (pqKeygenModel realPEParams realXeddsaSignVec .A 0 tA).1 dirA) :
    KeygenDirInv realPEParams .A 0
      { (pqKeygenModel realPEParams realXeddsaSignVec .A 0 tA).1 with
        peerId := some ⟨⟨peerPub⟩⟩ }
      (dirA ++ [(identityFile (partyAddressName .B), djbKey peerPub)]) := by
  set rA := pqKeygenModel realPEParams realXeddsaSignVec .A 0 tA
  set ikB := djbKey peerPub
  set stA0 : PqParty := { rA.1 with peerId := some ⟨⟨peerPub⟩⟩ }
  obtain ⟨hsh, hwf, hmem_dir, hdreq⟩ := hInv
  set idPath := identityFile (partyAddressName .B)
  set extra : List (String × List (BitVec 8)) := [(idPath, ikB)]
  have hkeys_dir : ∀ f ∈ dirA, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => isKeygenFsKey_cliKeygenPartyPaths .A 0 f.1 (hmem_dir f hf).1
  have hkeys_extra : ∀ f ∈ extra, IsKeygenFsKey (Arm64.normalizePath f.1) := by
    intro f hf
    rw [List.mem_singleton.mp hf]
    refine Or.inr (Or.inl ⟨"identities", partyAddressName .B, norm_identityFile_party .B, ?_⟩)
    decide
  have hkeys_dir' : ∀ f ∈ dirA ++ extra, IsKeygenFsKey (Arm64.normalizePath f.1) :=
    fun f hf => (List.mem_append.mp hf).elim (hkeys_dir f) (hkeys_extra f)
  have hid_len : ikB.length ≤ fileCapBytes := by simp [ikB, djbKey, fileCapBytes]
  set head0 :=
    [(addressFile, textBytes (partyAddress .A).text),
     (identityKeyPairFile, IdentityKeyPairStructure.encode
        ⟨djbKey (keyPairOf realPEParams.C rA.1.me.idPriv).publicKey.bytes, rA.1.me.idPriv.toList⟩),
     (registrationIdFile, le32 rA.1.me.regId)]
  set tailFiles :=
    rA.1.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes realPEParams.C i k)) ++
    rA.1.oneTime.map (fun (i, k) => (oneTimePreKeyFile i,
      match k with
      | some sk => oneTimeRecordBytes realPEParams.C i sk
      | none => [])) ++
    rA.1.kyberOneTime.map (fun (i, k) => (oneTimeKyberPreKeyFile i,
      match k with
      | some k => kyberRecordBytes i k
      | none => [])) ++
    (rA.1.kyberLastResort.map fun (i, k, seen) =>
      [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten
  have hst_eq : encodeDir realPEParams rA.1 = head0 ++ tailFiles := by
    unfold encodeDir
    simp [rA, pqKeygenModel, head0, tailFiles]
  have hst'_eq : encodeDir realPEParams stA0 = head0 ++ (idPath, ikB) :: tailFiles := by
    unfold encodeDir
    simp [stA0, rA, pqKeygenModel, head0, idPath, ikB, tailFiles,
      IdentityKey.serialize, PublicKey.serialize, djbKey, djbType]
  have hid_mem : idPath ∈ cliKeygenPartyPaths .A 0 := by simp [cliKeygenPartyPaths, idPath]
  refine ⟨⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2⟩,
    ⟨?_, ?_, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩,
    fun f hf => (List.mem_append.mp hf).elim (hmem_dir f) fun h2 =>
      (List.mem_singleton.mp h2) ▸ ⟨hid_mem, hid_len⟩, ?_⟩
  · intro _ _ h
    cases h
  · intro f hf
    simp only [hst'_eq, List.mem_append, List.mem_cons] at hf
    rcases hf with h1 | rfl | h2
    · exact hwf.2.1 f (hst_eq ▸ List.mem_append_left tailFiles h1)
    · have hlt_cap : fileCapBytes < 2 ^ 31 := by decide
      exact ⟨lt_of_le_of_lt hid_len hlt_cap, fun _ => hid_len⟩
    · exact hwf.2.1 f (hst_eq ▸ List.mem_append_right head0 h2)
  · have htail_kg : ∀ f ∈ tailFiles, IsKeygenFsKey (Arm64.normalizePath f.1) :=
      fun f hf => isKeygenFsKey_encodeDir realPEParams rA.1 f (hst_eq ▸ List.mem_append_right head0 hf)
    have htail_ne : ∀ f ∈ tailFiles, Arm64.normalizePath idPath ≠ Arm64.normalizePath f.1 := fun f hf => by
      simp only [tailFiles, List.mem_append, List.mem_map, List.mem_flatten] at hf
      rcases hf with (((⟨⟨_, _⟩, _, rfl⟩ | ⟨⟨_, _⟩, _, rfl⟩) | ⟨⟨_, _⟩, _, rfl⟩) |
        ⟨_, ⟨⟨_, _, _⟩, _, rfl⟩, hfl⟩)
      case inr =>
        rcases by simpa using hfl with rfl | rfl
        all_goals simp [idPath, norm_identityFile_party, norm_lastResortKyberPreKeyFile, norm_baseKeysFile]
      all_goals simp [idPath, norm_identityFile_party, norm_signedPreKeyFile, norm_oneTimePreKeyFile,
        norm_oneTimeKyberPreKeyFile]
    have hpt : ∀ p,
        (filesOf (encodeDir realPEParams stA0) p = filesOf (encodeDir realPEParams rA.1) p ∧
          filesOf (dirA ++ extra) p = filesOf dirA p) ∨
        filesOf (encodeDir realPEParams stA0) p = filesOf (dirA ++ extra) p := fun p => by
      by_cases hp : IsKeygenFsKey (Arm64.normalizePath p)
      · by_cases hpi : Arm64.normalizePath p = Arm64.normalizePath idPath
        · exact Or.inr (by
            rw [hst'_eq, filesOf_eq_of_norm_eq (hst'_eq ▸ isKeygenFsKey_encodeDir realPEParams stA0) hpi,
              filesOf_hit_kg head0 tailFiles idPath ikB (hpi ▸ hp) htail_kg htail_ne,
              filesOf_eq_of_norm_eq hkeys_dir' hpi,
              filesOf_hit_kg dirA [] idPath ikB (hpi ▸ hp) (by simp) (by simp)])
        · refine Or.inl ⟨?_, filesOf_append_kg_right dirA extra p hp hkeys_extra
            fun f hf => (List.mem_singleton.mp hf) ▸ hpi⟩
          rw [filesOf_eq_last_kg _ p hp (isKeygenFsKey_encodeDir realPEParams stA0),
            filesOf_eq_last_kg _ p hp (isKeygenFsKey_encodeDir realPEParams rA.1), hst'_eq, hst_eq]
          simp only [List.reverse_append, List.reverse_cons, List.find?_append, List.find?_cons,
            beq_false_of_ne (Ne.symm hpi), List.find?_nil, Option.or_none]
      · exact Or.inl ⟨(filesOf_of_not_isKeygenFsKey _ p (isKeygenFsKey_encodeDir realPEParams stA0) hp).trans
            (filesOf_of_not_isKeygenFsKey _ p (isKeygenFsKey_encodeDir realPEParams rA.1) hp).symm,
          (filesOf_of_not_isKeygenFsKey _ p hkeys_dir' hp).trans
            (filesOf_of_not_isKeygenFsKey _ p hkeys_dir hp).symm⟩
    refine ⟨fun p hnpub hnbk => (hpt p).elim (fun ⟨h1, h2⟩ => h1.trans ((hdreq.1 p hnpub hnbk).trans h2.symm)) id,
      fun idx => (hpt (baseKeysFile idx)).elim (fun ⟨h1, h2⟩ => ?_)
        (congrArg fun o : Option (List (BitVec 8)) => o.getD [])⟩
    rw [h1, h2, hdreq.2 idx]

private theorem honestRoundtrip_of_elfCorrect {elf : ElfImage} (hCorr : CliPqxdhElfCorrect elf) :
    ∀ (tA tB : List.Vector (BitVec 8) (cliKeygenTapeLen 0))
      (tInit : List.Vector (BitVec 8) initiateTapeLen)
      (rSend : List.Vector (BitVec 8) 64) (rc : BitVec 256)
      (m : List (BitVec 8)),
      m.length < 10 ^ 6 →
      let iKgA := cliKeygenInputs (keygenPartyAddress .A) 0 tA
      let iKgB := cliKeygenInputs (keygenPartyAddress .B) 0 tB
      CliReachesSampleNttStuckKeygen elf iKgA ∨
      CliReachesSampleNttStuckKeygen elf iKgB ∨
      ∃ fsA fsB,
        cliRun elf iKgA = some (.exited 0 [] fsA) ∧
        cliRun elf iKgB = some (.exited 0 [] fsB) ∧
        let dirA := cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA
        let dirB := cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB
        ∃ ikA ikB bundleFiles,
          keygenDirLookup dirA publicIdentityKeyFile = some ikA ∧
          keygenDirLookup dirB publicIdentityKeyFile = some ikB ∧
          copyPublicBundle dirB none = some bundleFiles ∧
          let dirA0 := dirA ++ [(identityFile (partyAddressName .B), ikB)]
          let dirB0 := dirB ++ [(identityFile (partyAddressName .A), ikA)]
          let iInit := cliKeygenInitInp dirA0 bundleFiles tInit
          CliReachesSampleNttStuckKeygen elf iInit ∨
          ∃ fsInit,
            cliRun elf iInit = some (.exited 0 [] fsInit) ∧
            let dirA1 := cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit
            let iSend := cliKeygenDirInputs dirA1 (.send (keygenPartyAddress .B)) [] rSend.toList m
            CliReachesSampleNttStuckKeygen elf iSend ∨
            ∃ wire fsSend,
              cliRun elf iSend = some (.exited 0 wire fsSend) ∧
              let iRecv := cliKeygenDirInputs dirB0 (.recv (keygenPartyAddress .A)) []
                (keyToBytes32 rc) wire
              CliReachesSampleNttStuckKeygen elf iRecv ∨
              (SignalPqxdh.kemHonestExchangeFails keygenPrimitives
                  (vecU8 (keygenLastResortSeed tB)) (vecU8 (initiateKemCoins tInit)) = false →
                ∃ fsRecv, cliRun elf iRecv = some (.exited 0 m fsRecv)) := by
  intro tA tB tInit rSend rc m hm_len
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  let hKg := (hCorr X).2.2.1
  let hDirEq := (hCorr X).2.2.2
  rcases hKg .A 0 (by omega) tA with ⟨_, hrunA, rfl⟩ | ⟨_, hstA⟩
  · rcases hKg .B 0 (by omega) tB with ⟨_, hrunB, rfl⟩ | ⟨_, hstB⟩
    · right
      right
      set rA := pqKeygenModel realPEParams realXeddsaSignVec .A 0 tA
      set rB := pqKeygenModel realPEParams realXeddsaSignVec .B 0 tB
      set fsA := filesOf (encodeKeygenOut realPEParams rA.1 rA.2 tA.toList)
      set fsB := filesOf (encodeKeygenOut realPEParams rB.1 rB.2 tB.toList)
      refine ⟨fsA, fsB, hrunA, hrunB, ?_⟩
      dsimp only
      have hdir_eq : ∀ (P : Party) (t : List.Vector (BitVec 8) (cliKeygenTapeLen 0)),
          let r := pqKeygenModel realPEParams realXeddsaSignVec P 0 t
          let fs := filesOf (encodeKeygenOut realPEParams r.1 r.2 t.toList)
          cliKeygenReadBack (cliKeygenPartyPaths P 0) fs = cliKeygenReadBack (cliKeygenAllPaths 0) fs :=
        fun P t => by
          dsimp only
          set r := pqKeygenModel realPEParams realXeddsaSignVec P 0 t
          set encOut := encodeKeygenOut realPEParams r.1 r.2 t.toList
          have hmiss : ∀ p, IsKeygenFsKey (Arm64.normalizePath p) →
              (∀ q ∈ [coinsFile, addressFile, identityKeyPairFile, registrationIdFile, signedPreKeyFile 1#32,
                      lastResortKyberPreKeyFile 1#32, publicIdentityKeyFile, publicRegistrationIdFile,
                      publicSignedPreKeyFile 1#32, publicLastResortKyberPreKeyFile 1#32],
                Arm64.normalizePath p ≠ Arm64.normalizePath q) →
              filesOf encOut p = none := fun p hpk hne =>
            filesOf_miss_kg encOut p hpk (isKeygenFsKey_encodeKeygenOut realPEParams r.1 r.2 t.toList) fun f hf => by
              have hf1 : f.1 ∈ encOut.map Prod.fst := List.mem_map_of_mem hf
              rw [show encOut.map Prod.fst = _ from encodeKeygenOut_paths_eq realPEParams realXeddsaSignVec P 0 t]
                at hf1
              simp only [List.range_zero, List.map_nil, List.append_nil] at hf1
              exact hne f.1 hf1
          have hkey_id : IsKeygenFsKey (Arm64.normalizePath (identityFile (partyAddressName P.other))) := by
            refine Or.inr (Or.inl ⟨"identities", partyAddressName P.other, norm_identityFile_party P.other, ?_⟩)
            decide
          have hkey_sess : IsKeygenFsKey (Arm64.normalizePath (sessionFile (keygenPartyAddress P.other))) := by
            refine Or.inr (Or.inl ⟨"sessions", (partyAddress P.other).text, norm_sessionFile_party P.other, ?_⟩)
            decide
          have hfs_miss : filesOf encOut (identityFile (partyAddressName P.other)) = none ∧
              filesOf encOut (sessionFile (keygenPartyAddress P.other)) = none := by
            refine ⟨hmiss _ hkey_id fun q hq => ?_, hmiss _ hkey_sess fun q hq => ?_⟩
            · rcases by simpa using hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals simp [norm_identityFile_party, norm_coinsFile, norm_addressFile,
                norm_identityKeyPairFile, norm_registrationIdFile, norm_signedPreKeyFile,
                norm_lastResortKyberPreKeyFile, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
                norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile]
            · rw [show keygenPartyAddress P.other = partyAddress P.other from rfl]
              rcases by simpa using hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals simp [norm_sessionFile_party, norm_coinsFile, norm_addressFile,
                norm_identityKeyPairFile, norm_registrationIdFile, norm_signedPreKeyFile,
                norm_lastResortKyberPreKeyFile, norm_publicIdentityKeyFile, norm_publicRegistrationIdFile,
                norm_publicSignedPreKeyFile, norm_publicLastResortKyberPreKeyFile]
          simp [cliKeygenPartyPaths, cliKeygenReadBack, hfs_miss.1, hfs_miss.2]
      have hdirA_eq : cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA =
          cliKeygenReadBack (cliKeygenAllPaths 0) fsA := hdir_eq .A tA
      have hdirB_eq : cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB =
          cliKeygenReadBack (cliKeygenAllPaths 0) fsB := hdir_eq .B tB
      set dirA := cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsA
      set dirB := cliKeygenReadBack (cliKeygenPartyPaths .B 0) fsB
      let ikA := djbKey (keyPairOf realPEParams.C rA.1.me.idPriv).publicKey.bytes
      let ikB := djbKey (keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes
      set spkPrivB := clampScalar (toByteVec 32 ((tB.toList.drop 36).take 32))
      set spkSigB := realXeddsaSignVec (clampScalar (toByteVec 32 (tB.toList.take 32)))
        (djbKey (keyPairOf realPEParams.C spkPrivB).publicKey.bytes) (toByteVec 64 ((tB.toList.drop 68).take 64))
      set klrPairB := kyber1024KeyPair (stride4Bytes64 tB.toList 132).toList
      set klrPubB := toByteVec 1568 klrPairB.1
      set klrSecB := toByteVec 3168 klrPairB.2
      set klrSigB := realXeddsaSignVec (clampScalar (toByteVec 32 (tB.toList.take 32)))
        (kyberKey klrPubB) (toByteVec 64 ((tB.toList.drop 388).take 64))
      let kB : ResponderPreKeySecrets :=
        { spkId := 1#32
          spkPriv := spkPrivB
          kpkId := 1#32
          kpkPub := klrPubB
          kpkSec := klrSecB
          opk := none }
      let bB : PreKeyBundleFields := honestBundle realPEParams.C rB.1.me kB spkSigB klrSigB
      let bundleFiles := (publicBundleOf bB).files bundleDir
      refine ⟨ikA, ikB, bundleFiles, ?_, ?_, ?_, ?_⟩
      · rw [show dirA = _ from hdirA_eq]
        exact keygenDirLookup_pubId (by omega) tA
      · rw [show dirB = _ from hdirB_eq]
        exact keygenDirLookup_pubId (by omega) tB
      · rw [show dirB = _ from hdirB_eq]
        exact copyPublicBundle_keygen_eq_publicBundleOf realPEParams realXeddsaSignVec .B (by omega)
          tB rfl rfl none
      set stA0 : PqParty := { rA.1 with peerId := some ⟨⟨(keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes⟩⟩ }
      set stB0 : PqParty := { rB.1 with peerId := some ⟨⟨(keyPairOf realPEParams.C rA.1.me.idPriv).publicKey.bytes⟩⟩ }
      have hInvA0 : KeygenDirInv realPEParams .A 0 stA0 (dirA ++ [(identityFile (partyAddressName .B), ikB)]) :=
        keygenDirInv_initPeerA tA (keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes dirA (by
          rw [show dirA = _ from hdirA_eq]
          exact keygenDirInv_after_keygen realPEParams realXeddsaSignVec .A (by omega) tA)
      have hInvB0 : KeygenDirInv realPEParams .B 0 stB0 (dirB ++ [(identityFile (partyAddressName .A), ikA)]) :=
        keygenDirInv_initPeer .B
          (by
            rw [show dirB = _ from hdirB_eq]
            exact keygenDirInv_after_keygen realPEParams realXeddsaSignVec .B (by omega) tB)
          rfl rfl (fun h => nomatch h) (keyPairOf realPEParams.C rA.1.me.idPriv).publicKey.bytes
      have hsigs : bB.signaturesVerify X realPEParams = true := by
        have hik_pk : vecU8 (keyPairOf realPEParams.C rB.1.me.idPriv).publicKey.bytes =
            (realUnreachedPrims kyber1024KemKeyGen).sigPkGen (vecU8 rB.1.me.idPriv) := by
          change vecU8 (x25519PubFromSecretRef (clampScalar rB.1.me.idPriv)) =
            vecU8 (x25519PubFromSecretRef (clampScalar (u8Vec 32 (vecU8 rB.1.me.idPriv))))
          rw [u8Vec_vecU8]
        unfold PreKeyBundleFields.signaturesVerify
        rw [modelPrims_realPEParamsWithKeygen_eq, Bool.and_eq_true]
        dsimp only [bB, honestBundle, kB, initiateInput]
        rw [show spkSigB = realXeddsaSignVec rB.1.me.idPriv
              (djbKey (keyPairOf realPEParams.C spkPrivB).publicKey.bytes)
              (toByteVec 64 ((tB.toList.drop 68).take 64)) from rfl,
          show klrSigB = realXeddsaSignVec rB.1.me.idPriv (kyberKey klrPubB)
              (toByteVec 64 ((tB.toList.drop 388).take 64)) from rfl,
          vecU8_realXeddsaSignVec, vecU8_realXeddsaSignVec, hik_pk]
        exact ⟨realXeddsaSign_correct kyber1024KemKeyGen _ _ _, realXeddsaSign_correct kyber1024KemKeyGen _ _ _⟩
      obtain ⟨stA1, stA2, preMsg, hInitMod, hstA1_klr, hstA1_party, hSendMod,
          hinner_lt, hRecvMod_of_kem⟩ :=
        honestFirstMsg_models X stA0 stB0 spkPrivB spkSigB klrPubB klrSecB klrSigB tInit rSend rc m
          hm_len rfl rfl rfl rfl rfl rfl rfl rfl hsigs
      have hStepOk : ∀ {i₂ : Inputs} {out : List (BitVec 8)}
          {f₁ f₂ fs₁ : String → Option (List (BitVec 8))} {o : Outcome},
          cliRun elf i₂ = some o → OutcomeDirReadEquiv f₁ f₂ (.exited 0 out fs₁) o →
          ∃ fs₂, cliRun elf i₂ = some (.exited 0 out fs₂) ∧
            OutcomeDirReadEquiv f₁ f₂ (.exited 0 out fs₁) (.exited 0 out fs₂) :=
        fun {_ _ _ _ _ o} hrun hodre => by
          cases o with
          | aborted => cases hodre
          | exited c o' fs₂ =>
              rcases hodre with ⟨h1, h2, h3, h4⟩
              subst h1
              subst h2
              exact ⟨fs₂, hrun, ⟨rfl, rfl, h3, h4⟩⟩
      have hFsNoExtra : ∀ {P : Party} {st : PqParty} {dir : List (String × List (BitVec 8))} {cmd : Cmd}
          {coins stdin : List (BitVec 8)} {i₁ : Inputs},
          KeygenDirInv realPEParams P 0 st dir → i₁.dirs = (cliKeygenDirInputs dir cmd [] coins stdin).dirs →
          (∀ a d, cmd = .init a d → False) → i₁.files = encodeDir realPEParams st ++ [] ++ [(coinsFile, coins)] →
          coins.length ≤ fileCapBytes →
          InputsFsValid (cliKeygenDirInputs dir cmd [] coins stdin) ∧
          FsReadEquiv (Arm64.Process.initFsState (cliProcessInputs i₁))
            (Arm64.Process.initFsState (cliProcessInputs (cliKeygenDirInputs dir cmd [] coins stdin))) :=
        fun hInv hdirs hcmd hfiles hcoins =>
          fsReadEquiv_keygenDir hInv hdirs (fun a d h => (hcmd a d h).elim) hfiles (by simp) (by simp)
            (fun _ => by simp [NoBundleFiles]) hcoins
      -- Step 3: Alice's `init` via `hDirEq`
      set dirA0 := dirA ++ [(identityFile (partyAddressName .B), ikB)]
      let iInit₁ := pqInitInputs realPEParams stA0 bB tInit
      let iInit₂ := cliKeygenInitInp dirA0 bundleFiles tInit
      obtain ⟨hB_kg, hB_load, hB_npub⟩ := publicBundleOf_files_props bB
      obtain ⟨hvalid_init, hfs_init⟩ := fsReadEquiv_keygenDir (i₁ := iInit₁)
        (cmd := .init (keygenPartyAddress .B) bundleDir) (extra := bundleFiles)
        (coins := tInit.toList) (stdin := []) hInvA0 rfl (fun _ _ h => (Cmd.init.inj h).2.symm) rfl hB_kg hB_load
        (fun h => by simp [iInit₁, pqInitInputs, pqInputs] at h) (by
          rw [tInit.toList_length]
          decide)
      rcases (hDirEq stA0 hInvA0.2.1).1 bB tInit iInit₂ rfl hvalid_init
          (by simp [iInit₂, pqInitInputs, cliKeygenDirInputs, pqInputs, stA0, rA, pqKeygenModel,
            keygenPartyAddress, partyAddress])
          rfl hfs_init with ⟨oInit, hrunInit, hODRE_init⟩ | ⟨_, hstInit⟩
      · right
        rw [hInitMod] at hODRE_init
        obtain ⟨fsInit, hrunInit, hODRE_init⟩ := hStepOk hrunInit hODRE_init
        obtain ⟨dirA1, _, _, _, hafterInit, hInvA1⟩ := cliKeygenAfter_of_pqStep (i₁ := iInit₁) (i₂ := iInit₂)
          (by omega) hInvA0
          (PqStep.init bB tInit stA1 [] rfl hInitMod)
          (by
            unfold lastResortUses
            rw [hstA1_klr]
            simp [stA0, rA, pqKeygenModel])
          (fun f hf => by
            simp only [iInit₁, pqInitInputs, pqInputs, List.mem_append, List.mem_singleton] at hf
            rcases hf with (h1 | h2) | rfl
            · exact isKeygenFsKey_encodeDir realPEParams stA0 f h1
            · exact hB_kg f h2
            · exact isKeygenFsKey_coinsFile)
          (fun p hp => filesOf_append_nonPublic_eq
            (fun f hf => isKeygenFsKey_cliKeygenPartyPaths .A 0 f.1 (hInvA0.2.2.1 f hf).1) hB_kg hB_npub hp)
          hODRE_init
        refine ⟨fsInit, hrunInit, ?_⟩
        have hInvA1' : KeygenDirInv realPEParams .A 0 stA1 (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit) := by
          simp only [cliKeygenAfter, Option.some.injEq, Prod.mk.injEq] at hafterInit
          exact hafterInit.1.symm ▸ hInvA1
        -- Step 4: Alice's `send` via `hDirEq`
        let wire := wirePrekey :: preMsg.bytes
        let iSend₂ := cliKeygenDirInputs (cliKeygenReadBack (cliKeygenPartyPaths .A 0) fsInit)
          (.send (keygenPartyAddress .B)) [] rSend.toList m
        obtain ⟨hvalid_send, hfs_send⟩ := hFsNoExtra (i₁ := pqSendInputs realPEParams stA1 m rSend)
          (cmd := .send (keygenPartyAddress .B)) (coins := rSend.toList) (stdin := m) hInvA1' rfl
          (fun _ _ h => nomatch h) rfl (by
            rw [rSend.toList_length]
            decide)
        rcases (hDirEq stA1 hInvA1'.2.1).2.1 m rSend iSend₂ (by omega) hvalid_send
            (by simp [iSend₂, pqSendInputs, cliKeygenDirInputs, pqInputs, hstA1_party,
              keygenPartyAddress, partyAddress])
            rfl hfs_send with ⟨oSend, hrunSend, hODRE_send⟩ | ⟨_, hstSend⟩
        · right
          simp only [show ¬ (m.length > stdinCapBytes) by
              unfold stdinCapBytes
              omega,
            show ¬ (m.length > maxPlaintextBytes) by
              unfold maxPlaintextBytes
              omega, ↓reduceIte, hSendMod] at hODRE_send
          obtain ⟨fsSend, hrunSend, _⟩ := hStepOk hrunSend hODRE_send
          refine ⟨wire, fsSend, hrunSend, ?_⟩
          -- Step 5: Bob's `recv` via `hDirEq`
          let iRecv₂ := cliKeygenDirInputs (dirB ++ [(identityFile (partyAddressName .A), ikA)])
            (.recv (keygenPartyAddress .A)) [] (keyToBytes32 rc) wire
          obtain ⟨hvalid_recv, hfs_recv⟩ := hFsNoExtra (i₁ := pqRecvInputs realPEParams stB0 wire rc)
            (cmd := .recv (keygenPartyAddress .A)) (coins := keyToBytes32 rc) (stdin := wire) hInvB0 rfl
            (fun _ _ h => nomatch h) rfl (by simp [keyToBytes32, fileCapBytes])
          rcases (hDirEq stB0 hInvB0.2.1).2.2.2.1 preMsg rc iRecv₂ hinner_lt
              (fun _ _ h => by cases h) hvalid_recv
              (by simp [iRecv₂, pqRecvInputs, cliKeygenDirInputs, pqInputs, stB0, rB, pqKeygenModel,
                keygenPartyAddress, partyAddress])
              rfl hfs_recv with ⟨oRecv, hrunRecv, hODRE_recv⟩ | ⟨_, hstRecv⟩
          · right
            intro hkemOk
            have hKyberDecaps : realPEParams.Q.decaps kB.kpkSec
                (realPEParams.Q.encaps kB.kpkPub (initiateKemCoins tInit)).1 =
                (realPEParams.Q.encaps kB.kpkPub (initiateKemCoins tInit)).2 := by
              have hstride : stride4Bytes64 tB.toList 132 = keygenLastResortSeed tB := by
                apply List.Vector.eq
                unfold stride4Bytes64 keygenLastResortSeed
                simp only [List.Vector.toList_ofFn]
                congr 1
                funext j
                have hlt : 132 + 4 * j.val < tB.toList.length := by
                  rw [tB.toList_length]
                  unfold cliKeygenTapeLen
                  omega
                simp only [List.getD, List.Vector.get, List.getElem?_eq_getElem hlt]
                rfl
              have htv : ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = n → (toByteVec n bs).toList = bs :=
                fun n bs h => List.ext_getElem (by simp [toByteVec, h]) fun i _ hi2 => by simp [toByteVec, hi2]
              let encRes := realPEParams.Q.encaps klrPubB (initiateKemCoins tInit)
              have hkg_eq : keygenPrimitives.kemKeyGen (vecU8 (keygenLastResortSeed tB)) =
                  (vecU8 klrPubB, vecU8 klrSecB) := by
                dsimp only [keygenPrimitives, modelPrimsWithKeygen, modelPrims, blockLevelPrims,
                  PEParamsWithKeygen.toUnreachedPrims, realPEParamsWithKeygen]
                unfold kyber1024KemKeyGen
                rw [show (vecU8 (keygenLastResortSeed tB)).map UInt8.toBitVec = (keygenLastResortSeed tB).toList by
                    unfold vecU8 toU8
                    rw [List.map_map, show (UInt8.toBitVec ∘ UInt8.ofBitVec) = id from funext UInt8.toBitVec_ofBitVec,
                      List.map_id],
                  ← hstride]
                change (toU8 klrPairB.1, toU8 klrPairB.2) = _
                unfold vecU8
                rw [htv 1568 _ (by simp [klrPairB, kyber1024KeyPair]),
                  htv 3168 _ (by simp [klrPairB, kyber1024KeyPair])]
              have henc_kg : keygenPrimitives.kemEncaps (vecU8 klrPubB) (vecU8 (initiateKemCoins tInit)) =
                  some (vecU8 encRes.2, vecU8 encRes.1) := by
                dsimp only [keygenPrimitives, modelPrimsWithKeygen, modelPrims, blockLevelPrims,
                  realPEParamsWithKeygen, SignalPqxdh.kyberPkLen]
                rw [vecU8_length, u8Vec_vecU8, u8Vec_vecU8]
                rfl
              have hdec_kg : keygenPrimitives.kemDecaps (vecU8 klrSecB) (vecU8 encRes.1) =
                  some (vecU8 (realPEParams.Q.decaps klrSecB encRes.1)) := by
                dsimp only [keygenPrimitives, modelPrimsWithKeygen, modelPrims, blockLevelPrims,
                  realPEParamsWithKeygen, SignalPqxdh.kyberCtLen]
                rw [vecU8_length, u8Vec_vecU8, u8Vec_vecU8]
                rfl
              have hkem_imp : ∀ {P : SignalPqxdh.Primitives} {kgSeed encCoins pk sk ss ct},
                  P.kemKeyGen kgSeed = (pk, sk) → P.kemEncaps pk encCoins = some (ss, ct) →
                  SignalPqxdh.kemHonestExchangeFails P kgSeed encCoins = false →
                  P.kemDecaps sk ct = some ss := fun hkg henc hf => by
                unfold SignalPqxdh.kemHonestExchangeFails at hf
                rw [hkg] at hf
                dsimp only at hf
                rw [henc] at hf
                simpa using hf
              have hres := hkem_imp hkg_eq henc_kg hkemOk
              rw [hdec_kg] at hres
              have hss_eq := congrArg (u8Vec 32) (Option.some.inj hres)
              rwa [u8Vec_vecU8, u8Vec_vecU8] at hss_eq
            obtain ⟨stB1, hRM⟩ := hRecvMod_of_kem hKyberDecaps
            have hwire_not_gt : ¬ (wire.length > stdinCapBytes) :=
              Nat.not_lt.mpr (honest_send_ciphertext_le_stdinCap
                (fun x g hs =>
                  let ⟨⟨g₀, hR, _, heq⟩, _⟩ := hInvA1'.2.1.1 x g hs
                  ⟨g₀, hR, heq⟩)
                (by
                  unfold maxPlaintextBytes
                  omega) hSendMod).2
            simp only [show (wirePrekey :: preMsg.bytes) = wire from rfl, hwire_not_gt, ↓reduceIte, hRM]
              at hODRE_recv
            obtain ⟨fsRecv, hrunRecv, _⟩ := hStepOk hrunRecv hODRE_recv
            exact ⟨fsRecv, hrunRecv⟩
          · exact Or.inl (cliReachesSampleNttStuck_imp_keygen hstRecv)
        · exact Or.inl (cliReachesSampleNttStuck_imp_keygen hstSend)
      · exact Or.inl (cliReachesSampleNttStuck_imp_keygen hstInit)
    · exact Or.inr (Or.inl hstB)
  · exact Or.inl hstA

/-! ## 4. Main theorem -/

/-- Whole-ELF functional correctness `CliPqxdhElfCorrect elf` implies the L4-decoupled
process-boundary well-behavedness and honest roundtrip property `CliProcessWellBehaved elf`. -/
theorem cliProcessWellBehaved_of_elfCorrect {elf : ElfImage} (hCorr : CliPqxdhElfCorrect elf) :
    CliProcessWellBehaved elf where
  keygenTotal := fun P n hn t => by
    rcases (hCorr (realPEParamsWithKeygen.toUnreachedPrims realMathOracles)).2.2.1 P n hn t with
      ⟨_, hrun, rfl⟩ | ⟨_, hexc⟩
    · exact Or.inl ⟨_, hrun⟩
    · exact Or.inr hexc
  gameTraceSilentAndTotal := gameTraceSilentAndTotal_of_elfCorrect hCorr
  honestRoundtrip := honestRoundtrip_of_elfCorrect hCorr

end Computational.Proofs.LibsignalCli.ProcessWellBehaved
