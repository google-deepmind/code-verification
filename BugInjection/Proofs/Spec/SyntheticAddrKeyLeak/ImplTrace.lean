/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug01.Witness
public import BugInjection.Proofs.Spec.SyntheticAddrKeyLeak.Defs
public import BugInjection.Proofs.Spec.Common.CompFitsPin
public import BugInjection.Proofs.Spec.Common.CompFitsSatisfiable
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import Symbolic.Proofs.SpecLemmas.ElfBindingSha256 -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.Common.CompHooks0Eq
import BugInjection.Proofs.Spec.Common443.CliCoinSplit
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import BugInjection.Proofs.Spec.Common443.CompI0Laws
import BugInjection.Proofs.Spec.Common443.CompMemoInjGt
import BugInjection.Proofs.Spec.Common443.CompMemoInjGtDraws
import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
import BugInjection.Proofs.Spec.Common443.CompPrefixInvBundle
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import BugInjection.Proofs.Spec.Common443.CompPrefixInvIni
import BugInjection.Proofs.Spec.Common443.CompPrefixInvStruct
import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.PartyStates
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.PtDead
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ShaGuard
import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard
import BugInjection.Proofs.Spec.CliExec.CompHooks0
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealGuard
import BugInjection.Proofs.Spec.SyntheticAddrKeyLeak.NoFullExplains
import Symbolic.Proofs.Refinement.Composed.Cli.Model
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.InputsInj
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.Refinement.Cli.ExternWitness

/-!
# Direct-ELF 2-Call CLI Implementation Trace Builder and Spec-Half Bridge for `AddrKeyLeakCli`

Reduces `(cliCompShapeElf addrs).ImplHalf` at `akFitsPinned Witnesses.AddrKeyLeakCli.setup` on any
`H : Arm64.Process.ElfImage` to two direct-ELF `cliRunElf H addrs` call outcomes (`akInp0`,
`akInp1 files0` → `akOut0 files0`, `akOut1 files1`) validated by `ValidCall0Files`.

Why `akI0` / `akHooks0` instead of `compI0` / `compHooks0`:
On direct-ELF (`0`-hook) runs, `elfRelGuarded elf _interp W i o` requires `RealHooksAgreeOnInput W i`,
which checks agreement between `pqSendModel ⟨W.C, W.Q⟩` and `pqSendModel realCliHooks`. The shared
table `compSha256` inside `compI0` / `compHooks0` only caches `"hello bob"`'s ciphertext block
(`fca4e87c...`); `"attack-at-dawn"` (`5d39d22c...`) misses the table and falls back to
`compDefaultSha256` (`0xd7d7d7d7...`), so `RealHooksAgreeOnInput compHooks0 (akInp1 files0)` is
provably false. Keeping shared modules untouched (preserving `.olean` caches), we define `akI0` as
`compI0` with `sha256CompressSymbol` mapped to real `sha256Compress`, `akHooks0 := withRealSha256
compHooks0`, and prove:
- `akI0_externContractsHoldCli`, `akI0_hooksMatchPlaced`;
- `spec_half_ak` (combining `NoFullExplains.not_explains_any_interp` with `akI0`-instantiated
  `CollisionAfterExplainedPrefix` refutation on the 14-byte plaintext `"attack-at-dawn"`);
- `akCoinsFresh`;
- `realHooksAgreeOnInput_akInp0` and `realHooksAgreeOnInput_akInp1` (using an
  `OutgoingTripleRatchet.encrypt` congruence lemma so `spqr.send` is checked solely against the
  plaintext-independent tabled `compP0RealFast` / `realP0Hybrid` entries without re-evaluating
  SHA-256 on `"attack-at-dawn"`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.ImplTrace

open Arm64 (FsPath normalizePath)
open CryptoGames.LibsignalSession
  (Crypto GhostState Mut OutgoingTripleRatchet SessionState SignalMessage SignalMessageProtoCodec Spqr)
open CryptoProofLib.Refinement (ByteString ExternInterpretation)
open CryptoVerification.E2E
  (PEParams PreKeyBundleFields RecordExtras ReachablePqxdhSession fitVec initiateTapeLen
   pqxdhSessionParams pqxdhSpqrSession)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (sha256Compress)
open CryptoVerification.SignalSession
  (Address CliElfAddrs CliHooks Inputs Outcome PqParty PqxdhPartyInSpecDomain bundleDir cliRunElf
   coinsFile encodeDir filesOf partyDirs pqInitInputs pqInputs pqSendInputs publicBundleOf)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent MachineEvent RunEvent)
open DY.Libsignal.Refinement
  (CryptoEquationsHold ExternCryptoLawsHold StubSymbol aesCbcDecryptSymbol aesCbcEncryptSymbol
   sha256CompressFunction sha256CompressSymbol shaStateBytes shaStateOfBytes torsionShift
   x25519AgreementSymbol x25519PublicKeySymbol x25519TorsionSymbol)
open DY.Libsignal.PQXDH.Refinement
  (X25519TorsionShiftsRejected kyberDecapsSymbol kyberEncapsSymbol libcruxHmacSymbol)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (Compat EventMatchesEntry Explains ExplainsMoves Ghost MatchedPrefix MemoCollisionOn
   Move OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF Records RecordsWF Sem VisEntry
   assumedInjective eventBytes eventKind gamma gamma' prefixTerms ptEntryOfNextEncrypt
   pubBytes randTerm runTraceMoves runVis secretBytes setupPublic setupSecret X25519PubCanonical)
open DY.Libsignal.Composed.Refinement.Cli
  (BundleFilesFlat CliCall CliTraces CliTurn CoinsFresh DirectorySnapshot ExternContractsHoldCli
   FilesBounded HonestBundleDir HooksMatchInterpretation HooksMatchPlaced InputsEquiv InputsFor
   InvertsGuarded RealHooksAgreeOnInput StdinBounded ValidCall bobUuid bobPreKeyFiles bundleBlob
   commonFiles initDirs realCliHooks runEventOf runInput scrub shaStateOfBytes_shaStateBytes
   withRealSha256)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (DirsAgreeOnInput ModelAgreesOnInput)
open DY.Libsignal.Composed.Refinement.Cli.SDet
  (PqPartyEquiv filesOf_append_of_regular regularFileList_bundle_files regularFileList_coins
   regularFileList_encodeDir)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.Proofs.Swarm.UA.Defs (SchedFits callsOf)
open Symbolic.Proofs.Swarm.UA.ClassicalBridge (BreakFree breakFree_nil)
open Symbolic.BugInjection
  (PQXDHSpqrSetup SetupMatches TorsionShiftsRecorded cliCompShape cliCompShapeElf fillFresh)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0
  (compAesDec compAesPerm compHmac compI0 compKyberDecaps compKyberEncaps compLookupDh
   compLookupPub compLookupTorsion)
open Symbolic.BugInjection.Proofs.Common.CoinsFresh (coinsFresh_of_compFits)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (compHooks0 compI0_externContractsHoldCli compI0_hooksAgree compRecordsI0)
open Symbolic.BugInjection.Proofs.Common.CompHooks0Eq (compHooks0_eq)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose
  (cliCoins0_eq_fast cliCoins0_length)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge
  (breakFree_cons_run not_collisionAfterExplainedPrefix_of_splits not_nextEventCollidesClassical_init
   not_nextEventCollidesClassical_send not_readCollisionCliClassical_of_no_recv)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws
  (compI0_agreement compI0_aesDecrypt compI0_aesEncrypt compI0_cryptoEquationsHold compI0_hmac
   compI0_kyberDecaps compI0_kyberEncaps compI0_pubCanonical compI0_publicKey compI0_torsion
   compI0_torsionShiftsRejected compLookupDh_length compLookupPub_length)
open Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt
  (MemoInjGt bytes_rec_gAll compKyberEncaps_drop_length forall2_exists_left
   memoInjGt_concat memoInjGt_draws_of_aliceVis memoInjGt_hkdfBlock1 memoInjGt_hkdfBlock2
   memoInjGt_hmac memoInjGt_kemPk memoInjGt_lit memoInjGt_of_dhPk memoInjGt_pqxdhKdf_none
   memoInjGt_prefixTerms memoInjGt_serialize_local_tr memoInjGt_serializedIk
   memoInjGt_setupSecret memoInjGt_spqrInit memoInjGt_storedSecrets_of_inv
   not_pt_collision_of_ne_bytes setupPublic_2 setupPublic_4 setupPublic_6 setupSecret_1
   setupSecret_2 setupSecret_4)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvIni
  (movesAnchored_append_left' runMoves_cons_fst' storedSecrets_inv_of_no_setup)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes bunBytes_eq)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443
  (bundleBytes bundleBytes_getElem4_ne_one call0RngEvents call0RngEvents_kind call0RngEvents_length)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files commonFiles_alice_eq_ssAliceBaseFiles bobFiles_eq_ssBobBaseFiles
   cliCoins0_eq_ssC0Coins compRecordsI0_wf_of_plausible hbInp0 honestPublicBundle_eq_ssBundle
   invertsGuarded_of_noInverts mkInp mkTurn sameCliEval scrubList ssAliceBaseFiles ssBobBaseFiles
   ssBundle ssC0Coins ssC1Coins ssCall0 ssInp0 ssOut0 validCall0Files_alice_records_ne_none
   validCall0Files_cliFilePath validCall0Files_sameCliEval validCall0Files_scrub_bounded
   validCall0Files_scrub_cliFilePath)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates
  (hbAlice0 hbAlice1 hbAlice1Files hbBundleFields hbTape0)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ShaGuard
  (realHooksAgreeOnInput_hbInp0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard
  (checkInitEq checkPartyWF compP0 compP0Real compP0RealFast dummyX initiateState_eq_of_checkInitEqAt
   inputsEquiv_symm inputsEquiv_trans modelAgreesOnInput_of_pqInitInputsAt
   modelAgreesOnInput_of_pqSendInputsAt pqInitInputsFast pqInitInputs_eq_fast pqPartyEquiv_of_checkPartyWF
   pqSendInputsFast pqSendInputs_eq_fast sha256CompressTabled_eq_spqr)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealGuard
  (checkInitEqReal checkPartyKeysInTable dirsAgreeOnInput_of_pqSendInputs_pending
   eq_of_sessionPairOptEqBool initiateStateFast initiateState_eq_fast reachReal_of_init realP0
   realP0Hybrid realP0_eq_hybrid sessionPairOptEqBool)
open Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.Defs
  (akEvents akEvents_eq akSetup akTrace bunBytes_eq_bundleBytes call0RngEvents_drop_33_gt_14
   call0RngEvents_take_1_gt_14 coins0 coins0_length coins1 evInit evSend init_draws_coins0_eq_call0
   list_eq_two_splits pt1 pt1_length sentWire1 schedFits_evInit)
open Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.NoFullExplains
  (not_explains_any_interp)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath
   cliEvalAt cliEvalAt_idle cliFilesOf_eq_evalAt commonFiles_alice_bounded
   commonFiles_alice_cliFilePath commonFiles_bob_bounded commonFiles_bob_cliFilePath
   filesBounded_of_cliFilePaths honestBundleDir_honestPublicBundle honestBundleDir_to_flat_and_honest
   initDirs_alice_no_session inputsFor_of_cliFilePaths parseBundleFiles_of_honestBundleDir)
open Symbolic.BugInjection.Synthetic

/-! ## 1. `akI0`, `akHooks0`, and `akFitsPinned` -/

/-- `ExternInterpretation` agreeing with `compI0` on every symbol except `sha256CompressSymbol`,
which evaluates the real FIPS 180-4 SHA-256 block compression `sha256Compress`. -/
def akI0 : ExternInterpretation :=
  fun s args =>
    if s = sha256CompressSymbol then
      match args with
      | [st, blk] =>
        some (shaStateBytes (sha256Compress (shaStateOfBytes st) blk))
      | _ => none
    else
      compI0 s args

/-- Concrete `CliHooks` pairing `compHooks0` with real `sha256Compress`. -/
def akHooks0 : CliHooks :=
  withRealSha256 compHooks0

private theorem akI0_eq_compI0_of_ne {s : StubSymbol} (h : s ≠ sha256CompressSymbol)
    (args : List ByteString) : akI0 s args = compI0 s args := by
  unfold akI0; simp [h]

theorem akI0_publicKey (sk : HwBytes) :
    akI0 x25519PublicKeySymbol [sk] = some (compLookupPub sk) := by
  rw [akI0_eq_compI0_of_ne (by decide)]
  exact compI0_publicKey sk

theorem akI0_agreement (sk pk : HwBytes) :
    akI0 x25519AgreementSymbol [sk, pk] = some (compLookupDh sk pk) := by
  rw [akI0_eq_compI0_of_ne (by decide)]
  exact compI0_agreement sk pk

theorem akI0_torsion (pt : HwBytes) (b : BitVec 8) :
    akI0 x25519TorsionSymbol [pt, [b]] = compLookupTorsion pt b := by
  rw [akI0_eq_compI0_of_ne (by decide)]
  exact compI0_torsion pt b

theorem akI0_aesEncrypt (text k iv : HwBytes) :
    akI0 aesCbcEncryptSymbol [text, k, iv] = some (compAesPerm k iv text) := by
  rw [akI0_eq_compI0_of_ne (by decide)]
  exact compI0_aesEncrypt text k iv

theorem akI0_aesDecrypt (text k iv : HwBytes) :
    akI0 aesCbcDecryptSymbol [text, k, iv] = compAesDec k iv text := by
  rw [akI0_eq_compI0_of_ne (by decide)]
  exact compI0_aesDecrypt text k iv

theorem akI0_kyberEncaps (pk e : HwBytes) :
    akI0 kyberEncapsSymbol [pk, e] = some (compKyberEncaps e) := by
  rw [akI0_eq_compI0_of_ne (by decide)]
  exact compI0_kyberEncaps pk e

theorem akI0_kyberDecaps (sk ct : HwBytes) :
    akI0 kyberDecapsSymbol [sk, ct] = some (compKyberDecaps ct) := by
  rw [akI0_eq_compI0_of_ne (by decide)]
  exact compI0_kyberDecaps sk ct

theorem akI0_hmac (k d : HwBytes) :
    akI0 libcruxHmacSymbol [k, d] = some (compHmac k d) := by
  rw [akI0_eq_compI0_of_ne (by decide)]
  exact compI0_hmac k d

theorem akI0_sha256CompressFunction : sha256CompressFunction akI0 = sha256Compress := by
  funext st blk
  unfold sha256CompressFunction akI0
  simp only [↓reduceIte, Option.getD_some, shaStateOfBytes_shaStateBytes]

private theorem akI0_torsionShift (pt : HwBytes) (t : Fin 8) :
    torsionShift akI0 pt t = torsionShift compI0 pt t := by
  unfold torsionShift
  simp only [akI0_eq_compI0_of_ne (by decide : x25519TorsionSymbol ≠ sha256CompressSymbol)]

theorem akI0_pubBytes (b : HwBytes) : pubBytes akI0 b = pubBytes compI0 b := by
  unfold pubBytes
  rw [akI0_eq_compI0_of_ne (by decide)]

theorem akI0_commonFiles (r : ProtocolSetup) (p : Participant) :
    commonFiles akI0 r p = commonFiles compI0 r p := by
  unfold commonFiles
  simp only [akI0_pubBytes]

theorem akI0_bobPreKeyFiles (r : ProtocolSetup) :
    bobPreKeyFiles akI0 r = bobPreKeyFiles compI0 r := by
  unfold bobPreKeyFiles
  simp only [akI0_pubBytes]

theorem akI0_initDirs (r : ProtocolSetup) : initDirs akI0 r = initDirs compI0 r := by
  funext p
  unfold initDirs
  simp only [akI0_commonFiles, akI0_bobPreKeyFiles]

theorem akI0_cryptoEquationsHold : CryptoEquationsHold akI0 where
  x25519_agreement_commutes a b := by
    simp only [akI0_eq_compI0_of_ne (by decide : x25519AgreementSymbol ≠ sha256CompressSymbol),
      akI0_eq_compI0_of_ne (by decide : x25519PublicKeySymbol ≠ sha256CompressSymbol)]
    exact compI0_cryptoEquationsHold.x25519_agreement_commutes a b
  x25519_agreement_length a p := by
    rw [akI0_eq_compI0_of_ne (by decide)]
    exact compI0_cryptoEquationsHold.x25519_agreement_length a p
  x25519_public_key_length a := by
    rw [akI0_eq_compI0_of_ne (by decide)]
    exact compI0_cryptoEquationsHold.x25519_public_key_length a
  x25519_agreement_reads_u_coordinate a b b' hb hb' hu := by
    simp only [akI0_eq_compI0_of_ne (by decide : x25519AgreementSymbol ≠ sha256CompressSymbol)]
    exact compI0_cryptoEquationsHold.x25519_agreement_reads_u_coordinate a b b' hb hb' hu
  x25519_agreement_torsion_invariant secret point t := by
    simp only [akI0_torsionShift,
      akI0_eq_compI0_of_ne (by decide : x25519AgreementSymbol ≠ sha256CompressSymbol)]
    exact compI0_cryptoEquationsHold.x25519_agreement_torsion_invariant secret point t
  x25519_agreement_zero_iff_low_order a b ha hb := by
    rw [akI0_eq_compI0_of_ne (by decide)]
    exact compI0_cryptoEquationsHold.x25519_agreement_zero_iff_low_order a b ha hb
  x25519_public_key_not_low_order a ha := by
    rw [akI0_eq_compI0_of_ne (by decide)]
    exact compI0_cryptoEquationsHold.x25519_public_key_not_low_order a ha
  aes_cbc_decrypt_inverts_encrypt pt key iv := by
    rw [akI0_eq_compI0_of_ne (by decide : aesCbcEncryptSymbol ≠ sha256CompressSymbol),
      akI0_eq_compI0_of_ne (by decide : aesCbcDecryptSymbol ≠ sha256CompressSymbol)]
    exact compI0_cryptoEquationsHold.aes_cbc_decrypt_inverts_encrypt pt key iv
  aes_cbc_encrypt_of_decrypt c k iv p hk hiv h := by
    rw [akI0_eq_compI0_of_ne (by decide : aesCbcDecryptSymbol ≠ sha256CompressSymbol)] at h
    rw [akI0_eq_compI0_of_ne (by decide : aesCbcEncryptSymbol ≠ sha256CompressSymbol)]
    exact compI0_cryptoEquationsHold.aes_cbc_encrypt_of_decrypt c k iv p hk hiv h
  hmac_tag_length k d t h := by
    rw [akI0_eq_compI0_of_ne (by decide : libcruxHmacSymbol ≠ sha256CompressSymbol)] at h
    exact compI0_cryptoEquationsHold.hmac_tag_length k d t h

theorem akI0_pubCanonical : X25519PubCanonical akI0 := by
  intro s
  rw [akI0_eq_compI0_of_ne (by decide)]
  exact compI0_pubCanonical s

theorem akI0_torsionShiftsRejected : X25519TorsionShiftsRejected akI0 := by
  intro s t k hk hu hne htf
  rw [akI0_eq_compI0_of_ne (by decide : x25519PublicKeySymbol ≠ sha256CompressSymbol),
    akI0_torsionShift] at hu
  rw [akI0_eq_compI0_of_ne (by decide : x25519PublicKeySymbol ≠ sha256CompressSymbol)] at hne
  exact compI0_torsionShiftsRejected s t k hk hu hne htf

theorem akI0_externContractsHoldCli : ExternContractsHoldCli akI0 :=
  ⟨akI0_cryptoEquationsHold, akI0_pubCanonical, akI0_torsionShiftsRejected⟩

theorem akI0_hooksAgree : HooksMatchInterpretation akI0 akHooks0 := by
  refine ⟨akI0_sha256CompressFunction.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p k iv hk hiv
    rw [akI0_eq_compI0_of_ne (by decide)]
    exact compI0_hooksAgree.2.1 p k iv hk hiv
  · intro c k iv hk hiv
    rw [akI0_eq_compI0_of_ne (by decide)]
    exact compI0_hooksAgree.2.2.1 c k iv hk hiv
  · intro a b
    rw [akI0_eq_compI0_of_ne (by decide)]
    exact compI0_hooksAgree.2.2.2.1 a b
  · intro a
    rw [akI0_eq_compI0_of_ne (by decide)]
    exact compI0_hooksAgree.2.2.2.2.1 a
  · intro pk rand
    rw [akI0_eq_compI0_of_ne (by decide)]
    exact compI0_hooksAgree.2.2.2.2.2.1 pk rand
  · intro sk ct
    rw [akI0_eq_compI0_of_ne (by decide)]
    exact compI0_hooksAgree.2.2.2.2.2.2 sk ct

theorem akI0_hooksAgreePlaced : HooksMatchPlaced akI0 akHooks0 :=
  ⟨akI0_hooksAgree, rfl, rfl⟩

/-- Strengthens `SetupMatches w i r` by pinning `i = akI0` (identical to `compFitsPinned` except
`sha256CompressSymbol` evaluates real `sha256Compress`). -/
def akCompFitsPinned (w : PQXDHSpqrSetup) (i : ExternInterpretation) (r : ProtocolSetup) : Prop :=
  SetupMatches w i r ∧ i = akI0 ∧
    (secretBytes r 3 = fillFresh 11 64 ∧ secretBytes r 4 = fillFresh 16 64 ∧
      secretBytes r 5 = fillFresh 17 64) ∧ (r.alice = "alice" ∧ r.bob = "bob") ∧
    X25519TorsionShiftsRejected i ∧
    TorsionShiftsRecorded i w.torsionShifts

/-- Combines `akCompFitsPinned w` with `ExternContractsHoldCli` and `HooksMatchInterpretation`. -/
def akFitsPinned (w : PQXDHSpqrSetup)
    (iw : ExternInterpretation × CliHooks) (r : ProtocolSetup) : Prop :=
  akCompFitsPinned w iw.1 r ∧
    ExternContractsHoldCli iw.1 ∧
    HooksMatchInterpretation iw.1 iw.2

theorem akFitsPinned_akI0_of_plausible (w : PQXDHSpqrSetup)
    (hPlaus : w.Plausible) (hKyberEmpty : w.kyberCts = [])
    (hTorEmpty : w.torsionShifts = []) (hw : w.withOpk = false := by rfl) :
    akFitsPinned w (akI0, akHooks0) (compRecordsI0 w) := by
  have hbase := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.cliSetupMatchesPinned_compI0_of_plausible
    w hPlaus (by rw [hTorEmpty]; intro _ hm; nomatch hm) hw
  obtain ⟨hs, _, hsec, hab, _, _⟩ := hbase.1
  have hsetup : SetupMatches w akI0 (compRecordsI0 w) :=
    ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
     hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
     hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1,
     hs.2.2.2.2.2.2.2.2.2.2.2.2.1,
     akI0_cryptoEquationsHold, akI0_pubCanonical,
     by rw [hKyberEmpty]; intro _ hm; nomatch hm⟩
  exact ⟨⟨hsetup, rfl, hsec, hab, akI0_torsionShiftsRejected,
    by rw [hTorEmpty]; intro _ hm; nomatch hm⟩,
    akI0_externContractsHoldCli, akI0_hooksAgree⟩

theorem akFitsPinned_satisfiable :
    ∃ iw r, akFitsPinned akSetup iw r :=
  ⟨(akI0, akHooks0), compRecordsI0 akSetup,
    akFitsPinned_akI0_of_plausible akSetup (by decide +kernel) rfl rfl⟩

/-- `CoinsFresh` for `AddrKeyLeakCli.trace` under `akFitsPinned`. -/
theorem akCoinsFresh :
    ∀ iw r, akFitsPinned Witnesses.AddrKeyLeakCli.setup iw r →
      CoinsFresh r Witnesses.AddrKeyLeakCli.trace := by
  intro _ r hf
  change CoinsFresh r akTrace
  rw [← akEvents_eq]
  exact coinsFresh_of_compFits hf.1.1 (by decide +kernel)

/-! ## 2. Spec-Half Disproof at `akI0` (`spec_half_ak`) -/

section SpecHalfAk

private theorem memoInjGt_dhPk_akI0 {S : Sem} {g : Ghost} {k : Nat} {sk : DY.Bytes}
    (hk : k < 32) (hsk : MemoInjGt akI0 S g k sk) :
    MemoInjGt akI0 S g k (DY.DiffieHellman.dhPk sk) := by
  intro x hx hinj
  unfold gamma' at hx
  rw [show DY.DiffieHellman.dhPk sk = ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDhPk akI0)
      (DY.Libsignal.Composed.Refinement.concretizeAll akI0 S g)] at hx
  simp only [DY.Libsignal.Composed.Refinement.concretizeDhPk,
    DY.Libsignal.Composed.Refinement.node,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, bytes_rec_gAll] at hx
  rcases hx with rfl | hxsk
  · change k < ((akI0 x25519PublicKeySymbol [_]).getD []).length
    rw [akI0_publicKey, Option.getD_some, compLookupPub_length]
    exact hk
  · exact hsk x hxsk hinj

private theorem memoInjGt_dh_pack_akI0 {S : Sem} {g : Ghost} {k : Nat} {pk sk : DY.Bytes}
    (hk : k < 32) (hpk : MemoInjGt akI0 S g k pk) (hsk : MemoInjGt akI0 S g k sk) :
    MemoInjGt akI0 S g k (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) := by
  intro x hx hinj
  unfold gamma' at hx
  rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeDh akI0)
    (DY.Libsignal.Composed.Refinement.concretizeAll akI0 S g)] at hx
  simp only [DY.Libsignal.Composed.Refinement.concretizeDh,
    DY.Libsignal.Composed.Refinement.node,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append,
    bytes_rec_gAll] at hx
  rcases hx with rfl | hxpk | hxsk
  · change k < ((akI0 x25519AgreementSymbol [_, _]).getD []).length
    rw [akI0_agreement, Option.getD_some, compLookupDh_length]
    exact hk
  · exact hpk x hxpk hinj
  · exact hsk x hxsk hinj

private theorem memoInjGt_dh_akI0 {S : Sem} {g : Ghost} {k : Nat} {pk sk : DY.Bytes}
    (hk : k < 32) (hpk : MemoInjGt akI0 S g k pk) (hsk : MemoInjGt akI0 S g k sk) :
    MemoInjGt akI0 S g k (DY.DiffieHellman.dh pk sk) := by
  have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]
  split
  · rename_i sk2 heq
    rw [heq] at hv; simp only at hv; subst hv
    have hsk2 := memoInjGt_of_dhPk hpk
    split
    · exact memoInjGt_dh_pack_akI0 hk hpk hsk
    · exact memoInjGt_dh_pack_akI0 hk (memoInjGt_dhPk_akI0 hk hsk) hsk2
  · exact memoInjGt_dh_pack_akI0 hk hpk hsk

private theorem memoInjGt_kemEncap_snd_akI0 {S : Sem} {g : Ghost} {k : Nat} {pk e : DY.Bytes}
    (hk : k < 32) (hpk : MemoInjGt akI0 S g k pk) (he : MemoInjGt akI0 S g k e) :
    MemoInjGt akI0 S g k (DY.PQKem.kemEncap pk e).2 := by
  intro x hx hinj
  unfold gamma' at hx
  rw [show (DY.PQKem.kemEncap pk e).2 =
      ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemSS akI0 S)
      (DY.Libsignal.Composed.Refinement.concretizeAll akI0 S g)] at hx
  dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemSS] at hx
  split_ifs at hx with helen
  · simp only [DY.Libsignal.Composed.Refinement.node,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append,
      bytes_rec_gAll] at hx
    rcases hx with rfl | hxpk | hxe
    · change k < (((akI0 kyberEncapsSymbol [_, _]).getD []).drop 1568).length
      rw [akI0_kyberEncaps, Option.getD_some, compKyberEncaps_drop_length]
      exact hk
    · exact hpk x hxpk hinj
    · exact he x hxe hinj
  · simp only [DY.Libsignal.Composed.Refinement.opaqueNode,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, bytes_rec_gAll] at hx
    exact hx.elim (fun h => hpk x h hinj) (fun h => he x h hinj)

private theorem memoInjGt_createChain_akI0 {S : Sem} {g : Ghost} {k : Nat} {rk pk sk : DY.Bytes}
    (hk : k < 32) (hrk : MemoInjGt akI0 S g k rk)
    (hpk : MemoInjGt akI0 S g k (DY.X25519.x25519Key pk)) (hsk : MemoInjGt akI0 S g k sk) :
    MemoInjGt akI0 S g k (DY.Libsignal.TripleRatchet.createChain rk pk sk).1 ∧
    MemoInjGt akI0 S g k (DY.Libsignal.TripleRatchet.createChain rk pk sk).2 := by
  have hprk := memoInjGt_hmac hk hrk (memoInjGt_dh_akI0 hk hpk hsk)
  have hinfo : MemoInjGt akI0 S g k (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") :=
    memoInjGt_lit akI0 S g k _
  exact ⟨memoInjGt_hkdfBlock1 hk hprk hinfo, memoInjGt_hkdfBlock2 hk hprk hinfo⟩

private theorem memoInjGt_iniAliceStartState_akI0 {S : Sem} {g : Ghost} {k : Nat}
    (tr : DY.ExecTrace) (a b : Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    (hk : k < 32) (hikA : MemoInjGt akI0 S g k o.ikA) (hikB : MemoInjGt akI0 S g k o.ikB)
    (hspk : MemoInjGt akI0 S g k o.spk) (hspk_key : MemoInjGt akI0 S g k (DY.X25519.x25519Key o.spk))
    (hrk : MemoInjGt akI0 S g k o.keys.rk) (hck : MemoInjGt akI0 S g k o.keys.ck)
    (hpqr : MemoInjGt akI0 S g k o.keys.pqr)
    (hdhsA : MemoInjGt akI0 S g k (randTerm (tr.length + 2) 32)) :
    MemoInjGt akI0 S g k
      (Comparse.serialize
        (⟨a, Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.iniAliceStartState tr b o⟩ :
          DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) := by
  have hcc := memoInjGt_createChain_akI0 hk hrk hspk_key hdhsA
  refine memoInjGt_serialize_local_tr (memoInjGt_serializedIk hikA) (memoInjGt_serializedIk hikB)
    hcc.1 hdhsA hcc.2 (memoInjGt_concat (memoInjGt_dhPk_akI0 hk hdhsA) hrk)
    (memoInjGt_spqrInit hpqr (memoInjGt_lit akI0 S g k _)) (fun d hd => ?_)
  simp only [Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.iniAliceStartState,
    List.mem_singleton] at hd
  subst hd
  exact ⟨hspk, hck⟩

attribute [local irreducible] setupPublic setupSecret

private def IniPrefixStateSecretsInvAk (r : Records) (S : Sem) (g : Ghost) (ms : List Move)
    (bun : HwBytes) (rs : List MachineEvent) : Prop :=
  (∀ j : Nat, ∀ e : Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry,
    ((runTraceMoves r ms).at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStEntry) = some e →
      e.st.state.sk = setupSecret r 0 ∨ e.st.state.sk = setupSecret r 1 ∨
      e.st.state.sk = setupSecret r 2 ∨ e.st.state.sk = setupSecret r 4 ∨
      (r.withOpk = true ∧ e.st.state.sk = randTerm 22 32)) ∧
  (∀ ls ∈ DY.Libsignal.Composed.Refinement.storedStates r (runTraceMoves r ms),
    ∃ (tr₁ : DY.ExecTrace) (a : Participant) (ikA : DY.Bytes)
      (hb : DY.Libsignal.PQXDH.BundleHandles),
      (ikA = setupSecret r 0 ∨ ikA = setupSecret r 1) ∧
      List.Forall₂ (EventMatchesEntry akI0 r S g) (.recv bun :: rs)
        (DY.Libsignal.Composed.Refinement.aliceVis tr₁
          (Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.iniAliceStartTr tr₁ a r.bob
            (Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.iniAliceOut tr₁ ikA
              (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) hb) ∧
      ls = ⟨a, Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.iniAliceStartState tr₁ r.bob
        (Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.iniAliceOut tr₁ ikA
          (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)⟩)

private theorem iniPrefixStateSecretsInvAk_of_matchedPrefix_ini
    {r : Records} {S : Sem} {who : List Participant} {g : Ghost} {ms : List Move}
    {bun : HwBytes} {rs : List MachineEvent}
    (hwf : RecordsWF r) (hnb : CompSetupSecrecy.NoBrk r ms)
    (hmp : MatchedPrefix akI0 r S who g ms (.recv bun :: rs))
    (hrs_len : rs.length = 34) (hrs_kind : ∀ e ∈ rs, eventKind e = .rng)
    (hbun4 : bun[4]? ≠ some 1#8) :
    IniPrefixStateSecretsInvAk r S g ms bun rs := by
  have hmp_old : Symbolic.Swarm.CREF.MatchedPrefix akI0 r S g ms (.recv bun :: rs) :=
    Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp
  have hNe : r.alice ≠ r.bob := hwf.1
  have hreach_all : (runTraceMoves r ms).Reachable DY.Libsignal.Composed.reachability :=
    CompPrefixInvStruct.matchedPrefix6_prefix_reachable hmp_old ms [] (by simp)
  refine ⟨storedSecrets_inv_of_no_setup hwf hmp_old.2.1.2.1 hreach_all, ?_⟩
  intro ls hls
  let blk₁ : List MachineEvent := .recv bun :: rs
  have hhead₁ : ∀ e ∈ blk₁.head?, eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he; simp [blk₁] at he; subst he; exact Or.inl rfl
  have hmp₁' : Symbolic.Swarm.CREF.MatchedPrefix akI0 r S g ms ([] ++ blk₁) := by
    simpa using hmp_old
  obtain ⟨ms₀, δ₁, hms₁, hmp₀, hfor₁⟩ :=
    Symbolic.Swarm.CREF.matchedPrefix6_split hmp₁' hhead₁
      (CompPrefixInvStruct.matchedPrefix6_prefix_reachable hmp₁')
  have hB₁ : Symbolic.Swarm.CREF.XplBlock6 akI0 r S g ms₀ δ₁ [] blk₁ :=
    ⟨hmp₀, hms₁ ▸ hmp_old.2.1, hfor₁⟩
  have hne₁ : blk₁ ≠ [] := by simp [blk₁]
  have htail₁ : ∀ e ∈ blk₁.tail, eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he; rw [hrs_kind e he]; decide
  obtain ⟨pre₁, m₀, post₁, rfl, hpre₁, ⟨hs₀, ha₀, hm₀⟩, hpost₁⟩ :=
    Symbolic.Swarm.CREF.xpl6_oneMove hB₁ hhead₁ hne₁ htail₁
  let pre := ms₀ ++ pre₁
  have htr₁_eq : (DY.Libsignal.Composed.Refinement.runMoves pre₁ (runTraceMoves r ms₀)).1 =
      (DY.Libsignal.Composed.Refinement.runMoves pre (DY.Libsignal.Composed.Refinement.setupTrace r)).1 := by
    dsimp [pre]
    rw [CompPrefixInvStruct.runMoves_append_fst, ← Symbolic.Swarm.CREF.xpl_runTrace_eq]
  rw [htr₁_eq] at ha₀ hm₀ hpost₁
  have hpre : Symbolic.Swarm.CREF.MovesFrom Symbolic.Swarm.CREF.InvisibleNoEffect
      (DY.Libsignal.Composed.Refinement.setupTrace r) pre := by
    rw [Symbolic.Swarm.CREF.movesFrom_append, ← Symbolic.Swarm.CREF.xpl_runTrace_eq]
    exact ⟨CompPrefixInvStruct.movesFrom_invisibleNoEffect_of_matchedPrefix_nil hmp₀, hpre₁⟩
  have hms_eq : ms = pre ++ m₀ :: post₁ := by simp [hms₁, pre, List.append_assoc]
  have hrun_ms : runTraceMoves r ms =
      (DY.Libsignal.Composed.Refinement.runMoves post₁
        (m₀.next (DY.Libsignal.Composed.Refinement.runMoves pre
          (DY.Libsignal.Composed.Refinement.setupTrace r)).1)).1 := by
    rw [hms_eq, Symbolic.Swarm.CREF.xpl_runTrace_eq, CompPrefixInvStruct.runMoves_append_fst,
      runMoves_cons_fst']
  have hno₁ : CompPrefixInvStruct.NoTRState
      (DY.Libsignal.Composed.Refinement.runMoves pre (DY.Libsignal.Composed.Refinement.setupTrace r)).1 :=
    CompPrefixInvStruct.noTRState_of_movesFrom_invisibleNoEffect
      (CompPrefixInvStruct.noTRState_setupTrace r) hpre
  by_cases heff : Symbolic.Swarm.CREF.NoSessionEffect
      (DY.Libsignal.Composed.Refinement.runMoves pre (DY.Libsignal.Composed.Refinement.setupTrace r)).1 m₀
  · exfalso
    have hno_m₀ : CompPrefixInvStruct.NoTRState
        (m₀.next (DY.Libsignal.Composed.Refinement.runMoves pre
          (DY.Libsignal.Composed.Refinement.setupTrace r)).1) :=
      CompPrefixInvStruct.noTRState_of_noSessionEffect hno₁ heff
    have hno_ms : CompPrefixInvStruct.NoTRState (runTraceMoves r ms) := by
      rw [hrun_ms]
      exact CompPrefixInvStruct.noTRState_of_movesFrom_invisibleNoEffect hno_m₀ hpost₁
    unfold DY.Libsignal.Composed.Refinement.storedStates
      DY.Libsignal.Composed.Refinement.newIndices DY.ExecTrace.getLocalStateAt at hls
    simp only [List.mem_filterMap, List.mem_range'_1, Option.map_eq_some_iff] at hls
    obtain ⟨j, _, ⟨ls'⟩, hat, _⟩ := hls
    rw [hno_ms j] at hat; cases hat
  · obtain ⟨a, b, idS, regB, hb, shown, rfl, _, hdone, hm₀_vis⟩ :=
      CompPrefixInvStruct.invert_ini_move_of_not_noSessionEffect hs₀ ha₀ hm₀ hrs_len hrs_kind heff
    have hreach₁ : (DY.Libsignal.Composed.Refinement.runMoves pre
        (DY.Libsignal.Composed.Refinement.setupTrace r)).1.Reachable
        DY.Libsignal.Composed.reachability := by
      rw [← Symbolic.Swarm.CREF.xpl_runTrace_eq]
      exact CompPrefixInvStruct.matchedPrefix6_prefix_reachable hmp_old pre
        (.aliceStart a b idS regB hb shown :: post₁) hms_eq
    have hnb_pre : CompSetupSecrecy.NoBrk r pre :=
      CompSetupSecrecy.noBrk_of_le
        (by
          rw [hms_eq, Symbolic.Swarm.CREF.xpl_runTrace_eq (ms := pre ++ _),
            CompPrefixInvStruct.runMoves_append_fst (ms₁ := pre),
            ← Symbolic.Swarm.CREF.xpl_runTrace_eq]
          exact CompPrefixInvEnc.runMoves_le _ _) hnb
    have hs_pre : ∀ m ∈ pre, m.isSetup = false := fun m hm =>
      hmp_old.2.1.2.1 m (by rw [hms_eq]; exact List.mem_append_left _ hm)
    have ha_pre : DY.Libsignal.Composed.Refinement.MovesAnchored pre
        (DY.Libsignal.Composed.Refinement.setupTrace r) := by
      have ha_all := hmp_old.2.1.2.2.1.2.1
      rw [hms_eq] at ha_all
      exact movesAnchored_append_left' pre _ (DY.Libsignal.Composed.Refinement.setupTrace r) ha_all
    obtain ⟨rfl, rfl, _, _, ikA, _, _, hid, _, _, _, _, _, _, _, hnext⟩ :=
      CompPrefixInvBundle.pia_bundle_inv hNe hnb_pre hs_pre ha_pre hpre hreach₁ hdone hm₀_vis hbun4
    generalize (DY.Libsignal.Composed.Refinement.runMoves pre
      (DY.Libsignal.Composed.Refinement.setupTrace r)).1 = tr₁
      at hrun_ms hno₁ hpost₁ hm₀_vis hnext
    let o := CompPrefixInvAlice.iniAliceOut tr₁ ikA
      (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    have hnext' : (Move.aliceStart a r.bob idS 6 hb shown).next tr₁ =
        CompPrefixInvAlice.iniAliceStartTr tr₁ a r.bob o := hnext
    unfold DY.Libsignal.Composed.Refinement.storedStates
      DY.Libsignal.Composed.Refinement.newIndices DY.ExecTrace.getLocalStateAt at hls
    simp only [List.mem_filterMap, List.mem_range'_1, Option.map_eq_some_iff] at hls
    obtain ⟨j, _, ⟨ls'⟩, hat, rfl⟩ := hls
    rw [hrun_ms, CompPrefixInvEnc.at?_trSt_of_movesFrom_invisibleNoEffect hpost₁ j, hnext',
      CompPrefixInvAlice.at?_trSt_iniAliceStartTr_of_noTRState hno₁ a r.bob o j] at hat
    split_ifs at hat with hj
    injection hat with hls_eq
    have hls_eq' : ls' = ⟨a, CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o⟩ :=
      congrArg (fun e : Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry => e.st) hls_eq.symm
    subst hls_eq'; rw [hnext'] at hm₀_vis
    have hid' : ikA = setupSecret r 0 ∨ ikA = setupSecret r 1 := by
      rcases hid with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact .inl rfl
      · exact .inr rfl
    exact ⟨tr₁, a, ikA, hb, hid', hm₀_vis, rfl⟩

private theorem memoInjGt_iniAliceStartState_of_aliceVis_ak
    {r : Records} {S : Sem} {g : Ghost} {k : Nat} {tr₁ : DY.ExecTrace} {a : Participant}
    {ikA : DY.Bytes} {hb : DY.Libsignal.PQXDH.BundleHandles} {bun : HwBytes}
    {rs : List MachineEvent}
    (hcompat : Compat akI0 r S g) (hwf : RecordsWF r) (hk : k < 32)
    (hid : ikA = setupSecret r 0 ∨ ikA = setupSecret r 1)
    (hm₀_vis : List.Forall₂ (EventMatchesEntry akI0 r S g) (.recv bun :: rs)
      (DY.Libsignal.Composed.Refinement.aliceVis tr₁
        (CompPrefixInvAlice.iniAliceStartTr tr₁ a r.bob
          (CompPrefixInvAlice.iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4)
            (setupPublic r 6) none)) hb))
    (hrs_ek : ∀ e ∈ rs.take 1, k < (Census443Defs.eventBytes e).length)
    (hrs_dhs : ∀ e ∈ rs.drop 33, k < (Census443Defs.eventBytes e).length) :
    MemoInjGt akI0 S g k
      (Comparse.serialize
        (⟨a, CompPrefixInvAlice.iniAliceStartState tr₁ r.bob
          (CompPrefixInvAlice.iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4)
            (setupPublic r 6) none)⟩ :
          DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) := by
  have hNe : r.alice ≠ r.bob := hwf.1
  let o := CompPrefixInvAlice.iniAliceOut tr₁ ikA
    (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
  obtain ⟨hek_draw, hent_draw, hdhs_draw⟩ :=
    memoInjGt_draws_of_aliceVis hk hm₀_vis (fun b hb => hrs_ek (.rng b) hb) (fun b hb => hrs_dhs (.rng b) hb)
  have hsec := memoInjGt_setupSecret hcompat hwf hk
  have hikA_gt : MemoInjGt akI0 S g k ikA := by rcases hid with rfl | rfl; exacts [hsec 0, hsec 1]
  have hikA_pk : MemoInjGt akI0 S g k o.ikA := memoInjGt_dhPk_akI0 hk hikA_gt
  have hikB_pk : MemoInjGt akI0 S g k o.ikB := by
    change MemoInjGt akI0 S g k (setupPublic r 2)
    rw [setupPublic_2 hNe, ← setupSecret_1 hNe]
    exact memoInjGt_dhPk_akI0 hk (hsec 1)
  have hspk_pk : MemoInjGt akI0 S g k o.spk := by
    change MemoInjGt akI0 S g k (setupPublic r 4)
    rw [setupPublic_4 hNe, ← setupSecret_2 hNe]
    exact memoInjGt_dhPk_akI0 hk (hsec 2)
  have hspk_key : MemoInjGt akI0 S g k (DY.X25519.x25519Key o.spk) := by
    change MemoInjGt akI0 S g k (DY.X25519.normalizeX25519Key (setupPublic r 4))
    rw [setupPublic_4 hNe,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq,
      ← setupSecret_2 hNe]
    exact memoInjGt_dhPk_akI0 hk (hsec 2)
  have hikB_key : MemoInjGt akI0 S g k (DY.X25519.x25519Key (setupPublic r 2)) := by
    change MemoInjGt akI0 S g k (DY.X25519.normalizeX25519Key (setupPublic r 2))
    rw [setupPublic_2 hNe,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq,
      ← setupSecret_1 hNe]
    exact memoInjGt_dhPk_akI0 hk (hsec 1)
  have hpq_pk : MemoInjGt akI0 S g k (setupPublic r 6) := by
    rw [setupPublic_6 hNe, ← setupSecret_4 hNe]
    exact memoInjGt_kemPk (hsec 4)
  have hkdf := memoInjGt_pqxdhKdf_none hk (memoInjGt_dh_akI0 hk hspk_key hikA_gt)
    (memoInjGt_dh_akI0 hk hikB_key hek_draw) (memoInjGt_dh_akI0 hk hspk_key hek_draw)
    (memoInjGt_kemEncap_snd_akI0 hk hpq_pk hent_draw)
  exact memoInjGt_iniAliceStartState_akI0 tr₁ a r.bob o hk
    hikA_pk hikB_pk hspk_pk hspk_key hkdf.1 hkdf.2.1 hkdf.2.2 hdhs_draw

private theorem memoInjGt_prefixTerms_of_matchedPrefix_ini_ak
    {r : Records} {S : Sem} {who : List Participant} {g : Ghost} {k : Nat} {ms : List Move}
    {bun : HwBytes} {rs : List MachineEvent}
    (hwf : RecordsWF r) (hmp : MatchedPrefix akI0 r S who g ms (.recv bun :: rs))
    (hinv : IniPrefixStateSecretsInvAk r S g ms bun rs) (hk : k < 32)
    (hrs_kind : ∀ e ∈ rs, eventKind e = .rng)
    (hrs_ek : ∀ e ∈ rs.take 1, k < (Census443Defs.eventBytes e).length)
    (hrs_dhs : ∀ e ∈ rs.drop 33, k < (Census443Defs.eventBytes e).length) :
    ∀ u ∈ prefixTerms r (runTraceMoves r ms) (runVis r ms), MemoInjGt akI0 S g k u := by
  have hcompat : Compat akI0 r S g := hmp.1
  refine memoInjGt_prefixTerms ?_ ?_ (memoInjGt_storedSecrets_of_inv hcompat hwf hk hinv.1) ?_
  · intro v hv hv_kind
    obtain ⟨e, he, hem⟩ := forall2_exists_left hmp.2.2.2.2.2 hv
    have he_kind : eventKind e = .send := hem.1.trans hv_kind
    rcases List.mem_cons.mp he with rfl | hrs_mem <;>
      [cases he_kind; (rw [hrs_kind e hrs_mem] at he_kind; cases he_kind)]
  · intro ls hls
    obtain ⟨tr₁, a, ikA, hb, hid, hm₀_vis, rfl⟩ := hinv.2 ls hls
    exact memoInjGt_iniAliceStartState_of_aliceVis_ak hcompat hwf hk hid hm₀_vis hrs_ek hrs_dhs
  · intro v hv hv_kind
    obtain ⟨e, he, hem⟩ := forall2_exists_left hmp.2.2.2.2.2 hv
    have he_kind : eventKind e = .pt := hem.1.trans hv_kind
    rcases List.mem_cons.mp he with rfl | hrs_mem <;>
      [cases he_kind; (rw [hrs_kind e hrs_mem] at he_kind; cases he_kind)]

private theorem ptDead14_self_ak {r : Records} {S : Sem} {who₀ : List Participant}
    {ok₀ : Nat → Bool} {g : Ghost} {ms : List Move} {pt : HwBytes}
    (hwf : RecordsWF r) (hnb : CompSetupSecrecy.NoBrk r ms) (hlen : pt.length = 14)
    (hexp : ExplainsMoves akI0 r S who₀ ok₀ g ms (.recv bundleBytes :: call0RngEvents))
    (hem : EventMatchesEntry akI0 r S g (.pt pt) (ptEntryOfNextEncrypt r ms)) :
    ¬ MemoCollisionOn akI0 r S g (fun u => u.AttackerKnows (runTraceMoves r ms))
        (runTraceMoves r ms) (runVis r ms)
        (ptEntryOfNextEncrypt r ms).terms (ptEntryOfNextEncrypt r ms).terms := by
  refine not_pt_collision_of_ne_bytes hem fun t ht x hx hinj hval_eq => ?_
  have hinv := iniPrefixStateSecretsInvAk_of_matchedPrefix_ini hwf hnb hexp.1
    call0RngEvents_length call0RngEvents_kind bundleBytes_getElem4_ne_one
  have hgt : 14 < x.2.2.length := memoInjGt_prefixTerms_of_matchedPrefix_ini_ak hwf hexp.1 hinv
    (by decide) call0RngEvents_kind call0RngEvents_take_1_gt_14 call0RngEvents_drop_33_gt_14
    t ht x hx hinj
  rw [hval_eq, hlen] at hgt
  exact Nat.lt_irrefl 14 hgt

private theorem not_collisionAfterExplainedPrefix_ak {r : Records} {S : Sem}
    (hwf : ProtocolSetupWF r) :
    ¬ DY.Libsignal.Composed.Refinement.Cli.CollisionAfterExplainedPrefix akI0 r S akTrace := by
  rw [← akEvents_eq]
  have hbf : BreakFree (akEvents sentWire1) :=
    breakFree_cons_run _ (breakFree_cons_run _ breakFree_nil)
  refine not_collisionAfterExplainedPrefix_of_splits hbf ?_
  intro evs₁ ev evs₂ g ss vis hevs hex
  rcases list_eq_two_splits hevs with ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩
  · injection hev with hev'; subst hev'
    exact not_nextEventCollidesClassical_init rfl
  · injection hev with hev'; subst hev'
    have hnrc₁ : ¬ DY.Libsignal.Composed.Refinement.Cli.ReadCollisionCliClassical akI0 r S g ss
        [.run evInit] := by
      refine not_readCollisionCliClassical_of_no_recv ?_
      intro ev' out' hev' ⟨p', hcmd'⟩ _
      simp only [List.mem_singleton] at hev'
      injection hev' with hev''; subst hev''; cases hcmd'
    refine not_nextEventCollidesClassical_send hwf schedFits_evInit hex hnrc₁ rfl ?_
    intro τ ms hex_cli _ hnb hbme hmcol
    obtain ⟨hτ, hex_hw⟩ := CliCoinSplit.init_exit0_cut_eq (by decide) coins0_length hex_cli
    dsimp only [evInit] at hτ
    rw [init_draws_coins0_eq_call0] at hτ
    subst hτ
    have hem : EventMatchesEntry akI0 r S g (.pt pt1) (ptEntryOfNextEncrypt r ms) :=
      ⟨rfl, by simpa [EventMatchesEntry, DY.Libsignal.Composed.Refinement.BytesMatchEntry,
        DY.Libsignal.Composed.Refinement.ptEntryAt, ptEntryOfNextEncrypt, eventBytes,
        Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.Defs.evSendOf,
        Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.Defs.evSendWithExit] using hbme⟩
    have hmcol' : MemoCollisionOn akI0 r S g (fun u => u.AttackerKnows (runTraceMoves r ms))
        (runTraceMoves r ms) (runVis r ms)
        (ptEntryOfNextEncrypt r ms).terms (ptEntryOfNextEncrypt r ms).terms := by
      simpa [MemoCollisionOn, DY.Libsignal.Composed.Refinement.ptEntryAt, ptEntryOfNextEncrypt] using hmcol
    exact ptDead14_self_ak hwf hnb pt1_length hex_hw hem hmcol'

end SpecHalfAk

/-- Machine-checked spec-half disproof on `AddrKeyLeakCli.trace` at `akFitsPinned akSetup`. -/
theorem spec_half_ak :
    cliCompShape.SpecHalf (akFitsPinned akSetup) akTrace := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  have hiw : iw.1 = akI0 := hfits.1.2.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  change (∃ g ss vis, Explains iw.1 r S g ss vis akTrace) ∨
    DY.Libsignal.Composed.Refinement.Cli.CollisionAfterExplainedPrefix iw.1 r S akTrace at hdisj
  rw [hiw] at hdisj
  rcases hdisj with hex | hcol
  · exact not_explains_any_interp hex
  · exact not_collisionAfterExplainedPrefix_ak hwf hcol

/-! ## 3. Concrete 2-Call Inputs & Outputs (`akInp0`, `akInp1`, `akOut0`, `akOut1`, `c1Out`) -/

/-- Real recorded Call-1 (`send "attack-at-dawn"`) stdout from `AddrKeyLeakCli.trace` (1793 bytes). -/
def c1Out : HwBytes := sentWire1

/-- Call 1 `CliCall`: Alice sends `"attack-at-dawn"` (`pt1`) using `ssC1Coins`. -/
def akCall1 : CliCall :=
  { party := "alice"
    cmd := .send ⟨bobUuid, 1⟩
    bundle := []
    stdin := pt1
    coins := ssC1Coins }

def akInp0 : Inputs := ssInp0 Witnesses.AddrKeyLeakCli.setup

def akInp1 (files0 : List (String × HwBytes)) : Inputs :=
  { argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
    dirs := partyDirs
    files := scrubList files0 ++ akCall1.extra
    stdin := pt1 }

def akOut0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0

def akOut1 (files1 : List (String × HwBytes)) : Outcome :=
  .exited 0 c1Out (filesOf files1)

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem akInp0_eq_hbInp0 : akInp0 = hbInp0 := by rfl_kernel

private theorem akInp0_eq_mkInp :
    akInp0 = mkInp (ssCall0 akSetup) (ssAliceBaseFiles akSetup) := by
  simp [akInp0, ssInp0, mkInp, ssCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem akInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    akInp1 files0 = mkInp akCall1 (scrubList files0) := by
  simp [akInp1, mkInp, akCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem akBundle_blob_eq :
    bundleBlob (ssBundle akSetup) = bundleFast := by
  decide +kernel

private theorem coins1_eq_ssC1Coins : coins1 = ssC1Coins := by rfl_kernel

/-! ## 4. Per-Call Real-Hook Agreement (`RealHooksAgreeOnInput akHooks0`) -/

section RealGuard

private def akCoins1Vec : List.Vector (BitVec 8) 64 := fitVec 64 ssC1Coins

private theorem compP0Real_eq_fast_ak : compP0Real = compP0RealFast := by
  unfold compP0Real compP0RealFast
  rw [sha256CompressTabled_eq_spqr]

private theorem encodeDirFast_eq_ps (W : PEParams) (st : PqParty) :
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.encodeDirFast W st =
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.encodeDirFast W st :=
  rfl

private theorem cliEvalAt_eq_of_sameCliEval {l1 l2 : List (String × HwBytes)}
    (hsame : sameCliEval l1 l2 = true) (q : FsPath) :
    cliEvalAt q none l1 = cliEvalAt q none l2 := by
  unfold sameCliEval at hsame
  obtain ⟨ha1, ha2⟩ := (Bool.and_eq_true _ _).mp hsame
  by_cases hm1 : ∃ x ∈ l1, normalizePath x.1 = q
  · obtain ⟨x, hx, hnx⟩ := hm1
    rw [← hnx]
    exact beq_iff_eq.mp (List.all_eq_true.mp ha1 x hx)
  · by_cases hm2 : ∃ x ∈ l2, normalizePath x.1 = q
    · obtain ⟨x, hx, hnx⟩ := hm2
      rw [← hnx]
      exact beq_iff_eq.mp (List.all_eq_true.mp ha2 x hx)
    · rw [cliEvalAt_idle (fun x hx h => hm1 ⟨x, hx, h⟩) none,
          cliEvalAt_idle (fun x hx h => hm2 ⟨x, hx, h⟩) none]

private theorem filesOf_append_eq_of_sameCliEval {l1 l2 extra : List (String × HwBytes)}
    (hl1 : ∀ x ∈ l1, CliFilePath x.1) (hl2 : ∀ x ∈ l2, CliFilePath x.1)
    (hex : ∀ x ∈ extra, CliFilePath x.1)
    (hsame : sameCliEval l1 l2 = true) (p : String) :
    filesOf (l1 ++ extra) p = filesOf (l2 ++ extra) p := by
  have hl1' : ∀ x ∈ l1 ++ extra, CliFilePath x.1 := fun x hx =>
    (List.mem_append.mp hx).elim (hl1 x) (hex x)
  have hl2' : ∀ x ∈ l2 ++ extra, CliFilePath x.1 := fun x hx =>
    (List.mem_append.mp hx).elim (hl2 x) (hex x)
  rw [cliFilesOf_eq_evalAt hl1', cliFilesOf_eq_evalAt hl2']
  split
  · rfl
  · split
    · rfl
    · unfold cliEvalAt
      rw [List.foldl_append, List.foldl_append]
      exact congrArg (fun v => extra.foldl _ v)
        (cliEvalAt_eq_of_sameCliEval hsame (normalizePath p))

private theorem inputsEquiv_of_eq {i j j' : Inputs}
    (hj : j = j') (h : InputsEquiv i j') : InputsEquiv i j :=
  ⟨h.1.trans (congrArg Inputs.argv hj.symm),
   h.2.1.trans (congrArg Inputs.dirs hj.symm),
   h.2.2.1.trans (congrArg Inputs.stdin hj.symm),
   fun p => (h.2.2.2 p).trans
     (congrArg (fun x => filesOf x.files p) hj.symm)⟩

private theorem hbAlice1Files_cliFilePath : ∀ x ∈ hbAlice1Files, CliFilePath x.1 := by
  have h : (hbAlice1Files.all fun f => decide (CliFilePath f.1)) = true := by decide +kernel
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

private theorem coinsFile_cliFilePath (c : HwBytes) :
    ∀ x ∈ ([(coinsFile, c)] : List (String × HwBytes)), CliFilePath x.1 := by
  have h : decide (CliFilePath coinsFile) = true := by decide +kernel
  intro x hx
  rcases List.mem_singleton.mp hx with rfl
  exact of_decide_eq_true h

private theorem hbInp0_files_eq :
    hbInp0.files = (pqInitInputsFast compP0 hbAlice0 hbBundleFields hbTape0).files := by
  unfold hbInp0 ssInp0 ssCall0 DY.Libsignal.Composed.Refinement.Cli.CliCall.extra ssC0Coins
  rw [cliCoins0_eq_fast]
  rfl_kernel

private theorem hbInp0_inputsEquiv_compP0Real :
    InputsEquiv hbInp0 (pqInitInputs compP0Real hbAlice0 hbBundleFields hbTape0) :=
  inputsEquiv_of_eq (pqInitInputs_eq_fast compP0Real hbAlice0 hbBundleFields hbTape0)
    ⟨by rfl_kernel, by rfl_kernel, rfl,
     fun p => congrArg (fun fs => filesOf fs p) hbInp0_files_eq⟩

private theorem ak0_init_eq_sha : checkInitEq hbAlice0 hbBundleFields hbTape0 = true := by
  rfl_kernel

private theorem ak0_init_eq_real : checkInitEqReal hbAlice0 hbBundleFields hbTape0 = true := by
  rfl_kernel

private theorem ak0_wf : checkPartyWF compP0 hbAlice0 = true := by
  rfl_kernel

private theorem ak0_wf_real : checkPartyWF compP0Real hbAlice0 = true := by
  rfl_kernel

private theorem filesOf_eq_none_of_forall_ne_ak {l : List (String × HwBytes)} {p : String}
    (hreg : DY.Libsignal.Composed.Refinement.Cli.SDet.RegularFileList l)
    (hne : ∀ f ∈ l, normalizePath f.1 ≠ normalizePath p) : filesOf l p = none := by
  cases hf : filesOf l p with
  | none => rfl
  | some b =>
    obtain ⟨f, hmem, hp, _⟩ :=
      DY.Libsignal.Composed.Refinement.Cli.SDet.mem_of_filesOf_eq_some hreg hf
    exact False.elim (hne f hmem hp)

private theorem regularFileList_of_bundleFilesFlat_ak {extra : List (String × HwBytes)}
    (hflat : BundleFilesFlat extra) :
    DY.Libsignal.Composed.Refinement.Cli.SDet.RegularFileList extra := by
  intro f hf
  obtain ⟨⟨name, hnorm⟩, _⟩ := hflat f hf
  refine ⟨by rw [hnorm]; simp, ?_, ?_, ?_⟩
  · have hstdio : CryptoVerification.SignalSession.stdioPaths.map normalizePath =
        [["<stdin>"], ["<stdout>"], ["<stderr>"]] := by decide
    rw [hstdio, hnorm]; simp
  · intro d _ h; rw [hnorm] at h; nomatch (List.cons.inj h).2
  · intro pref hp
    rw [hnorm] at hp
    simp only [Arm64.FsPath.nonEmptyPrefixes, List.map, List.dropLast, List.mem_singleton] at hp
    exact ⟨"bundle", by decide, hp⟩

private theorem toString_one_ak : toString (1 : Nat) = "1" := by
  change Nat.repr 1 = "1"
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]
  rfl

private theorem encodeDir_norm_ne_coins_and_bundle_ak (P : PEParams) (st : PqParty)
    {f : String × HwBytes} (hf : f ∈ encodeDir P st) :
    normalizePath f.1 ≠ ["coins"] ∧ (normalizePath f.1).head? ≠ some "bundle" := by
  unfold encodeDir at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · dsimp only; decide
  · dsimp only; decide
  · dsimp only; decide
  · cases hp : st.peerId with
    | none => simp [hp] at h
    | some k => simp only [hp, List.mem_singleton] at h; subst h; dsimp only; cases st.party <;> decide
  · cases hs : st.session with
    | none => simp [hs] at h
    | some xg =>
      simp only [hs, List.mem_singleton] at h; subst h; dsimp only
      cases st.party <;>
        simp only [CryptoVerification.SignalSession.sessionFile,
          CryptoVerification.SignalSession.partyAddress,
          CryptoVerification.SignalSession.Address.text,
          CryptoVerification.E2E.partyAddressName, toString_one_ak] <;>
        decide
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hn : normalizePath (CryptoVerification.SignalSession.signedPreKeyFile i) =
        ["signed-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.signedPreKeyFile] using
        DY.Libsignal.Composed.Refinement.Cli.SDet.normalizePath_dir_nat_suf
          (d := "signed-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
    dsimp only; rw [hn]
    exact ⟨fun he => absurd (List.cons.inj he).1 (by decide),
      fun he => absurd (Option.some.inj he) (by decide)⟩
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hn : normalizePath (CryptoVerification.SignalSession.oneTimePreKeyFile i) =
        ["one-time-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimePreKeyFile] using
        DY.Libsignal.Composed.Refinement.Cli.SDet.normalizePath_dir_nat_suf
          (d := "one-time-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
    dsimp only; rw [hn]
    exact ⟨fun he => absurd (List.cons.inj he).1 (by decide),
      fun he => absurd (Option.some.inj he) (by decide)⟩
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hn : normalizePath (CryptoVerification.SignalSession.oneTimeKyberPreKeyFile i) =
        ["one-time-kyber-pre-keys", toString i.toNat] := by
      simpa [CryptoVerification.SignalSession.oneTimeKyberPreKeyFile] using
        DY.Libsignal.Composed.Refinement.Cli.SDet.normalizePath_dir_nat_suf
          (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
    dsimp only; rw [hn]
    exact ⟨fun he => absurd (List.cons.inj he).1 (by decide),
      fun he => absurd (Option.some.inj he) (by decide)⟩
  · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have hn : normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat] := by
        simpa [CryptoVerification.SignalSession.lastResortKyberPreKeyFile] using
          DY.Libsignal.Composed.Refinement.Cli.SDet.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      dsimp only; rw [hn]
      exact ⟨fun he => absurd (List.cons.inj he).1 (by decide),
        fun he => absurd (Option.some.inj he) (by decide)⟩
    · have hn : normalizePath (CryptoVerification.SignalSession.baseKeysFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
        simpa [CryptoVerification.SignalSession.baseKeysFile] using
          DY.Libsignal.Composed.Refinement.Cli.SDet.normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
            (by decide) (by decide) (by decide) (by decide)
      dsimp only; rw [hn]
      exact ⟨fun he => absurd (List.cons.inj he).1 (by decide),
        fun he => absurd (Option.some.inj he) (by decide)⟩

private theorem strip_init_filesOf_ak {P : PEParams} {st₀ st : PqParty}
    {b₀ : PreKeyBundleFields} {t₀ : List.Vector (BitVec 8) initiateTapeLen}
    {peer : Address} {extra : List (String × HwBytes)} {coins stdin : HwBytes}
    (hflat : BundleFilesFlat extra)
    (h : InputsEquiv (pqInitInputs P st₀ b₀ t₀) (pqInputs P st (.init peer bundleDir) extra coins stdin)) :
    ∀ p, filesOf (encodeDir P st₀) p = filesOf (encodeDir P st) p := by
  intro p
  have hregB₀ := regularFileList_bundle_files (publicBundleOf b₀)
  have hreg₀ := (regularFileList_encodeDir P st₀).append hregB₀
  have hreg₁ := (regularFileList_encodeDir P st).append (regularFileList_of_bundleFilesFlat_ak hflat)
  by_cases hpc : normalizePath p = ["coins"]
  · rw [filesOf_eq_none_of_forall_ne_ak (regularFileList_encodeDir P st₀)
          (fun _ hf => by rw [hpc]; exact (encodeDir_norm_ne_coins_and_bundle_ak P st₀ hf).1),
        filesOf_eq_none_of_forall_ne_ak (regularFileList_encodeDir P st)
          (fun _ hf => by rw [hpc]; exact (encodeDir_norm_ne_coins_and_bundle_ak P st hf).1)]
  · by_cases hpb : (normalizePath p).head? = some "bundle"
    · rw [filesOf_eq_none_of_forall_ne_ak (regularFileList_encodeDir P st₀)
            (fun _ hf he => (encodeDir_norm_ne_coins_and_bundle_ak P st₀ hf).2 (he ▸ hpb)),
          filesOf_eq_none_of_forall_ne_ak (regularFileList_encodeDir P st)
            (fun _ hf he => (encodeDir_norm_ne_coins_and_bundle_ak P st hf).2 (he ▸ hpb))]
    · have hp := h.2.2.2 p
      change filesOf (encodeDir P st₀ ++ (publicBundleOf b₀).files bundleDir ++ [(coinsFile, t₀.toList)]) p =
             filesOf (encodeDir P st ++ extra ++ [(coinsFile, coins)]) p at hp
      have hcNone : ∀ c : HwBytes, filesOf [(coinsFile, c)] p = none := fun c =>
        filesOf_eq_none_of_forall_ne_ak (regularFileList_coins c) fun f hf he => by
          rw [List.mem_singleton] at hf; subst hf
          exact hpc (he.symm.trans (by decide : normalizePath coinsFile = ["coins"]))
      have hb₀None : filesOf ((publicBundleOf b₀).files bundleDir) p = none :=
        filesOf_eq_none_of_forall_ne_ak hregB₀ fun f hf he => by
          unfold CryptoVerification.SignalSession.PublicBundle.files at hf
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with (rfl | rfl | rfl | rfl) | ho
          · exact hpb (he ▸ by dsimp only; decide)
          · exact hpb (he ▸ by dsimp only; decide)
          · exact hpb (he ▸ by dsimp only; decide)
          · exact hpb (he ▸ by dsimp only; decide)
          · cases hot : (publicBundleOf b₀).oneTime with
            | none => simp [hot] at ho
            | some ik =>
              rcases ik with ⟨_, _⟩; simp only [hot, List.mem_singleton] at ho; subst ho
              exact hpb (he ▸ by dsimp only; decide)
      have hb₁None : filesOf extra p = none :=
        filesOf_eq_none_of_forall_ne_ak (regularFileList_of_bundleFilesFlat_ak hflat) fun f hf he => by
          obtain ⟨⟨name, hnorm⟩, _⟩ := hflat f hf
          exact hpb (he ▸ by rw [hnorm]; rfl)
      rw [filesOf_append_of_regular hreg₀ (regularFileList_coins t₀.toList),
          filesOf_append_of_regular hreg₁ (regularFileList_coins coins),
          hcNone t₀.toList, hcNone coins, Option.none_or, Option.none_or,
          filesOf_append_of_regular (regularFileList_encodeDir P st₀) hregB₀,
          filesOf_append_of_regular (regularFileList_encodeDir P st) (regularFileList_of_bundleFilesFlat_ak hflat),
          hb₀None, hb₁None, Option.none_or, Option.none_or] at hp
      exact hp

private theorem realHooksAgreeOnInput_akInp0_placed :
    RealHooksAgreeOnInput (withRealSha256 Symbolic.BugInjection.Proofs.CliExec.CompHooks0.compHooks0) hbInp0 := by
  have hdirs : DirsAgreeOnInput compP0Real realP0 hbInp0 := by
    intro st cmd extra coins stdin hwf hcmd heq
    have h := inputsEquiv_trans (inputsEquiv_symm hbInp0_inputsEquiv_compP0Real) heq
    cases cmd with
    | send _ => have h0 : (some "init" : Option String) = some "send" := congrArg List.head? h.1; nomatch h0
    | recv _ => have h0 : (some "init" : Option String) = some "recv" := congrArg List.head? h.1; nomatch h0
    | keygen _ _ => have h0 : (some "init" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
    | init peer d =>
      rcases hcmd with ⟨rfl, hflat⟩
      have hdir := strip_init_filesOf_ak hflat h
      have hst := pqPartyEquiv_of_checkPartyWF hwf ak0_wf_real (fun p => (hdir p).symm)
      have hsNone : st.session = none := by
        have hrel := hst.session_rel
        change Option.Rel _ st.session none at hrel
        cases hs : st.session with
        | none => rfl
        | some _ => rw [hs] at hrel; cases hrel
      have hwfComp : PqxdhPartyInSpecDomain compP0 st :=
        ⟨(fun _ _ hs => nomatch (hsNone.symm.trans hs)), hwf.2.1, hwf.2.2⟩
      have hhb := realHooksAgreeOnInput_hbInp0
      rw [← compHooks0_eq] at hhb
      exact hhb.1 st (.init peer bundleDir) extra coins stdin hwfComp ⟨rfl, hflat⟩ heq
  have hmod : ModelAgreesOnInput compP0Real realP0 hbInp0 := by
    have hEqSha := initiateState_eq_of_checkInitEqAt compP0Real_eq_fast_ak ak0_init_eq_sha
    have hEqReal := initiateState_eq_of_checkInitEqAt realP0_eq_hybrid ak0_init_eq_real
    exact modelAgreesOnInput_of_pqInitInputsAt
      (P := compP0Real) (P₀ := realP0) ak0_wf_real hbInp0_inputsEquiv_compP0Real
      (hEqSha.symm.trans hEqReal)
  exact ⟨hdirs, hmod⟩

theorem realHooksAgreeOnInput_akInp0 : RealHooksAgreeOnInput akHooks0 akInp0 := by
  rw [akInp0_eq_hbInp0]
  unfold akHooks0
  rw [← compHooks0_eq]
  exact realHooksAgreeOnInput_akInp0_placed

private theorem outgoingEncrypt_congr {PQ PQC : Type}
    (C₁ C₂ : Crypto) (codec : SignalMessageProtoCodec) (spqr₁ spqr₂ : Spqr PQ PQC)
    (ptext : HwBytes) (addrs : Option HwBytes) (coins : PQC)
    (o : OutgoingTripleRatchet PQ)
    (hF : C₁.F = C₂.F) (hE : C₁.E = C₂.E)
    (hPan : spqr₁.sendPanics o.pqrState coins = spqr₂.sendPanics o.pqrState coins)
    (hSend : spqr₁.send o.pqrState coins = spqr₂.send o.pqrState coins) :
    Mut.exec (OutgoingTripleRatchet.encrypt C₁ codec spqr₁ ptext addrs coins) o =
    Mut.exec (OutgoingTripleRatchet.encrypt C₂ codec spqr₂ ptext addrs coins) o := by
  unfold OutgoingTripleRatchet.encrypt
  simp only [Symbolic.Swarm.CREF.Cli.mut_exec_bind, Symbolic.Swarm.CREF.Cli.mut_exec_get]
  rw [hPan]
  split
  · rfl
  · rw [hSend]
    cases spqr₂.send o.pqrState coins with
    | none => rfl
    | some _ => rw [hF, hE]

private noncomputable def spqrSendChecks : Bool :=
  match hbAlice1.session with
  | none => false
  | some (_, g) =>
    match Mut.exec OutgoingTripleRatchet.fromSessionState g.session with
    | (.ok o, _) =>
      ((pqxdhSpqrSession compP0RealFast).sendPanics o.pqrState akCoins1Vec.toList ==
        (pqxdhSpqrSession realP0Hybrid).sendPanics o.pqrState akCoins1Vec.toList) &&
      ((pqxdhSpqrSession compP0RealFast).send o.pqrState akCoins1Vec.toList ==
        (pqxdhSpqrSession realP0Hybrid).send o.pqrState akCoins1Vec.toList)
    | (.error _, _) => false

private theorem spqrSendChecks_ok : spqrSendChecks = true := by
  rfl_kernel

private theorem ak1_checks :
    (let st := hbAlice1
     checkPartyWF compP0 st &&
     checkPartyWF compP0Real st &&
     checkPartyKeysInTable st &&
     (["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] ==
       (pqSendInputsFast compP0 st pt1 akCoins1Vec).argv) &&
     sessionPairOptEqBool
       (initiateStateFast compP0 hbAlice0.party hbAlice0.me hbBundleFields hbTape0)
       st.session) = true := by
  rfl_kernel

private theorem compP0Real_F_eq_realP0 : compP0Real.C.F = realP0.C.F := rfl
private theorem compP0Real_E_eq_realP0 : compP0Real.C.E = realP0.C.E := rfl
private theorem pqxdhSessionParams_sendAddrs_eq (P₁ P₂ : PEParams) (p : CryptoGames.Party) :
    (pqxdhSessionParams P₁).sendAddrs p = (pqxdhSessionParams P₂).sendAddrs p := rfl

private theorem hbAlice1_pending_some :
    (hbAlice1.session.map fun (_, g) => g.session.pendingPreKey) = some true := by
  rfl_kernel

theorem realHooksAgreeOnInput_akInp1 {files0 : List (String × HwBytes)}
    (hValid0 : ValidCall0Files files0 = true) :
    RealHooksAgreeOnInput akHooks0 (akInp1 files0) := by
  unfold akHooks0
  rw [← compHooks0_eq]
  have hchk := ak1_checks
  dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have hppkOpt := hbAlice1_pending_some
  cases hs1 : hbAlice1.session with
  | none => rw [hs1] at hppkOpt; nomatch hppkOpt
  | some xg =>
    rcases xg with ⟨x1, g1⟩
    rw [hs1] at hppkOpt
    injection hppkOpt with hppk1
    have hMe : hbAlice1.me = hbAlice0.me := by rfl_kernel
    have hReachReal := reachReal_of_init ak0_init_eq_real hs1 hMe hchk.2
    have hInitComp : CryptoVerification.E2E.initiateState dummyX compP0
        hbAlice0.party hbAlice0.me hbBundleFields hbTape0 = some (x1, g1) := by
      rw [initiateState_eq_fast]
      exact (eq_of_sessionPairOptEqBool hchk.2).trans hs1
    have hReachComp : ReachablePqxdhSession compP0 hbAlice1.me x1 g1 :=
      hMe ▸ ReachablePqxdhSession.initiate dummyX hbAlice0.party hbAlice0.me
        hbBundleFields hbTape0 x1 g1 hInitComp
    have hf_inp : (akInp1 files0).files = scrubList files0 ++ [(coinsFile, ssC1Coins)] :=
      congrArg (scrubList files0 ++ ·) (by rfl_kernel : akCall1.extra = [(coinsFile, ssC1Coins)])
    have hf_eq : (pqSendInputsFast compP0 hbAlice1 pt1 akCoins1Vec).files =
        hbAlice1Files ++ [(coinsFile, ssC1Coins)] :=
      congrArg₂ List.append (encodeDirFast_eq_ps compP0 hbAlice1)
        (congrArg (fun c => [(coinsFile, c)]) (by rfl_kernel : akCoins1Vec.toList = ssC1Coins))
    have heq_comp : InputsEquiv (akInp1 files0) (pqSendInputs compP0 hbAlice1 pt1 akCoins1Vec) :=
      inputsEquiv_of_eq (pqSendInputs_eq_fast compP0 hbAlice1 pt1 akCoins1Vec)
        ⟨hchk.1.2, rfl, rfl, fun p =>
          (congrArg (fun fs => filesOf fs p) hf_inp).trans
            ((filesOf_append_eq_of_sameCliEval
                (validCall0Files_scrub_cliFilePath hValid0)
                hbAlice1Files_cliFilePath
                (coinsFile_cliFilePath ssC1Coins)
                (validCall0Files_sameCliEval hValid0) p).trans
              (congrArg (fun fs => filesOf fs p) hf_eq.symm))⟩
    have hdirs_comp := dirsAgreeOnInput_of_pqSendInputs_pending
      (st₀ := hbAlice1) (x₀ := x1) (g₀ := g1) (m₀ := pt1) (r₀ := akCoins1Vec)
      hchk.1.1.1.1 hs1 hppk1 hchk.1.1.2 hReachReal heq_comp
    have hdirs : DirsAgreeOnInput compP0Real realP0 (akInp1 files0) := by
      intro st cmd extra coins stdin hwf hcmd heq
      have h := inputsEquiv_trans (inputsEquiv_symm heq_comp) heq
      cases cmd with
      | init _ _ => have h0 : (some "send" : Option String) = some "init" := congrArg List.head? h.1; nomatch h0
      | recv _ => have h0 : (some "send" : Option String) = some "recv" := congrArg List.head? h.1; nomatch h0
      | keygen _ _ => have h0 : (some "send" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
      | send peer =>
        subst hcmd
        have hdir := (InputsInjAux.strip_coins_filesOf
          compP0Real hbAlice1 st akCoins1Vec.toList coins h.2.2.2).2
        have hst := pqPartyEquiv_of_checkPartyWF hwf hchk.1.1.1.2 (fun p => (hdir p).symm)
        have hwfComp : PqxdhPartyInSpecDomain compP0 st := by
          refine ⟨?_, hwf.2.1, hwf.2.2⟩
          intro x g hs
          have hrel := hst.session_rel; rw [hs, hs1] at hrel
          cases hrel with
          | some hse =>
            dsimp only at hse
            have hxEq : x = x1 :=
              hse.pending_eq ((congrArg SessionState.pendingPreKey hse.session_eq).trans hppk1)
            exact ⟨⟨g1, (by rw [hst.me_eq, hxEq]; exact hReachComp),
              hse.party_eq.symm, hse.session_eq.symm⟩, (hwf.1 x g hs).2⟩
        exact hdirs_comp st (.send peer) [] coins stdin hwfComp rfl heq
    have hmod : ModelAgreesOnInput compP0Real realP0 (akInp1 files0) := by
      refine modelAgreesOnInput_of_pqSendInputsAt (P := compP0Real) (P₀ := realP0)
        hchk.1.1.1.2 (by simp [hs1]) heq_comp ?_
      rw [hs1]
      simp only [Option.map_some, Option.some.injEq]
      rw [pqxdhSessionParams_sendAddrs_eq compP0Real realP0 g1.party]
      have hsp := spqrSendChecks_ok
      unfold spqrSendChecks at hsp
      rw [hs1] at hsp
      dsimp only at hsp
      unfold SessionState.messageEncrypt
      cases hfs : Mut.exec OutgoingTripleRatchet.fromSessionState g1.session with
      | mk res taken =>
        rw [hfs] at hsp
        cases res with
        | error _ => nomatch hsp
        | ok o0 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hsp
          have hPan0 : (pqxdhSpqrSession compP0Real).sendPanics o0.pqrState akCoins1Vec.toList =
              (pqxdhSpqrSession realP0).sendPanics o0.pqrState akCoins1Vec.toList := by
            rw [compP0Real_eq_fast_ak, realP0_eq_hybrid]; exact hsp.1
          have hSend0 : (pqxdhSpqrSession compP0Real).send o0.pqrState akCoins1Vec.toList =
              (pqxdhSpqrSession realP0).send o0.pqrState akCoins1Vec.toList := by
            rw [compP0Real_eq_fast_ak, realP0_eq_hybrid]; exact hsp.2
          dsimp only
          rw [outgoingEncrypt_congr compP0Real.C realP0.C protoSignalCodec
            (pqxdhSpqrSession compP0Real) (pqxdhSpqrSession realP0) pt1
            (g1.session.encryptAddresses ((pqxdhSessionParams realP0).sendAddrs g1.party))
            akCoins1Vec.toList o0 compP0Real_F_eq_realP0 compP0Real_E_eq_realP0 hPan0 hSend0]
    exact ⟨hdirs, hmod⟩

end RealGuard

/-! ## 5. Direct-ELF 2-Call `ImplHalf` Assembly (`impl_half_pinned_of_two_calls_elf`) -/

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

private theorem initTurn_eq_mkTurn (w : PQXDHSpqrSetup)
    (hSpk : w.spkId = 7) (hKpk : w.kpkId = 9) :
    CliTurn.init (initDirs akI0 (compRecordsI0 w)) =
      mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false := by
  rw [akI0_initDirs]
  unfold CliTurn.init mkTurn
  refine cliTurn_mk_eq (funext fun p => ?_) rfl rfl
  simp only [initDirs,
    show (compRecordsI0 w).alice = "alice" from rfl,
    show (compRecordsI0 w).bob = "bob" from rfl]
  by_cases hpa : p = "alice"
  · subst hpa
    simp [commonFiles_alice_eq_ssAliceBaseFiles w]
  · by_cases hpb : p = "bob"
    · subst hpb
      simp [hpa, bobFiles_eq_ssBobBaseFiles w hSpk hKpk]
    · simp [hpa, hpb]

open Classical in
private theorem after_alice_mkTurn {w : PQXDHSpqrSetup} {aDir bDir outDir : DirectorySnapshot}
    {sent : List HwBytes} {c : CliCall} {out : HwBytes} (hp : c.party = "alice") :
    (mkTurn aDir bDir sent false).after (compRecordsI0 w) c 0 out outDir =
      mkTurn (scrub outDir) bDir
        (sent ++ (match c.cmd with | .send _ => (DY.Libsignal.Composed.Refinement.sentBody out).toList | _ => []))
        false := by
  have hnm : ¬ (0 = 0 ∧ DY.Libsignal.Composed.Refinement.Cli.PreKeyNoMatch
      (compRecordsI0 w) (mkTurn aDir bDir sent false) c) := by
    rintro ⟨_, hbob, _⟩
    have hab : ("alice" : String) = "bob" := hp.symm.trans hbob
    exact absurd hab (by decide)
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ DY.Libsignal.Composed.Refinement.Cli.PreKeyNoMatch
        (compRecordsI0 w) (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]; simp only [hp]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqa : q = "alice" <;> simp [hqa]

private theorem akI0_honestBundleDir {r : ProtocolSetup} {b : CryptoVerification.SignalSession.PublicBundle}
    (h : HonestBundleDir compI0 r b) : HonestBundleDir akI0 r b := by
  refine ⟨h.1, fun hlen => ?_⟩
  have hb := h.2 hlen
  simpa [DY.Libsignal.Composed.Refinement.HonestBundle, akI0_pubBytes] using hb

/-- Direct-ELF pinned `ImplHalf` for `AddrKeyLeakCli` from two concrete direct-ELF CLI runs
(`init`, then `send "attack-at-dawn"`). -/
theorem impl_half_pinned_of_two_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs akInp0 = some (akOut0 files0))
    (hRun1 : cliRunElf H addrs (akInp1 files0) = some (akOut1 files1)) :
    (cliCompShapeElf addrs).ImplHalf
      (akFitsPinned Witnesses.AddrKeyLeakCli.setup)
      H Witnesses.AddrKeyLeakCli.trace := by
  have hPlaus : akSetup.Plausible := by decide +kernel
  have hFits := akFitsPinned_akI0_of_plausible akSetup hPlaus rfl rfl
  have hwf := compRecordsI0_wf_of_plausible akSetup hPlaus rfl
  refine ⟨(akI0, akHooks0), compRecordsI0 akSetup, hFits,
    ⟨akI0_externContractsHoldCli, akI0_hooksAgreePlaced⟩, ?_, ?_⟩
  · change CliTraces (DY.Libsignal.Composed.Refinement.Cli.elfRelGuarded H akI0 akHooks0)
      akI0 (compRecordsI0 akSetup) (CliTurn.init (initDirs akI0 (compRecordsI0 akSetup))) akTrace
    rw [← akEvents_eq]
    have hHonBunComp : HonestBundleDir compI0 (compRecordsI0 akSetup) (ssBundle akSetup) := by
      rw [← honestPublicBundle_eq_ssBundle akSetup]
      exact honestBundleDir_honestPublicBundle compI0_cryptoEquationsHold hwf
    have hHonBun : HonestBundleDir akI0 (compRecordsI0 akSetup) (ssBundle akSetup) :=
      akI0_honestBundleDir hHonBunComp
    have hAliceFp : ∀ x ∈ ssAliceBaseFiles akSetup, CliFilePath x.1 := by
      rw [← commonFiles_alice_eq_ssAliceBaseFiles akSetup]
      exact commonFiles_alice_cliFilePath compI0 (compRecordsI0 akSetup)
    have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles akSetup)) := by
      rw [← commonFiles_alice_eq_ssAliceBaseFiles akSetup]
      exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath compI0 (compRecordsI0 akSetup))
        (commonFiles_alice_bounded compI0_cryptoEquationsHold hwf)
    let t0 := mkTurn (filesOf (ssAliceBaseFiles akSetup)) (filesOf (ssBobBaseFiles akSetup)) [] false
    rw [initTurn_eq_mkTurn akSetup rfl rfl]
    have hVal0 : ValidCall akI0 (compRecordsI0 akSetup) t0 (ssCall0 akSetup) := by
      have hNoSess0 : t0.records (compRecordsI0 akSetup) "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_eq_mkTurn akSetup rfl rfl, akI0_initDirs]
        exact initDirs_alice_no_session compI0 (compRecordsI0 akSetup)
      have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
      dsimp only [ValidCall, StdinBounded, DY.Libsignal.Composed.Refinement.Cli.BobCallAllowed,
        ssCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor (ssCall0 akSetup) (t0.dirs "alice") akInp0 := by
      rw [akInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall0 akSetup) (ssAliceBaseFiles akSetup) hAliceFp
        (bundleFiles_cliFilePath (ssBundle akSetup))
        (by rw [← commonFiles_alice_eq_ssAliceBaseFiles akSetup]
            exact commonFiles_alice_bounded compI0_cryptoEquationsHold hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [ssCall0]; omega)
    have hEv0 : runEventOf (ssCall0 akSetup) (some (0, [])) = evInit := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      have hbunEq : bunBytes = bundleFast := by rw [bunBytes_eq]; rfl
      unfold runEventOf runInput ssCall0 evInit
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, akBundle_blob_eq, ← hbunEq, ← cliCoins0_eq_ssC0Coins]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles akSetup)) [] false
    have hAfter0 : t0.after (compRecordsI0 akSetup) (ssCall0 akSetup) 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn (w := akSetup) rfl,
        Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace.scrub_filesOf_eq_filesOf_scrubList
          (validCall0Files_cliFilePath hValid0)]
      rfl
    have hVal1 : ValidCall akI0 (compRecordsI0 akSetup) t1 akCall1 := by
      have hc1Len : ssC1Coins.length = 64 := by decide +kernel
      have hptLen : pt1.length < 2 ^ 32 := by rw [pt1_length]; decide
      dsimp only [ValidCall, StdinBounded, DY.Libsignal.Composed.Refinement.Cli.BobCallAllowed,
        akCall1, t1, mkTurn]
      exact ⟨hc1Len, hptLen, validCall0Files_scrub_bounded hValid0, (fun h => nomatch h),
        Or.inl rfl, rfl, rfl, by decide,
        validCall0Files_alice_records_ne_none hValid0 rfl (filesOf (ssBobBaseFiles akSetup)) [] false⟩
    have hInp1 : InputsFor akCall1 (t1.dirs "alice") (akInp1 files0) := by
      rw [akInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths akCall1 (scrubList files0)
        (validCall0Files_scrub_cliFilePath hValid0) (fun _ h => nomatch h)
        (fun x hx => by
          have hv := hValid0; unfold ValidCall0Files at hv; simp only [Bool.and_eq_true] at hv
          exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
        (fun _ h => nomatch h)
        (by change ssC1Coins.length < 2 ^ 31; decide +kernel)
    have hEv1 : runEventOf akCall1 (some (0, c1Out)) =
        Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.Defs.evSendOf sentWire1 := by
      unfold runEventOf runInput akCall1
        Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.Defs.evSendOf
        Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.Defs.evSendWithExit c1Out
      rw [← coins1_eq_ssC1Coins]
      rfl
    unfold akEvents
    rw [← hEv0, ← hEv1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0
      ⟨hRun0, realHooksAgreeOnInput_akInp0⟩ ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1
      ⟨hRun1, realHooksAgreeOnInput_akInp1 hValid0⟩ ?_
    exact CliTraces.done _
  · change InvertsGuarded akI0 (compRecordsI0 akSetup) akTrace
    rw [← akEvents_eq]
    exact invertsGuarded_of_noInverts rfl

end Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.ImplTrace
