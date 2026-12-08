/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.WIT.Pure -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.ByteSpecs
public import Symbolic.Proofs.Tests.Refinement.Cli.RecvWhisperNonVacuityBase
import DY.ALaCarte.Basic
import DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.Basic
public import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDefs
import Symbolic.Proofs.Refinement.Composed.Cli.ParD7PureGates
import Symbolic.Proofs.Refinement.Composed.Cli.SDet
import Symbolic.Proofs.Refinement.Composed.Cli.Transfer
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDir
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDirAux
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.Refinement.Cli.ExternWitness
import Symbolic.Proofs.Swarm.CREF.GammaBridge

/-!
# Concrete Machine-Free Witness for `cli_hndl_witness`

Constructs the concrete extern interpretation, `PEParams`, `ProtocolSetup`, `OpaqueSymbolSemantics`, `Ghost`, and 3-event
guarded CLI trace (`init`, `breakDH`, `invertDH`) for `cli_hndl_witness`. The symbolic model
explanation (`Explains`, `BrokenDH`, `AliceDone`, `HNDLPremise`) lives in `Explains.lean`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Model.ExplanationTightness.CliHndlWitness.Witness

open CryptoProofLib.Refinement (ByteString ExternInterpretation)
open CryptoVerification.E2E (PEParams)
open DY DY.Comparse
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (ExternCryptoLawsHold x25519AgreementSymbol x25519PublicKeySymbol
  x25519TorsionSymbol torsionShift aesCbcEncryptSymbol aesCbcDecryptSymbol
  sha256CompressFunction)
open DY.Libsignal.PQXDH.Refinement (X25519TorsionShiftsRejected
  kyberEncapsSymbol kyberDecapsSymbol)
open DY.Libsignal.Composed.Refinement (X25519PubCanonical)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli ModelAgree)
open Symbolic.Proofs.Swarm.WIT.Pure (exampleBasepoint exampleAgreement length_exampleAgreement
  witnessLength witnessInterpretation witnessInterpretation_cryptoEquationsHold
  witnessInterpretation_pubCanonical)

open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (clampScalar)
open DY.Libsignal.Composed.Refinement.ProtocolSetup (pqpkPubTerm)

/-! ## Concrete Machine-Free Interpretation and Model Parameters -/

/-- Identity block cipher for the machine-free CBC witness. -/
@[expose] def idBlock : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block := fun _ b => b

/-- Concrete machine-free `ExternInterpretation`: `witnessInterpretation` equipped with
AES-256-CBC-PKCS#7 over `idBlock`. -/
@[expose] def hndlInterp : ExternInterpretation := fun sym args =>
  if sym = aesCbcEncryptSymbol then
    match args with
    | [p, k, iv] =>
      some (CryptoGames.LibsignalSession.aesCbcEncrypt idBlock (bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) p)
    | _ => none
  else if sym = aesCbcDecryptSymbol then
    match args with
    | [c, k, iv] =>
      CryptoGames.LibsignalSession.aesCbcDecrypt idBlock (bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) c
    | _ => none
  else
    witnessInterpretation sym args

private theorem hndlInterp_other {s : String} (he : s ≠ aesCbcEncryptSymbol) (hd : s ≠ aesCbcDecryptSymbol) :
    hndlInterp s = witnessInterpretation s := by
  funext args; simp [hndlInterp, he, hd]

theorem hndlInterp_cryptoEquationsHold : ExternCryptoLawsHold hndlInterp :=
  Symbolic.Proofs.Tests.Refinement.Cli.cliWitnessInterp_cryptoEquationsHold

theorem hndlInterp_contracts : ExternContractsHoldCli hndlInterp :=
  Symbolic.Proofs.Tests.Refinement.Cli.cliWitnessInterp_contracts

theorem hndlInterp_torsionShiftsRejected : X25519TorsionShiftsRejected hndlInterp := hndlInterp_contracts.2.2

@[expose] def repVec (n : Nat) (x : BitVec 8) : List.Vector (BitVec 8) n :=
  ⟨List.replicate n x, List.length_replicate⟩

@[expose] def hndlMlKem : CryptoVerification.LibsignalSpqrV1.MlKem where
  keyPair _ := repVec 2400 0#8
  encaps1 _ _ := some (repVec 960 0#8, repVec 2080 0#8, repVec 32 0#8)
  encaps2 _ _ := repVec 128 0#8
  decaps _ _ _ := repVec 32 0#8
  validPk _ _ := true

/-- Concrete model primitives `P : PEParams` agreeing with `hndlInterp` and with `F512 = 0^8`. -/
@[expose] def hndlP : PEParams where
  C :=
    { F := sha256CompressFunction hndlInterp
      E := idBlock
      D := idBlock
      X := fun a b => ⟨exampleAgreement a.toList b.toList, length_exampleAgreement a.toList b.toList⟩
      pubKey := fun a =>
        ⟨exampleAgreement a.toList exampleBasepoint, length_exampleAgreement a.toList exampleBasepoint⟩ }
  Q :=
    { F512 := fun _ _ => List.Vector.replicate 8 0#64
      encaps := fun _ _ => (repVec 1568 0#8, repVec 32 0#8)
      decaps := fun _ _ => repVec 32 0#8
      K := hndlMlKem }

private theorem hndlInterp_of_witnessLength {s : String} {n : Nat}
    (hw : witnessLength s = some n) (args : List ByteString) :
    hndlInterp s args = some (List.replicate n 0#8) := by
  have he : s ≠ aesCbcEncryptSymbol := by rintro rfl; cases hw
  have hd : s ≠ aesCbcDecryptSymbol := by rintro rfl; cases hw
  rw [hndlInterp_other he hd]
  simp [witnessInterpretation, hw]

theorem hndlP_modelAgree : ModelAgree hndlInterp hndlP := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p k iv _ _
    simp only [hndlInterp, ↓reduceIte]
    rfl
  · intro c k iv _ _
    have hne : aesCbcDecryptSymbol ≠ aesCbcEncryptSymbol := by decide
    simp only [hndlInterp, hne, ↓reduceIte]
    rfl
  · intro a b
    rw [hndlInterp_other (by decide) (by decide)]
    rfl
  · intro a
    rw [hndlInterp_other (by decide) (by decide)]
    rfl
  · intro pk rand
    rw [hndlInterp_of_witnessLength (n := 1600) (by decide)]
    dsimp only [hndlP, repVec]
    exact congrArg some (List.replicate_add 1568 32 0#8)
  · intro sk ct
    rw [hndlInterp_of_witnessLength (n := 32) (by decide)]
    rfl

/-! ## Concrete `ProtocolSetup`, `OpaqueSymbolSemantics`, and `Ghost` -/

open DY.Libsignal.PQXDH.Refinement (preKeyBundleByteLength)
open DY.Libsignal.Composed.Refinement (ProtocolSetup OpaqueSymbolSemantics Ghost ProtocolSetupWF GhostAndSemMatchSetup GhostWF
  setupTrace setupAct setupPublic setupRandomsAt secretBytes pubBytes slice ecKey kyberKey le32
  gamma gamma' concretizeAll concretizeRandom concretizeKemPk concretizeSign randTerm kyberDecapsBytes HonestBundle vec32)
open DY.Libsignal.Composed.Refinement.Cli (bundleBlob parseBundleFiles HonestBundleFiles
  BundleFilesFlat)
open CryptoVerification.E2E (PreKeyBundleFields ResponderPreKeySecrets honestBundle initiateTapeLen)
open CryptoVerification.SignalSession (publicBundleOf bundleDir filesOf)

/-- Concrete fresh-value table: `5#8^32` for runtime draws (`22 <= t`, `n = 32`), and
`[t, 0, ..., 0]` of length `n` for setup timestamps (`t < 22`). -/
@[expose] def hndlFresh (t n : Nat) : HwBytes :=
  if 22 ≤ t ∧ n = 32 then List.replicate 32 5#8
  else BitVec.ofNat 8 t :: List.replicate (n - 1) 0

theorem hndlFresh_length (t n : Nat) (hn : n ≠ 0) : (hndlFresh t n).length = n := by
  unfold hndlFresh
  split_ifs with h
  · simp [h.2]
  · simp; omega

@[expose] def hndlSem : OpaqueSymbolSemantics where
  init := fun _ _ => []
  chainKey := fun _ _ _ => []
  sendState := fun _ _ => []
  sendKey := fun _ _ => []
  sendMsg := fun _ _ => []
  recvState := fun _ _ => []
  recvKey := fun _ _ => []
  kemPk := fun _ => List.replicate 1568 0#8
  kemDecap := fun _ _ => List.replicate 32 0#8
  vk := fun _ => []
  sign := fun _ _ _ => 1#8 :: List.replicate 63 0#8

@[expose] def hndlGhost : Ghost where
  σ := hndlFresh
  addr := fun _ => []

@[expose] def hndlRecords : ProtocolSetup where
  alice := "alice"
  bob := "bob"
  withOpk := false
  regIdA := 10#32
  regIdB := 20#32
  spkId := 1#32
  kpkId := 2#32
  opkId := 0#32
  kyberSecB := List.replicate 3169 0#8
  fresh := hndlFresh
  opaqueBytes := gamma hndlInterp hndlSem hndlGhost

theorem hndl_gamma_randTerm_pos (i n : Nat) (hn : n ≠ 0) :
    gamma hndlInterp hndlSem hndlGhost (randTerm i n) = hndlFresh i n := by
  unfold gamma gamma'
  conv => lhs; unfold randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom hndlGhost) (concretizeAll hndlInterp hndlSem hndlGhost)]
  simp only [concretizeRandom, hn, ite_false]
  rfl

private theorem hndl_gamma_kemPk (sk : DY.Bytes) :
    gamma hndlInterp hndlSem hndlGhost (DY.PQKem.kemPk sk) = List.replicate 1568 0#8 := by
  unfold gamma gamma'
  show ((({sk} : DY.PQKem.Pk.SubF DY.Bytes).pack).rec (concretizeAll hndlInterp hndlSem hndlGhost)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeKemPk hndlSem) (concretizeAll hndlInterp hndlSem hndlGhost)]
  rfl

private theorem hndl_gamma_sign (sk n m : DY.Bytes) :
    gamma hndlInterp hndlSem hndlGhost (DY.Signature.sign sk n m) = 1#8 :: List.replicate 63 0#8 := by
  unfold gamma gamma'
  show ((({sk, nonce := n, msg := m} : DY.Signature.Sign.SubF DY.Bytes).pack).rec
    (concretizeAll hndlInterp hndlSem hndlGhost)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeSign hndlSem) (concretizeAll hndlInterp hndlSem hndlGhost)]
  rfl

theorem hndlRecords_ne : hndlRecords.alice ≠ hndlRecords.bob := by decide

private theorem hndlRecords_opaque_5 :
    hndlRecords.opaqueBytes (setupPublic hndlRecords 5) = 1#8 :: List.replicate 63 0#8 := by
  rw [Symbolic.Swarm.CREF.b1_setupPublic_5 hndlRecords hndlRecords_ne]
  exact hndl_gamma_sign _ _ _

private theorem hndlRecords_opaque_6 :
    hndlRecords.opaqueBytes (setupPublic hndlRecords 6) = List.replicate 1568 0#8 := by
  rw [Symbolic.Swarm.CREF.b1_setupPublic_6 hndlRecords hndlRecords_ne]
  exact hndl_gamma_kemPk _

private theorem hndlRecords_opaque_7 :
    hndlRecords.opaqueBytes (setupPublic hndlRecords 7) = 1#8 :: List.replicate 63 0#8 := by
  rw [Symbolic.Swarm.CREF.b1_setupPublic_7 hndlRecords hndlRecords_ne]
  exact hndl_gamma_sign _ _ _

theorem hndlRecords_wf : ProtocolSetupWF hndlRecords := by
  have hR : setupRandomsAt hndlRecords = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
    rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq hndlRecords hndlRecords_ne]
    rfl
  refine ⟨hndlRecords_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [hndlRecords]; exact hndlFresh_length _ _ (by decide))
  · rw [hR]
    show [hndlFresh 0 32, hndlFresh 5 32, hndlFresh 10 32, hndlFresh 11 64, hndlFresh 16 64, hndlFresh 17 64].Nodup
    decide
  · dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm]
    rw [hndlRecords_opaque_5]; simp
  · dsimp only [pqpkPubTerm]
    rw [hndlRecords_opaque_6]; exact List.length_replicate
  · dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm]
    rw [hndlRecords_opaque_7]; simp
  · exact List.length_replicate
  · dsimp only [pqpkPubTerm]
    rw [hndlRecords_opaque_6]
    show slice (List.replicate 3169 0#8) 1537 1568 = List.replicate 1568 0#8
    unfold slice
    rw [List.drop_replicate, List.take_replicate]
    rfl

theorem hndlCompat : GhostAndSemMatchSetup hndlInterp hndlRecords hndlSem hndlGhost := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun ct => ?_⟩
  unfold kyberDecapsBytes
  rw [hndlInterp_of_witnessLength (n := 32) (by decide)]
  rfl

/-! ## Concrete CLI `init` Call, `PqModelRel`, `CliTraces`, and `InvertsGuarded` -/

open DY.Libsignal.HwEvents (RunEvent EnvEvent CliEvent)
open DY.Libsignal.Composed.Refinement (clamp x25519UCoord leBytes)
open DY.Libsignal.Composed.Refinement.Cli (initDirs peerOf commonFiles CliCall CliTurn ValidCall
  InputsFor LeaksFrom CliTraces InvertsGuarded HonestDHSecret StdinBounded BobCallAllowed
  FilesVisible FilesBounded runInput runEventOf PqModelPost PqModelRel
  parseBundleFiles_publicBundleOf bundleFilesFlat_publicBundleOf InputsEquiv sdet)
open DY.Libsignal.Composed.Refinement.Cli.SDet (RegularFileList regularFileList_encodeDir
  regularFileList_bundle_files regularFileList_coins regularFileList_pqInitInputs
  filesOf_append_of_regular mem_of_filesOf_eq_some)
open CryptoGames.LibsignalSession (KeyPair initializeInitiatorSession rootCreateChain)
open CryptoGames.Ratchet (createChain)
open CryptoVerification.E2E (LocalIdentity keyPairOf modelPrims blockLevelPrims initiateInput initiateKemCoins
  initiateState pqxdhSpqrSession djbKey vecU8 u8Vec toU8 ofU8)
open CryptoVerification.SignalSession (PqParty Inputs Outcome partyDirs coinsFile pqInitInputs
  pqInitModel pqxdhExpectedOutcome encodeDir)
open Symbolic.Swarm.CREF.Cli (pubBytes_eq_keyPairOf_of_modelAgree secretBytes_1_length
  secretBytes_2_length)
open Symbolic.Swarm.CREF.Cli.Slots (aliceInitPqParty alicePqParty_aliceInitPqParty
  alicePqParty_trusts_iff encodeDir_aliceInitPqParty commonFiles_alice_bounded
  wfPq_aliceInitPqParty pqInitInputs_files_eq AliceDirState)
open Symbolic.Proofs.Swarm.WIT.Pure (exampleAgreement_of_not_low example_result
  exampleBasepoint_not_low uOf_exampleBasepoint)
open Symbolic.Proofs.Tests.Refinement.Cli.NonVacuityHelpers (nvX nvSigZero64 ofU8_toU8 u8Vec_vecU8 vecU8_length)

@[expose] def hndlStA0 : PqParty := aliceInitPqParty hndlInterp hndlRecords

@[expose] def hndlMeB : LocalIdentity := ⟨vec32 (secretBytes hndlRecords 1), hndlRecords.regIdB⟩

@[expose] def hndlKeysB : ResponderPreKeySecrets where
  spkId := hndlRecords.spkId
  spkPriv := vec32 (secretBytes hndlRecords 2)
  kpkId := hndlRecords.kpkId
  kpkPub := repVec 1568 0#8
  kpkSec := repVec 3168 0#8
  opk := none

@[expose] def hndlBundleB : PreKeyBundleFields := honestBundle hndlP.C hndlMeB hndlKeysB nvSigZero64 nvSigZero64

@[expose] def hndlTape : List.Vector (BitVec 8) initiateTapeLen := repVec initiateTapeLen 5#8

private theorem hndlBundleB_idPub : hndlBundleB.idPub.toList = pubBytes hndlInterp (secretBytes hndlRecords 1) := by
  dsimp only [hndlBundleB, honestBundle, hndlMeB]
  rw [← pubBytes_eq_keyPairOf_of_modelAgree hndlP_modelAgree,
    Proofs.libsignal.Hooks2.vec32_toList_of_length_32' _ (secretBytes_1_length hndlRecords_wf)]

private theorem hndlBundleB_spkPub : hndlBundleB.spkPub.toList = pubBytes hndlInterp (secretBytes hndlRecords 2) := by
  dsimp only [hndlBundleB, honestBundle, hndlKeysB]
  rw [← pubBytes_eq_keyPairOf_of_modelAgree hndlP_modelAgree,
    Proofs.libsignal.Hooks2.vec32_toList_of_length_32' _ (secretBytes_2_length hndlRecords_wf)]

private theorem slice_mid {a b c : HwBytes} {off len : Nat} (ha : a.length = off) (hb : b.length = len) :
    slice (a ++ b ++ c) off len = b := by
  unfold slice
  rw [List.append_assoc, List.drop_left' ha, List.take_left' hb]

theorem hndlBundleB_honest : HonestBundle hndlInterp hndlRecords (bundleBlob (publicBundleOf hndlBundleB)) := by
  intro _
  have hEq := hndlInterp_cryptoEquationsHold
  obtain ⟨_, _, _, hs5, hk6, hs7, _, _⟩ := hndlRecords_wf
  let sk := ecKey (pubBytes hndlInterp hndlRecords.spkSecBytes)
  let ss := hndlRecords.opaqueBytes hndlRecords.spkSigTerm
  let kk := kyberKey (hndlRecords.opaqueBytes hndlRecords.pqpkPubTerm)
  let ks := hndlRecords.opaqueBytes hndlRecords.pqpkSigTerm
  let ik := ecKey (pubBytes hndlInterp hndlRecords.ikBSecBytes)
  have hid : ik.length = 33 := by simp [ik, ecKey, pubBytes, hEq.x25519_public_key_length]
  have hspk : sk.length = 33 := by simp [sk, ecKey, pubBytes, hEq.x25519_public_key_length]
  have hkpk : kk.length = 1569 := by simp [kk, kyberKey, hk6]
  have hss : ss.length = 64 := hs5
  have hks : ks.length = 64 := hs7
  have hle4 : ∀ v : BitVec 32, (le32 v).length = 4 := fun v => by simp [le32]
  let p0 := le32 hndlRecords.regIdB ++ List.replicate 38 0#8 ++ le32 hndlRecords.spkId
  have hp0 : p0.length = 46 := by simp [p0, hle4]
  have hdjb_id : djbKey hndlBundleB.idPub = ik := by
    dsimp only [djbKey, ik, ecKey, DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecBytes]
    rw [hndlBundleB_idPub]
  have hdjb_spk : djbKey hndlBundleB.spkPub = sk := by
    dsimp only [djbKey, sk, ecKey, DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecBytes]
    rw [hndlBundleB_spkPub]
  have hkyb : CryptoVerification.E2E.kyberKey hndlBundleB.kpkPub = kk := by
    dsimp only [hndlBundleB, honestBundle, hndlKeysB, CryptoVerification.E2E.kyberKey, repVec,
      kk, kyberKey, pqpkPubTerm]
    rw [hndlRecords_opaque_6]; rfl
  have hss_eq : hndlBundleB.spkSig.toList = ss := by
    dsimp only [hndlBundleB, honestBundle, nvSigZero64, ss, DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm]
    rw [hndlRecords_opaque_5]; rfl
  have hks_eq : hndlBundleB.kpkSig.toList = ks := by
    dsimp only [hndlBundleB, honestBundle, nvSigZero64, ks,
      DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm]
    rw [hndlRecords_opaque_7]; rfl
  have hblob : bundleBlob (publicBundleOf hndlBundleB) =
      p0 ++ sk ++ ss ++ le32 hndlRecords.kpkId ++ kk ++ ks ++ ik := by
    dsimp only [bundleBlob, publicBundleOf]
    rw [show hndlBundleB.opk = none from rfl]
    dsimp only [Option.map]
    rw [hdjb_id, hdjb_spk, hkyb, hss_eq, hks_eq]
    simp only [hndlBundleB, honestBundle, hndlMeB, hndlKeysB, p0, List.append_assoc]
  rw [hblob]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using slice_mid (a := p0) (b := sk)
        (c := ss ++ le32 hndlRecords.kpkId ++ kk ++ ks ++ ik) hp0 hspk
  · simpa only [List.append_assoc] using slice_mid (a := p0 ++ sk) (b := ss)
        (c := le32 hndlRecords.kpkId ++ kk ++ ks ++ ik)
        (by rw [List.length_append, hp0, hspk]) hss
  · simpa only [List.append_assoc] using slice_mid (a := p0 ++ sk ++ ss ++ le32 hndlRecords.kpkId) (b := kk)
        (c := ks ++ ik)
        (by simp only [List.length_append, hp0, hspk, hss, hle4]) hkpk
  · simpa only [List.append_assoc] using
      slice_mid (a := p0 ++ sk ++ ss ++ le32 hndlRecords.kpkId ++ kk) (b := ks) (c := ik)
        (by simp only [List.length_append, hp0, hspk, hss, hle4, hkpk]) hks
  · have hlast : p0 ++ sk ++ ss ++ le32 hndlRecords.kpkId ++ kk ++ ks ++ ik =
        (p0 ++ sk ++ ss ++ le32 hndlRecords.kpkId ++ kk ++ ks) ++ ik ++ [] := by
      simp [List.append_assoc]
    rw [hlast]
    exact slice_mid (by simp only [List.length_append, hp0, hspk, hss, hle4, hkpk, hks]) hid

private theorem exampleAgreement_pub_ne_zero (a b : HwBytes) :
    exampleAgreement a (exampleAgreement b exampleBasepoint) ≠ List.replicate 32 0#8 := by
  let w₁ := 2 + (9 + DY.X25519.leValue ((clamp b).map BitVec.toNat)) % 2 ^ 200
  have hw₁ := example_result w₁ (by omega) (by omega)
  rw [exampleAgreement_of_not_low b exampleBasepoint exampleBasepoint_not_low,
    uOf_exampleBasepoint, exampleAgreement_of_not_low a (leBytes 32 w₁) hw₁.2, hw₁.1]
  let w₂ := 2 + (w₁ + DY.X25519.leValue ((clamp a).map BitVec.toNat)) % 2 ^ 200
  have hw₂ := (example_result w₂ (by omega) (by omega)).1
  intro h
  rw [h] at hw₂
  have hz : x25519UCoord (List.replicate 32 0#8) = 0 := by decide
  omega

private theorem hndlP_X (a b : List.Vector (BitVec 8) 32) :
    (hndlP.C.X a b).toList = exampleAgreement a.toList b.toList := rfl

private theorem keyPairOf_hndlP_pub_toList (v : List.Vector (BitVec 8) 32) :
    (keyPairOf hndlP.C v).publicKey.bytes.toList = exampleAgreement (clampScalar v).toList exampleBasepoint := rfl

private theorem hndlP_X_keyPairOf_pub (a v : List.Vector (BitVec 8) 32) :
    (hndlP.C.X a (keyPairOf hndlP.C v).publicKey.bytes).toList = exampleAgreement a.toList
        (exampleAgreement (clampScalar v).toList exampleBasepoint) := by
  rw [hndlP_X, keyPairOf_hndlP_pub_toList]

private theorem hndl_x25519_pub_ne_zero (x : List UInt8) (v : List.Vector (BitVec 8) 32) :
    ((modelPrims nvX hndlP).x25519 x (vecU8 (keyPairOf hndlP.C v).publicKey.bytes) !=
      List.replicate 32 0) = true := by
  rw [bne_iff_ne]
  dsimp only [modelPrims, blockLevelPrims]
  rw [u8Vec_vecU8]
  intro h
  have h' : ((hndlP.C.X (clampScalar (u8Vec 32 x))
      (keyPairOf hndlP.C v).publicKey.bytes).toList) = List.replicate 32 0#8 := by
    have h1 := congrArg ofU8 h
    dsimp only [vecU8] at h1
    rw [ofU8_toU8] at h1
    exact h1.trans rfl
  rw [hndlP_X_keyPairOf_pub] at h'
  exact exampleAgreement_pub_ne_zero _ _ h'

section HndlCurveHelpers

set_option maxRecDepth 8192

open VerifiedLibraries.Common (
  edOrderL fpInv recoverXEven leBytesToNat
  EdPoint edZero edBasepoint edOnCurve edAdd edNeg edSub edSmul encodeEd
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.CurveSpecs (montToEdwards)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge (
  montLiftEd montLiftEd_some_onCurve xeddsaVerifyRef_blockLevelPrims_eq
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4SymbolicBridge (
  montLiftEd_eq_some_of_witness
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edOnCurve_edZero edOnCurve_edBasepoint edAdd_edZero edNeg_edZero edSmul_eq_edNatSmul
)

attribute [local irreducible] fpInv recoverXEven montLiftEd montToEdwards edSmul

private def hndlSigZeroEd64 : List UInt8 := (1 : UInt8) :: List.replicate 63 0

private def hndlIdPubEd : EdPoint :=
  ⟨33304128707865079652137154594158750135640529194297972700686322598875833255992,
   9649340769776349618630915417390658987772498722136713669954798667326094136659⟩

private theorem hndl_ite_true {α : Sort _} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

private theorem hndl_secretBytes_1 : secretBytes hndlRecords 1 = hndlFresh 5 32 := by
  unfold secretBytes
  rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq hndlRecords hndlRecords_ne]
  rfl

private theorem hndlBundleB_idPub_closed :
    hndlBundleB.idPub = (keyPairOf hndlP.C (vec32 (hndlFresh 5 32))).publicKey.bytes := by
  dsimp only [hndlBundleB, honestBundle, hndlMeB]
  rw [hndl_secretBytes_1]

private theorem hndlBundleB_idPub_montLiftEd : montLiftEd hndlBundleB.idPub 0#8 = some hndlIdPubEd := by
  rw [hndlBundleB_idPub_closed]
  exact (montLiftEd_eq_some_of_witness (uNat := 11) (inv1my := 6) (P := hndlIdPubEd)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    _ 0#8 (by decide) (by decide)

private theorem hndl_sha512Pad_len_ge_128 (msg : List UInt8) : 128 ≤ (SignalPqxdh.sha512Pad msg).length := by
  unfold SignalPqxdh.sha512Pad SignalPqxdh.encodeBitLen128BE SignalPqxdh.encodeBitLen64BE
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  set rem := (msg.length + 17) % 128
  have hrem_lt : rem < 128 := Nat.mod_lt _ (by decide)
  by_cases h0 : rem == 0
  · have hr0 : rem = 0 := beq_iff_eq.mp h0
    simp only [h0, ↓reduceIte]; omega
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]; omega

private theorem hndl_foldl_const_aux {α β : Type} (f : α → β → α) (z : α) (hf : ∀ s x, f s x = z) :
    ∀ (l : List β), l.foldl f z = z
  | [] => rfl
  | _ :: rest => by simp only [List.foldl_cons, hf]; exact hndl_foldl_const_aux f z hf rest

private theorem hndl_foldl_const {α β : Type} (f : α → β → α) (z : α) (hf : ∀ s x, f s x = z) :
    ∀ (l : List β) (init : α), l ≠ [] → l.foldl f init = z
  | [], _, hne => absurd rfl hne
  | _ :: rest, _, _ => by
    simp only [List.foldl_cons, hf]
    exact hndl_foldl_const_aux f z hf rest

private theorem hndl_sha512_zero (msg : List UInt8) :
    SignalPqxdh.sha512Ref (blockLevelPrims nvX hndlP) msg = List.replicate 64 0 := by
  unfold SignalPqxdh.sha512Ref SignalPqxdh.chunkBlocks
  dsimp only []
  have hdiv : 1 ≤ (SignalPqxdh.sha512Pad msg).length / 128 := Nat.div_pos (hndl_sha512Pad_len_ge_128 msg) (by decide)
  have hne : ((List.range ((SignalPqxdh.sha512Pad msg).length / 128)).map
      (fun i => ((SignalPqxdh.sha512Pad msg).drop (i * 128)).take 128)) ≠ [] := by
    intro heq
    have hl := congrArg List.length heq
    simp at hl
    omega
  have hstep : ∀ s b, SignalPqxdh.sha512Step (blockLevelPrims nvX hndlP) s b = List.replicate 64 0 := by
    intro s b
    unfold SignalPqxdh.sha512Step
    dsimp only [blockLevelPrims, hndlP]
    decide
  rw [hndl_foldl_const _ (List.replicate 64 0) hstep _ _ hne]
  decide

private theorem sigVerify_hndl_sigZero64 (msg : List UInt8) :
    (modelPrims nvX hndlP).sigVerify (vecU8 hndlBundleB.idPub) msg (vecU8 nvSigZero64) = true := by
  have hsig : vecU8 nvSigZero64 = hndlSigZeroEd64 := by decide
  rw [hsig]
  have hmont := hndlBundleB_idPub_montLiftEd
  have hP_on : edOnCurve hndlIdPubEd = true := montLiftEd_some_onCurve hmont
  change SignalPqxdh.xeddsaVerifyRef
    ({ blockLevelPrims nvX hndlP with sha512 := SignalPqxdh.sha512Ref (blockLevelPrims nvX hndlP) })
    (vecU8 hndlBundleB.idPub) msg hndlSigZeroEd64 = true
  rw [xeddsaVerifyRef_blockLevelPrims_eq]
  have hcond : ((vecU8 hndlBundleB.idPub).length == 32 && hndlSigZeroEd64.length == 64 &&
      ((hndlSigZeroEd64.getD 63 0 &&& 0x60) == 0)) = true := by
    rw [vecU8_length]; decide
  rw [hndl_ite_true hcond]
  dsimp only
  have hs0 : ((hndlSigZeroEd64.getD 63 0 &&& 0x80) >>> 7).toBitVec = 0#8 := by decide
  rw [hs0, u8Vec_vecU8, hmont]
  dsimp only
  rw [hndl_sha512_zero]
  have hh0 : leBytesToNat (u8Vec 64 (List.replicate 64 (0 : UInt8))).toList % edOrderL = 0 := by
    decide
  have hsNat0 : leBytesToNat (u8Vec 32
      ((hndlSigZeroEd64.drop 32).take 31 ++ [(hndlSigZeroEd64.drop 32).getD 31 0 &&& 0x7F])).toList %
      edOrderL = 0 := by decide
  rw [hh0, hsNat0, edSmul_eq_edNatSmul (by decide) edOnCurve_edBasepoint, edSmul_eq_edNatSmul (by decide) hP_on]
  change (toU8 (encodeEd (edSub edZero edZero)) == hndlSigZeroEd64.take 32) = true
  have hsub0 : edSub edZero edZero = edZero := by
    change edAdd edZero (edNeg edZero) = edZero
    rw [edNeg_edZero, edAdd_edZero edOnCurve_edZero]
  rw [hsub0]
  decide

end HndlCurveHelpers

set_option maxRecDepth 8192 in
theorem hndl_pqInitModel_ok : ∃ st1, pqInitModel nvX hndlP hndlStA0 hndlBundleB hndlTape = some (some (st1, [])) := by
  have htrust : hndlStA0.trusts ⟨⟨hndlBundleB.idPub⟩⟩ = true :=
    (alicePqParty_trusts_iff (alicePqParty_aliceInitPqParty hndlInterp hndlRecords)
      hndlInterp_cryptoEquationsHold hndlBundleB).mpr hndlBundleB_idPub
  have hsig1 := sigVerify_hndl_sigZero64 (SignalPqxdh.encodeEC (vecU8 hndlBundleB.spkPub))
  have hsig2 := sigVerify_hndl_sigZero64 (SignalPqxdh.encodeKEM (vecU8 (repVec 1568 0#8)))
  have hkem : (modelPrims nvX hndlP).kemEncaps (vecU8 (repVec 1568 0#8)) (vecU8 (initiateKemCoins hndlTape)) =
      some (vecU8 (repVec 32 0#8), vecU8 (repVec 1568 0#8)) := rfl
  have hdh1 := hndl_x25519_pub_ne_zero
    (vecU8 (keyPairOf hndlP.C hndlStA0.me.idPriv).privateKey.bytes) hndlKeysB.spkPriv
  have hdh2 := hndl_x25519_pub_ne_zero (toU8 (hndlTape.toList.take 32)) hndlMeB.idPriv
  have hdh3 := hndl_x25519_pub_ne_zero (toU8 (hndlTape.toList.take 32)) hndlKeysB.spkPriv
  have hkeys : ∃ dk hdr, SignalPqxdh.Model.initiateKeys (modelPrims nvX hndlP)
      (initiateInput hndlP hndlStA0.me hndlBundleB hndlTape) = some (dk, hdr) := by
    dsimp only [initiateInput]
    rw [show hndlBundleB.opk = none from rfl,
      show hndlBundleB.kpkPub = repVec 1568 0#8 from rfl,
      show hndlBundleB.spkSig = nvSigZero64 from rfl,
      show hndlBundleB.kpkSig = nvSigZero64 from rfl]
    dsimp only [Option.map]
    unfold SignalPqxdh.Model.initiateKeys
    simp only [«guard», bind, Bind.bind, Option.bind, pure, Pure.pure, Option.map, ↓reduceIte,
      hsig1, hsig2, hkem, SignalPqxdh.dhOptNonZero]
    dsimp only [hndlBundleB, honestBundle]
    simp only [hdh1, hdh2, hdh3, ↓reduceIte]
    exact ⟨_, _, rfl⟩
  obtain ⟨dk, hdr, hkeys_eq⟩ := hkeys
  unfold pqInitModel initiateState
  rw [htrust]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hkeys_eq]
  dsimp only
  unfold initializeInitiatorSession rootCreateChain createChain
  have hcc : (hndlP.C.X (clampScalar (KeyPair.generate hndlP.C (bytesToKey32
        ((hndlTape.toList.drop 160).take 32))).privateKey.bytes) hndlBundleB.spkPub).toList ≠
      List.replicate 32 0#8 := by
    intro h
    have hspk_eq : hndlBundleB.spkPub = (keyPairOf hndlP.C hndlKeysB.spkPriv).publicKey.bytes := rfl
    rw [hspk_eq, hndlP_X_keyPairOf_pub] at h
    exact exampleAgreement_pub_ne_zero _ _ h
  simp only [bind, Except.bind, pure, Except.pure, hcc, ↓reduceIte]
  exact ⟨_, rfl⟩

@[expose] def hndlCall : CliCall where
  party := hndlRecords.alice
  cmd := .init (peerOf hndlRecords hndlRecords.alice) bundleDir
  bundle := (publicBundleOf hndlBundleB).files bundleDir
  stdin := []
  coins := hndlTape.toList

@[expose] def hndlInputs : Inputs := pqInitInputs hndlP hndlStA0 hndlBundleB hndlTape

theorem hndlCall_runInput : runInput hndlCall = bundleBlob (publicBundleOf hndlBundleB) := by
  unfold runInput hndlCall
  dsimp only
  rw [parseBundleFiles_publicBundleOf]
  rfl

theorem hndlCall_next : ValidCall hndlInterp hndlRecords
      (CliTurn.init (initDirs hndlInterp hndlRecords)) hndlCall := by
  have hEq := hndlInterp_cryptoEquationsHold
  have hwf := hndlRecords_wf
  have henc : encodeDir hndlP hndlStA0 = commonFiles hndlInterp hndlRecords hndlRecords.alice :=
    encodeDir_aliceInitPqParty hndlP_modelAgree hEq hwf
  have hreg_base : RegularFileList (commonFiles hndlInterp hndlRecords hndlRecords.alice) := by
    rw [← henc]
    exact regularFileList_encodeDir hndlP hndlStA0
  have hdirs : (CliTurn.init (initDirs hndlInterp hndlRecords)).dirs hndlRecords.alice =
      filesOf (commonFiles hndlInterp hndlRecords hndlRecords.alice) := by
    simp [CliTurn.init, initDirs]
  have halice_dir : AliceDirState hndlInterp hndlP hndlRecords
      ((CliTurn.init (initDirs hndlInterp hndlRecords)).dirs hndlRecords.alice) hndlStA0 :=
    ⟨alicePqParty_aliceInitPqParty hndlInterp hndlRecords, wfPq_aliceInitPqParty hndlP_modelAgree hEq hwf,
     by rw [hdirs, henc]⟩
  have hno_sess : (CliTurn.init (initDirs hndlInterp hndlRecords)).records hndlRecords hndlRecords.alice =
        none := by
    rw [AliceDirState.records_eq hndlP_modelAgree hEq hwf halice_dir]
    rfl
  have hfb : FilesBounded ((CliTurn.init (initDirs hndlInterp hndlRecords)).dirs hndlCall.party) := by
    dsimp only [hndlCall]
    rw [hdirs]
    intro path b hb
    obtain ⟨f, hf, _, rfl⟩ := mem_of_filesOf_eq_some hreg_base hb
    exact commonFiles_alice_bounded hEq hwf f hf
  have hflat : BundleFilesFlat hndlCall.bundle := bundleFilesFlat_publicBundleOf hndlBundleB
  have hhon_files : HonestBundleFiles hndlInterp hndlRecords hndlCall.bundle := by
    intro b hb
    dsimp only [hndlCall] at hb
    rw [parseBundleFiles_publicBundleOf, Option.some.injEq] at hb
    subst hb
    exact hndlBundleB_honest
  dsimp only [ValidCall, StdinBounded, BobCallAllowed]
  refine ⟨by dsimp only [hndlCall, hndlTape, repVec]; exact List.length_replicate,
    trivial, hfb, (fun h => nomatch h),
    rfl, rfl, rfl, rfl, hno_sess, hflat, hhon_files⟩

theorem hndlInputs_for : InputsFor hndlCall
      ((CliTurn.init (initDirs hndlInterp hndlRecords)).dirs hndlCall.party) hndlInputs := by
  have henc : encodeDir hndlP hndlStA0 = commonFiles hndlInterp hndlRecords hndlRecords.alice :=
    encodeDir_aliceInitPqParty hndlP_modelAgree hndlInterp_cryptoEquationsHold hndlRecords_wf
  have hdirs : (CliTurn.init (initDirs hndlInterp hndlRecords)).dirs hndlCall.party =
      filesOf (encodeDir hndlP hndlStA0) := by
    dsimp only [hndlCall]
    simp only [CliTurn.init, initDirs, ↓reduceIte]
    rw [henc]
  have hreg_all := regularFileList_pqInitInputs hndlP hndlStA0 hndlBundleB hndlTape
  have hreg_dir := regularFileList_encodeDir hndlP hndlStA0
  have hreg_ext : RegularFileList hndlCall.extra :=
    (regularFileList_bundle_files (publicBundleOf hndlBundleB)).append (regularFileList_coins hndlTape.toList)
  refine ⟨?_, rfl, rfl, ?_, fun f hf => ⟨(hreg_all f hf).1, (hreg_all f hf).2.1, ?_⟩⟩
  · dsimp only [hndlInputs, pqInitInputs, CryptoVerification.SignalSession.pqInputs,
      hndlStA0, aliceInitPqParty, hndlCall]
    rw [Symbolic.Swarm.CREF.Cli.peerOf_eq_addrE_other, Symbolic.Swarm.CREF.Cli.partyOf_alice]
  · intro p _
    rw [hdirs]
    dsimp only [hndlInputs]
    rw [pqInitInputs_files_eq]
    exact filesOf_append_of_regular hreg_dir hreg_ext p
  · dsimp only [hndlInputs] at hf
    rw [pqInitInputs_files_eq, henc] at hf
    have ⟨hl, hsz⟩ : (Arm64.hasLeadingSlash f.1 || Arm64.hasDotDot f.1) = false ∧ f.2.length < 2 ^ 31 := by
      rcases List.mem_append.mp hf with hfe | hfx
      · refine ⟨?_, commonFiles_alice_bounded hndlInterp_cryptoEquationsHold hndlRecords_wf f hfe⟩
        have hp : f.1 ∈ (commonFiles hndlInterp hndlRecords hndlRecords.alice).map Prod.fst := List.mem_map_of_mem hfe
        generalize f.1 = p at hp ⊢
        clear f hf hfe
        dsimp only [commonFiles, hndlRecords, List.map] at hp
        revert p hp
        decide
      · rcases List.mem_append.mp hfx with hfb | hfc
        · refine ⟨?_, (bundleFilesFlat_publicBundleOf hndlBundleB f hfb).2⟩
          have hp : f.1 ∈ ((publicBundleOf hndlBundleB).files bundleDir).map Prod.fst := List.mem_map_of_mem hfb
          generalize f.1 = p at hp ⊢
          clear f hf hfx hfb
          cases hopk : hndlBundleB.opk <;>
            simp only [CryptoVerification.SignalSession.PublicBundle.files, publicBundleOf, hopk,
              Option.map, List.map_append, List.map_cons, List.map_nil] at hp <;>
            revert p hp <;> decide
        · simp only [List.mem_singleton] at hfc
          subst hfc
          exact ⟨by decide, by dsimp only; rw [List.Vector.toList_length]; decide⟩
    rw [Bool.or_eq_false_iff] at hl
    exact ⟨hl.1, hl.2, Nat.le_trans (Nat.le_of_lt hsz) (by decide)⟩

@[expose] def hndlSkA : HwBytes := secretBytes hndlRecords 0
@[expose] def hndlPkA : HwBytes := pubBytes hndlInterp hndlSkA

@[expose] def hndlInitEv : RunEvent := runEventOf hndlCall (some (0, []))

@[expose] def hndlEvs : List CliEvent := [.run hndlInitEv, .env .breakDH, .env (.invertDH hndlPkA hndlSkA)]

theorem hndl_cliTraces : CliTraces (PqModelRel hndlInterp hndlP) hndlInterp hndlRecords
      (CliTurn.init (initDirs hndlInterp hndlRecords)) hndlEvs := by
  obtain ⟨st1, hst1⟩ := hndl_pqInitModel_ok
  let files := filesOf (hndlInputs.files ++ encodeDir hndlP st1)
  have hobs : pqxdhExpectedOutcome hndlP hndlInputs
      (pqInitModel nvX hndlP hndlStA0 hndlBundleB hndlTape) = .exited 0 [] files := by
    rw [hst1]; rfl
  have hwf0 := wfPq_aliceInitPqParty hndlP_modelAgree hndlInterp_cryptoEquationsHold hndlRecords_wf
  have hdraft : DY.Libsignal.Composed.Refinement.Cli.SDet.Draft.PqModelRel
      (fun _ => nvX) (fun _ => hndlP) hndlInterp hndlInputs (.exited 0 [] files) :=
    ⟨hndlStA0, hndlInputs, hwf0, InputsEquiv.refl hndlInputs, Or.inl ⟨hndlBundleB, hndlTape, rfl, rfl, hobs.symm⟩⟩
  have hpost : PqModelPost hndlInterp hndlP hndlInputs (.exited 0 [] files) :=
    sdet (fun _ => nvX) (fun _ => hndlP) hndlInterp hndlInputs (.exited 0 [] files) hdraft
  have hrel : PqModelRel hndlInterp hndlP hndlInputs (some (.exited 0 [] files)) := Or.inr ⟨_, rfl, hpost⟩
  have hleaks : LeaksFrom hndlRecords (CliTurn.init (initDirs hndlInterp hndlRecords)) [] := fun _ h => nomatch h
  exact CliTraces.step (leaks := []) hleaks hndlCall_next hndlInputs_for hrel
    (CliTraces.breakInvert trivial (CliTraces.breakInvert trivial (CliTraces.done _)))

theorem hndl_invertsGuarded : InvertsGuarded hndlInterp hndlRecords hndlEvs := by
  intro pre post e heq
  dsimp only [hndlEvs] at heq
  rcases pre with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, pre'⟩⟩⟩
  · simp at heq
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.env.injEq] at heq
    obtain ⟨_, rfl, _⟩ := heq
    trivial
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.env.injEq] at heq
    obtain ⟨rfl, rfl, rfl, _⟩ := heq
    exact ⟨List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), Or.inl (Or.inl rfl), rfl⟩
  · simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨_, _, _, hnil⟩ := heq
    nomatch (List.append_eq_nil_iff.mp hnil.symm).2

theorem hndl_has_invertDH : ∃ pk sk, CliEvent.env (EnvEvent.invertDH pk sk) ∈ hndlEvs :=
  ⟨hndlPkA, hndlSkA, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))⟩

end Symbolic.Proofs.Tests.Model.ExplanationTightness.CliHndlWitness.Witness
