/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec
public import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipRam
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.E2E.ComposedKeyIndHop
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.LibsignalCli.CliPqHandshakeStepCore
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.Entry.CliPqSessionCap
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA
import Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.SpecLemmas.FsFold
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv
import ToMathlib.MeasureTheory.Measure.Bool
import VCVio.EvalDist.ProbabilityNotation

/-!
# Tier 2 Security-Game Advantage Proof for `Synthetic/Bug05` (`verify-mac-skip`)

Proves unconditionally (zero cryptographic hardness assumptions, zero `KyberNoiseGap` /
`MlKem.CorrectWith`) that `verifyMacSkipAdv 1` breaks `cliPqExpWithKeygen` on any runner
satisfying `MutantVerifyMacSkipTotalSpec` with distinguishing/forgery advantage
`≥ 1 - 27/64 - 3/2^250 = 37/64 - 3/2^250 > 1/4 = benchmarkEpsTarget`, and lifts this bound
to any ELF satisfying `MutantVerifyMacSkipSpec elf` and `BenchmarkSampleNttRare`.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory OracleComp OracleSpec

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipGame

open Arm64.Process (ElfImage initFsState)
open BugInjection.Computational (BenchmarkGuaranteeRefuted GameAdvantageRefuted
  benchmarkGuaranteeRefuted_of_gameAdvantageRefuted benchmarkGuaranteeRefuted_refutes_clause1
  benchmarkGuaranteeRefuted_refutes_clause2 gameAdvantageRefuted_of_attack)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipAdv (injectAQ injectLoopFrom
  maxBundleRespBits prin0 prin1 runOneSession sendIdx0 sendIdx1 sendIdx2 spkIdx0
  verifyMacSkipAdv verifyMacSkipRun)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipRam (verifyMacSkipAdv_admissible)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec (MutantVerifyMacSkipSpec
  MutantVerifyMacSkipTotalSpec bhDecodePreKeyMsgE_forgedWhisper bhInjOK_forgedWhisper
  cliKeygenLenOk_forgedWhisper forgedRatchetKey forgedSignalMessage forgedWhisper
  forgedWhisperBody_tryFrom forgedWhisperWinByte)
open Computational.Proofs.GameHop.Advantage (evalDist_bind_mono_prob
  evalDist_bind_mono_prob_of_support)
open Computational.Proofs.GameHop.Rnd (evalDistEq_uniformSample_bind_of_bijective
  evalDistEq_uniformSample_prod)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (isCanonicalX25519_basepoint
  x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (realPow8_of_isCanonicalX25519
  realX25519_canon_base realX25519_ec_coll_bound_ennreal)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (realScalarAdd_len
  realXeddsaSign_correct)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA (evalDistEq_vecU8_32_sampleScalar32
  norm_baseKeysFile)
open Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun (cliPqWithKeygenAdvantage_le_add_badProb
  cliPqxdhExpFlaggedWithKeygen_agree)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSM.Proofs.Correctness (KeyPair_generate_publicKey dh_base_ne_zero
  encT_injective)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey KeyPair PublicKey SessionState
  SignalMessage)
open CryptoGames.MLKEM (toByteVec)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoGames.SM (GameState)
open CryptoGames.XEdDSA (realXeddsaSign realXeddsaSignVec)
open CryptoVerification.E2E (CliKeygenExcusedAbort CliPqxdhWithKeygenAdvantage
  CliPqxdhWithKeygenFlagProb KeygenCliDriverState KeygenCliInst KeygenCliPartyState
  PEParams PreKeyBundleFields RecordExtras UnreachedPqxdhPrimitives allTestedSessionsFresh
  appendInitiateTape bhDrvInitiateIkOk bhWireInnerBytes cliDrvImplKeygenM cliDrvKeygenInitiateM
  cliDrvKeygenKiM cliDrvKeygenStartM cliDrvSMKeygenM cliKeygenAfter cliKeygenAllPaths
  cliKeygenDirInputs cliKeygenIface cliKeygenInitInp cliKeygenInitM cliKeygenInputs
  cliKeygenPartyPaths cliKeygenReadBack cliKeygenReceiveM cliKeygenRecvInp cliKeygenRecvM
  cliKeygenRunPure cliKeygenSchemeM cliKeygenTapeLen cliPqExpWithKeygen
  cliPqxdhExpFlaggedWithKeygen composedExp copyPublicBundle djbKey encodeRecordUnderExtras
  initiateInput initiateState initiateState_of_initiateKeys_eq_some initiateTapeLen keyPairOf
  keygenDirLookup keygenDriverSomeInstanceWon keygenDrvGuard keygenDrvInstClean keygenDrvMirror
  keygenLe32ToBitVec32 keygenLe32ToUInt32 keygenPartyAddress keygenPrivIdentitySk?
  keygenPrivLastResortKyberSk? keygenPrivSignedPreKeySk? keygenPubIdentityKey?
  keygenPubLastResortKyber? keygenPubRegId? keygenPubSignedPreKey? kyberKey modelPrims
  modelPrimsWithKeygen ofU8 partyAddressName pqStep_of_initiateState_eq_some realPow8
  tapeEkASk tapeKemCoins toU8 u8Vec vecU8)
open CryptoVerification.E2E.Abstract (realMathOracles)
open CryptoVerification.LibsignalCli.Benchmark (BenchmarkClause1Assumptions
  BenchmarkClause2Assumptions BenchmarkSampleNttRare CliBinaryBenchmarkClause1
  CliBinaryBenchmarkClause2 benchmarkAdvantage benchmarkEpsTarget benchmarkMaxMsgLen
  benchmarkQep benchmarkSampleNttAbortProb benchmarkSampleNttCap benchmarkSetup)
open CryptoVerification.LibsignalCli.Entry (wfPq_step_r3)
open CryptoVerification.LibsignalProtoCodec (encodeBytesField encodeKey encodeUint32Field
  encodeVarint protoSignalCodec)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure SignedPreKeyRecordStructure
  encodeProto3BytesField encodeProto3Fixed64Field encodeProto3Uint32Field)
open CryptoVerification.SignalSession (CliReachesSampleNttStuckKeygen CliRun DirReadEquiv
  FsReadEquiv Inputs InputsFsValid Outcome OutcomeDirReadEquiv OutcomeOrExcusedAbort PqKyberKey
  PqParty PqSignedKey PqStep PqxdhPartyInSpecDomain addressFile baseKeysFile bundleDir
  cliProcessInputs cliRun coinsFile dirsFold encodeDir encodeDirForNoEmptyBaseKeys encodeKeygenOut
  encodeKeygenOutFor encodePublicDir fileCapBytes filesFold filesOf fsView identityFile
  identityKeyPairFile isBaseKeysPath isPublicPath keygenTapeLen kyberRecordBytes
  lastResortKyberPreKeyFile le32 oneTimeKyberPreKeyFile oneTimePreKeyFile partyAddress
  partyDirs pqInitInputs pqInitModel pqKeygenExpectedOutcome pqKeygenInputs pqKeygenModel
  pqRecvInputs pqxdhExpectedOutcome publicBundleOf publicIdentityKeyFile
  publicLastResortKyberPreKeyFile publicOneTimeKyberPreKeyFile publicOneTimePreKeyFile
  publicRegistrationIdFile publicSignedPreKeyFile realPEParams realPEParamsWithKeygen
  registrationIdFile sessionFile signedPreKeyFile signedRecordBytes stdioPaths textBytes)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (isCanonicalX25519_x25519)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref (isCanonicalX25519
  x25519PubFromSecretRef_toList)
open LibsignalBinary.Proofs.SpecLemmas.SignalSession.KeygenBundleEquiv
  (pqKeygenModel_inSpecDomain)
open MainSecurity (BitCodec)

/-! ## 1. Fixed-`n = 8` Directory, `filesOf`, and `FsReadEquiv` Infrastructure -/

private theorem toString_nat_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have hl := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits,
    String.toList_ofList, String.toList_ofList] at hl
  simpa only [Nat.ofDigitChars_ten_toDigits] using
    congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hl

private theorem toString_digit_str {d : Nat} (hd : d < 10) (c : Char) (s : String)
    (hc : Nat.digitChar d = c) (hs : s.toList = [c]) : toString d = s := by
  apply String.ext
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits_eq_ite (by decide),
    ite_eq_left hd, hc, hs]

private theorem toString_1 : toString (1 : Nat) = "1" :=
  toString_digit_str (by decide) '1' "1" (Nat.digitChar_eq_one.mpr rfl) (by decide)
private theorem toString_2 : toString (2 : Nat) = "2" :=
  toString_digit_str (by decide) '2' "2" (Nat.digitChar_eq_two.mpr rfl) (by decide)
private theorem toString_3 : toString (3 : Nat) = "3" :=
  toString_digit_str (by decide) '3' "3" (Nat.digitChar_eq_three.mpr rfl) (by decide)
private theorem toString_4 : toString (4 : Nat) = "4" :=
  toString_digit_str (by decide) '4' "4" (Nat.digitChar_eq_four.mpr rfl) (by decide)
private theorem toString_5 : toString (5 : Nat) = "5" :=
  toString_digit_str (by decide) '5' "5" (Nat.digitChar_eq_five.mpr rfl) (by decide)
private theorem toString_6 : toString (6 : Nat) = "6" :=
  toString_digit_str (by decide) '6' "6" (Nat.digitChar_eq_six.mpr rfl) (by decide)
private theorem toString_7 : toString (7 : Nat) = "7" :=
  toString_digit_str (by decide) '7' "7" (Nat.digitChar_eq_seven.mpr rfl) (by decide)
private theorem toString_8 : toString (8 : Nat) = "8" :=
  toString_digit_str (by decide) '8' "8" (Nat.digitChar_eq_eight.mpr rfl) (by decide)
private theorem toString_9 : toString (9 : Nat) = "9" :=
  toString_digit_str (by decide) '9' "9" (Nat.digitChar_eq_nine.mpr rfl) (by decide)

private abbrev addrAText : String := "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"
private abbrev addrBText : String := "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"

private theorem partyAddress_A_text : (partyAddress .A).text = addrAText := by
  unfold partyAddress CryptoVerification.SignalSession.Address.text partyAddressName
  rw [toString_1]; rfl

private theorem partyAddress_B_text : (partyAddress .B).text = addrBText := by
  unfold partyAddress CryptoVerification.SignalSession.Address.text partyAddressName
  rw [toString_1]; rfl

private theorem keygenPartyAddress_A_text : (keygenPartyAddress .A).text = addrAText :=
  partyAddress_A_text

private theorem keygenPartyAddress_B_text : (keygenPartyAddress .B).text = addrBText :=
  partyAddress_B_text

private theorem sessionFile_A_eq :
    sessionFile (keygenPartyAddress .A) = "sessions/" ++ addrAText := by
  unfold sessionFile; rw [keygenPartyAddress_A_text]

private theorem sessionFile_B_eq :
    sessionFile (partyAddress .B) = "sessions/" ++ addrBText := by
  unfold sessionFile; rw [partyAddress_B_text]

private theorem signedPreKeyFile_1_eq : signedPreKeyFile 1#32 = "signed-pre-keys/1" := by
  unfold signedPreKeyFile; change "signed-pre-keys/" ++ toString (1 : Nat) = _
  rw [toString_1]; rfl

private theorem lastResortKyberPreKeyFile_1_eq :
    lastResortKyberPreKeyFile 1#32 = "last-resort-kyber-pre-keys/1" := by
  unfold lastResortKyberPreKeyFile
  change "last-resort-kyber-pre-keys/" ++ toString (1 : Nat) = _; rw [toString_1]; rfl

private theorem baseKeysFile_1_eq :
    baseKeysFile 1#32 = "last-resort-kyber-pre-keys/1.base-keys" := by
  unfold baseKeysFile
  change "last-resort-kyber-pre-keys/" ++ toString (1 : Nat) ++ ".base-keys" = _
  rw [toString_1]; rfl

private theorem publicSignedPreKeyFile_1_eq :
    publicSignedPreKeyFile 1#32 = "public/signed-pre-keys/1" := by
  unfold publicSignedPreKeyFile
  change "public/signed-pre-keys/" ++ toString (1 : Nat) = _; rw [toString_1]; rfl

private theorem publicLastResortKyberPreKeyFile_1_eq :
    publicLastResortKyberPreKeyFile 1#32 = "public/last-resort-kyber-pre-keys/1" := by
  unfold publicLastResortKyberPreKeyFile
  change "public/last-resort-kyber-pre-keys/" ++ toString (1 : Nat) = _; rw [toString_1]; rfl

private def otpkPaths8 : List String :=
  ["one-time-pre-keys/1", "one-time-pre-keys/2", "one-time-pre-keys/3", "one-time-pre-keys/4",
   "one-time-pre-keys/5", "one-time-pre-keys/6", "one-time-pre-keys/7", "one-time-pre-keys/8"]

private def otKyberPaths8 : List String :=
  ["one-time-kyber-pre-keys/2", "one-time-kyber-pre-keys/3", "one-time-kyber-pre-keys/4",
   "one-time-kyber-pre-keys/5", "one-time-kyber-pre-keys/6", "one-time-kyber-pre-keys/7",
   "one-time-kyber-pre-keys/8", "one-time-kyber-pre-keys/9"]

private def pubOtpkPaths8 : List String :=
  ["public/one-time-pre-keys/1", "public/one-time-pre-keys/2", "public/one-time-pre-keys/3",
   "public/one-time-pre-keys/4", "public/one-time-pre-keys/5", "public/one-time-pre-keys/6",
   "public/one-time-pre-keys/7", "public/one-time-pre-keys/8"]

private def pubOtKyberPaths8 : List String :=
  ["public/one-time-kyber-pre-keys/2", "public/one-time-kyber-pre-keys/3",
   "public/one-time-kyber-pre-keys/4", "public/one-time-kyber-pre-keys/5",
   "public/one-time-kyber-pre-keys/6", "public/one-time-kyber-pre-keys/7",
   "public/one-time-kyber-pre-keys/8", "public/one-time-kyber-pre-keys/9"]

private theorem otpkPaths8_eq :
    (List.range 8).map (fun k => oneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) = otpkPaths8 := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr]; simp only [List.map_cons, List.map_nil, oneTimePreKeyFile, BitVec.toNat_ofNat]
  change ["one-time-pre-keys/" ++ toString (1 : Nat), "one-time-pre-keys/" ++ toString (2 : Nat),
    "one-time-pre-keys/" ++ toString (3 : Nat), "one-time-pre-keys/" ++ toString (4 : Nat),
    "one-time-pre-keys/" ++ toString (5 : Nat), "one-time-pre-keys/" ++ toString (6 : Nat),
    "one-time-pre-keys/" ++ toString (7 : Nat), "one-time-pre-keys/" ++ toString (8 : Nat)] = _
  rw [toString_1, toString_2, toString_3, toString_4, toString_5, toString_6, toString_7,
    toString_8]; rfl

private theorem otKyberPaths8_eq :
    (List.range 8).map (fun k => oneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) =
      otKyberPaths8 := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr]; simp only [List.map_cons, List.map_nil, oneTimeKyberPreKeyFile, BitVec.toNat_ofNat]
  change ["one-time-kyber-pre-keys/" ++ toString (2 : Nat),
    "one-time-kyber-pre-keys/" ++ toString (3 : Nat),
    "one-time-kyber-pre-keys/" ++ toString (4 : Nat),
    "one-time-kyber-pre-keys/" ++ toString (5 : Nat),
    "one-time-kyber-pre-keys/" ++ toString (6 : Nat),
    "one-time-kyber-pre-keys/" ++ toString (7 : Nat),
    "one-time-kyber-pre-keys/" ++ toString (8 : Nat),
    "one-time-kyber-pre-keys/" ++ toString (9 : Nat)] = _
  rw [toString_2, toString_3, toString_4, toString_5, toString_6, toString_7, toString_8,
    toString_9]; rfl

private theorem pubOtpkPaths8_eq :
    (List.range 8).map (fun k => publicOneTimePreKeyFile (BitVec.ofNat 32 (k + 1))) =
      pubOtpkPaths8 := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr]; simp only [List.map_cons, List.map_nil, publicOneTimePreKeyFile, BitVec.toNat_ofNat]
  change ["public/one-time-pre-keys/" ++ toString (1 : Nat),
    "public/one-time-pre-keys/" ++ toString (2 : Nat),
    "public/one-time-pre-keys/" ++ toString (3 : Nat),
    "public/one-time-pre-keys/" ++ toString (4 : Nat),
    "public/one-time-pre-keys/" ++ toString (5 : Nat),
    "public/one-time-pre-keys/" ++ toString (6 : Nat),
    "public/one-time-pre-keys/" ++ toString (7 : Nat),
    "public/one-time-pre-keys/" ++ toString (8 : Nat)] = _
  rw [toString_1, toString_2, toString_3, toString_4, toString_5, toString_6, toString_7,
    toString_8]; rfl

private theorem pubOtKyberPaths8_eq :
    (List.range 8).map (fun k => publicOneTimeKyberPreKeyFile (BitVec.ofNat 32 (k + 2))) =
      pubOtKyberPaths8 := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr]
  simp only [List.map_cons, List.map_nil, publicOneTimeKyberPreKeyFile, BitVec.toNat_ofNat]
  change ["public/one-time-kyber-pre-keys/" ++ toString (2 : Nat),
    "public/one-time-kyber-pre-keys/" ++ toString (3 : Nat),
    "public/one-time-kyber-pre-keys/" ++ toString (4 : Nat),
    "public/one-time-kyber-pre-keys/" ++ toString (5 : Nat),
    "public/one-time-kyber-pre-keys/" ++ toString (6 : Nat),
    "public/one-time-kyber-pre-keys/" ++ toString (7 : Nat),
    "public/one-time-kyber-pre-keys/" ++ toString (8 : Nat),
    "public/one-time-kyber-pre-keys/" ++ toString (9 : Nat)] = _
  rw [toString_2, toString_3, toString_4, toString_5, toString_6, toString_7, toString_8,
    toString_9]; rfl

private def allPaths8Lit : List String :=
  [addressFile, identityKeyPairFile, registrationIdFile,
   "signed-pre-keys/1", "last-resort-kyber-pre-keys/1",
   "last-resort-kyber-pre-keys/1.base-keys"] ++
  otpkPaths8 ++ otKyberPaths8 ++
  [publicIdentityKeyFile, publicRegistrationIdFile,
   "public/signed-pre-keys/1", "public/last-resort-kyber-pre-keys/1"] ++
  pubOtpkPaths8 ++ pubOtKyberPaths8

private def partyPathsA8Lit : List String :=
  [identityFile (partyAddressName .B), "sessions/" ++ addrBText] ++ allPaths8Lit

private theorem cliKeygenAllPaths_8_eq : cliKeygenAllPaths 8 = allPaths8Lit := by
  unfold cliKeygenAllPaths allPaths8Lit
  rw [signedPreKeyFile_1_eq, lastResortKyberPreKeyFile_1_eq, baseKeysFile_1_eq,
    otpkPaths8_eq, otKyberPaths8_eq, publicSignedPreKeyFile_1_eq,
    publicLastResortKyberPreKeyFile_1_eq, pubOtpkPaths8_eq, pubOtKyberPaths8_eq]

private theorem cliKeygenPartyPaths_A_8_eq : cliKeygenPartyPaths .A 8 = partyPathsA8Lit := by
  unfold cliKeygenPartyPaths partyPathsA8Lit
  change [identityFile (partyAddressName .B), sessionFile (partyAddress .B)] ++
    cliKeygenAllPaths 8 = _
  rw [sessionFile_B_eq, cliKeygenAllPaths_8_eq]

/-- Concrete finite universe of all relative file paths used for `n = 8` (pure literals). -/
private def validPaths8 : List String :=
  partyPathsA8Lit ++
  [identityFile (partyAddressName .A), "sessions/" ++ addrAText,
   bundleDir ++ "/identity-key", bundleDir ++ "/registration-id",
   bundleDir ++ "/signed-pre-key", bundleDir ++ "/kyber-pre-key",
   coinsFile]

private def validNormPaths8 : List Arm64.FsPath :=
  validPaths8.map Arm64.normalizePath

private theorem initFsState_files_entries (dirs : List String)
    (files : List (String × List (BitVec 8))) :
    (initFsState { dirs := dirs, files := files }).entries =
      (filesFold files (dirsFold dirs {})).entries := rfl

private theorem setFile_entries_eq (fs : Arm64.FsState) (p : String) (v : Option Arm64.FsEntry) :
    (fs.setFile p v).entries (Arm64.normalizePath p) = v := by
  simp [Arm64.FsState.setFile, Arm64.FsState.setEntry]

private theorem setFile_entries_ne (fs : Arm64.FsState) {p : String} {q : Arm64.FsPath}
    (v : Option Arm64.FsEntry) (hne : q ≠ Arm64.normalizePath p) :
    (fs.setFile p v).entries q = fs.entries q := by
  simp [Arm64.FsState.setFile, Arm64.FsState.setEntry, hne]

private theorem foldl_setEntry_entries_ne (prefs : List Arm64.FsPath)
    (v : Option Arm64.FsEntry) (np : Arm64.FsPath) (fs : Arm64.FsState) (hnot : np ∉ prefs) :
    (prefs.foldl (fun acc pref => acc.setEntry pref v) fs).entries np = fs.entries np := by
  induction prefs generalizing fs with
  | nil => rfl
  | cons hd tl ih =>
      have hne : np ≠ hd := fun h => hnot (by simp [h])
      have htl : np ∉ tl := fun h => hnot (List.mem_cons_of_mem hd h)
      rw [List.foldl_cons, ih _ htl]
      simp [Arm64.FsState.setEntry, hne]

private def validNormPaths8Lit : List Arm64.FsPath :=
  [["identities", partyAddressName .B], ["sessions", addrBText],
   ["address"], ["identity-key-pair"], ["registration-id"],
   ["signed-pre-keys", "1"], ["last-resort-kyber-pre-keys", "1"],
   ["last-resort-kyber-pre-keys", "1.base-keys"],
   ["one-time-pre-keys", "1"], ["one-time-pre-keys", "2"], ["one-time-pre-keys", "3"],
   ["one-time-pre-keys", "4"], ["one-time-pre-keys", "5"], ["one-time-pre-keys", "6"],
   ["one-time-pre-keys", "7"], ["one-time-pre-keys", "8"],
   ["one-time-kyber-pre-keys", "2"], ["one-time-kyber-pre-keys", "3"],
   ["one-time-kyber-pre-keys", "4"], ["one-time-kyber-pre-keys", "5"],
   ["one-time-kyber-pre-keys", "6"], ["one-time-kyber-pre-keys", "7"],
   ["one-time-kyber-pre-keys", "8"], ["one-time-kyber-pre-keys", "9"],
   ["public", "identity-key"], ["public", "registration-id"],
   ["public", "signed-pre-keys", "1"], ["public", "last-resort-kyber-pre-keys", "1"],
   ["public", "one-time-pre-keys", "1"], ["public", "one-time-pre-keys", "2"],
   ["public", "one-time-pre-keys", "3"], ["public", "one-time-pre-keys", "4"],
   ["public", "one-time-pre-keys", "5"], ["public", "one-time-pre-keys", "6"],
   ["public", "one-time-pre-keys", "7"], ["public", "one-time-pre-keys", "8"],
   ["public", "one-time-kyber-pre-keys", "2"], ["public", "one-time-kyber-pre-keys", "3"],
   ["public", "one-time-kyber-pre-keys", "4"], ["public", "one-time-kyber-pre-keys", "5"],
   ["public", "one-time-kyber-pre-keys", "6"], ["public", "one-time-kyber-pre-keys", "7"],
   ["public", "one-time-kyber-pre-keys", "8"], ["public", "one-time-kyber-pre-keys", "9"],
   ["identities", partyAddressName .A], ["sessions", addrAText],
   ["bundle", "identity-key"], ["bundle", "registration-id"],
   ["bundle", "signed-pre-key"], ["bundle", "kyber-pre-key"],
   ["coins"]]

private theorem validNormPaths8_eq : validNormPaths8 = validNormPaths8Lit := by
  decide

private theorem validNormPaths8_nodup : validNormPaths8.Nodup := by
  rw [validNormPaths8_eq]; decide

private theorem validPaths8_basic_props :
    validPaths8.all (fun p => !Arm64.hasLeadingSlash p && !Arm64.hasDotDot p) = true := by
  decide

private theorem validNormPaths8_not_empty_not_stdio :
    validNormPaths8Lit.all (fun np =>
      !np.isEmpty && !(stdioPaths.map Arm64.normalizePath).contains np) = true := by
  decide

private theorem validNormPaths8_no_anc :
    validNormPaths8Lit.all (fun np =>
      validNormPaths8Lit.all (fun nq =>
        !(Arm64.FsPath.nonEmptyPrefixes nq).dropLast.contains np)) = true := by
  decide

private theorem validPaths8_anc_in_bundleDirs :
    validNormPaths8Lit.all (fun np =>
      (Arm64.FsPath.nonEmptyPrefixes np).dropLast.all (fun anc =>
        ((partyDirs ++ [bundleDir]).map Arm64.normalizePath).contains anc)) = true := by
  decide

private theorem validPaths8_noBundle_anc_in_partyDirs :
    validNormPaths8Lit.all (fun np =>
      np.head? == some "bundle" ||
      (Arm64.FsPath.nonEmptyPrefixes np).dropLast.all (fun anc =>
        (partyDirs.map Arm64.normalizePath).contains anc)) = true := by
  decide

private def isSomeDir : Option Arm64.FsEntry → Bool
  | some .dir => true
  | _ => false

private theorem isSomeDir_eq_true {e : Option Arm64.FsEntry} (h : isSomeDir e = true) :
    e = some .dir := by
  cases e with
  | none => cases h
  | some x => cases x with
      | dir => rfl
      | file _ => cases h

private theorem dirsFold_partyDirs_has_all_dirs :
    (partyDirs.map Arm64.normalizePath).all (fun anc =>
      isSomeDir ((dirsFold partyDirs {}).entries anc)) = true ∧
    ((partyDirs ++ [bundleDir]).map Arm64.normalizePath).all (fun anc =>
      isSomeDir ((dirsFold (partyDirs ++ [bundleDir]) {}).entries anc)) = true := by
  decide

private def dirAllPrefixes (ds : List String) : List Arm64.FsPath :=
  ds.flatMap fun d => (Arm64.normalizePath d).nonEmptyPrefixes

private theorem dirsFold_entries_none (ds : List String) {np : Arm64.FsPath}
    (hne : np.isEmpty = false) (hnot : np ∉ dirAllPrefixes ds) :
    (dirsFold ds {}).entries np = none := by
  have hgo : ∀ (l : List String) (fs : Arm64.FsState),
      np ∉ dirAllPrefixes l → fs.entries np = none →
      (dirsFold l fs).entries np = none := by
    intro l
    induction l with
    | nil => intro fs _ hfs; exact hfs
    | cons d tl ih =>
        intro fs hnot' hfs
        unfold dirsFold at ih ⊢
        rw [List.foldl_cons]
        refine ih _ (fun hm => hnot' (by
          unfold dirAllPrefixes at hm ⊢; rw [List.flatMap_cons, List.mem_append]; exact Or.inr hm)) ?_
        rw [foldl_setEntry_entries_ne _ _ np fs (fun hm => hnot' (by
          unfold dirAllPrefixes; rw [List.flatMap_cons, List.mem_append]; exact Or.inl hm))]
        exact hfs
  exact hgo ds {} hnot (by
    change (if np.isEmpty then some Arm64.FsEntry.dir else none) = none
    simp [hne])

private theorem validNormPaths8_disj_bundleDirPrefs :
    validNormPaths8Lit.all (fun np =>
      !(dirAllPrefixes (partyDirs ++ [bundleDir])).contains np) = true := by
  decide

private theorem validPaths8_norm_mem_lit {p : String} (hp : p ∈ validPaths8) :
    Arm64.normalizePath p ∈ validNormPaths8Lit := by
  rw [← validNormPaths8_eq]; exact List.mem_map.mpr ⟨p, hp, rfl⟩

private theorem validPaths8_norm_inj {p q : String}
    (hp : p ∈ validPaths8) (hq : q ∈ validPaths8)
    (h : Arm64.normalizePath p = Arm64.normalizePath q) : p = q := by
  have hnd := validNormPaths8_nodup
  unfold validNormPaths8 at hnd
  have hinj : ∀ l : List String, (l.map Arm64.normalizePath).Nodup →
      ∀ a ∈ l, ∀ b ∈ l, Arm64.normalizePath a = Arm64.normalizePath b → a = b := by
    intro l
    induction l with
    | nil => intro _ _ ha; cases ha
    | cons hd tl ih =>
        intro hnd' a ha b hb hab
        rw [List.map_cons, List.nodup_cons] at hnd'
        rcases List.mem_cons.mp ha with rfl | ha' <;>
          rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact False.elim (hnd'.1 (List.mem_map.mpr ⟨b, hb', hab.symm⟩))
        · exact False.elim (hnd'.1 (List.mem_map.mpr ⟨a, ha', hab⟩))
        · exact ih hnd'.2 a ha' b hb' hab
  exact hinj validPaths8 hnd p hp q hq h

private theorem validPaths8_not_empty {p : String} (hp : p ∈ validPaths8) :
    (Arm64.normalizePath p).isEmpty = false := by
  have h := List.all_eq_true.mp validNormPaths8_not_empty_not_stdio _ (validPaths8_norm_mem_lit hp)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1

private theorem validPaths8_not_stdio {p : String} (hp : p ∈ validPaths8) :
    Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath := by
  have h := List.all_eq_true.mp validNormPaths8_not_empty_not_stdio _ (validPaths8_norm_mem_lit hp)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  exact h.2

private theorem validPaths8_no_slash_dotdot {p : String} (hp : p ∈ validPaths8) :
    Arm64.hasLeadingSlash p = false ∧ Arm64.hasDotDot p = false := by
  have h := List.all_eq_true.mp validPaths8_basic_props p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

private theorem validPaths8_not_anc {p q : String}
    (hp : p ∈ validPaths8) (hq : q ∈ validPaths8) :
    Arm64.normalizePath p ∉
      (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath q)).dropLast := by
  have h1 := List.all_eq_true.mp validNormPaths8_no_anc _ (validPaths8_norm_mem_lit hp)
  have h2 := List.all_eq_true.mp h1 _ (validPaths8_norm_mem_lit hq)
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h2
  exact h2

private theorem dirsFold_empty_entries_valid8 {ds : List String}
    (hds : ds = [] ∨ ds = partyDirs ∨ ds = partyDirs ++ [bundleDir])
    {p : String} (hp : p ∈ validPaths8) :
    (dirsFold ds {}).entries (Arm64.normalizePath p) = none := by
  have hnot_all : Arm64.normalizePath p ∉ dirAllPrefixes (partyDirs ++ [bundleDir]) := by
    have h := List.all_eq_true.mp validNormPaths8_disj_bundleDirPrefs _ (validPaths8_norm_mem_lit hp)
    simpa [List.contains_eq_mem] using h
  refine dirsFold_entries_none ds (validPaths8_not_empty hp) ?_
  rcases hds with rfl | rfl | rfl
  · simp [dirAllPrefixes]
  · intro hm; apply hnot_all; unfold dirAllPrefixes at hm ⊢; rw [List.flatMap_append]
    exact List.mem_append_left _ hm
  · exact hnot_all

private theorem filesFold_valid8_at_valid
    (fs0 : Arm64.FsState) (files : List (String × List (BitVec 8)))
    (hfiles : ∀ f ∈ files, f.1 ∈ validPaths8)
    {p : String} (hp : p ∈ validPaths8) :
    (filesFold files fs0).entries (Arm64.normalizePath p) =
      match files.reverse.find? (fun e => e.1 == p) with
      | some e => some (.file e.2)
      | none => fs0.entries (Arm64.normalizePath p) := by
  induction files generalizing fs0 with
  | nil => simp [filesFold]
  | cons hd tl ih =>
      rcases hd with ⟨hp0, bs0⟩
      have hhd : hp0 ∈ validPaths8 := hfiles (hp0, bs0) List.mem_cons_self
      have htl : ∀ f ∈ tl, f.1 ∈ validPaths8 := fun f hf => hfiles f (List.mem_cons_of_mem _ hf)
      unfold filesFold at ih ⊢
      rw [List.foldl_cons, ih _ htl, List.reverse_cons, List.find?_append]
      cases hfind : tl.reverse.find? (fun e => e.1 == p) with
      | some e => rfl
      | none =>
          simp only [List.find?_cons, List.find?_nil]
          by_cases heq : hp0 = p
          · subst heq
            simp only [beq_self_eq_true, Option.none_or]
            exact setFile_entries_eq _ hp0 (some (.file bs0))
          · have hne_beq : (hp0 == p) = false := beq_eq_false_iff_ne.mpr heq
            have hne_norm : Arm64.normalizePath p ≠ Arm64.normalizePath hp0 := fun h =>
              heq (validPaths8_norm_inj hhd hp h.symm)
            simp only [hne_beq, Option.none_or]
            rw [setFile_entries_ne _ _ hne_norm]
            exact foldl_setEntry_entries_ne _ (some .dir) (Arm64.normalizePath p) fs0
              (validPaths8_not_anc hp hhd)

private theorem filesOf_valid8_at_valid {files : List (String × List (BitVec 8))}
    (hfiles : ∀ f ∈ files, f.1 ∈ validPaths8) {p : String} (hp : p ∈ validPaths8) :
    filesOf files p = (files.reverse.find? (fun e => e.1 == p)).map Prod.snd := by
  unfold filesOf fsView
  simp only [validPaths8_not_stdio hp, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry,
    validPaths8_not_empty hp, Bool.false_eq_true]
  change (match (filesFold files (dirsFold [] {})).entries (Arm64.normalizePath p) with
    | some (.file bs) => some bs | _ => none) = _
  rw [filesFold_valid8_at_valid _ files hfiles hp, dirsFold_empty_entries_valid8 (Or.inl rfl) hp]
  cases files.reverse.find? (fun e => e.1 == p) <;> rfl

private theorem filesOf_valid8_mem_of_nodup {files : List (String × List (BitVec 8))}
    (hfiles : ∀ f ∈ files, f.1 ∈ validPaths8)
    (hnd : (files.map Prod.fst).Nodup)
    {p : String} {bs : List (BitVec 8)} (hmem : (p, bs) ∈ files) :
    filesOf files p = some bs := by
  rw [filesOf_valid8_at_valid hfiles (hfiles (p, bs) hmem)]
  have hrev_nd : (files.reverse.map Prod.fst).Nodup := by
    simpa [List.map_reverse] using List.nodup_reverse.mpr hnd
  have hrev_mem : (p, bs) ∈ files.reverse := List.mem_reverse.mpr hmem
  generalize files.reverse = l at hrev_nd hrev_mem
  induction l with
  | nil => cases hrev_mem
  | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hrev_nd
      rcases List.mem_cons.mp hrev_mem with rfl | htl
      · simp
      · have hne : (hd.1 == p) = false := beq_eq_false_iff_ne.mpr fun h =>
          hrev_nd.1 (List.mem_map.mpr ⟨(p, bs), htl, h.symm⟩)
        simp only [List.find?_cons, hne]
        exact ih hrev_nd.2 htl

private theorem filesOf_valid8_none_of_not_mem {files : List (String × List (BitVec 8))}
    (hfiles : ∀ f ∈ files, f.1 ∈ validPaths8)
    {p : String} (hp : p ∈ validPaths8) (hnot : p ∉ files.map Prod.fst) :
    filesOf files p = none := by
  rw [filesOf_valid8_at_valid hfiles hp]
  have hnone : files.reverse.find? (fun e => e.1 == p) = none := by
    rw [List.find?_eq_none]
    intro e he hbeq
    have hpe : e.1 = p := beq_iff_eq.mp hbeq
    exact hnot (List.mem_map.mpr ⟨e, List.mem_reverse.mp he, hpe⟩)
  rw [hnone]; rfl

private theorem filesOf_valid8_not_mem_validNorm {files : List (String × List (BitVec 8))}
    (hfiles : ∀ f ∈ files, f.1 ∈ validPaths8) {p : String}
    (hnot : Arm64.normalizePath p ∉ validNormPaths8) :
    filesOf files p = none := by
  unfold filesOf fsView
  by_cases hst : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath
  · simp [hst]
  · simp only [hst, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry]
    by_cases hemp : (Arm64.normalizePath p).isEmpty = true
    · simp [hemp]
    · simp only [hemp]
      change (match (filesFold files (dirsFold [] {})).entries (Arm64.normalizePath p) with
        | some (.file bs) => some bs | _ => none) = none
      have hnot_file : ∀ (l : List (String × List (BitVec 8))) (fs : Arm64.FsState),
          (∀ f ∈ l, f.1 ∈ validPaths8) →
          (∀ bs, fs.entries (Arm64.normalizePath p) ≠ some (.file bs)) →
          ∀ bs, (filesFold l fs).entries (Arm64.normalizePath p) ≠ some (.file bs) := by
        intro l
        induction l with
        | nil => intro fs _ hfs; exact hfs
        | cons hd tl ih =>
            rcases hd with ⟨hp0, bs0⟩
            intro fs hl hfs
            unfold filesFold at ih ⊢
            rw [List.foldl_cons]
            refine ih _ (fun f hf => hl f (List.mem_cons_of_mem _ hf)) fun bs hEq => ?_
            have hhd := hl (hp0, bs0) List.mem_cons_self
            have hne : Arm64.normalizePath p ≠ Arm64.normalizePath hp0 := fun h =>
              hnot (List.mem_map.mpr ⟨hp0, hhd, h.symm⟩)
            rw [setFile_entries_ne _ _ hne] at hEq
            have hfold : ∀ (prefs : List Arm64.FsPath) (a : Arm64.FsState),
                (∀ bs', a.entries (Arm64.normalizePath p) ≠ some (.file bs')) →
                (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).entries
                  (Arm64.normalizePath p) ≠ some (.file bs) := by
              intro prefs
              induction prefs with
              | nil => intro a ha; exact ha bs
              | cons pr prs ihp =>
                  intro a ha
                  rw [List.foldl_cons]
                  refine ihp _ fun bs' h' => ?_
                  simp only [Arm64.FsState.setEntry] at h'
                  split_ifs at h'
                  · cases h'
                  · exact ha bs' h'
            exact hfold _ fs hfs hEq
      have hnf := hnot_file files (dirsFold [] {}) hfiles (fun _ h => by
        change (if (Arm64.normalizePath p).isEmpty then some Arm64.FsEntry.dir else none) = _ at h
        simp [hemp] at h)
      cases hent : (filesFold files (dirsFold [] {})).entries (Arm64.normalizePath p) with
      | none => rfl
      | some e =>
          cases e with
          | dir => rfl
          | file bs => exact False.elim (hnf bs hent)

private theorem keygenDirLookup_readBack_of_nodup {paths : List String} (hnd : paths.Nodup)
    (fs : String → Option (List (BitVec 8))) {p : String} (hp : p ∈ paths) :
    keygenDirLookup (cliKeygenReadBack paths fs) p = fs p := by
  unfold keygenDirLookup cliKeygenReadBack
  rw [← List.filterMap_reverse]
  have hrev_nd : paths.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hrev_mem : p ∈ paths.reverse := List.mem_reverse.mpr hp
  generalize paths.reverse = l at hrev_nd hrev_mem
  induction l with
  | nil => cases hrev_mem
  | cons hd tl ih =>
      rw [List.nodup_cons] at hrev_nd
      rcases List.mem_cons.mp hrev_mem with rfl | htl
      · cases hfp : fs p with
        | none =>
            simp only [List.filterMap_cons, hfp, Option.map_none]
            have hnone : (tl.filterMap fun q => (fs q).map fun bs => (q, bs)).find?
                (fun e => e.1 == p) = none := by
              rw [List.find?_eq_none]
              intro e he hbeq
              rw [List.mem_filterMap] at he
              rcases he with ⟨q, hq, hmap⟩
              cases hfq : fs q with
              | none => simp [hfq] at hmap
              | some bs =>
                  simp only [hfq, Option.map_some, Option.some.injEq] at hmap
                  subst hmap
                  exact hrev_nd.1 ((beq_iff_eq.mp hbeq) ▸ hq)
            rw [hnone]; rfl
        | some bs =>
            simp only [List.filterMap_cons, hfp, Option.map_some, List.find?_cons,
              beq_self_eq_true]
      · have hne : hd ≠ p := fun h => hrev_nd.1 (h ▸ htl)
        cases hfh : fs hd with
        | none =>
            simp only [List.filterMap_cons, hfh, Option.map_none]
            exact ih hrev_nd.2 htl
        | some bs =>
            simp only [List.filterMap_cons, hfh, Option.map_some, List.find?_cons,
              beq_eq_false_iff_ne.mpr hne]
            exact ih hrev_nd.2 htl

private theorem filesOf_readBack_valid8 {paths : List String}
    (hsub : ∀ q ∈ paths, q ∈ validPaths8) (hnd : paths.Nodup)
    (fs : String → Option (List (BitVec 8))) {p : String} (hp : p ∈ paths) :
    filesOf (cliKeygenReadBack paths fs) p = fs p := by
  have hrb_valid : ∀ f ∈ cliKeygenReadBack paths fs, f.1 ∈ validPaths8 := by
    intro f hf
    rw [cliKeygenReadBack, List.mem_filterMap] at hf
    rcases hf with ⟨q, hq, hmap⟩
    cases hfq : fs q with
    | none => simp [hfq] at hmap
    | some bs =>
        simp only [hfq, Option.map_some, Option.some.injEq] at hmap
        subst hmap; exact hsub q hq
  rw [filesOf_valid8_at_valid hrb_valid (hsub p hp)]
  exact keygenDirLookup_readBack_of_nodup hnd fs hp

private theorem filesOf_readBack_valid8_not_mem {paths : List String}
    (hsub : ∀ q ∈ paths, q ∈ validPaths8)
    (fs : String → Option (List (BitVec 8))) {p : String}
    (hp : p ∈ validPaths8) (hnot : p ∉ paths) :
    filesOf (cliKeygenReadBack paths fs) p = none := by
  have hrb_valid : ∀ f ∈ cliKeygenReadBack paths fs, f.1 ∈ validPaths8 := by
    intro f hf
    rw [cliKeygenReadBack, List.mem_filterMap] at hf
    rcases hf with ⟨q, hq, hmap⟩
    cases hfq : fs q with
    | none => simp [hfq] at hmap
    | some bs =>
        simp only [hfq, Option.map_some, Option.some.injEq] at hmap
        subst hmap; exact hsub q hq
  refine filesOf_valid8_none_of_not_mem hrb_valid hp ?_
  intro hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨f, hf, hfp⟩
  rw [cliKeygenReadBack, List.mem_filterMap] at hf
  rcases hf with ⟨q, hq, hmap⟩
  cases hfq : fs q with
  | none => simp [hfq] at hmap
  | some bs =>
      simp only [hfq, Option.map_some, Option.some.injEq] at hmap
      subst hmap; exact hnot (hfp ▸ hq)

private theorem initFsState_valid8_files_at_valid {ds : List String}
    (hds : ds = partyDirs ∨ ds = partyDirs ++ [bundleDir])
    {files : List (String × List (BitVec 8))}
    (hfiles : ∀ f ∈ files, f.1 ∈ validPaths8)
    {p : String} (hp : p ∈ validPaths8) :
    (initFsState { dirs := ds, files := files }).files p =
      (filesOf files p).map Arm64.FsEntry.file := by
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry, validPaths8_not_empty hp,
    Bool.false_eq_true, ↓reduceIte]
  rw [initFsState_files_entries ds files, filesFold_valid8_at_valid _ files hfiles hp,
    dirsFold_empty_entries_valid8 (Or.inr hds) hp, filesOf_valid8_at_valid hfiles hp]
  cases files.reverse.find? (fun e => e.1 == p) <;> rfl

private theorem validPaths8_no_dir_collision :
    validNormPaths8Lit.all (fun np =>
      !((partyDirs ++ [bundleDir]).map Arm64.normalizePath).contains np) = true := by
  decide

private theorem initFsState_valid8_files_outside {ds : List String}
    (hds : ds = partyDirs ∨ ds = partyDirs ++ [bundleDir])
    {files : List (String × List (BitVec 8))}
    (hfiles : ∀ f ∈ files, f.1 ∈ validPaths8)
    (hanc : ∀ f ∈ files,
      ∀ anc ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        anc ∈ ds.map Arm64.normalizePath)
    {p : String} (hnot : Arm64.normalizePath p ∉ validNormPaths8) :
    (initFsState { dirs := ds, files := files }).files p =
      (initFsState { dirs := ds, files := [] }).files p := by
  simp only [Arm64.FsState.files, Arm64.FsState.getEntry]
  by_cases hemp : (Arm64.normalizePath p).isEmpty = true
  · simp [hemp]
  · simp only [hemp]
    rw [initFsState_files_entries ds files, initFsState_files_entries ds []]
    have hdir_in_init : ∀ anc ∈ ds.map Arm64.normalizePath,
        (dirsFold ds {}).entries anc = some .dir := by
      intro anc ha
      rcases hds with rfl | rfl
      · exact isSomeDir_eq_true (List.all_eq_true.mp dirsFold_partyDirs_has_all_dirs.1 anc ha)
      · exact isSomeDir_eq_true (List.all_eq_true.mp dirsFold_partyDirs_has_all_dirs.2 anc ha)
    have hpres : ∀ (l : List (String × List (BitVec 8))) (fs : Arm64.FsState),
        (∀ f ∈ l, f.1 ∈ validPaths8) →
        (∀ f ∈ l, ∀ anc ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
          anc ∈ ds.map Arm64.normalizePath) →
        (∀ anc ∈ ds.map Arm64.normalizePath, fs.entries anc = some .dir) →
        (filesFold l fs).entries (Arm64.normalizePath p) =
          fs.entries (Arm64.normalizePath p) := by
      intro l
      induction l with
      | nil => intro fs _ _ _; rfl
      | cons hd tl ih =>
          rcases hd with ⟨hp0, bs0⟩
          intro fs hl ha hfs_dir
          have hhd := hl (hp0, bs0) List.mem_cons_self
          have hne_hd : Arm64.normalizePath p ≠ Arm64.normalizePath hp0 := fun h =>
            hnot (List.mem_map.mpr ⟨hp0, hhd, h.symm⟩)
          have hstep_pres : ∀ (prefs : List Arm64.FsPath) (a : Arm64.FsState) (q : Arm64.FsPath),
              (∀ pr ∈ prefs, a.entries pr = some .dir) →
              (prefs.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).entries q =
                a.entries q := by
            intro prefs
            induction prefs with
            | nil => intro a q _; rfl
            | cons pr prs ihp =>
                intro a q hp'
                rw [List.foldl_cons]
                have hpr := hp' pr List.mem_cons_self
                have ha_eq : ∀ x, (a.setEntry pr (some .dir)).entries x = a.entries x := by
                  intro x; simp only [Arm64.FsState.setEntry]
                  split_ifs with hx
                  · rw [beq_iff_eq.mp hx, hpr]
                  · rfl
                rw [ihp _ q (fun pr' hpr' => by
                  rw [ha_eq]; exact hp' pr' (List.mem_cons_of_mem pr hpr')), ha_eq]
          let fs1 : Arm64.FsState :=
            (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath hp0)).dropLast).foldl
              (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile hp0 (some (.file bs0))
          have hadd_p : fs1.entries (Arm64.normalizePath p) = fs.entries (Arm64.normalizePath p) := by
            dsimp only [fs1]
            rw [setFile_entries_ne _ _ hne_hd]
            exact hstep_pres _ fs _ (fun pr hpr => hfs_dir pr (ha (hp0, bs0) List.mem_cons_self pr hpr))
          have hadd_dir : ∀ anc ∈ ds.map Arm64.normalizePath, fs1.entries anc = some .dir := by
            intro anc hanc_m
            have hne_anc : anc ≠ Arm64.normalizePath hp0 := by
              have hq := List.all_eq_true.mp validPaths8_no_dir_collision _
                (validPaths8_norm_mem_lit hhd)
              simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hq
              intro heq; apply hq; rw [← heq]
              rcases hds with rfl | rfl
              · rw [List.map_append, List.mem_append]; exact Or.inl hanc_m
              · exact hanc_m
            dsimp only [fs1]
            rw [setFile_entries_ne _ _ hne_anc,
              hstep_pres _ fs anc (fun pr hpr => hfs_dir pr (ha (hp0, bs0) List.mem_cons_self pr hpr))]
            exact hfs_dir anc hanc_m
          change (filesFold tl fs1).entries (Arm64.normalizePath p) = _
          rw [ih fs1 (fun f hf => hl f (List.mem_cons_of_mem _ hf))
            (fun f hf => ha f (List.mem_cons_of_mem _ hf)) hadd_dir, hadd_p]
    exact hpres files (dirsFold ds {}) hfiles hanc hdir_in_init

private theorem validNormPaths8_lkp_check :
    validNormPaths8Lit.all (fun p =>
      match p with
      | ["last-resort-kyber-pre-keys", s] => s == "1" || s == "1.base-keys"
      | _ => true) = true := by
  decide

private theorem baseKeysFile_not_mem_validNorm_of_ne_one {idx : BitVec 32} (hne : idx ≠ 1#32) :
    Arm64.normalizePath (baseKeysFile idx) ∉ validNormPaths8 := by
  intro hm
  rw [norm_baseKeysFile, validNormPaths8_eq] at hm
  have hc := List.all_eq_true.mp validNormPaths8_lkp_check _ hm
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with h1 | h2
  · have hl := congrArg String.length h1
    rw [String.length_append] at hl
    have h10 : ".base-keys".length = 10 := by decide
    have h1l : "1".length = 1 := by decide
    omega
  · have hdig : toString idx.toNat = "1" := by
      have hsub : (toString idx.toNat ++ ".base-keys").toList = ("1" ++ ".base-keys").toList := by
        simpa using congrArg String.toList h2
      simp only [String.toList_append, List.append_cancel_right_eq] at hsub
      exact String.ext hsub
    have hnat : idx.toNat = 1 := toString_nat_inj (hdig.trans toString_1.symm)
    exact hne (BitVec.eq_of_toNat_eq (by simpa using hnat))

private theorem fsReadEquiv_of_dirReadEquiv_valid8 {i₁ i₂ : Inputs}
    (hdirs : i₁.dirs = i₂.dirs)
    (hds : i₁.dirs = partyDirs ∨ i₁.dirs = partyDirs ++ [bundleDir])
    (hf1 : ∀ f ∈ i₁.files, f.1 ∈ validPaths8)
    (hf2 : ∀ f ∈ i₂.files, f.1 ∈ validPaths8)
    (hnb : i₁.dirs = partyDirs →
      (∀ f ∈ i₁.files, (Arm64.normalizePath f.1).head? ≠ some "bundle") ∧
      (∀ f ∈ i₂.files, (Arm64.normalizePath f.1).head? ≠ some "bundle"))
    (hdir : DirReadEquiv (filesOf i₁.files) (filesOf i₂.files)) :
    FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) := by
  have hanc_of : ∀ {fs : List (String × List (BitVec 8))},
      (∀ f ∈ fs, f.1 ∈ validPaths8) →
      (i₁.dirs = partyDirs → ∀ f ∈ fs, (Arm64.normalizePath f.1).head? ≠ some "bundle") →
      ∀ f ∈ fs, ∀ anc ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        anc ∈ i₁.dirs.map Arm64.normalizePath := by
    intro fs hfs hnb' f hf anc hanc'
    rcases hds with hd1 | hd2
    · rw [hd1]
      have h1 := List.all_eq_true.mp validPaths8_noBundle_anc_in_partyDirs _
        (validPaths8_norm_mem_lit (hfs f hf))
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with hbun | hok
      · exact False.elim (hnb' hd1 f hf hbun)
      · have h2 := List.all_eq_true.mp hok anc hanc'
        simpa [List.contains_eq_mem] using h2
    · rw [hd2]
      have h1 := List.all_eq_true.mp validPaths8_anc_in_bundleDirs _
        (validPaths8_norm_mem_lit (hfs f hf))
      have h2 := List.all_eq_true.mp h1 anc hanc'
      simpa [List.contains_eq_mem] using h2
  have hanc1 := hanc_of hf1 (fun h => (hnb h).1)
  have hanc2 : ∀ f ∈ i₂.files,
      ∀ anc ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        anc ∈ i₂.dirs.map Arm64.normalizePath := by
    rw [← hdirs]; exact hanc_of hf2 (fun h => (hnb h).2)
  have hds2 : i₂.dirs = partyDirs ∨ i₂.dirs = partyDirs ++ [bundleDir] := hdirs ▸ hds
  have hproc : ∀ (i : Inputs) (p : String),
      (initFsState (cliProcessInputs i)).files p =
        (initFsState { dirs := i.dirs, files := i.files }).files p := fun _ _ => rfl
  refine ⟨fun p hpub hbk => ?_, fun idx => ?_⟩
  · rw [hproc, hproc]
    by_cases hmem : Arm64.normalizePath p ∈ validNormPaths8
    · rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
      have hfeq : ∀ (fs : Arm64.FsState), fs.files p = fs.files q := by
        intro fs; simp [Arm64.FsState.files, Arm64.FsState.getEntry, hqp]
      rw [hfeq, hfeq,
        initFsState_valid8_files_at_valid hds hf1 hq,
        initFsState_valid8_files_at_valid hds2 hf2 hq]
      have hpubq : isPublicPath q = false := by
        unfold isPublicPath at hpub ⊢; rwa [hqp]
      have hbkq : ¬ isBaseKeysPath q := by
        rintro ⟨j, hj⟩; exact hbk ⟨j, hqp.symm.trans hj⟩
      rw [hdir.1 q hpubq hbkq]
    · rw [initFsState_valid8_files_outside hds hf1 hanc1 hmem,
        initFsState_valid8_files_outside hds2 hf2 hanc2 hmem, hdirs]
  · rw [hproc, hproc]
    by_cases hmem : Arm64.normalizePath (baseKeysFile idx) ∈ validNormPaths8
    · rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
      have hfeq : ∀ (fs : Arm64.FsState), fs.files (baseKeysFile idx) = fs.files q := by
        intro fs; simp [Arm64.FsState.files, Arm64.FsState.getEntry, hqp]
      rw [hfeq, hfeq,
        initFsState_valid8_files_at_valid hds hf1 hq,
        initFsState_valid8_files_at_valid hds2 hf2 hq]
      have hfof : ∀ (fl : List (String × List (BitVec 8))),
          filesOf fl q = filesOf fl (baseKeysFile idx) := by
        intro fl; unfold filesOf fsView
        simp [Arm64.FsState.files, Arm64.FsState.getEntry, hqp]
      rw [hfof, hfof]
      have hgd := hdir.2 idx
      cases h1 : filesOf i₁.files (baseKeysFile idx) with
      | none =>
          cases h2 : filesOf i₂.files (baseKeysFile idx) with
          | none => exact Or.inl rfl
          | some bs2 =>
              simp only [h1, h2, Option.getD_none, Option.getD_some] at hgd
              subst hgd
              exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
      | some bs1 =>
          cases h2 : filesOf i₂.files (baseKeysFile idx) with
          | none =>
              simp only [h1, h2, Option.getD_none, Option.getD_some] at hgd
              subst hgd
              exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
          | some bs2 =>
              simp only [h1, h2, Option.getD_some] at hgd
              subst hgd
              exact Or.inl rfl
    · rw [initFsState_valid8_files_outside hds hf1 hanc1 hmem,
        initFsState_valid8_files_outside hds2 hf2 hanc2 hmem, hdirs]
      exact Or.inl rfl

private theorem inputsFsValid_of_valid8 {i : Inputs}
    (hds : i.dirs = partyDirs ∨ i.dirs = partyDirs ++ [bundleDir])
    (hfiles : ∀ f ∈ i.files, f.1 ∈ validPaths8 ∧ f.2.length ≤ Arm64.MAX_LFS_FILESIZE) :
    InputsFsValid i := by
  refine ⟨?_, ?_⟩
  · have hcheck : (partyDirs ++ [bundleDir]).all
        (fun d => !(Arm64.hasLeadingSlash d || Arm64.hasDotDot d)) = true := by decide
    rw [List.any_eq_false]
    intro d hd
    have hd' : d ∈ partyDirs ++ [bundleDir] := by
      rcases hds with h1 | h2
      · rw [h1] at hd; exact List.mem_append_left _ hd
      · rwa [h2] at hd
    simpa using List.all_eq_true.mp hcheck d hd'
  · rw [List.any_eq_false]
    intro f hf
    obtain ⟨hmem, hlen⟩ := hfiles f hf
    obtain ⟨hL, hD⟩ := validPaths8_no_slash_dotdot hmem
    simp [hL, hD, hlen]

/-! ## 2. Fixed-`n = 8` `keygen` Readback, Bundle Size, and `init` Model Lemmas -/

private abbrev KeygenTape8 := List.Vector (BitVec 8) (cliKeygenTapeLen 8)

private noncomputable abbrev kgModel8 (t : KeygenTape8) :
    PqParty × CryptoVerification.SignalSession.KeygenPublicDir :=
  pqKeygenModel realPEParams realXeddsaSignVec .B 8 t

private noncomputable abbrev kgOut8 (t : KeygenTape8) : List (String × List (BitVec 8)) :=
  encodeKeygenOut realPEParams (kgModel8 t).1 (kgModel8 t).2 t.toList

private noncomputable abbrev kgDir8 (t : KeygenTape8) : List (String × List (BitVec 8)) :=
  cliKeygenReadBack (cliKeygenAllPaths 8) (filesOf (kgOut8 t))

private def kgOutPaths8 : List String :=
  [coinsFile, addressFile, identityKeyPairFile, registrationIdFile, "signed-pre-keys/1"] ++
  otpkPaths8 ++ otKyberPaths8 ++
  ["last-resort-kyber-pre-keys/1", publicIdentityKeyFile, publicRegistrationIdFile,
   "public/signed-pre-keys/1", "public/last-resort-kyber-pre-keys/1"] ++
  pubOtpkPaths8 ++ pubOtKyberPaths8

private def stA0Paths8 : List String :=
  [addressFile, identityKeyPairFile, registrationIdFile,
   identityFile (partyAddressName .B), "signed-pre-keys/1"] ++
  otpkPaths8 ++ otKyberPaths8 ++
  ["last-resort-kyber-pre-keys/1", "last-resort-kyber-pre-keys/1.base-keys"]

private def stA1Paths8 : List String :=
  [addressFile, identityKeyPairFile, registrationIdFile,
   identityFile (partyAddressName .B), "sessions/" ++ addrBText, "signed-pre-keys/1"] ++
  otpkPaths8 ++ otKyberPaths8 ++
  ["last-resort-kyber-pre-keys/1", "last-resort-kyber-pre-keys/1.base-keys"]

private def pqInitPaths8 : List String :=
  stA0Paths8 ++
  [bundleDir ++ "/identity-key", bundleDir ++ "/registration-id",
   bundleDir ++ "/signed-pre-key", bundleDir ++ "/kyber-pre-key", coinsFile]

private theorem kgOut8_map_fst (t : KeygenTape8) :
    (kgOut8 t).map Prod.fst = kgOutPaths8 := by
  unfold kgOut8 kgModel8 pqKeygenModel encodeKeygenOut encodeKeygenOutFor
    encodeDirForNoEmptyBaseKeys encodePublicDir kgOutPaths8
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    List.append_assoc, List.nil_append, List.cons_append, List.flatten_cons, List.flatten_nil,
    List.isEmpty_nil, ↓reduceIte]
  rw [signedPreKeyFile_1_eq, lastResortKyberPreKeyFile_1_eq, otpkPaths8_eq, otKyberPaths8_eq,
    publicSignedPreKeyFile_1_eq, publicLastResortKyberPreKeyFile_1_eq, pubOtpkPaths8_eq,
    pubOtKyberPaths8_eq]

private theorem kgOutPaths8_props :
    kgOutPaths8.Nodup ∧
    kgOutPaths8.all (fun p => validPaths8.contains p) = true ∧
    (cliKeygenAllPaths 8).Nodup ∧
    (cliKeygenAllPaths 8).all (fun p => validPaths8.contains p) = true ∧
    (cliKeygenPartyPaths .A 8).Nodup ∧
    (cliKeygenPartyPaths .A 8).all (fun p => validPaths8.contains p) = true := by
  rw [cliKeygenAllPaths_8_eq, cliKeygenPartyPaths_A_8_eq]
  decide

private theorem kgOut8_valid (t : KeygenTape8) : ∀ f ∈ kgOut8 t, f.1 ∈ validPaths8 := by
  intro f hf
  have hm : f.1 ∈ kgOutPaths8 := by
    rw [← kgOut8_map_fst t]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
  simpa [List.contains_eq_mem] using List.all_eq_true.mp kgOutPaths8_props.2.1 f.1 hm

private theorem kgOut8_nodup (t : KeygenTape8) : ((kgOut8 t).map Prod.fst).Nodup := by
  rw [kgOut8_map_fst t]; exact kgOutPaths8_props.1

private theorem keygenDirLookup_kgDir8 (t : KeygenTape8) {p : String} {bs : List (BitVec 8)}
    (hp : p ∈ cliKeygenAllPaths 8) (hmem : (p, bs) ∈ kgOut8 t) :
    keygenDirLookup (kgDir8 t) p = some bs := by
  rw [keygenDirLookup_readBack_of_nodup kgOutPaths8_props.2.2.1 _ hp]
  exact filesOf_valid8_mem_of_nodup (kgOut8_valid t) (kgOut8_nodup t) hmem

private theorem keygenLe32ToBitVec32_le32 (v : BitVec 32) :
    keygenLe32ToBitVec32 (le32 v) = some v := by
  unfold le32 keygenLe32ToBitVec32
  dsimp only
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]
  have hv := v.isLt
  omega

private theorem keygenLe32ToUInt32_le32_one :
    keygenLe32ToUInt32 (le32 1#32) = some 1 := by
  decide

private theorem identityKeyPair_encode_form (pk sk : List.Vector (BitVec 8) 32) :
    IdentityKeyPairStructure.encode ⟨djbKey pk, sk.toList⟩ =
      [0x0a#8, 0x21#8, 0x05#8] ++ pk.toList ++ [0x12#8, 0x20#8] ++ sk.toList := by
  have hdjb : djbKey pk = 0x05#8 :: pk.toList := rfl
  have hdjb_ne : djbKey pk ≠ [] := by rw [hdjb]; simp
  have hdjb_len : (djbKey pk).length = 33 := by rw [hdjb]; simp
  have hsk_len : sk.toList.length = 32 := sk.2
  have hsk_ne : sk.toList ≠ [] := by intro h; rw [h] at hsk_len; cases hsk_len
  unfold IdentityKeyPairStructure.encode encodeProto3BytesField
  simp only [hdjb_ne, hsk_ne, ↓reduceIte, encodeBytesField, hdjb_len, hsk_len]
  have hk1 : encodeKey 1 .lengthDelimited = [0x0a#8] := by decide
  have hv33 : encodeVarint (BitVec.ofNat 64 33) = [0x21#8] := by decide
  have hk2 : encodeKey 2 .lengthDelimited = [0x12#8] := by decide
  have hv32 : encodeVarint (BitVec.ofNat 64 32) = [0x20#8] := by decide
  rw [hdjb, hk1, hv33, hk2, hv32]
  simp [List.append_assoc]

private theorem signedPreKeyRecord_encode_form (C : Crypto) (priv : List.Vector (BitVec 8) 32)
    (sig : List.Vector (BitVec 8) 64) :
    signedRecordBytes C 1#32 ⟨priv, sig, 0#64⟩ =
      [0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ (keyPairOf C priv).publicKey.bytes.toList ++
        [0x1a#8, 0x20#8] ++ priv.toList ++ [0x22#8, 0x40#8] ++ sig.toList := by
  have h1ne : (1#32 : BitVec 32) ≠ 0 := by decide
  have hdjb_len : (0x05#8 :: (keyPairOf C priv).publicKey.bytes.toList).length = 33 := by simp
  have hsk_len : priv.toList.length = 32 := priv.2
  have hsig_len : sig.toList.length = 64 := sig.2
  have hsk_ne : priv.toList ≠ [] := by intro h; rw [h] at hsk_len; cases hsk_len
  have hsig_ne : sig.toList ≠ [] := by intro h; rw [h] at hsig_len; cases hsig_len
  unfold signedRecordBytes SignedPreKeyRecordStructure.encode
    encodeProto3Uint32Field encodeProto3BytesField encodeProto3Fixed64Field
  dsimp only [djbKey]
  simp only [h1ne, hsk_ne, hsig_ne, reduceCtorEq, ↓reduceIte,
    encodeUint32Field, encodeBytesField, hdjb_len, hsk_len, hsig_len]
  have hk1 : encodeKey 1 .varint = [0x08#8] := by decide
  have hv1 : encodeVarint ((1#32 : BitVec 32).setWidth 64) = [0x01#8] := by decide
  have hk2 : encodeKey 2 .lengthDelimited = [0x12#8] := by decide
  have hv33 : encodeVarint (BitVec.ofNat 64 33) = [0x21#8] := by decide
  have hk3 : encodeKey 3 .lengthDelimited = [0x1a#8] := by decide
  have hv32 : encodeVarint (BitVec.ofNat 64 32) = [0x20#8] := by decide
  have hk4 : encodeKey 4 .lengthDelimited = [0x22#8] := by decide
  have hv64 : encodeVarint (BitVec.ofNat 64 64) = [0x40#8] := by decide
  rw [hk1, hv1, hk2, hv33, hk3, hv32, hk4, hv64]
  simp [List.append_assoc]

private theorem kyberRecord_encode_form (pub : List.Vector (BitVec 8) 1568)
    (sec : List.Vector (BitVec 8) 3168) (sig : List.Vector (BitVec 8) 64) :
    kyberRecordBytes 1#32 ⟨pub, sec, sig, 0#64⟩ =
      [0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ pub.toList ++
        [0x1a#8, 0xe1#8, 0x18#8, 0x08#8] ++ sec.toList ++ [0x22#8, 0x40#8] ++ sig.toList := by
  have h1ne : (1#32 : BitVec 32) ≠ 0 := by decide
  have hkpub_len : (0x08#8 :: pub.toList).length = 1569 := by simp
  have hsec_len : (0x08#8 :: sec.toList).length = 3169 := by simp
  have hsig_len : sig.toList.length = 64 := sig.2
  have hsig_ne : sig.toList ≠ [] := by intro h; rw [h] at hsig_len; cases hsig_len
  unfold kyberRecordBytes SignedPreKeyRecordStructure.encode
    encodeProto3Uint32Field encodeProto3BytesField encodeProto3Fixed64Field
  dsimp only [kyberKey]
  simp only [h1ne, reduceCtorEq, hsig_ne, ↓reduceIte,
    encodeUint32Field, encodeBytesField, hkpub_len, hsec_len, hsig_len]
  have hk1 : encodeKey 1 .varint = [0x08#8] := by decide
  have hv1 : encodeVarint ((1#32 : BitVec 32).setWidth 64) = [0x01#8] := by decide
  have hk2 : encodeKey 2 .lengthDelimited = [0x12#8] := by decide
  have hv1569 : encodeVarint (BitVec.ofNat 64 1569) = [0xa1#8, 0x0c#8] := by decide
  have hk3 : encodeKey 3 .lengthDelimited = [0x1a#8] := by decide
  have hv3169 : encodeVarint (BitVec.ofNat 64 3169) = [0xe1#8, 0x18#8] := by decide
  have hk4 : encodeKey 4 .lengthDelimited = [0x22#8] := by decide
  have hv64 : encodeVarint (BitVec.ofNat 64 64) = [0x40#8] := by decide
  rw [hk1, hv1, hk2, hv1569, hk3, hv3169, hk4, hv64]
  simp [List.append_assoc]

private noncomputable def kgIdPriv8 (t : KeygenTape8) : List.Vector (BitVec 8) 32 :=
  (kgModel8 t).1.me.idPriv

private noncomputable def kgIdPubVec8 (t : KeygenTape8) : List.Vector (BitVec 8) 32 :=
  (keyPairOf realPEParams.C (kgIdPriv8 t)).publicKey.bytes

private noncomputable def kgRegId8 (t : KeygenTape8) : BitVec 32 :=
  (kgModel8 t).1.me.regId

private noncomputable def kgSpkPriv8 (t : KeygenTape8) : List.Vector (BitVec 8) 32 :=
  clampScalar (toByteVec 32 ((t.toList.drop 36).take 32))

private noncomputable def kgSpkPubVec8 (t : KeygenTape8) : List.Vector (BitVec 8) 32 :=
  (keyPairOf realPEParams.C (kgSpkPriv8 t)).publicKey.bytes

private noncomputable def kgSpkSig8 (t : KeygenTape8) : List.Vector (BitVec 8) 64 :=
  realXeddsaSignVec (kgIdPriv8 t) (djbKey (kgSpkPubVec8 t))
    (toByteVec 64 ((t.toList.drop 68).take 64))

private noncomputable def kgKlrPubVec8 (t : KeygenTape8) : List.Vector (BitVec 8) 1568 :=
  toByteVec 1568 (CryptoGames.MLKEM.kyber1024KeyPair
    (CryptoVerification.SignalSession.stride4Bytes64 t.toList 132).toList).1

private noncomputable def kgKlrSecVec8 (t : KeygenTape8) : List.Vector (BitVec 8) 3168 :=
  toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair
    (CryptoVerification.SignalSession.stride4Bytes64 t.toList 132).toList).2

private noncomputable def kgKlrSig8 (t : KeygenTape8) : List.Vector (BitVec 8) 64 :=
  realXeddsaSignVec (kgIdPriv8 t) (kyberKey (kgKlrPubVec8 t))
    (toByteVec 64 ((t.toList.drop 388).take 64))

private noncomputable def kgBundleInput8 (t : KeygenTape8) : SignalPqxdh.PreKeyBundleInput where
  ikB := toU8 (kgIdPubVec8 t).toList
  spkId := 1
  spkB := toU8 (kgSpkPubVec8 t).toList
  spkSig := toU8 (kgSpkSig8 t).toList
  opkB? := none
  pqspkId := 1
  pqspkB := toU8 (kgKlrPubVec8 t).toList
  pqspkSig := toU8 (kgKlrSig8 t).toList

private noncomputable def kgBundleFields8 (t : KeygenTape8) : PreKeyBundleFields where
  regId := kgRegId8 t
  idPub := kgIdPubVec8 t
  spkId := 1#32
  spkPub := kgSpkPubVec8 t
  spkSig := kgSpkSig8 t
  kpkId := 1#32
  kpkPub := kgKlrPubVec8 t
  kpkSig := kgKlrSig8 t
  opk := none

private theorem keygenDirLookup_pubId_kgDir8 (t : KeygenTape8) :
    keygenDirLookup (kgDir8 t) publicIdentityKeyFile = some (djbKey (kgIdPubVec8 t)) :=
  keygenDirLookup_kgDir8 t (by rw [cliKeygenAllPaths_8_eq]; decide)
    (by unfold kgOut8 kgIdPubVec8 kgIdPriv8 kgModel8 pqKeygenModel encodeKeygenOut
          encodeKeygenOutFor encodePublicDir
        simp)

private theorem keygenPubIdentityKey?_kgDir8 (t : KeygenTape8) :
    keygenPubIdentityKey? (kgDir8 t) = some (toU8 (kgIdPubVec8 t).toList) := by
  unfold keygenPubIdentityKey?
  rw [keygenDirLookup_pubId_kgDir8 t]
  simp [djbKey]

private theorem keygenPubRegId?_kgDir8 (t : KeygenTape8) :
    keygenPubRegId? (kgDir8 t) = some (kgRegId8 t) := by
  have hlu : keygenDirLookup (kgDir8 t) publicRegistrationIdFile = some (le32 (kgRegId8 t)) :=
    keygenDirLookup_kgDir8 t (by rw [cliKeygenAllPaths_8_eq]; decide)
      (by unfold kgOut8 kgRegId8 kgModel8 pqKeygenModel encodeKeygenOut encodeKeygenOutFor
            encodePublicDir
          simp)
  unfold keygenPubRegId?
  rw [hlu]
  exact keygenLe32ToBitVec32_le32 _

private theorem kgModel8_klr_eq (t : KeygenTape8) :
    (kgModel8 t).1.kyberLastResort =
      [(1#32, ⟨kgKlrPubVec8 t, kgKlrSecVec8 t, kgKlrSig8 t, 0#64⟩, [])] ∧
    (kgModel8 t).2.lastResort =
      (1#32, kyberKey (kgKlrPubVec8 t), (kgKlrSig8 t).toList) := by
  have hid : kgIdPriv8 t = clampScalar (toByteVec 32 ((t.toList.drop 0).take 32)) := rfl
  unfold kgModel8 pqKeygenModel kgKlrSig8 kgKlrPubVec8 kgKlrSecVec8
  have htl : List.Vector.toList (n := CryptoVerification.SignalSession.keygenTapeLen 8) t =
      List.Vector.toList (n := cliKeygenTapeLen 8) t := rfl
  rw [hid, htl]
  dsimp only
  generalize CryptoGames.MLKEM.kyber1024KeyPair
      (CryptoVerification.SignalSession.stride4Bytes64
        (List.Vector.toList (n := cliKeygenTapeLen 8) t) 132).toList = kp
  rcases kp with ⟨a, b⟩
  exact ⟨rfl, rfl⟩

private theorem keygenDirLookup_pubSpk_kgDir8 (t : KeygenTape8) :
    keygenDirLookup (kgDir8 t) (publicSignedPreKeyFile 1#32) =
      some (le32 1#32 ++ djbKey (kgSpkPubVec8 t) ++ (kgSpkSig8 t).toList) :=
  keygenDirLookup_kgDir8 t (by rw [cliKeygenAllPaths_8_eq, publicSignedPreKeyFile_1_eq]; decide)
    (by
      unfold kgOut8 encodeKeygenOut encodeKeygenOutFor
      refine List.mem_append_right _ ?_
      unfold encodePublicDir
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

private theorem keygenDirLookup_pubKlr_kgDir8 (t : KeygenTape8) :
    keygenDirLookup (kgDir8 t) (publicLastResortKyberPreKeyFile 1#32) =
      some (le32 1#32 ++ kyberKey (kgKlrPubVec8 t) ++ (kgKlrSig8 t).toList) :=
  keygenDirLookup_kgDir8 t
    (by rw [cliKeygenAllPaths_8_eq, publicLastResortKyberPreKeyFile_1_eq]; decide)
    (by
      unfold kgOut8 encodeKeygenOut encodeKeygenOutFor
      refine List.mem_append_right _ ?_
      unfold encodePublicDir
      rw [(kgModel8_klr_eq t).2]
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

private theorem keygenPubSignedPreKey?_kgDir8 (t : KeygenTape8) :
    keygenPubSignedPreKey? (kgDir8 t) =
      some (1, toU8 (kgSpkPubVec8 t).toList, toU8 (kgSpkSig8 t).toList) := by
  have hlu := keygenDirLookup_pubSpk_kgDir8 t
  unfold keygenPubSignedPreKey?
  rw [hlu]
  set pk := kgSpkPubVec8 t
  set sig := kgSpkSig8 t
  have hle4 : (le32 1#32).length = 4 := rfl
  have hlen : (le32 1#32 ++ djbKey pk ++ sig.toList).length = 101 := by simp [djbKey, le32]
  have h4 : (le32 1#32 ++ djbKey pk ++ sig.toList)[4]? = some 0x05#8 := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), hle4]; rfl
  have htake4 : (le32 1#32 ++ djbKey pk ++ sig.toList).take 4 = le32 1#32 := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have hdrop5 : (le32 1#32 ++ djbKey pk ++ sig.toList).drop 5 = pk.toList ++ sig.toList := by
    have heq : le32 1#32 ++ djbKey pk ++ sig.toList =
        (le32 1#32 ++ [0x05#8]) ++ (pk.toList ++ sig.toList) := by
      simp [djbKey, List.append_assoc]
    rw [heq, List.drop_append_of_le_length (by rfl), List.drop_of_length_le (by rfl),
      List.nil_append]
  have hdrop37 : (le32 1#32 ++ djbKey pk ++ sig.toList).drop 37 = sig.toList := by
    have h37 : (le32 1#32 ++ djbKey pk).length = 37 := by simp [djbKey, le32]
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  simp only [Option.bind_eq_bind, Option.bind_some, hlen, h4, htake4, hdrop5, hdrop37,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, keygenLe32ToUInt32_le32_one,
    List.take_append_of_le_length (show 32 ≤ pk.toList.length by simp),
    List.take_of_length_le (show pk.toList.length ≤ 32 by simp)]

private theorem keygenPubLastResortKyber?_kgDir8 (t : KeygenTape8) :
    keygenPubLastResortKyber? (kgDir8 t) =
      some (1, toU8 (kgKlrPubVec8 t).toList, toU8 (kgKlrSig8 t).toList) := by
  have hlu := keygenDirLookup_pubKlr_kgDir8 t
  unfold keygenPubLastResortKyber?
  rw [hlu]
  set pk := kgKlrPubVec8 t
  set sig := kgKlrSig8 t
  have hle4 : (le32 1#32).length = 4 := rfl
  have hlen : (le32 1#32 ++ kyberKey pk ++ sig.toList).length = 1637 := by simp [kyberKey, le32]
  have h4 : (le32 1#32 ++ kyberKey pk ++ sig.toList)[4]? = some 0x08#8 := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), hle4]; rfl
  have htake4 : (le32 1#32 ++ kyberKey pk ++ sig.toList).take 4 = le32 1#32 := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have hdrop5 : (le32 1#32 ++ kyberKey pk ++ sig.toList).drop 5 = pk.toList ++ sig.toList := by
    have heq : le32 1#32 ++ kyberKey pk ++ sig.toList =
        (le32 1#32 ++ [0x08#8]) ++ (pk.toList ++ sig.toList) := by
      simp [kyberKey, List.append_assoc]
    rw [heq, List.drop_append_of_le_length (by rfl), List.drop_of_length_le (by rfl),
      List.nil_append]
  have hdrop1573 : (le32 1#32 ++ kyberKey pk ++ sig.toList).drop 1573 = sig.toList := by
    have h1573 : (le32 1#32 ++ kyberKey pk).length = 1573 := by simp [kyberKey, le32]
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append]
  simp only [Option.bind_eq_bind, Option.bind_some, hlen, h4, htake4, hdrop5, hdrop1573,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, keygenLe32ToUInt32_le32_one,
    List.take_append_of_le_length (show 1568 ≤ pk.toList.length by simp),
    List.take_of_length_le (show pk.toList.length ≤ 1568 by simp)]

private theorem keygenPrivIdentitySk?_kgDir8 (t : KeygenTape8) :
    keygenPrivIdentitySk? (kgDir8 t) = some (toU8 (kgIdPriv8 t).toList) := by
  have hlu : keygenDirLookup (kgDir8 t) identityKeyPairFile =
      some (IdentityKeyPairStructure.encode ⟨djbKey (kgIdPubVec8 t), (kgIdPriv8 t).toList⟩) :=
    keygenDirLookup_kgDir8 t (by rw [cliKeygenAllPaths_8_eq]; decide)
      (by unfold kgOut8 kgIdPubVec8 kgIdPriv8 kgModel8 pqKeygenModel encodeKeygenOut
            encodeKeygenOutFor encodeDirForNoEmptyBaseKeys
          simp)
  unfold keygenPrivIdentitySk?
  rw [hlu, identityKeyPair_encode_form]
  set pk := kgIdPubVec8 t
  set sk := kgIdPriv8 t
  set bs := [0x0a#8, 0x21#8, 0x05#8] ++ pk.toList ++ [0x12#8, 0x20#8] ++ sk.toList
  have hlen : bs.length = 69 := by simp [bs]
  have h0 : bs[0]? = some 0x0a#8 := rfl
  have h1 : bs[1]? = some 0x21#8 := rfl
  have hpre35 : ([0x0a#8, 0x21#8, 0x05#8] ++ pk.toList).length = 35 := by simp
  have hsp : bs = ([0x0a#8, 0x21#8, 0x05#8] ++ pk.toList) ++ ([0x12#8, 0x20#8] ++ sk.toList) := by
    simp [bs, List.append_assoc]
  have h35 : bs[35]? = some 0x12#8 := by
    rw [hsp, List.getElem?_append_right (by omega), hpre35]; rfl
  have h36 : bs[36]? = some 0x20#8 := by
    rw [hsp, List.getElem?_append_right (by omega), hpre35]; rfl
  have hdrop : (bs.drop 37).take 32 = sk.toList := by
    have h37 : ([0x0a#8, 0x21#8, 0x05#8] ++ pk.toList ++ [0x12#8, 0x20#8]).length = 37 := by simp
    rw [show bs.drop 37 = sk.toList by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]]
    simp
  simp only [Option.bind_eq_bind, Option.bind_some, hlen, h0, h1, h35, h36, hdrop,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem keygenPrivSignedPreKeySk?_kgDir8 (t : KeygenTape8) :
    keygenPrivSignedPreKeySk? (kgDir8 t) = some (toU8 (kgSpkPriv8 t).toList) := by
  have hlu : keygenDirLookup (kgDir8 t) (signedPreKeyFile 1#32) =
      some (signedRecordBytes realPEParams.C 1#32 ⟨kgSpkPriv8 t, kgSpkSig8 t, 0#64⟩) :=
    keygenDirLookup_kgDir8 t (by rw [cliKeygenAllPaths_8_eq, signedPreKeyFile_1_eq]; decide)
      (by
        unfold kgOut8 encodeKeygenOut encodeKeygenOutFor
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        unfold encodeDirForNoEmptyBaseKeys
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ ?_)))
        exact List.mem_cons_self ..)
  unfold keygenPrivSignedPreKeySk?
  rw [hlu, signedPreKeyRecord_encode_form]
  set pk := (keyPairOf realPEParams.C (kgSpkPriv8 t)).publicKey.bytes
  set sk := kgSpkPriv8 t
  set sig := kgSpkSig8 t
  set bs := [0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ pk.toList ++
      [0x1a#8, 0x20#8] ++ sk.toList ++ [0x22#8, 0x40#8] ++ sig.toList
  have hlen : bs.length = 137 := by simp [bs]
  have h0 : bs[0]? = some 0x08#8 := rfl
  have h1 : bs[1]? = some 0x01#8 := rfl
  have hpre37 : ([0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ pk.toList).length = 37 := by simp
  have hsp : bs = ([0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ pk.toList) ++
      ([0x1a#8, 0x20#8] ++ sk.toList ++ [0x22#8, 0x40#8] ++ sig.toList) := by
    simp [bs, List.append_assoc]
  have h37 : bs[37]? = some 0x1a#8 := by
    rw [hsp, List.getElem?_append_right (by omega), hpre37]; rfl
  have h38 : bs[38]? = some 0x20#8 := by
    rw [hsp, List.getElem?_append_right (by omega), hpre37]; rfl
  have hdrop : (bs.drop 39).take 32 = sk.toList := by
    have hpre39 : ([0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ pk.toList ++
        [0x1a#8, 0x20#8]).length = 39 := by simp
    have hsp39 : bs = ([0x08#8, 0x01#8, 0x12#8, 0x21#8, 0x05#8] ++ pk.toList ++
        [0x1a#8, 0x20#8]) ++ (sk.toList ++ ([0x22#8, 0x40#8] ++ sig.toList)) := by
      simp [bs, List.append_assoc]
    rw [hsp39, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, List.take_append_of_le_length (show 32 ≤ sk.toList.length by simp),
      List.take_of_length_le (show sk.toList.length ≤ 32 by simp)]
  simp only [Option.bind_eq_bind, Option.bind_some, hlen, h0, h1, h37, h38, hdrop,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem keygenPrivLastResortKyberSk?_kgDir8 (t : KeygenTape8) :
    keygenPrivLastResortKyberSk? (kgDir8 t) = some (toU8 (kgKlrSecVec8 t).toList) := by
  have hlu : keygenDirLookup (kgDir8 t) (lastResortKyberPreKeyFile 1#32) =
      some (kyberRecordBytes 1#32 ⟨kgKlrPubVec8 t, kgKlrSecVec8 t, kgKlrSig8 t, 0#64⟩) :=
    keygenDirLookup_kgDir8 t
      (by rw [cliKeygenAllPaths_8_eq, lastResortKyberPreKeyFile_1_eq]; decide)
      (by
        unfold kgOut8 encodeKeygenOut encodeKeygenOutFor
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        unfold encodeDirForNoEmptyBaseKeys
        refine List.mem_append_right _ ?_
        rw [(kgModel8_klr_eq t).1]
        exact List.mem_cons_self ..)
  unfold keygenPrivLastResortKyberSk?
  rw [hlu, kyberRecord_encode_form]
  set pk := kgKlrPubVec8 t
  set sk := kgKlrSecVec8 t
  set sig := kgKlrSig8 t
  set bs := [0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ pk.toList ++
      [0x1a#8, 0xe1#8, 0x18#8, 0x08#8] ++ sk.toList ++ [0x22#8, 0x40#8] ++ sig.toList
  have hlen : bs.length = 4812 := by simp [bs]
  have h0 : bs[0]? = some 0x08#8 := rfl
  have h1 : bs[1]? = some 0x01#8 := rfl
  have hpre1574 : ([0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ pk.toList).length =
      1574 := by simp
  have hsp : bs = ([0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ pk.toList) ++
      ([0x1a#8, 0xe1#8, 0x18#8, 0x08#8] ++ sk.toList ++ [0x22#8, 0x40#8] ++ sig.toList) := by
    simp [bs, List.append_assoc]
  have h1574 : bs[1574]? = some 0x1a#8 := by
    rw [hsp, List.getElem?_append_right (by omega), hpre1574]; rfl
  have h1575 : bs[1575]? = some 0xe1#8 := by
    rw [hsp, List.getElem?_append_right (by omega), hpre1574]; rfl
  have h1576 : bs[1576]? = some 0x18#8 := by
    rw [hsp, List.getElem?_append_right (by omega), hpre1574]; rfl
  have h1577 : bs[1577]? = some 0x08#8 := by
    rw [hsp, List.getElem?_append_right (by omega), hpre1574]; rfl
  have hdrop : (bs.drop 1578).take 3168 = sk.toList := by
    have hpre1578 : ([0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ pk.toList ++
        [0x1a#8, 0xe1#8, 0x18#8, 0x08#8]).length = 1578 := by simp
    have hsp1578 : bs = ([0x08#8, 0x01#8, 0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ pk.toList ++
        [0x1a#8, 0xe1#8, 0x18#8, 0x08#8]) ++
        (sk.toList ++ ([0x22#8, 0x40#8] ++ sig.toList)) := by
      simp [bs, List.append_assoc]
    rw [hsp1578, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, List.take_append_of_le_length (show 3168 ≤ sk.toList.length by simp),
      List.take_of_length_le (show sk.toList.length ≤ 3168 by simp)]
  simp only [Option.bind_eq_bind, Option.bind_some, hlen, h0, h1, h1574, h1575, h1576, h1577,
    hdrop, beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem copyPublicBundle_kgDir8_none (t : KeygenTape8) :
    copyPublicBundle (kgDir8 t) none =
      some ((publicBundleOf (kgBundleFields8 t)).files bundleDir) := by
  have hreg : keygenDirLookup (kgDir8 t) publicRegistrationIdFile = some (le32 (kgRegId8 t)) :=
    keygenDirLookup_kgDir8 t (by rw [cliKeygenAllPaths_8_eq]; decide)
      (by unfold kgOut8 kgRegId8 kgModel8 pqKeygenModel encodeKeygenOut encodeKeygenOutFor
            encodePublicDir
          simp)
  have hspk := keygenDirLookup_pubSpk_kgDir8 t
  have hklr := keygenDirLookup_pubKlr_kgDir8 t
  unfold copyPublicBundle publicBundleOf kgBundleFields8
    CryptoVerification.SignalSession.PublicBundle.files
  rw [keygenDirLookup_pubId_kgDir8 t, hreg, hspk, hklr]
  simp

private theorem enc_list_u8_len (bs : List UInt8) :
    (BitCodec.encode bs).length = 9 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      change (true :: (BitCodec.encode b ++ BitCodec.encode tl)).length = _
      have hb : (BitCodec.encode b).length = 8 := by simp [BitCodec.encode]
      simp [hb, ih]; omega

private theorem kgBundleInput8_encode_len_le (t : KeygenTape8) :
    (BitCodec.encode (kgBundleInput8 t)).length + 22 ≤ maxBundleRespBits := by
  change (BitCodec.encode (kgBundleInput8 t).ikB ++
    BitCodec.encode (kgBundleInput8 t).spkId ++
    BitCodec.encode (kgBundleInput8 t).spkB ++
    BitCodec.encode (kgBundleInput8 t).spkSig ++
    BitCodec.encode (kgBundleInput8 t).opkB? ++
    BitCodec.encode (kgBundleInput8 t).pqspkId ++
    BitCodec.encode (kgBundleInput8 t).pqspkB ++
    BitCodec.encode (kgBundleInput8 t).pqspkSig).length + 22 ≤ maxBundleRespBits
  have h32 : ∀ x : UInt32, (BitCodec.encode x).length = 32 := fun x => by
    change (BitCodec.encode x.toBitVec).length = 32
    simp [BitCodec.encode]
  have hopk : (BitCodec.encode (kgBundleInput8 t).opkB?).length = 1 := rfl
  simp only [List.length_append, enc_list_u8_len, h32, hopk]
  have l1 : (kgBundleInput8 t).ikB.length = 32 := by simp [kgBundleInput8, toU8]
  have l2 : (kgBundleInput8 t).spkB.length = 32 := by simp [kgBundleInput8, toU8]
  have l3 : (kgBundleInput8 t).spkSig.length = 64 := by simp [kgBundleInput8, toU8]
  have l4 : (kgBundleInput8 t).pqspkB.length = 1568 := by simp [kgBundleInput8, toU8]
  have l5 : (kgBundleInput8 t).pqspkSig.length = 64 := by simp [kgBundleInput8, toU8]
  unfold maxBundleRespBits
  omega

/-- Concrete `UnreachedPqxdhPrimitives` and `SignalPqxdh.Primitives` used by `benchmarkAdvantage`. -/
private noncomputable abbrev X0 : UnreachedPqxdhPrimitives :=
  realPEParamsWithKeygen.toUnreachedPrims realMathOracles

private noncomputable abbrev P0 : SignalPqxdh.Primitives :=
  modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen

private theorem ofU8_toU8_eq (bs : List (BitVec 8)) : ofU8 (toU8 bs) = bs := by
  unfold ofU8 toU8
  rw [List.map_map]
  have hid : (UInt8.toBitVec ∘ UInt8.ofBitVec) = id := funext fun b => UInt8.toBitVec_ofBitVec b
  rw [hid, List.map_id]

private theorem toU8_ofU8_eq (bs : List UInt8) : toU8 (ofU8 bs) = bs := by
  unfold toU8 ofU8
  rw [List.map_map]
  have hid : (UInt8.ofBitVec ∘ UInt8.toBitVec) = id := funext fun b => UInt8.ofBitVec_toBitVec b
  rw [hid, List.map_id]

private theorem u8Vec_toU8_eq {n : Nat} (v : List.Vector (BitVec 8) n) :
    u8Vec n (toU8 v.toList) = v := by
  apply List.Vector.eq
  change (ofU8 (toU8 v.toList) ++ List.replicate n 0#8).take n = v.toList
  rw [ofU8_toU8_eq, List.take_append_of_le_length (by rw [v.toList_length]),
    List.take_of_length_le (by rw [v.toList_length])]

private theorem realXeddsaSign_length_64 (sk m rand : List UInt8) :
    (realXeddsaSign sk m rand).length = 64 := by
  have hcomp : ∀ pt : VerifiedLibraries.Common.EdPoint,
      (CryptoGames.XEdDSA.realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    unfold VerifiedLibraries.Common.encodeEd
    simp [VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b : List UInt8,
      (CryptoGames.XEdDSA.realXeddsaPrims.scalarAdd a b).length = 32 := realScalarAdd_len
  unfold realXeddsaSign
  dsimp only
  simp [hcomp, hadd]

private theorem toU8_realXeddsaSignVec (sk : List.Vector (BitVec 8) 32)
    (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) :
    toU8 (realXeddsaSignVec sk m r).toList =
      realXeddsaSign (toU8 sk.toList) (toU8 m) (toU8 r.toList) := by
  unfold realXeddsaSignVec
  have hlen := realXeddsaSign_length_64 (toU8 sk.toList) (toU8 m) (toU8 r.toList)
  change toU8 ((ofU8 (realXeddsaSign (toU8 sk.toList) (toU8 m) (toU8 r.toList)) ++
    List.replicate 64 0#8).take 64) = _
  have hlen' : (ofU8 (realXeddsaSign (toU8 sk.toList) (toU8 m) (toU8 r.toList))).length = 64 := by
    simpa [ofU8] using hlen
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), toU8_ofU8_eq]

private theorem realPow8_keyPairOf (sk : List.Vector (BitVec 8) 32) :
    realPow8 (toU8 (keyPairOf realPEParams.C sk).publicKey.bytes.toList) =
      toU8 (keyPairOf realPEParams.C sk).publicKey.bytes.toList := by
  refine realPow8_of_isCanonicalX25519 ?_
  rw [ofU8_toU8_eq]
  change isCanonicalX25519
    (CryptoVerification.SignalSession.realCrypto.pubKey (clampScalar sk)).toList = true
  change isCanonicalX25519
    (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519PubFromSecretRef
      (clampScalar sk)).toList = true
  rw [x25519PubFromSecretRef_toList]
  exact isCanonicalX25519_x25519 isCanonicalX25519_basepoint

private theorem P0_pow8_eq (pk : SignalPqxdh.Bytes) : P0.pow8 pk = realPow8 pk := rfl

private theorem P0_sigVerify_kgSpk (t : KeygenTape8) :
    P0.sigVerify (toU8 (kgIdPubVec8 t).toList)
      (SignalPqxdh.encodeEC (toU8 (kgSpkPubVec8 t).toList))
      (toU8 (kgSpkSig8 t).toList) = true := by
  have h := realXeddsaSign_correct realPEParamsWithKeygen.kemKeyGen
    (toU8 (kgIdPriv8 t).toList)
    (SignalPqxdh.encodeEC (toU8 (kgSpkPubVec8 t).toList))
    (toU8 (toByteVec 64 ((t.toList.drop 68).take 64)).toList)
  have hpk : (CryptoVerification.E2E.realUnreachedPrims
      realPEParamsWithKeygen.kemKeyGen).sigPkGen (toU8 (kgIdPriv8 t).toList) =
      toU8 (kgIdPubVec8 t).toList := by
    change toU8 (realPEParams.C.pubKey (clampScalar (u8Vec 32 (toU8 (kgIdPriv8 t).toList)))).toList =
      toU8 (realPEParams.C.pubKey (clampScalar (kgIdPriv8 t))).toList
    rw [u8Vec_toU8_eq]
  have hsig : CryptoVerification.E2E.realXeddsaSign (toU8 (kgIdPriv8 t).toList)
      (SignalPqxdh.encodeEC (toU8 (kgSpkPubVec8 t).toList))
      (toU8 (toByteVec 64 ((t.toList.drop 68).take 64)).toList) =
      toU8 (kgSpkSig8 t).toList := by
    have hmsg2 : SignalPqxdh.encodeEC (toU8 (kgSpkPubVec8 t).toList) =
        toU8 (djbKey (kgSpkPubVec8 t)) := by
      unfold SignalPqxdh.encodeEC djbKey toU8; rfl
    rw [hmsg2]
    exact (toU8_realXeddsaSignVec _ _ _).symm
  rw [hpk, hsig] at h
  exact h

private theorem P0_sigVerify_kgKlr (t : KeygenTape8) :
    P0.sigVerify (toU8 (kgIdPubVec8 t).toList)
      (SignalPqxdh.encodeKEM (toU8 (kgKlrPubVec8 t).toList))
      (toU8 (kgKlrSig8 t).toList) = true := by
  have h := realXeddsaSign_correct realPEParamsWithKeygen.kemKeyGen
    (toU8 (kgIdPriv8 t).toList)
    (SignalPqxdh.encodeKEM (toU8 (kgKlrPubVec8 t).toList))
    (toU8 (toByteVec 64 ((t.toList.drop 388).take 64)).toList)
  have hpk : (CryptoVerification.E2E.realUnreachedPrims
      realPEParamsWithKeygen.kemKeyGen).sigPkGen (toU8 (kgIdPriv8 t).toList) =
      toU8 (kgIdPubVec8 t).toList := by
    change toU8 (realPEParams.C.pubKey (clampScalar (u8Vec 32 (toU8 (kgIdPriv8 t).toList)))).toList =
      toU8 (realPEParams.C.pubKey (clampScalar (kgIdPriv8 t))).toList
    rw [u8Vec_toU8_eq]
  have hsig : CryptoVerification.E2E.realXeddsaSign (toU8 (kgIdPriv8 t).toList)
      (SignalPqxdh.encodeKEM (toU8 (kgKlrPubVec8 t).toList))
      (toU8 (toByteVec 64 ((t.toList.drop 388).take 64)).toList) =
      toU8 (kgKlrSig8 t).toList := by
    have hmsg2 : SignalPqxdh.encodeKEM (toU8 (kgKlrPubVec8 t).toList) =
        toU8 (kyberKey (kgKlrPubVec8 t)) := by
      unfold SignalPqxdh.encodeKEM kyberKey toU8; rfl
    rw [hmsg2]
    exact (toU8_realXeddsaSignVec _ _ _).symm
  rw [hpk, hsig] at h
  exact h

private theorem P0_kemEncaps_of_len (pk coins : SignalPqxdh.Bytes)
    (h : pk.length = SignalPqxdh.kyberPkLen) :
    P0.kemEncaps pk coins =
      some (vecU8 (realPEParams.Q.encaps (u8Vec 1568 pk) (u8Vec 32 coins)).2,
            vecU8 (realPEParams.Q.encaps (u8Vec 1568 pk) (u8Vec 32 coins)).1) := by
  change (if pk.length == SignalPqxdh.kyberPkLen then _ else none) = _
  rw [h, beq_self_eq_true]; rfl

private theorem P0_kemEncaps_kgKlr (t : KeygenTape8) (coins : SignalPqxdh.Bytes) :
    P0.kemEncaps (toU8 (kgKlrPubVec8 t).toList) coins =
      some (vecU8 (realPEParams.Q.encaps (kgKlrPubVec8 t) (u8Vec 32 coins)).2,
            vecU8 (realPEParams.Q.encaps (kgKlrPubVec8 t) (u8Vec 32 coins)).1) := by
  have hu : u8Vec 1568 (toU8 (kgKlrPubVec8 t).toList) = kgKlrPubVec8 t := u8Vec_toU8_eq _
  have hlen : (toU8 (kgKlrPubVec8 t).toList).length = SignalPqxdh.kyberPkLen := by
    unfold toU8 SignalPqxdh.kyberPkLen; rw [List.length_map, (kgKlrPubVec8 t).toList_length]
  rw [P0_kemEncaps_of_len _ _ hlen, hu]

private theorem realCrypto_x25519_ne_zero (a b : List.Vector (BitVec 8) 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8 := by
  intro heq
  let kA := CryptoGames.HKDF.bytesToKey32 (clampScalar a).toList
  let kB := CryptoGames.HKDF.bytesToKey32 b.toList
  have hkv : ∀ v : List.Vector (BitVec 8) 32,
      CryptoGames.Ratchet.keyToBytesVec32 (CryptoGames.HKDF.bytesToKey32 v.toList) = v := by
    intro v; apply List.Vector.eq
    change keyToBytes32 (CryptoGames.HKDF.bytesToKey32 v.toList) = v.toList
    exact CryptoVerification.E2E.keyToBytes32_bytesToKey32 v.toList v.2
  have hX := x25519RealizesDh_realCrypto
  have hpub : realPEParams.C.pubKey (clampScalar b) =
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := by
    have h1 := KeyPair_generate_publicKey hX kB
    change (⟨realPEParams.C.pubKey (clampScalar
      (CryptoGames.Ratchet.keyToBytesVec32 kB))⟩ : PublicKey) = _ at h1
    rw [hkv b] at h1
    exact congrArg PublicKey.bytes h1
  have hdh : realPEParams.C.X (clampScalar a)
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes =
      (x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))).bytes := by
    have h2 := hX.1.hook kA (x25519Dh.dh kB x25519Dh.base)
    have hvec32 : ∀ v : List.Vector (BitVec 8) 32,
        CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := by
      intro v; apply List.Vector.eq; apply List.ext_getElem
      · simp [CryptoGames.Ratchet.LibsignalInst.vec32]
      · intro i hi1 hi2
        simp [CryptoGames.Ratchet.LibsignalInst.vec32]
    have hka : CryptoGames.Ratchet.LibsignalInst.vec32 (keyToBytes32 kA) = clampScalar a := by
      rw [CryptoVerification.E2E.keyToBytes32_bytesToKey32 (clampScalar a).toList (clampScalar a).2]
      exact hvec32 (clampScalar a)
    have hkb_vec : CryptoGames.Ratchet.LibsignalInst.vec32
        (x25519EncPt (x25519Dh.dh kB x25519Dh.base)) =
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := hvec32 _
    apply List.Vector.eq
    rw [← hka, ← hkb_vec, h2]
    rfl
  rw [hpub, hdh] at heq
  have hzero : x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base)) = x25519EncT 0 :=
    congrArg PublicKey.mk heq
  have h0 := encT_injective hX hzero
  rw [← x25519Dh_zero kA] at h0
  exact dh_base_ne_zero hX kB (x25519Dh_inj kA h0)

private noncomputable def stA0Of (tA tB : KeygenTape8) : PqParty :=
  { (kgModel8 tA).1 with party := .A, peerId := some ⟨⟨kgIdPubVec8 tB⟩⟩ }

private theorem byteArray_loop_len (bs : ByteArray) (i : Nat) (acc : List UInt8) (hi : i ≤ bs.size) :
    (ByteArray.toList.loop bs i acc).length = acc.length + (bs.size - i) := by
  unfold ByteArray.toList.loop
  split
  · rw [byteArray_loop_len bs (i + 1) _ (by omega)]; simp; omega
  · simp; omega
termination_by bs.size - i
decreasing_by
  have : i < bs.size := ‹_›; omega

private theorem utf8_addrAText_len :
    (CryptoVerification.LibsignalTripleRatchetRepr.utf8 addrAText).length = 38 := by
  unfold CryptoVerification.LibsignalTripleRatchetRepr.utf8 ByteArray.toList
  rw [List.length_map, byteArray_loop_len _ 0 [] (Nat.zero_le _), String.toUTF8_eq_toByteArray]
  have hsz : addrAText.toByteArray.size = addrAText.utf8ByteSize := String.size_toByteArray
  have hbs : addrAText.utf8ByteSize = 38 := by decide
  simp [hsz, hbs]

private theorem stA0Of_inSpecDomain (tA tB : KeygenTape8) :
    PqxdhPartyInSpecDomain realPEParams (stA0Of tA tB) := by
  have hwf := pqKeygenModel_inSpecDomain realPEParams realXeddsaSignVec .B 8 (by decide) tA
  refine ⟨(fun x g hs => by cases hs), ?_, hwf.2.2⟩
  intro f hf
  unfold encodeDir at hf
  simp only [stA0Of, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
  · rcases h1 with rfl | rfl | rfl
    · have hlen : (textBytes (partyAddress .A).text).length = 38 := by
        rw [partyAddress_A_text]; exact utf8_addrAText_len
      refine ⟨by rw [hlen]; omega, fun _ => by rw [hlen]; unfold fileCapBytes; omega⟩
    · exact hwf.2.1 _ (by unfold encodeDir; simp)
    · exact hwf.2.1 _ (by unfold encodeDir; simp)
  · subst h2
    have hlen : (IdentityKey.serialize ⟨⟨kgIdPubVec8 tB⟩⟩).length = 33 := by
      simp [IdentityKey.serialize, PublicKey.serialize]
    refine ⟨by rw [hlen]; omega, fun _ => by rw [hlen]; unfold fileCapBytes; omega⟩
  · have hnone : (kgModel8 tA).1.session = none := rfl
    simp [hnone] at h3
  · exact hwf.2.1 _ (by unfold encodeDir; simp [h4])
  · exact hwf.2.1 _ (by unfold encodeDir; simp [h5])
  · exact hwf.2.1 _ (by unfold encodeDir; simp [h6])
  · exact hwf.2.1 _ (by unfold encodeDir; simp [h7])

private theorem initiateKeys_eq_some_of (inp : SignalPqxdh.InitiateKeysInput)
    (htrust : inp.trustedPeer = true)
    (h4 : P0.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB)
      inp.bundle.spkSig = true)
    (h5 : P0.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB)
      inp.bundle.pqspkSig = true)
    {ss ct : SignalPqxdh.Bytes}
    (hkem : P0.kemEncaps inp.bundle.pqspkB inp.kemCoins = some (ss, ct))
    (hdh1 : P0.x25519 inp.ikASk inp.bundle.spkB ≠ List.replicate 32 0)
    (hdh2 : P0.x25519 inp.ekASk inp.bundle.ikB ≠ List.replicate 32 0)
    (hdh3 : P0.x25519 inp.ekASk inp.bundle.spkB ≠ List.replicate 32 0)
    (hdho : SignalPqxdh.dhOptNonZero
      (inp.bundle.opkB?.map fun (_, opk) => P0.x25519 inp.ekASk opk) = true) :
    ∃ dk hdr, SignalPqxdh.Model.initiateKeys P0 inp = some (dk, hdr) := by
  have hbne : ∀ a b : SignalPqxdh.Bytes, a ≠ b → (a != b) = true := fun a b h => by
    change (!(a == b)) = true; rw [beq_eq_false_iff_ne.mpr h]; rfl
  have h1 := hbne _ _ hdh1
  have h2 := hbne _ _ hdh2
  have h3 := hbne _ _ hdh3
  unfold SignalPqxdh.Model.initiateKeys
  simp only [htrust, h4, h5, hkem, h1, h2, h3, hdho, guard, ↓reduceIte,
    Bind.bind, Option.bind]
  exact ⟨_, _, rfl⟩

private theorem initiateKeys_kg8_eq_some (tA tB : KeygenTape8)
    (t_init : List.Vector (BitVec 8) 160) (t_dr : List.Vector (BitVec 8) 32) :
    ∃ dk hdr,
      SignalPqxdh.Model.initiateKeys P0
        (initiateInput realPEParams (stA0Of tA tB).me (kgBundleFields8 tB)
          (appendInitiateTape t_init t_dr)) = some (dk, hdr) := by
  have hne0 : ∀ (a b : SignalPqxdh.Bytes),
      P0.x25519 a (P0.x25519Base b) ≠ List.replicate 32 (0 : UInt8) := by
    intro a b hzero
    apply realCrypto_x25519_ne_zero (u8Vec 32 a) (u8Vec 32 b)
    apply List.Vector.eq
    have hof := congrArg ofU8 hzero
    change ofU8 (toU8 (realPEParams.C.X (clampScalar (u8Vec 32 a))
      (realPEParams.C.pubKey (clampScalar (u8Vec 32 b)))).toList) =
      ofU8 (List.replicate 32 (0 : UInt8)) at hof
    rw [ofU8_toU8_eq] at hof
    simpa [ofU8, List.Vector.replicate] using hof
  have hsp : (toU8 (kgSpkPubVec8 tB).toList) = P0.x25519Base (toU8 (kgSpkPriv8 tB).toList) := by
    change toU8 (realPEParams.C.pubKey (clampScalar (kgSpkPriv8 tB))).toList =
      toU8 (realPEParams.C.pubKey (clampScalar (u8Vec 32 (toU8 (kgSpkPriv8 tB).toList)))).toList
    rw [u8Vec_toU8_eq]
  have hik : (toU8 (kgIdPubVec8 tB).toList) = P0.x25519Base (toU8 (kgIdPriv8 tB).toList) := by
    change toU8 (realPEParams.C.pubKey (clampScalar (kgIdPriv8 tB))).toList =
      toU8 (realPEParams.C.pubKey (clampScalar (u8Vec 32 (toU8 (kgIdPriv8 tB).toList)))).toList
    rw [u8Vec_toU8_eq]
  let inp := initiateInput realPEParams (stA0Of tA tB).me (kgBundleFields8 tB)
    (appendInitiateTape t_init t_dr)
  have h5 : P0.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB)
      inp.bundle.pqspkSig = true := by
    dsimp only [inp, initiateInput, kgBundleFields8, vecU8]
    exact P0_sigVerify_kgKlr tB
  have hkem : P0.kemEncaps inp.bundle.pqspkB inp.kemCoins =
      some (vecU8 (realPEParams.Q.encaps (kgKlrPubVec8 tB)
          (u8Vec 32 (vecU8 (CryptoVerification.E2E.initiateKemCoins
            (appendInitiateTape t_init t_dr))))).2,
        vecU8 (realPEParams.Q.encaps (kgKlrPubVec8 tB)
          (u8Vec 32 (vecU8 (CryptoVerification.E2E.initiateKemCoins
            (appendInitiateTape t_init t_dr))))).1) := by
    dsimp only [inp, initiateInput, kgBundleFields8, vecU8]
    exact P0_kemEncaps_kgKlr tB _
  refine initiateKeys_eq_some_of inp rfl (P0_sigVerify_kgSpk tB) h5 hkem ?_ ?_ ?_ rfl
  · change P0.x25519 _ (toU8 (kgSpkPubVec8 tB).toList) ≠ _
    rw [hsp]; exact hne0 _ _
  · change P0.x25519 _ (toU8 (kgIdPubVec8 tB).toList) ≠ _
    rw [hik]; exact hne0 _ _
  · change P0.x25519 _ (toU8 (kgSpkPubVec8 tB).toList) ≠ _
    rw [hsp]; exact hne0 _ _

private theorem pqInitModel_kg8_eq_some (tA tB : KeygenTape8)
    (t_init : List.Vector (BitVec 8) 160) (t_dr : List.Vector (BitVec 8) 32) :
    ∃ x g,
      initiateState X0 realPEParams .A (stA0Of tA tB).me (kgBundleFields8 tB)
        (appendInitiateTape t_init t_dr) = some (x, g) ∧
      pqInitModel X0 realPEParams (stA0Of tA tB) (kgBundleFields8 tB)
        (appendInitiateTape t_init t_dr) =
        some (some ({ stA0Of tA tB with session := some (x, g) }, [])) := by
  obtain ⟨dk, hdr, hIK⟩ := initiateKeys_kg8_eq_some tA tB t_init t_dr
  let spkCoins : BitVec 256 := CryptoGames.HKDF.bytesToKey32 (kgSpkPriv8 tB).toList
  have hspk : (⟨(kgBundleFields8 tB).spkPub⟩ : PublicKey) =
      (KeyPair.generate realPEParams.C spkCoins).publicKey := by
    have hkv : CryptoGames.Ratchet.keyToBytesVec32 spkCoins = kgSpkPriv8 tB := by
      apply List.Vector.eq
      exact CryptoVerification.E2E.keyToBytes32_bytesToKey32 (kgSpkPriv8 tB).toList (kgSpkPriv8 tB).2
    unfold KeyPair.generate
    dsimp only [kgBundleFields8, kgSpkPubVec8, keyPairOf]
    rw [hkv]
  have hinit := initiateState_of_initiateKeys_eq_some X0 realPEParams (stA0Of tA tB).me
    (kgBundleFields8 tB) (appendInitiateTape t_init t_dr) dk hdr spkCoins hIK hspk
    realCrypto_x25519_ne_zero
  dsimp only at hinit
  set x := (CryptoVerification.E2E.initiateState X0 realPEParams .A (stA0Of tA tB).me
    (kgBundleFields8 tB) (appendInitiateTape t_init t_dr)).get (by rw [hinit]; rfl)
  rcases hinit_eq : initiateState X0 realPEParams .A (stA0Of tA tB).me (kgBundleFields8 tB)
      (appendInitiateTape t_init t_dr) with _ | ⟨x0, g0⟩
  · rw [hinit_eq] at hinit; cases hinit
  · refine ⟨x0, g0, rfl, ?_⟩
    unfold pqInitModel
    have htrust : (stA0Of tA tB).trusts ⟨⟨(kgBundleFields8 tB).idPub⟩⟩ = true := by
      simp [CryptoVerification.SignalSession.PqParty.trusts, stA0Of, kgBundleFields8]
    have hparty : (stA0Of tA tB).party = .A := rfl
    simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hparty, hinit_eq]
    rfl

private noncomputable def dirAInitOf (tA tB : KeygenTape8) : List (String × List (BitVec 8)) :=
  (kgDir8 tA).filter (·.1 != addressFile) ++
    [(addressFile, CryptoVerification.LibsignalTripleRatchetRepr.utf8 (keygenPartyAddress .A).text),
     (identityFile (partyAddressName .B), djbKey (kgIdPubVec8 tB))]

private theorem encodeDir_stA0Of_map_fst (tA tB : KeygenTape8) :
    (encodeDir realPEParams (stA0Of tA tB)).map Prod.fst = stA0Paths8 := by
  unfold encodeDir stA0Of kgModel8 pqKeygenModel stA0Paths8
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    List.append_assoc, List.nil_append, List.cons_append, List.flatten_cons, List.flatten_nil]
  rw [signedPreKeyFile_1_eq, lastResortKyberPreKeyFile_1_eq, baseKeysFile_1_eq,
    otpkPaths8_eq, otKyberPaths8_eq]
  rfl

private theorem encodeDir_stA0Of_nodup (tA tB : KeygenTape8) :
    ((encodeDir realPEParams (stA0Of tA tB)).map Prod.fst).Nodup := by
  rw [encodeDir_stA0Of_map_fst]; decide

private theorem encodeDir_stA1_map_fst (tA tB : KeygenTape8) (x : RecordExtras)
    (g : GhostState CryptoVerification.E2E.Bytes) :
    (encodeDir realPEParams { stA0Of tA tB with session := some (x, g) }).map Prod.fst =
      stA1Paths8 := by
  unfold encodeDir stA0Of kgModel8 pqKeygenModel stA1Paths8
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    List.append_assoc, List.nil_append, List.cons_append, List.flatten_cons, List.flatten_nil]
  have hother : Party.A.other = .B := rfl
  rw [hother, sessionFile_B_eq, signedPreKeyFile_1_eq, lastResortKyberPreKeyFile_1_eq,
    baseKeysFile_1_eq, otpkPaths8_eq, otKyberPaths8_eq]

private theorem encodeDir_stA1_nodup (tA tB : KeygenTape8) (x : RecordExtras)
    (g : GhostState CryptoVerification.E2E.Bytes) :
    ((encodeDir realPEParams { stA0Of tA tB with session := some (x, g) }).map Prod.fst).Nodup := by
  rw [encodeDir_stA1_map_fst]; decide

private theorem pqInitInputs_map_fst (tA tB : KeygenTape8)
    (t : List.Vector (BitVec 8) initiateTapeLen) :
    (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files.map Prod.fst =
      pqInitPaths8 := by
  unfold pqInitInputs CryptoVerification.SignalSession.pqInputs publicBundleOf kgBundleFields8
    CryptoVerification.SignalSession.PublicBundle.files pqInitPaths8
  dsimp only [Option.map_none]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_nil, List.append_assoc]
  rw [encodeDir_stA0Of_map_fst]
  rfl

private theorem pqInitInputs_nodup (tA tB : KeygenTape8)
    (t : List.Vector (BitVec 8) initiateTapeLen) :
    ((pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files.map Prod.fst).Nodup := by
  rw [pqInitInputs_map_fst]; decide

private theorem baseKeysFile_1_in_validPaths8 : baseKeysFile 1#32 ∈ validPaths8 := by
  rw [baseKeysFile_1_eq]; decide

private theorem baseKeysFile_1_in_partyPathsA8 : baseKeysFile 1#32 ∈ cliKeygenPartyPaths .A 8 := by
  rw [baseKeysFile_1_eq, cliKeygenPartyPaths_A_8_eq]; decide

private theorem sessionFile_B_in_validPaths8 : sessionFile (partyAddress .B) ∈ validPaths8 := by
  rw [sessionFile_B_eq]; decide

private theorem encodeDir_stA0Of_paths_valid (tA tB : KeygenTape8) :
    ∀ f ∈ encodeDir realPEParams (stA0Of tA tB),
      f.1 ∈ validPaths8 ∧ (Arm64.normalizePath f.1).head? ≠ some "bundle" := by
  have hcheck : stA0Paths8.all (fun p => validPaths8.contains p &&
      !((Arm64.normalizePath p).head? == some "bundle")) = true := by decide
  intro f hf
  have hm : f.1 ∈ stA0Paths8 := by
    rw [← encodeDir_stA0Of_map_fst tA tB]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
  have hc := List.all_eq_true.mp hcheck f.1 hm
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne] at hc
  exact hc

private theorem encodeDir_stA1_paths_valid (tA tB : KeygenTape8) (x : RecordExtras)
    (g : GhostState CryptoVerification.E2E.Bytes) :
    ∀ f ∈ encodeDir realPEParams { stA0Of tA tB with session := some (x, g) },
      f.1 ∈ validPaths8 ∧ (Arm64.normalizePath f.1).head? ≠ some "bundle" := by
  have hcheck : stA1Paths8.all (fun p => validPaths8.contains p &&
      !((Arm64.normalizePath p).head? == some "bundle")) = true := by decide
  intro f hf
  have hm : f.1 ∈ stA1Paths8 := by
    rw [← encodeDir_stA1_map_fst tA tB x g]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
  have hc := List.all_eq_true.mp hcheck f.1 hm
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne] at hc
  exact hc

private theorem encodePublicDir_kgModel8_map_fst (t : KeygenTape8) :
    (encodePublicDir (kgModel8 t).2).map Prod.fst =
      [publicIdentityKeyFile, publicRegistrationIdFile, "public/signed-pre-keys/1",
       "public/last-resort-kyber-pre-keys/1"] ++ pubOtpkPaths8 ++ pubOtKyberPaths8 := by
  unfold encodePublicDir kgModel8 pqKeygenModel
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    List.append_assoc]
  rw [publicSignedPreKeyFile_1_eq, publicLastResortKyberPreKeyFile_1_eq,
    pubOtpkPaths8_eq, pubOtKyberPaths8_eq]

private theorem kgDir8_mem_allPaths_and_len (t : KeygenTape8) :
    ∀ f ∈ kgDir8 t, f.1 ∈ cliKeygenAllPaths 8 ∧ f.2.length ≤ fileCapBytes := by
  intro f hf
  rw [kgDir8, cliKeygenReadBack, List.mem_filterMap] at hf
  rcases hf with ⟨q, hq, hmap⟩
  cases hfq : filesOf (kgOut8 t) q with
  | none => simp [hfq] at hmap
  | some bs =>
      simp only [hfq, Option.map_some, Option.some.injEq] at hmap
      subst hmap
      refine ⟨hq, ?_⟩
      have hqv : q ∈ validPaths8 := by
        simpa [List.contains_eq_mem] using List.all_eq_true.mp kgOutPaths8_props.2.2.2.1 q hq
      rw [filesOf_valid8_at_valid (kgOut8_valid t) hqv] at hfq
      cases hfind : (kgOut8 t).reverse.find? (fun e => e.1 == q) with
      | none => simp [hfind] at hfq
      | some e =>
          simp only [hfind, Option.map_some, Option.some.injEq] at hfq
          rw [← hfq]
          have hmem : e ∈ kgOut8 t := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
          have hwf := pqKeygenModel_inSpecDomain realPEParams realXeddsaSignVec .B 8 (by decide) t
          unfold kgOut8 encodeKeygenOut encodeKeygenOutFor at hmem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with (rfl | hpriv) | hpub
          · rw [t.toList_length]; unfold cliKeygenTapeLen fileCapBytes; omega
          · have hmem_enc : e ∈ encodeDir realPEParams (kgModel8 t).1 := by
              unfold encodeDirForNoEmptyBaseKeys at hpriv
              unfold encodeDir
              simp only [List.mem_append] at hpriv ⊢
              rcases hpriv with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
              · exact Or.inl (Or.inl (Or.inr h5))
              · exact Or.inl (Or.inr h6)
              · right
                rw [List.mem_flatten] at h7 ⊢
                rcases h7 with ⟨l, hl, hel⟩
                rw [List.mem_map] at hl
                rcases hl with ⟨⟨i, k, seen⟩, hm, rfl⟩
                refine ⟨[(lastResortKyberPreKeyFile i, kyberRecordBytes i k),
                  (baseKeysFile i, CryptoVerification.SignalSession.baseKeysBytes seen)],
                  List.mem_map.mpr ⟨(i, k, seen), hm, rfl⟩, ?_⟩
                split_ifs at hel <;> simp_all
            have hne_bk : ∀ i, e.1 ≠ baseKeysFile i := by
              intro i hEq
              have hmem_kg : e.1 ∈ kgOutPaths8 := by
                rw [← kgOut8_map_fst t]; exact List.mem_map.mpr ⟨e, List.mem_reverse.mp
                  (List.mem_of_find?_eq_some hfind), rfl⟩
              by_cases hi1 : i = 1#32
              · subst hi1
                rw [hEq, baseKeysFile_1_eq] at hmem_kg
                exact absurd hmem_kg (by decide)
              · exact baseKeysFile_not_mem_validNorm_of_ne_one hi1
                  (hEq ▸ List.mem_map.mpr ⟨e.1, kgOut8_valid t e
                    (List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)), rfl⟩)
            exact (hwf.2.1 e hmem_enc).2 hne_bk
          · unfold kgModel8 pqKeygenModel encodePublicDir at hpub
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.map_map, Function.comp_def, List.mem_map] at hpub
            rcases hpub with ((rfl | rfl | rfl | rfl) | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩
            · simp [djbKey, fileCapBytes]
            · simp [le32, fileCapBytes]
            · simp [le32, djbKey, fileCapBytes]
            · simp only [List.length_append, le32, kyberKey, List.length_cons, List.length_nil,
                List.Vector.toList_length]
              unfold fileCapBytes; omega
            · simp only [List.length_append, le32, djbKey, List.length_cons, List.length_nil,
                List.Vector.toList_length]
              unfold fileCapBytes; omega
            · simp only [List.length_append, le32, kyberKey, List.length_cons, List.length_nil,
                List.Vector.toList_length]
              unfold fileCapBytes; omega

private theorem fileCapBytes_le_maxLfs : fileCapBytes ≤ Arm64.MAX_LFS_FILESIZE := by
  unfold fileCapBytes Arm64.MAX_LFS_FILESIZE; omega

private theorem dirAInit_valid_and_fsReadEquiv (tA tB : KeygenTape8)
    (t : List.Vector (BitVec 8) initiateTapeLen) :
    let i₁ := pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t
    let i₂ := cliKeygenInitInp (dirAInitOf tA tB)
      ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t
    InputsFsValid i₂ ∧
    i₁.argv = i₂.argv ∧ i₁.stdin = i₂.stdin ∧
    FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) := by
  dsimp only
  set bfiles := (publicBundleOf (kgBundleFields8 tB)).files bundleDir
  have hbfiles_valid : ∀ f ∈ bfiles, f.1 ∈ validPaths8 ∧ f.2.length ≤ fileCapBytes := by
    intro f hf
    unfold bfiles publicBundleOf kgBundleFields8
      CryptoVerification.SignalSession.PublicBundle.files at hf
    dsimp only [Option.map_none] at hf
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨by dsimp only; decide, by simp [djbKey, fileCapBytes]⟩
    · exact ⟨by dsimp only; decide, by simp [le32, fileCapBytes]⟩
    · exact ⟨by dsimp only; decide, by simp [le32, djbKey, fileCapBytes]⟩
    · exact ⟨by dsimp only; decide, by simp [le32, kyberKey, fileCapBytes]⟩
  have hdirA_valid : ∀ f ∈ dirAInitOf tA tB, f.1 ∈ validPaths8 ∧ f.2.length ≤ fileCapBytes := by
    intro f hf
    unfold dirAInitOf at hf
    simp only [List.mem_append, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨hf1, _⟩ | rfl | rfl
    · obtain ⟨ha, hl⟩ := kgDir8_mem_allPaths_and_len tA f hf1
      exact ⟨by simpa [List.contains_eq_mem] using
        List.all_eq_true.mp kgOutPaths8_props.2.2.2.1 f.1 ha, hl⟩
    · refine ⟨by dsimp only; decide, ?_⟩
      dsimp only
      rw [keygenPartyAddress_A_text, utf8_addrAText_len]
      unfold fileCapBytes; omega
    · exact ⟨by dsimp only; decide, by simp [djbKey, fileCapBytes]⟩
  have hi₂_valid : ∀ f ∈ (cliKeygenInitInp (dirAInitOf tA tB) bfiles t).files,
      f.1 ∈ validPaths8 ∧ f.2.length ≤ Arm64.MAX_LFS_FILESIZE := by
    intro f hf
    simp only [cliKeygenInitInp, cliKeygenDirInputs, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with (h1 | h2) | rfl
    · exact ⟨(hdirA_valid f h1).1, le_trans (hdirA_valid f h1).2 fileCapBytes_le_maxLfs⟩
    · exact ⟨(hbfiles_valid f h2).1, le_trans (hbfiles_valid f h2).2 fileCapBytes_le_maxLfs⟩
    · exact ⟨by dsimp only; decide, by simp [initiateTapeLen, Arm64.MAX_LFS_FILESIZE]⟩
  have hi₁_valid : ∀ f ∈ (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files,
      f.1 ∈ validPaths8 := by
    intro f hf
    simp only [pqInitInputs, CryptoVerification.SignalSession.pqInputs, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (h1 | h2) | rfl
    · exact (encodeDir_stA0Of_paths_valid tA tB f h1).1
    · exact (hbfiles_valid f h2).1
    · dsimp only; decide
  refine ⟨inputsFsValid_of_valid8 (Or.inr rfl) hi₂_valid, rfl, rfl, ?_⟩
  refine fsReadEquiv_of_dirReadEquiv_valid8 rfl (Or.inr rfl) hi₁_valid
    (fun f hf => (hi₂_valid f hf).1) (fun h => by
      have hl := congrArg List.length h
      change (partyDirs ++ [bundleDir]).length = partyDirs.length at hl
      simp at hl) ?_
  have hDirEq : ∀ p, isPublicPath p = false → ¬ isBaseKeysPath p →
      filesOf (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files p =
      filesOf (cliKeygenInitInp (dirAInitOf tA tB) bfiles t).files p := by
    intro p hpub hbk
    by_cases hmem : Arm64.normalizePath p ∈ validNormPaths8
    · rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
      have hfof : ∀ fl, filesOf fl p = filesOf fl q := fun fl => by
        unfold filesOf fsView; simp [Arm64.FsState.files, Arm64.FsState.getEntry, hqp]
      rw [hfof, hfof, filesOf_valid8_at_valid hi₁_valid hq,
        filesOf_valid8_at_valid (fun f hf => (hi₂_valid f hf).1) hq]
      have hpubq : isPublicPath q = false := by unfold isPublicPath at hpub ⊢; rwa [hqp]
      have hbkq : q ≠ baseKeysFile 1#32 := fun heq => hbk ⟨1#32, hqp.symm.trans (by rw [heq])⟩
      have hrev1 : (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files =
          encodeDir realPEParams (stA0Of tA tB) ++ bfiles ++ [(coinsFile, t.toList)] := rfl
      have hrev2 : (cliKeygenInitInp (dirAInitOf tA tB) bfiles t).files =
          dirAInitOf tA tB ++ bfiles ++ [(coinsFile, t.toList)] := rfl
      rw [hrev1, hrev2]
      simp only [List.reverse_append, List.find?_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.find?_cons, List.find?_nil]
      by_cases hqc : coinsFile = q
      · simp [hqc]
      · have hnc : (coinsFile == q) = false := beq_eq_false_iff_ne.mpr hqc
        simp only [hnc, Option.none_or]
        generalize bfiles.reverse.find? (fun e => e.1 == q) = ob
        cases ob with
        | some e => simp only [Option.some_or]
        | none =>
              simp only [Option.none_or]
              unfold dirAInitOf
              simp only [List.reverse_append, List.find?_append]
              by_cases hq_id : q = identityFile (partyAddressName .B)
              · subst hq_id
                have h1 : (encodeDir realPEParams (stA0Of tA tB)).reverse.find?
                    (fun e => e.1 == identityFile (partyAddressName .B)) =
                    some (identityFile (partyAddressName .B), djbKey (kgIdPubVec8 tB)) := by
                  have hnd := encodeDir_stA0Of_nodup tA tB
                  have hmem_e : (identityFile (partyAddressName .B), djbKey (kgIdPubVec8 tB)) ∈
                      encodeDir realPEParams (stA0Of tA tB) := by
                    unfold encodeDir stA0Of
                    simp [IdentityKey.serialize, PublicKey.serialize, djbKey,
                      CryptoGames.LibsignalSession.djbType]
                  have hf := filesOf_valid8_mem_of_nodup
                    (fun f hf => (encodeDir_stA0Of_paths_valid tA tB f hf).1) hnd hmem_e
                  rw [filesOf_valid8_at_valid
                    (fun f hf => (encodeDir_stA0Of_paths_valid tA tB f hf).1) hq] at hf
                  cases hr : (encodeDir realPEParams (stA0Of tA tB)).reverse.find?
                      (fun e => e.1 == identityFile (partyAddressName .B)) with
                  | none => simp [hr] at hf
                  | some e =>
                      simp only [hr, Option.map_some, Option.some.injEq] at hf
                      have hbeq : (e.1 == identityFile (partyAddressName .B)) = true :=
                        List.find?_some (p := fun x : String × List (BitVec 8) =>
                          x.1 == identityFile (partyAddressName .B)) hr
                      have he1 : e.1 = identityFile (partyAddressName .B) := beq_iff_eq.mp hbeq
                      cases e; simp_all
                simp [h1]
              · by_cases hq_addr : q = addressFile
                · subst hq_addr
                  have h1 : (encodeDir realPEParams (stA0Of tA tB)).reverse.find?
                      (fun e => e.1 == addressFile) =
                      some (addressFile, textBytes (partyAddress .A).text) := by
                    have hnd := encodeDir_stA0Of_nodup tA tB
                    have hmem_e : (addressFile, textBytes (partyAddress .A).text) ∈
                        encodeDir realPEParams (stA0Of tA tB) := by
                      unfold encodeDir stA0Of; simp
                    have hf := filesOf_valid8_mem_of_nodup
                      (fun f hf => (encodeDir_stA0Of_paths_valid tA tB f hf).1) hnd hmem_e
                    rw [filesOf_valid8_at_valid
                      (fun f hf => (encodeDir_stA0Of_paths_valid tA tB f hf).1) hq] at hf
                    cases hr : (encodeDir realPEParams (stA0Of tA tB)).reverse.find?
                        (fun e => e.1 == addressFile) with
                    | none => simp [hr] at hf
                    | some e =>
                        simp only [hr, Option.map_some, Option.some.injEq] at hf
                        have hbeq : (e.1 == addressFile) = true :=
                          List.find?_some (p := fun x : String × List (BitVec 8) =>
                            x.1 == addressFile) hr
                        have he1 : e.1 = addressFile := beq_iff_eq.mp hbeq
                        cases e; simp_all
                  have hne_ab : (identityFile (partyAddressName .B) == addressFile) = false := by
                    decide
                  simp [h1, hne_ab]
                  rfl
                · have hne1 : (identityFile (partyAddressName .B) == q) = false :=
                    beq_eq_false_iff_ne.mpr (Ne.symm hq_id)
                  have hne2 : (addressFile == q) = false :=
                    beq_eq_false_iff_ne.mpr (Ne.symm hq_addr)
                  simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                    List.cons_append, List.find?_cons, List.find?_nil, hne1, hne2]
                  rw [← List.filter_reverse]
                  have hfilt : ((kgDir8 tA).reverse.filter (fun x => x.1 != addressFile)).find?
                      (fun e => e.1 == q) =
                      (kgDir8 tA).reverse.find? (fun e => e.1 == q) := by
                    generalize (kgDir8 tA).reverse = l
                    induction l with
                    | nil => rfl
                    | cons hd tl ih =>
                        rw [List.filter_cons]
                        by_cases ha : (hd.1 != addressFile) = true
                        · simp only [ha, ↓reduceIte, List.find?_cons]
                          cases (hd.1 == q) <;> simp [ih]
                        · have hha : hd.1 = addressFile := by simpa using ha
                          simp only [List.find?_cons, hha, hne2]
                          exact ih
                  rw [hfilt]
                  change ((encodeDir realPEParams (stA0Of tA tB)).reverse.find?
                      (fun e => e.1 == q)).map Prod.snd =
                    keygenDirLookup (kgDir8 tA) q
                  rw [← filesOf_valid8_at_valid
                    (fun f hf => (encodeDir_stA0Of_paths_valid tA tB f hf).1) hq]
                  by_cases hq_all : q ∈ cliKeygenAllPaths 8
                  · rw [keygenDirLookup_readBack_of_nodup kgOutPaths8_props.2.2.1 _ hq_all,
                      filesOf_valid8_at_valid (kgOut8_valid tA) hq,
                      filesOf_valid8_at_valid
                        (fun f hf => (encodeDir_stA0Of_paths_valid tA tB f hf).1) hq]
                    have hq_not_coins : q ≠ coinsFile := by
                      intro he; subst he; rw [cliKeygenAllPaths_8_eq] at hq_all
                      exact absurd hq_all (by decide)
                    have hq_not_pub : ∀ f ∈ encodePublicDir (kgModel8 tA).2, f.1 ≠ q := by
                      intro f hf he
                      have hm : f.1 ∈ [publicIdentityKeyFile, publicRegistrationIdFile,
                          "public/signed-pre-keys/1", "public/last-resort-kyber-pre-keys/1"] ++
                          pubOtpkPaths8 ++ pubOtKyberPaths8 := by
                        rw [← encodePublicDir_kgModel8_map_fst tA]
                        exact List.mem_map.mpr ⟨f, hf, rfl⟩
                      have hchk : ([publicIdentityKeyFile, publicRegistrationIdFile,
                          "public/signed-pre-keys/1", "public/last-resort-kyber-pre-keys/1"] ++
                          pubOtpkPaths8 ++ pubOtKyberPaths8).all isPublicPath = true := by decide
                      have hpub_true := List.all_eq_true.mp hchk f.1 hm
                      rw [he, hpubq] at hpub_true; cases hpub_true
                    have hfind_none : ∀ (l : List (String × List (BitVec 8))),
                        (∀ f ∈ l, f.1 ≠ q) → l.reverse.find? (fun e => e.1 == q) = none := by
                      intro l hl
                      rw [List.find?_eq_none]
                      intro e he hbeq
                      exact hl e (List.mem_reverse.mp he) (beq_iff_eq.mp hbeq)
                    have hpub_none := hfind_none (encodePublicDir (kgModel8 tA).2) hq_not_pub
                    unfold kgOut8 encodeKeygenOut encodeKeygenOutFor
                    simp only [List.reverse_append, List.find?_append, hpub_none,
                      Option.none_or]
                    have hcoins_none : ([(coinsFile, tA.toList)] : List _).reverse.find?
                        (fun e => e.1 == q) = none := by
                      simp [beq_eq_false_iff_ne.mpr (Ne.symm hq_not_coins)]
                    unfold encodeDir encodeDirForNoEmptyBaseKeys stA0Of
                    have hnone_sess : (kgModel8 tA).1.session = none := rfl
                    have hnone_peer : (kgModel8 tA).1.peerId = none := rfl
                    have hklr_eq := (kgModel8_klr_eq tA).1
                    have hotherA : Party.A.other = .B := rfl
                    simp only [hnone_sess, hnone_peer, hklr_eq, hotherA, List.append_nil,
                      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
                      List.isEmpty_nil, ↓reduceIte, List.reverse_append, List.find?_append,
                      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
                      List.find?_cons, List.find?_nil, hnc, hne1, hne2,
                      beq_eq_false_iff_ne.mpr (Ne.symm hbkq), Option.or_none]
                  · have hrb_none : keygenDirLookup (kgDir8 tA) q = none := by
                      have := filesOf_readBack_valid8_not_mem
                        (fun x hx => by
                          simpa [List.contains_eq_mem] using
                            List.all_eq_true.mp kgOutPaths8_props.2.2.2.1 x hx)
                        (filesOf (kgOut8 tA)) hq hq_all
                      rw [filesOf_valid8_at_valid (fun f hf => by
                        have h := (kgDir8_mem_allPaths_and_len tA f hf).1
                        simpa [List.contains_eq_mem] using
                          List.all_eq_true.mp kgOutPaths8_props.2.2.2.1 f.1 h) hq] at this
                      exact this
                    rw [hrb_none]
                    refine filesOf_valid8_none_of_not_mem
                      (fun f hf => (encodeDir_stA0Of_paths_valid tA tB f hf).1) hq ?_
                    intro hm
                    have hsub : ∀ s ∈ (encodeDir realPEParams (stA0Of tA tB)).map Prod.fst,
                        s = identityFile (partyAddressName .B) ∨ s ∈ cliKeygenAllPaths 8 := by
                      rw [encodeDir_stA0Of_map_fst, cliKeygenAllPaths_8_eq]
                      have hchk : stA0Paths8.all (fun s => s == identityFile (partyAddressName .B) ||
                          allPaths8Lit.contains s) = true := by decide
                      intro x hx
                      simpa [List.contains_eq_mem] using List.all_eq_true.mp hchk x hx
                    rcases hsub q hm with h1 | h2
                    · exact hq_id h1
                    · exact hq_all h2
    · rw [filesOf_valid8_not_mem_validNorm hi₁_valid hmem,
        filesOf_valid8_not_mem_validNorm (fun f hf => (hi₂_valid f hf).1) hmem]
  refine ⟨hDirEq, fun idx => ?_⟩
  by_cases h1 : idx = 1#32
  · subst h1
    have hbk_in : baseKeysFile 1#32 ∈ validPaths8 := baseKeysFile_1_in_validPaths8
    have h1_eq : filesOf (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files
        (baseKeysFile 1#32) = some [] := by
      refine filesOf_valid8_mem_of_nodup hi₁_valid (pqInitInputs_nodup tA tB t) ?_
      unfold pqInitInputs CryptoVerification.SignalSession.pqInputs encodeDir stA0Of kgModel8
        pqKeygenModel
      simp [CryptoVerification.SignalSession.baseKeysBytes]
    have h2_eq : filesOf (cliKeygenInitInp (dirAInitOf tA tB) bfiles t).files
        (baseKeysFile 1#32) = none := by
      refine filesOf_valid8_none_of_not_mem (fun f hf => (hi₂_valid f hf).1) hbk_in ?_
      intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨f, hf, hfeq⟩
      simp only [cliKeygenInitInp, cliKeygenDirInputs, dirAInitOf, List.mem_append,
        List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with ((⟨hf1, _⟩ | rfl | rfl) | hbf) | rfl
      · rw [kgDir8, cliKeygenReadBack, List.mem_filterMap] at hf1
        rcases hf1 with ⟨q, hq, hmap⟩
        cases hfq : filesOf (kgOut8 tA) q with
        | none => simp [hfq] at hmap
        | some bs =>
            simp only [hfq, Option.map_some, Option.some.injEq] at hmap
            subst hmap
            dsimp only at hfeq
            subst hfeq
            have hnot_kg : baseKeysFile 1#32 ∉ (kgOut8 tA).map Prod.fst := by
              rw [kgOut8_map_fst, baseKeysFile_1_eq]; decide
            rw [filesOf_valid8_none_of_not_mem (kgOut8_valid tA) hbk_in hnot_kg] at hfq
            cases hfq
      · rw [baseKeysFile_1_eq] at hfeq; exact absurd hfeq (by dsimp only; decide)
      · rw [baseKeysFile_1_eq] at hfeq; exact absurd hfeq (by dsimp only; decide)
      · unfold bfiles publicBundleOf kgBundleFields8
          CryptoVerification.SignalSession.PublicBundle.files at hbf
        dsimp only [Option.map_none] at hbf
        simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hbf
        rw [baseKeysFile_1_eq] at hfeq
        rcases hbf with rfl | rfl | rfl | rfl <;>
          exact absurd hfeq (by dsimp only; decide)
      · rw [baseKeysFile_1_eq] at hfeq; exact absurd hfeq (by dsimp only; decide)
    rw [h1_eq, h2_eq]; rfl
  · have hnot := baseKeysFile_not_mem_validNorm_of_ne_one h1
    rw [filesOf_valid8_not_mem_validNorm hi₁_valid hnot,
      filesOf_valid8_not_mem_validNorm (fun f hf => (hi₂_valid f hf).1) hnot]

/-! ## 3. Post-`init` Directory Equivalence -/

private theorem publicBundle_kg8_files_valid (tB : KeygenTape8) :
    ∀ f ∈ (publicBundleOf (kgBundleFields8 tB)).files bundleDir,
      f.1 ∈ validPaths8 ∧ f.2.length ≤ fileCapBytes := by
  intro f hf
  unfold publicBundleOf kgBundleFields8 CryptoVerification.SignalSession.PublicBundle.files at hf
  dsimp only [Option.map_none] at hf
  simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by dsimp only; decide, by simp [djbKey, fileCapBytes]⟩
  · exact ⟨by dsimp only; decide, by simp [le32, fileCapBytes]⟩
  · exact ⟨by dsimp only; decide, by simp [le32, djbKey, fileCapBytes]⟩
  · exact ⟨by dsimp only; decide, by simp [le32, kyberKey, fileCapBytes]⟩

private theorem dirA1_valid_and_fsReadEquiv (tA tB : KeygenTape8)
    (t : List.Vector (BitVec 8) initiateTapeLen)
    (x : RecordExtras) (g : GhostState CryptoVerification.E2E.Bytes)
    (hinit : pqInitModel X0 realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t =
      some (some ({ stA0Of tA tB with session := some (x, g) }, [])))
    (hinitState : initiateState X0 realPEParams .A (stA0Of tA tB).me (kgBundleFields8 tB) t =
      some (x, g))
    {o₂ : Outcome}
    (ho₂ : OutcomeDirReadEquiv
      (filesOf (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files)
      (filesOf (cliKeygenInitInp (dirAInitOf tA tB)
        ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t).files)
      (pqxdhExpectedOutcome realPEParams
        (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t)
        (pqInitModel X0 realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t))
      o₂) :
    ∃ fsInit, o₂ = .exited 0 [] fsInit ∧
      ∀ (c : CryptoVerification.E2E.Bytes) (rc : BitVec 256),
        let stA1 : PqParty := { stA0Of tA tB with session := some (x, g) }
        let dirA1 := cliKeygenReadBack (cliKeygenPartyPaths .A 8) fsInit
        let i₁ := pqRecvInputs realPEParams stA1 c rc
        let i₂ := cliKeygenDirInputs dirA1 (.recv (keygenPartyAddress .B)) [] (keyToBytes32 rc) c
        InputsFsValid i₂ ∧ i₁.argv = i₂.argv ∧ i₁.stdin = i₂.stdin ∧
        FsReadEquiv (initFsState (cliProcessInputs i₁)) (initFsState (cliProcessInputs i₂)) := by
  rw [hinit] at ho₂
  unfold pqxdhExpectedOutcome CryptoVerification.SignalSession.observe at ho₂
  dsimp only at ho₂
  cases o₂ with
  | aborted => cases ho₂
  | exited code out fsInit =>
      rcases ho₂ with ⟨rfl, rfl, hdir, hpub⟩
      refine ⟨fsInit, rfl, fun c rc => ?_⟩
      dsimp only
      set stA1 : PqParty := { stA0Of tA tB with session := some (x, g) }
      set dirA1 := cliKeygenReadBack (cliKeygenPartyPaths .A 8) fsInit
      have hstep : PqStep X0 realPEParams (stA0Of tA tB) stA1 :=
        (pqStep_of_initiateState_eq_some (stA0Of tA tB) rfl rfl (kgBundleFields8 tB)
          (by simp [CryptoVerification.SignalSession.PqParty.trusts, stA0Of, kgBundleFields8])
          t x g hinitState).1
      have hwf1 : PqxdhPartyInSpecDomain realPEParams stA1 :=
        (wfPq_step_r3 (stA0Of_inSpecDomain tA tB) hstep (by
          change (stA1.kyberLastResort.map (fun e => e.2.2.length)).sum < 2 ^ 25
          simp [stA1, stA0Of, kgModel8, pqKeygenModel])).1
      have hdirA1_valid : ∀ f ∈ dirA1,
          f.1 ∈ validPaths8 ∧ (Arm64.normalizePath f.1).head? ≠ some "bundle" ∧
          f.2.length ≤ Arm64.MAX_LFS_FILESIZE := by
        intro f hf
        dsimp only [dirA1] at hf
        rw [cliKeygenReadBack, List.mem_filterMap] at hf
        rcases hf with ⟨q, hq, hmap⟩
        cases hfq : fsInit q with
        | none => simp [hfq] at hmap
        | some bs =>
            simp only [hfq, Option.map_some, Option.some.injEq] at hmap
            subst hmap
            have hqv : q ∈ validPaths8 := by
              simpa [List.contains_eq_mem] using
                List.all_eq_true.mp kgOutPaths8_props.2.2.2.2.2 q hq
            have hqnb : (Arm64.normalizePath q).head? ≠ some "bundle" := by
              have hchk : partyPathsA8Lit.all
                  (fun p => !((Arm64.normalizePath p).head? == some "bundle")) = true := by decide
              rw [cliKeygenPartyPaths_A_8_eq] at hq
              simpa [beq_eq_false_iff_ne] using List.all_eq_true.mp hchk q hq
            refine ⟨hqv, hqnb, ?_⟩
            by_cases hpq : isPublicPath q = true
            · have hp2 := (hpub q hpq).2
              rw [hfq] at hp2
              have hlen_dirA : ∀ g ∈ (cliKeygenInitInp (dirAInitOf tA tB)
                  ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t).files,
                  g.1 ∈ validPaths8 ∧ g.2.length ≤ Arm64.MAX_LFS_FILESIZE := by
                have h := (dirAInit_valid_and_fsReadEquiv tA tB t).1.2
                intro g hg
                rw [List.any_eq_false] at h
                have h' := h g hg
                simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
                  not_or, not_not] at h'
                refine ⟨?_, h'.2⟩
                simp only [cliKeygenInitInp, cliKeygenDirInputs, dirAInitOf, List.mem_append,
                  List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with ((⟨hg1, _⟩ | rfl | rfl) | hbf) | rfl
                · have ha := (kgDir8_mem_allPaths_and_len tA g hg1).1
                  simpa [List.contains_eq_mem] using
                    List.all_eq_true.mp kgOutPaths8_props.2.2.2.1 g.1 ha
                · dsimp only; decide
                · dsimp only; decide
                · exact (publicBundle_kg8_files_valid tB g hbf).1
                · dsimp only; decide
              rw [filesOf_valid8_at_valid (fun g hg => (hlen_dirA g hg).1) hqv] at hp2
              cases hfi : (cliKeygenInitInp (dirAInitOf tA tB)
                  ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t).files.reverse.find?
                  (fun e => e.1 == q) with
              | none => simp [hfi] at hp2
              | some e =>
                  simp only [hfi, Option.map_some, Option.some.injEq] at hp2
                  rw [hp2]
                  exact (hlen_dirA e (List.mem_reverse.mp (List.mem_of_find?_eq_some hfi))).2
            · have hpq_f : isPublicPath q = false := by cases h : isPublicPath q <;> simp_all
              by_cases hbk : q = baseKeysFile 1#32
              · subst hbk
                have h2 := hdir.2 1#32
                rw [hfq] at h2
                have hmem_stA1 : (baseKeysFile 1#32, []) ∈ encodeDir realPEParams stA1 := by
                  unfold encodeDir stA1 stA0Of kgModel8 pqKeygenModel
                  simp [CryptoVerification.SignalSession.baseKeysBytes]
                have hst1_val : filesOf ((pqInitInputs realPEParams (stA0Of tA tB)
                    (kgBundleFields8 tB) t).files ++ encodeDir realPEParams stA1)
                    (baseKeysFile 1#32) = some [] := by
                  have hboth : ∀ f ∈ (pqInitInputs realPEParams (stA0Of tA tB)
                      (kgBundleFields8 tB) t).files ++ encodeDir realPEParams stA1,
                      f.1 ∈ validPaths8 := by
                    intro f hf
                    rcases List.mem_append.mp hf with h1 | h2
                    · simp only [pqInitInputs, CryptoVerification.SignalSession.pqInputs,
                        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
                      rcases h1 with (h1a | h1b) | rfl
                      · exact (encodeDir_stA0Of_paths_valid tA tB f h1a).1
                      · exact (publicBundle_kg8_files_valid tB f h1b).1
                      · dsimp only; decide
                    · exact (encodeDir_stA1_paths_valid tA tB x g f h2).1
                  rw [filesOf_valid8_at_valid hboth hqv, List.reverse_append, List.find?_append]
                  have h1 := filesOf_valid8_mem_of_nodup
                    (fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1)
                    (encodeDir_stA1_nodup tA tB x g) hmem_stA1
                  rw [filesOf_valid8_at_valid
                    (fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1) hqv] at h1
                  change ((encodeDir realPEParams stA1).reverse.find?
                    (fun e => e.1 == baseKeysFile 1#32)).map Prod.snd = some [] at h1
                  cases hr : (encodeDir realPEParams stA1).reverse.find?
                      (fun e => e.1 == baseKeysFile 1#32) with
                  | none => rw [hr] at h1; cases h1
                  | some e => rw [hr] at h1; simp only [Option.map_some, Option.some.injEq] at h1; simp [h1]
                rw [hst1_val] at h2
                simp only [Option.getD_some] at h2
                rw [← h2]; simp
              · have hnotbk : ¬ isBaseKeysPath q := by
                  rintro ⟨j, hj⟩
                  by_cases hj1 : j = 1#32
                  · subst hj1
                    exact hbk (validPaths8_norm_inj hqv baseKeysFile_1_in_validPaths8 hj)
                  · exact baseKeysFile_not_mem_validNorm_of_ne_one hj1
                      (hj ▸ List.mem_map.mpr ⟨q, hqv, rfl⟩)
                have h1 := hdir.1 q hpq_f hnotbk
                rw [hfq] at h1
                have hboth : ∀ f ∈ (pqInitInputs realPEParams (stA0Of tA tB)
                    (kgBundleFields8 tB) t).files ++ encodeDir realPEParams stA1,
                    f.1 ∈ validPaths8 := by
                  intro f hf
                  rcases List.mem_append.mp hf with h1 | h2
                  · simp only [pqInitInputs, CryptoVerification.SignalSession.pqInputs,
                      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
                    rcases h1 with (h1a | h1b) | rfl
                    · exact (encodeDir_stA0Of_paths_valid tA tB f h1a).1
                    · exact (publicBundle_kg8_files_valid tB f h1b).1
                    · dsimp only; decide
                  · exact (encodeDir_stA1_paths_valid tA tB x g f h2).1
                rw [filesOf_valid8_at_valid hboth hqv, List.reverse_append, List.find?_append] at h1
                have hq_in_st1 : q ∈ (encodeDir realPEParams stA1).map Prod.fst := by
                  rw [encodeDir_stA1_map_fst]
                  have hchk : partyPathsA8Lit.all (fun s =>
                      isPublicPath s || stA1Paths8.contains s) = true := by decide
                  rw [cliKeygenPartyPaths_A_8_eq] at hq
                  simpa [hpq_f, List.contains_eq_mem] using List.all_eq_true.mp hchk q hq
                cases hfi : (encodeDir realPEParams stA1).reverse.find? (fun e => e.1 == q) with
                | none =>
                    exfalso
                    rcases List.mem_map.mp hq_in_st1 with ⟨e, he, heq⟩
                    exact absurd (beq_iff_eq.mpr heq) (List.find?_eq_none.mp hfi e
                      (List.mem_reverse.mpr he))
                | some e =>
                    simp only [hfi, Option.some_or, Option.map_some, Option.some.injEq] at h1
                    rw [← h1]
                    have heq : e.1 = q :=
                      beq_iff_eq.mp (List.find?_some (p := fun e : String × List (BitVec 8) => e.1 == q) hfi)
                    have hne_bk : ∀ j, e.1 ≠ baseKeysFile j := fun j hEq =>
                      hnotbk ⟨j, by rw [← heq, hEq]⟩
                    exact le_trans
                      ((hwf1.2.1 e (List.mem_reverse.mp (List.mem_of_find?_eq_some hfi))).2 hne_bk)
                      fileCapBytes_le_maxLfs
      have hi₂_valid : ∀ f ∈ (cliKeygenDirInputs dirA1 (.recv (keygenPartyAddress .B)) []
          (keyToBytes32 rc) c).files,
          f.1 ∈ validPaths8 ∧ (Arm64.normalizePath f.1).head? ≠ some "bundle" ∧
          f.2.length ≤ Arm64.MAX_LFS_FILESIZE := by
        intro f hf
        simp only [cliKeygenDirInputs, List.append_nil, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hf
        rcases hf with h1 | rfl
        · exact hdirA1_valid f h1
        · exact ⟨by dsimp only; decide, by dsimp only; decide,
            by simp [keyToBytes32, Arm64.MAX_LFS_FILESIZE]⟩
      have hi₁_valid : ∀ f ∈ (pqRecvInputs realPEParams stA1 c rc).files,
          f.1 ∈ validPaths8 ∧ (Arm64.normalizePath f.1).head? ≠ some "bundle" := by
        intro f hf
        simp only [pqRecvInputs, CryptoVerification.SignalSession.pqInputs, List.append_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with h1 | rfl
        · exact encodeDir_stA1_paths_valid tA tB x g f h1
        · exact ⟨by dsimp only; decide, by dsimp only; decide⟩
      refine ⟨inputsFsValid_of_valid8 (Or.inl rfl)
        (fun f hf => ⟨(hi₂_valid f hf).1, (hi₂_valid f hf).2.2⟩), rfl, rfl, ?_⟩
      refine fsReadEquiv_of_dirReadEquiv_valid8 rfl (Or.inl rfl)
        (fun f hf => (hi₁_valid f hf).1) (fun f hf => (hi₂_valid f hf).1)
        (fun _ => ⟨fun f hf => (hi₁_valid f hf).2, fun f hf => (hi₂_valid f hf).2.1⟩) ?_
      refine ⟨fun p hpubp hbkp => ?_, fun idx => ?_⟩
      · by_cases hmem : Arm64.normalizePath p ∈ validNormPaths8
        · rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
          have hfof : ∀ fl, filesOf fl p = filesOf fl q := fun fl => by
            unfold filesOf fsView; simp [Arm64.FsState.files, Arm64.FsState.getEntry, hqp]
          rw [hfof, hfof, filesOf_valid8_at_valid (fun f hf => (hi₁_valid f hf).1) hq,
            filesOf_valid8_at_valid (fun f hf => (hi₂_valid f hf).1) hq]
          simp only [pqRecvInputs, CryptoVerification.SignalSession.pqInputs, cliKeygenDirInputs,
            List.append_nil, List.reverse_append, List.find?_append]
          cases ([(coinsFile, keyToBytes32 rc)].reverse.find? (fun e => e.1 == q)) with
          | some e => rfl
          | none =>
              simp only [Option.none_or]
              have hpubq : isPublicPath q = false := by unfold isPublicPath at hpubp ⊢; rwa [hqp]
              have hbkq : ¬ isBaseKeysPath q := fun ⟨j, hj⟩ => hbkp ⟨j, hqp.symm.trans hj⟩
              change (List.find? (fun e => e.1 == q) (encodeDir realPEParams stA1).reverse).map
                  Prod.snd = (List.find? (fun e => e.1 == q) dirA1.reverse).map Prod.snd
              rw [← filesOf_valid8_at_valid
                  (fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1) hq,
                ← filesOf_valid8_at_valid (fun f hf => (hdirA1_valid f hf).1) hq]
              by_cases hqp_mem : q ∈ cliKeygenPartyPaths .A 8
              · rw [filesOf_readBack_valid8 (fun s hs => by
                    simpa [List.contains_eq_mem] using
                      List.all_eq_true.mp kgOutPaths8_props.2.2.2.2.2 s hs)
                  kgOutPaths8_props.2.2.2.2.1 fsInit hqp_mem, ← hdir.1 q hpubq hbkq]
                have hboth : ∀ f ∈ (pqInitInputs realPEParams (stA0Of tA tB)
                    (kgBundleFields8 tB) t).files ++ encodeDir realPEParams stA1,
                    f.1 ∈ validPaths8 := by
                  intro f hf
                  rcases List.mem_append.mp hf with h1 | h2
                  · simp only [pqInitInputs, CryptoVerification.SignalSession.pqInputs,
                      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
                    rcases h1 with (h1a | h1b) | rfl
                    · exact (encodeDir_stA0Of_paths_valid tA tB f h1a).1
                    · exact (publicBundle_kg8_files_valid tB f h1b).1
                    · dsimp only; decide
                  · exact (encodeDir_stA1_paths_valid tA tB x g f h2).1
                rw [filesOf_valid8_at_valid hboth hq,
                  filesOf_valid8_at_valid
                    (fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1) hq,
                  List.reverse_append, List.find?_append]
                have hq_in_st1 : q ∈ (encodeDir realPEParams stA1).map Prod.fst := by
                  rw [encodeDir_stA1_map_fst]
                  have hchk : partyPathsA8Lit.all (fun s =>
                      isPublicPath s || stA1Paths8.contains s) = true := by decide
                  rw [cliKeygenPartyPaths_A_8_eq] at hqp_mem
                  simpa [hpubq, List.contains_eq_mem] using List.all_eq_true.mp hchk q hqp_mem
                cases hfi : (encodeDir realPEParams stA1).reverse.find? (fun e => e.1 == q) with
                | none =>
                    exfalso
                    rcases List.mem_map.mp hq_in_st1 with ⟨e, he, heq⟩
                    exact absurd (beq_iff_eq.mpr heq) (List.find?_eq_none.mp hfi e
                      (List.mem_reverse.mpr he))
                | some e => simp
              · rw [filesOf_readBack_valid8_not_mem (fun s hs => by
                    simpa [List.contains_eq_mem] using
                      List.all_eq_true.mp kgOutPaths8_props.2.2.2.2.2 s hs) fsInit hq hqp_mem]
                refine filesOf_valid8_none_of_not_mem
                  (fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1) hq ?_
                intro hm
                have hsub : ∀ s ∈ (encodeDir realPEParams stA1).map Prod.fst,
                    s ∈ cliKeygenPartyPaths .A 8 := by
                  rw [encodeDir_stA1_map_fst, cliKeygenPartyPaths_A_8_eq]
                  have hchk : stA1Paths8.all (fun s => partyPathsA8Lit.contains s) = true := by
                    decide
                  intro s hs; simpa [List.contains_eq_mem] using List.all_eq_true.mp hchk s hs
                exact hqp_mem (hsub q hm)
        · rw [filesOf_valid8_not_mem_validNorm (fun f hf => (hi₁_valid f hf).1) hmem,
            filesOf_valid8_not_mem_validNorm (fun f hf => (hi₂_valid f hf).1) hmem]
      · by_cases h1 : idx = 1#32
        · subst h1
          have hbk_in : baseKeysFile 1#32 ∈ validPaths8 := baseKeysFile_1_in_validPaths8
          have hbk_pp : baseKeysFile 1#32 ∈ cliKeygenPartyPaths .A 8 :=
            baseKeysFile_1_in_partyPathsA8
          have hne_c : (coinsFile == baseKeysFile 1#32) = false := by
            rw [baseKeysFile_1_eq]; decide
          rw [filesOf_valid8_at_valid (fun f hf => (hi₁_valid f hf).1) hbk_in,
            filesOf_valid8_at_valid (fun f hf => (hi₂_valid f hf).1) hbk_in]
          simp only [pqRecvInputs, CryptoVerification.SignalSession.pqInputs, cliKeygenDirInputs,
            List.append_nil, List.reverse_append, List.find?_append, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.find?_cons, List.find?_nil, hne_c,
            Option.none_or]
          rw [← filesOf_valid8_at_valid
              (fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1) hbk_in,
            ← filesOf_valid8_at_valid (fun f hf => (hdirA1_valid f hf).1) hbk_in,
            filesOf_readBack_valid8 (fun s hs => by
                simpa [List.contains_eq_mem] using
                  List.all_eq_true.mp kgOutPaths8_props.2.2.2.2.2 s hs)
              kgOutPaths8_props.2.2.2.2.1 fsInit hbk_pp,
            ← hdir.2 1#32]
          have hmem_st1 : (baseKeysFile 1#32, []) ∈ encodeDir realPEParams stA1 := by
            unfold encodeDir stA1 stA0Of kgModel8 pqKeygenModel
            simp [CryptoVerification.SignalSession.baseKeysBytes]
          have heq1 := filesOf_valid8_mem_of_nodup
            (fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1)
            (encodeDir_stA1_nodup tA tB x g) hmem_st1
          rw [heq1]
          have hboth : ∀ f ∈ (pqInitInputs realPEParams (stA0Of tA tB)
              (kgBundleFields8 tB) t).files ++ encodeDir realPEParams stA1,
              f.1 ∈ validPaths8 := by
            intro f hf
            rcases List.mem_append.mp hf with h1 | h2
            · simp only [pqInitInputs, CryptoVerification.SignalSession.pqInputs,
                List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with (h1a | h1b) | rfl
              · exact (encodeDir_stA0Of_paths_valid tA tB f h1a).1
              · exact (publicBundle_kg8_files_valid tB f h1b).1
              · dsimp only; decide
            · exact (encodeDir_stA1_paths_valid tA tB x g f h2).1
          rw [filesOf_valid8_at_valid hboth hbk_in, List.reverse_append, List.find?_append]
          rw [filesOf_valid8_at_valid
            (fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1) hbk_in] at heq1
          change ((encodeDir realPEParams stA1).reverse.find?
            (fun e => e.1 == baseKeysFile 1#32)).map Prod.snd = some [] at heq1
          cases hr : (encodeDir realPEParams stA1).reverse.find?
              (fun e => e.1 == baseKeysFile 1#32) with
          | none => rw [hr] at heq1; cases heq1
          | some e => rw [hr] at heq1; simp only [Option.map_some, Option.some.injEq] at heq1; simp [heq1]
        · have hnot := baseKeysFile_not_mem_validNorm_of_ne_one h1
          rw [filesOf_valid8_not_mem_validNorm (fun f hf => (hi₁_valid f hf).1) hnot,
            filesOf_valid8_not_mem_validNorm (fun f hf => (hi₂_valid f hf).1) hnot]

/-! ## 4. Probability Helpers: Uniform Byte Sweep & X25519 Collision Bound -/

private theorem uniform_fin256_miss_bound (v : BitVec 8) (q : ℝ≥0∞)
    (g : Fin 256 → ProbComp Bool)
    (hHit : ∀ r : Fin 256, (∃ j < 64, BitVec.ofNat 8 ((r.val + j) % 256) = v) →
      𝒟[g r] {false} = 0)
    (hLe : ∀ r : Fin 256, 𝒟[g r] {false} ≤ q) :
    𝒟[(query (spec := unifSpec) 255 : ProbComp (Fin 256)) >>= g] {false} ≤ (3 / 4 : ℝ≥0∞) * q := by
  have hunif : (query (spec := unifSpec) 255 : ProbComp (Fin 256)) = ($ᵗ Fin 256) := rfl
  let : MeasurableSpace (Fin 256) := ⊤
  rw [hunif, evalDist_bind_of_discrete,
    Measure.bind_apply (MeasurableSet.singleton false) Measurable.of_discrete.aemeasurable,
    lintegral_fintype]
  let hit : Fin 256 → Bool := fun r =>
    (List.range 64).any fun j => BitVec.ofNat 8 ((r.val + j) % 256) == v
  have hhit_iff : ∀ r : Fin 256,
      hit r = true ↔ ∃ j < 64, BitVec.ofNat 8 ((r.val + j) % 256) = v := fun r => by
    simp only [hit, List.any_eq_true, List.mem_range, beq_iff_eq]
  have hterm : ∀ r : Fin 256,
      𝒟[g r] {false} * 𝒟[($ᵗ Fin 256 : ProbComp (Fin 256))] {r} ≤
        if hit r = true then 0 else (1 / 256 : ℝ≥0∞) * q := by
    intro r
    split_ifs with hh
    · rw [hHit r ((hhit_iff r).mp hh), zero_mul]
    · have hp : 𝒟[($ᵗ Fin 256 : ProbComp (Fin 256))] {r} = 1 / 256 := by
        simp [Fintype.card_fin, one_div]
      rw [hp, mul_comm]
      exact mul_le_mul_of_nonneg_left (hLe r) zero_le
  refine (Finset.sum_le_sum fun r _ => hterm r).trans ?_
  have hsum : (∑ r : Fin 256, if hit r = true then (0 : ℝ≥0∞) else (1 / 256 : ℝ≥0∞) * q) =
      ((Finset.univ.filter fun r : Fin 256 => ¬ hit r = true).card : ℝ≥0∞) *
        ((1 / 256 : ℝ≥0∞) * q) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hcard : (Finset.univ.filter fun r : Fin 256 => ¬ hit r = true).card = 192 := by
    have hbij : (Finset.univ.filter fun r : Fin 256 => ¬ hit r = true).card =
        (Finset.univ : Finset (Fin 192)).card := by
      refine Finset.card_bij
        (fun r hr =>
          ⟨(v.toNat + 256 - r.val) % 256 - 64, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhit_iff] at hr
            have hge : 64 ≤ (v.toNat + 256 - r.val) % 256 := by
              by_contra hlt
              push Not at hlt
              apply hr
              refine ⟨(v.toNat + 256 - r.val) % 256, hlt, ?_⟩
              apply BitVec.eq_of_toNat_eq
              have hv := v.isLt; have hrlt := r.isLt
              simp only [BitVec.toNat_ofNat]; omega
            omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ h => ?_) (fun k _ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhit_iff] at hr₁ hr₂
        have hge : ∀ r : Fin 256, (¬ ∃ j < 64, BitVec.ofNat 8 ((r.val + j) % 256) = v) →
            64 ≤ (v.toNat + 256 - r.val) % 256 := by
          intro r hr; by_contra hlt; push Not at hlt; apply hr
          refine ⟨(v.toNat + 256 - r.val) % 256, hlt, ?_⟩
          apply BitVec.eq_of_toNat_eq; have hv := v.isLt; have hrlt := r.isLt
          simp only [BitVec.toNat_ofNat]; omega
        have hge1 := hge r₁ hr₁; have hge2 := hge r₂ hr₂
        have hval := congrArg Fin.val h; dsimp only at hval
        apply Fin.ext; have hv := v.isLt; have h1 := r₁.isLt; have h2 := r₂.isLt; omega
      · refine ⟨⟨(v.toNat + 256 - (k.val + 64)) % 256, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhit_iff]
          rintro ⟨j, hj, heq⟩
          have htn := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at htn
          have hv := v.isLt; have hklt := k.isLt; omega
        · apply Fin.ext; have hv := v.isLt; have hklt := k.isLt; dsimp only; omega
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [hcard, ← mul_assoc]
  have h192 : (192 : ℝ≥0∞) * (1 / 256 : ℝ≥0∞) = 3 / 4 := by
    rw [mul_one_div, show (192 : ℝ≥0∞) = 3 * 64 by norm_num,
      show (256 : ℝ≥0∞) = 4 * 64 by norm_num,
      ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
  rw [Nat.cast_ofNat, h192]

private def splitVec160 (t : List.Vector (BitVec 8) 160) :
    List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 128 :=
  (⟨t.toList.take 32, by simp⟩, ⟨t.toList.drop 32, by simp⟩)

private def joinVec160 (p : List.Vector (BitVec 8) 32 × List.Vector (BitVec 8) 128) :
    List.Vector (BitVec 8) 160 :=
  ⟨p.1.toList ++ p.2.toList, by simp⟩

private theorem bijective_splitVec160 : Function.Bijective splitVec160 := by
  refine Function.bijective_iff_has_inverse.mpr ⟨joinVec160, ?_, ?_⟩
  · intro t; apply Subtype.ext; simp [joinVec160, splitVec160]
  · intro ⟨a, b⟩; apply Prod.ext <;> apply Subtype.ext <;> simp [splitVec160, joinVec160]

private theorem tapeEkASk_coll_one (target : SignalPqxdh.Bytes) :
    𝒟[do
        let t ← ($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)
        pure (P0.x25519Base (tapeEkASk t) == target)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 250 := by
  have h1 :
      (do
        let t ← ($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)
        pure (P0.x25519Base (tapeEkASk t) == target)) =ᵈ
      (do
        let sk ← SignalPqxdh.sampleScalar32
        pure (P0.x25519Base sk == target)) := by
    have heq : (fun t : List.Vector (BitVec 8) 160 =>
        (pure (P0.x25519Base (tapeEkASk t) == target) : ProbComp Bool)) =
        (fun t => pure (P0.x25519Base (vecU8 (splitVec160 t).1) == target)) := rfl
    rw [heq]
    have hb1 := evalDistEq_uniformSample_bind_of_bijective bijective_splitVec160
      (fun p => (pure (P0.x25519Base (vecU8 p.1) == target) : ProbComp Bool))
    have hb2 := EvalDistEq.bind_left
      (evalDistEq_uniformSample_prod
        (α := List.Vector (BitVec 8) 32) (β := List.Vector (BitVec 8) 128))
      (fun p => (pure (P0.x25519Base (vecU8 p.1) == target) : ProbComp Bool))
    simp only [bind_assoc, pure_bind] at hb2
    have hb3 : (($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) >>= fun a =>
        ($ᵗ List.Vector (BitVec 8) 128 : ProbComp _) >>= fun _ =>
          pure (P0.x25519Base (vecU8 a) == target)) =ᵈ
        (($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) >>= fun a =>
          pure (P0.x25519Base (vecU8 a) == target)) := by
      refine EvalDistEq.bind_right _ fun a => ?_
      exact EvalDistEq.of_evalDist_eq (by simp)
    exact hb1.trans (hb2.trans (hb3.trans (evalDistEq_vecU8_32_sampleScalar32
      (fun sk => pure (P0.x25519Base sk == target)))))
  rw [h1.evalDist_eq]
  have hmono :
      𝒟[do let sk ← SignalPqxdh.sampleScalar32; pure (P0.x25519Base sk == target)] {true} ≤
      𝒟[do let sk ← SignalPqxdh.sampleScalar32
           pure (realPow8 (P0.x25519Base sk) == realPow8 target)] {true} :=
    evalDist_bind_mono_prob _ _ _ (MeasurableSet.singleton true) fun sk => by
      by_cases he : P0.x25519Base sk = target <;> simp [he]
  exact hmono.trans (realX25519_ec_coll_bound_ennreal X0 target)

private theorem tapeEkASk_coll_list (targets : List SignalPqxdh.Bytes) :
    𝒟[do
        let t ← ($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)
        pure (targets.any (fun y => y == P0.x25519Base (tapeEkASk t)))] {true} ≤
      (targets.length : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) := by
  induction targets with
  | nil => simp
  | cons hd tl ih =>
      let : MeasurableSpace (List.Vector (BitVec 8) 160) := ⊤
      have hle : ∀ t : List.Vector (BitVec 8) 160,
          𝒟[(pure ((hd :: tl).any (fun y => y == P0.x25519Base (tapeEkASk t))) :
            ProbComp Bool)] {true} ≤
          𝒟[(pure (P0.x25519Base (tapeEkASk t) == hd) : ProbComp Bool)] {true} +
          𝒟[(pure (tl.any (fun y => y == P0.x25519Base (tapeEkASk t))) :
            ProbComp Bool)] {true} := by
        intro t
        simp only [List.any_cons]
        by_cases h1 : hd = P0.x25519Base (tapeEkASk t)
        · simp [h1.symm]
        · have hb1 : (hd == P0.x25519Base (tapeEkASk t)) = false := beq_eq_false_iff_ne.mpr h1
          have hb2 : (P0.x25519Base (tapeEkASk t) == hd) = false :=
            beq_eq_false_iff_ne.mpr (Ne.symm h1)
          simp [hb1, hb2]
      rw [evalDist_bind_of_discrete,
        Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable]
      calc ∫⁻ t, 𝒟[(pure ((hd :: tl).any (fun y => y == P0.x25519Base (tapeEkASk t))) :
                ProbComp Bool)] {true} ∂𝒟[($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)]
          ≤ ∫⁻ t, (𝒟[(pure (P0.x25519Base (tapeEkASk t) == hd) : ProbComp Bool)] {true} +
                𝒟[(pure (tl.any (fun y => y == P0.x25519Base (tapeEkASk t))) :
                ProbComp Bool)] {true}) ∂𝒟[($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)] :=
            lintegral_mono hle
        _ = (∫⁻ t, 𝒟[(pure (P0.x25519Base (tapeEkASk t) == hd) : ProbComp Bool)] {true}
              ∂𝒟[($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)]) +
            (∫⁻ t, 𝒟[(pure (tl.any (fun y => y == P0.x25519Base (tapeEkASk t))) :
              ProbComp Bool)] {true} ∂𝒟[($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)]) :=
            lintegral_add_left Measurable.of_discrete _
        _ = 𝒟[do let t ← ($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)
                 pure (P0.x25519Base (tapeEkASk t) == hd)] {true} +
            𝒟[do let t ← ($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)
                 pure (tl.any (fun y => y == P0.x25519Base (tapeEkASk t)))] {true} := by
            rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete,
              Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable,
              Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable]
        _ ≤ 1 / (2 : ℝ≥0∞) ^ 250 + (tl.length : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) :=
            add_le_add (tapeEkASk_coll_one hd) ih
        _ = ((hd :: tl).length : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) := by
            simp [add_mul, add_comm]

private theorem bind_tape160_miss_bound (targets : List SignalPqxdh.Bytes) (q : ℝ≥0∞)
    (f : List.Vector (BitVec 8) 160 → ProbComp Bool)
    (hGood : ∀ t, targets.any (fun y => y == P0.x25519Base (tapeEkASk t)) = false →
      𝒟[f t] {false} ≤ q) :
    𝒟[($ᵗ List.Vector (BitVec 8) 160 : ProbComp _) >>= f] {false} ≤
      (targets.length : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) + q := by
  let : MeasurableSpace (List.Vector (BitVec 8) 160) := ⊤
  rw [evalDist_bind_of_discrete,
    Measure.bind_apply (MeasurableSet.singleton false) Measurable.of_discrete.aemeasurable]
  have hle : ∀ t, 𝒟[f t] {false} ≤
      𝒟[(pure (targets.any (fun y => y == P0.x25519Base (tapeEkASk t))) :
        ProbComp Bool)] {true} + q := by
    intro t
    cases h : targets.any (fun y => y == P0.x25519Base (tapeEkASk t)) with
    | true =>
        simp only [evalDist_pure, Measure.dirac_apply' _ (MeasurableSet.singleton true),
          Set.indicator_of_mem (Set.mem_singleton true), Pi.one_apply]
        exact le_trans prob_le_one le_self_add
    | false =>
        simp only [evalDist_pure, Measure.dirac_apply' _ (MeasurableSet.singleton true),
          Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)), zero_add]
        exact hGood t h
  calc ∫⁻ t, 𝒟[f t] {false} ∂𝒟[($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)]
      ≤ ∫⁻ t, (𝒟[(pure (targets.any (fun y => y == P0.x25519Base (tapeEkASk t))) :
            ProbComp Bool)] {true} + q) ∂𝒟[($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)] :=
        lintegral_mono hle
    _ = (∫⁻ t, 𝒟[(pure (targets.any (fun y => y == P0.x25519Base (tapeEkASk t))) :
          ProbComp Bool)] {true} ∂𝒟[($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)]) +
        ∫⁻ _, q ∂𝒟[($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)] :=
        lintegral_add_left Measurable.of_discrete _
    _ = 𝒟[do let t ← ($ᵗ List.Vector (BitVec 8) 160 : ProbComp _)
             pure (targets.any (fun y => y == P0.x25519Base (tapeEkASk t)))] {true} + q := by
        rw [evalDist_bind_of_discrete,
          Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable,
          lintegral_const, measure_univ, mul_one]
    _ ≤ (targets.length : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) + q :=
        add_le_add (tapeEkASk_coll_list targets) le_rfl

private theorem evalDist_bind_eq_zero_of_support {α : Type} (m : ProbComp α)
    (f : α → ProbComp Bool) (h : ∀ x ∈ support m, 𝒟[f x] {false} = 0) :
    𝒟[m >>= f] {false} = 0 := by
  refine le_antisymm ?_ zero_le
  calc 𝒟[m >>= f] {false}
      ≤ 𝒟[m >>= fun _ => (pure true : ProbComp Bool)] {false} :=
        evalDist_bind_mono_prob_of_support m f _ (MeasurableSet.singleton false) fun x hx => by
          rw [h x hx]; exact zero_le
    _ = 0 := by
        rw [OracleComp.evalDist_bind_const, evalDist_pure,
          Measure.dirac_apply' _ (MeasurableSet.singleton false)]
        simp

private theorem evalDist_bind_le_of_support {α : Type} (m : ProbComp α)
    (f : α → ProbComp Bool) (q : ℝ≥0∞) (h : ∀ x ∈ support m, 𝒟[f x] {false} ≤ q) :
    𝒟[m >>= f] {false} ≤ q := by
  classical
  let f' : α → ProbComp Bool := fun x => if x ∈ support m then f x else pure true
  have hm : m >>= f = m >>= f' :=
    bind_congr_of_forall_mem_support m fun x hx => by dsimp only [f']; simp [hx]
  rw [hm]
  let : MeasurableSpace α := ⊤
  rw [evalDist_bind_of_discrete,
    Measure.bind_apply (MeasurableSet.singleton false) Measurable.of_discrete.aemeasurable]
  calc ∫⁻ x, 𝒟[f' x] {false} ∂𝒟[m]
      ≤ ∫⁻ _, q ∂𝒟[m] := lintegral_mono fun x => by
        dsimp only [f']
        split_ifs with hx
        · exact h x hx
        · rw [evalDist_pure, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
          simp
    _ = q * 𝒟[m] Set.univ := lintegral_const q
    _ ≤ q * 1 := mul_le_mul_of_nonneg_left prob_le_one zero_le
    _ = q := mul_one q

/-! ## 5. Game State Invariant, 3-Session Execution & Advantage Lower Bound -/

/-- Exact subset of `MutantVerifyMacSkipTotalSpec` exercised by `verifyMacSkipAdv 1`. -/
private def MutantVerifyMacSkipGameRun (run : CliRun) : Prop :=
  (∀ t : KeygenTape8,
    run (pqKeygenInputs .B 8 t) = some (pqKeygenExpectedOutcome realPEParams .B 8 t)) ∧
  (∀ (tA tB : KeygenTape8) (t : List.Vector (BitVec 8) initiateTapeLen),
    let i₁ := pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t
    let i₂ := cliKeygenInitInp (dirAInitOf tA tB)
      ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t
    ∃ o₂, run i₂ = some o₂ ∧
      OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
        (pqxdhExpectedOutcome realPEParams i₁
          (pqInitModel X0 realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t)) o₂) ∧
  (∀ (tA tB : KeygenTape8) (t : List.Vector (BitVec 8) initiateTapeLen)
      (x : RecordExtras) (g : GhostState CryptoVerification.E2E.Bytes)
      (fsInit : String → Option (List (BitVec 8))) (rc : BitVec 256),
    initiateState X0 realPEParams .A (stA0Of tA tB).me (kgBundleFields8 tB) t = some (x, g) →
    OutcomeDirReadEquiv
      (filesOf (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files)
      (filesOf (cliKeygenInitInp (dirAInitOf tA tB)
        ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t).files)
      (pqxdhExpectedOutcome realPEParams
        (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t)
        (pqInitModel X0 realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t))
      (.exited 0 [] fsInit) →
    ∃ pt fs',
      run (cliKeygenDirInputs (cliKeygenReadBack (cliKeygenPartyPaths .A 8) fsInit)
        (.recv (keygenPartyAddress .B)) [] (keyToBytes32 rc)
        (forgedWhisper (forgedWhisperWinByte g.session))) = some (.exited 0 pt fs'))

private theorem gameRun_of_totalSpec {run : CliRun} (h : MutantVerifyMacSkipTotalSpec run) :
    MutantVerifyMacSkipGameRun run := by
  refine ⟨h.1, fun tA tB t => ?_, fun tA tB t x g fsInit rc hinitS ho => ?_⟩
  · have hv := dirAInit_valid_and_fsReadEquiv tA tB t
    exact h.2.1 X0 (stA0Of tA tB) (stA0Of_inSpecDomain tA tB) rfl rfl (kgBundleFields8 tB) t
      _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
  · have hmod : pqInitModel X0 realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t =
        some (some ({ stA0Of tA tB with session := some (x, g) }, [])) := by
      unfold pqInitModel
      have htrust : (stA0Of tA tB).trusts ⟨⟨(kgBundleFields8 tB).idPub⟩⟩ = true := by
        simp [CryptoVerification.SignalSession.PqParty.trusts, stA0Of, kgBundleFields8]
      rw [htrust]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hparty : (stA0Of tA tB).party = .A := rfl
      rw [hparty, hinitS]
      rfl
    obtain ⟨fs', hEq, hrecv⟩ := dirA1_valid_and_fsReadEquiv tA tB t x g hmod hinitS ho
    injection hEq with _ _ hfsEq
    subst hfsEq
    have hr := hrecv (forgedWhisper (forgedWhisperWinByte g.session)) rc
    exact h.2.2 X0 (stA0Of tA tB) { stA0Of tA tB with session := some (x, g) } x g
      (kgBundleFields8 tB) t (stA0Of_inSpecDomain tA tB) rfl rfl hmod rfl rc _
      hr.1 hr.2.1 hr.2.2.1 hr.2.2.2

private theorem stateT_run_lift {σ : Type} {m : Type → Type} [Monad m] {α : Type}
    (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

private theorem stateT_run_liftM {σ : Type} {m : Type → Type} [Monad m] {α : Type}
    (x : m α) (s : σ) :
    (liftM x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

private noncomputable abbrev implOf (run : CliRun) (b : Bool) :=
  cliDrvImplKeygenM benchmarkSetup 1 P0 (cliKeygenRunPure run) benchmarkQep x25519DecT x25519EncT
    CryptoVerification.E2E.bhNoExtWithSpqr (fun _ _ _ _ _ => some b)

private structure SessionInv (tA tB : KeygenTape8) (nSess : ℕ)
    (ds : KeygenCliDriverState benchmarkSetup 1)
    (st : SignalPqxdh.KeyIndState benchmarkSetup) : Prop where
  prins_eq : ds.prins = [(prin1, toU8 (kgIdPubVec8 tB).toList),
    (prin0, toU8 (kgIdPubVec8 tA).toList)]
  bundles_eq : ds.bundles =
    [((prin1, spkIdx0), (toU8 (kgSpkPubVec8 tB).toList, toU8 (kgKlrPubVec8 tB).toList))]
  prinDirs_eq : ds.prinDirs = [(prin1, kgDir8 tB), (prin0, kgDir8 tA)]
  prinRegIds_eq : ds.prinRegIds = [(prin1, kgRegId8 tB), (prin0, kgRegId8 tA)]
  corrPrins_nil : ds.corrPrins = []
  revealedSpks_nil : ds.revealedSpks = []
  consumedOpks_nil : ds.consumedOpks = []
  insts_len : ds.insts.length = nSess
  instMeta_len : ds.instMeta.length = nSess
  insts_sids : ∀ bi ∈ ds.insts, ∃ s : Fin benchmarkSetup.N_send_no_opk,
    s.val < nSess ∧ bi.sid = .sendNoOPK prin0 s
  sends_sids : ∀ e ∈ ds.sends, ∃ s : Fin benchmarkSetup.N_send_no_opk,
    s.val < nSess ∧ e.1 = .sendNoOPK prin0 s
  st_secb : st.secb = true
  st_prins : st.principals =
    [(1, { secIKA0 := toU8 (kgIdPriv8 tB).toList, ikAPk := toU8 (kgIdPubVec8 tB).toList,
           secIKAsign := toU8 (kgIdPriv8 tB).toList, ikSignPk := toU8 (kgIdPubVec8 tB).toList,
           corrupted := false }),
     (0, { secIKA0 := toU8 (kgIdPriv8 tA).toList, ikAPk := toU8 (kgIdPubVec8 tA).toList,
           secIKAsign := toU8 (kgIdPriv8 tA).toList, ikSignPk := toU8 (kgIdPubVec8 tA).toList,
           corrupted := false })]
  st_spk : ∃ rev : Bool, st.spkBundles =
    [((1, 0), { spkSk := toU8 (kgSpkPriv8 tB).toList, spkPk := toU8 (kgSpkPubVec8 tB).toList,
                spkSig := toU8 (kgSpkSig8 tB).toList, pqspkSk := toU8 (kgKlrSecVec8 tB).toList,
                pqspkPk := toU8 (kgKlrPubVec8 tB).toList, pqspkSig := toU8 (kgKlrSig8 tB).toList,
                revealed := rev })]
  st_resp_nil : st.respSessions = []
  st_sessions_sids : ∀ e ∈ st.sessions, ∃ s : Fin benchmarkSetup.N_send_no_opk,
    s.val < nSess ∧ e.sid = .sendNoOPK prin0 s
  st_sessions_fresh : ∀ e ∈ st.sessions,
    e.fresh = true ∧ e.revealed = false ∧ e.peerIkPk = toU8 (kgIdPubVec8 tB).toList

private structure FreshOnlyInv (tA tB : KeygenTape8)
    (st : SignalPqxdh.KeyIndState benchmarkSetup) : Prop where
  st_prins : st.principals =
    [(1, { secIKA0 := toU8 (kgIdPriv8 tB).toList, ikAPk := toU8 (kgIdPubVec8 tB).toList,
           secIKAsign := toU8 (kgIdPriv8 tB).toList, ikSignPk := toU8 (kgIdPubVec8 tB).toList,
           corrupted := false }),
     (0, { secIKA0 := toU8 (kgIdPriv8 tA).toList, ikAPk := toU8 (kgIdPubVec8 tA).toList,
           secIKAsign := toU8 (kgIdPriv8 tA).toList, ikSignPk := toU8 (kgIdPubVec8 tA).toList,
           corrupted := false })]
  st_resp_nil : st.respSessions = []
  st_sessions_fresh : ∀ e ∈ st.sessions,
    e.fresh = true ∧ e.revealed = false ∧ e.peerIkPk = toU8 (kgIdPubVec8 tB).toList

private theorem allTestedSessionsFresh_of_freshOnly {tA tB : KeygenTape8}
    {st : SignalPqxdh.KeyIndState benchmarkSetup} (h : FreshOnlyInv tA tB st) :
    allTestedSessionsFresh P0 st = true := by
  unfold allTestedSessionsFresh
  rw [h.st_resp_nil]
  simp only [List.all_nil, Bool.and_true, List.all_eq_true]
  intro e he
  obtain ⟨hf, hr, hpk⟩ := h.st_sessions_fresh e he
  by_cases ht : e.tested = true
  · simp only [ht, Bool.not_true, Bool.false_or]
    unfold SignalPqxdh.isKeyIndInitStillFresh SignalPqxdh.keyIndInitCorruptionClause
    rw [h.st_prins]
    simp only [hf, hr, Bool.not_false, ↓reduceIte, Bool.true_and]
    unfold SignalPqxdh.isHonestUncorruptedPeer SignalPqxdh.findHonestPrincipal
    simp [hpk]
  · simp [ht]

private theorem sessionInv_to_freshOnly {tA tB : KeygenTape8} {nSess : ℕ}
    {ds : KeygenCliDriverState benchmarkSetup 1}
    {st : SignalPqxdh.KeyIndState benchmarkSetup} (h : SessionInv tA tB nSess ds st) :
    FreshOnlyInv tA tB st :=
  ⟨h.st_prins, h.st_resp_nil, h.st_sessions_fresh⟩

private theorem cliKeygenReceiveM_pure (run : CliRun) (l : ℕ) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (s : KeygenCliPartyState)
    (c : CryptoVerification.E2E.Bytes) (rc : BitVec 256) :
    ∃ r, cliKeygenReceiveM (cliKeygenRunPure run) l regIdA hdr s c rc = pure r := by
  unfold cliKeygenReceiveM cliKeygenRecvM cliKeygenRunPure
  dsimp only
  cases s.bin.party
  · try dsimp only
    split_ifs <;> (try simp only [map_pure]) <;> exact ⟨_, rfl⟩
  · try dsimp only
    split_ifs <;> (try cases CryptoVerification.E2E.bhDecodePreKeyMsgE c) <;>
      (try dsimp only) <;> (try split_ifs) <;> (try simp only [map_pure]) <;> exact ⟨_, rfl⟩

private theorem inject_step_preserves_st_and_won (run : CliRun) (b : Bool) (idx : ℕ) (v : BitVec 8)
    (ds : KeygenCliDriverState benchmarkSetup 1)
    (st : SignalPqxdh.KeyIndState benchmarkSetup) :
    ∀ x ∈ support (((implOf run b (.inr (idx, .inl (.inr (.A, forgedWhisper v))))).run ds).run st),
      x.2 = st ∧
      (keygenDriverSomeInstanceWon ds b = true → keygenDriverSomeInstanceWon x.1.2 b = true) := by
  intro x hx
  unfold implOf cliDrvImplKeygenM at hx
  dsimp only [QueryImpl.add_apply, cliDrvSMKeygenM] at hx
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
  split_ifs at hx with hcl
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact ⟨rfl, id⟩
  · cases hbi : ds.insts[idx]? with
    | none =>
        simp only [hbi, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; exact ⟨rfl, id⟩
    | some bi =>
        cases him : ds.instMeta[idx]? with
        | none =>
            simp only [hbi, him, StateT.run_pure, support_pure,
              Set.mem_singleton_iff] at hx
            subst hx; exact ⟨rfl, id⟩
        | some im =>
            have hnotBob : CryptoVerification.E2E.bhIsBobRecvSMQuery
                (ℓ := 1) (PQC := BitVec 512) (.inl (.inr (.A, forgedWhisper v))) = false := rfl
            simp only [hbi, him, hnotBob, Bool.and_false, Bool.false_and] at hx
            cases hgs : bi.gs with
            | none =>
                simp only [hgs, CryptoVerification.E2E.bhNoExtWithSpqr] at hx
                subst hx; exact ⟨rfl, id⟩
            | some gs =>
                have hnotPrekey :
                    ((forgedWhisper v).head? == some CryptoVerification.SignalSession.msgTypePreKey) =
                      false := rfl
                simp only [hgs, CryptoVerification.E2E.cliStepLocalSMKeygenM,
                  hnotPrekey, Bool.false_eq_true,
                  ↓reduceIte, CryptoVerification.E2E.cliRunStdSMKeygenM,
                  CryptoVerification.E2E.cliOracleImplRM, QueryImpl.add_apply,
                  CryptoVerification.E2E.injectRM, stateT_run_lift, StateT.run_bind,
                  StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc] at hx
                have hwon_set : ∀ (gs' : GameState KeygenCliPartyState (CryptoGames.CBC.Plain 1)
                    CryptoVerification.E2E.Bytes) (im' : CryptoVerification.E2E.ModelDriverInstanceMeta benchmarkSetup),
                    (gs.b = b → gs.win = true → gs'.b = b ∧ gs'.win = true) →
                    keygenDriverSomeInstanceWon ds b = true →
                    keygenDriverSomeInstanceWon
                      { ds with insts := ds.insts.set idx { bi with gs := some gs' },
                                instMeta := ds.instMeta.set idx im' } b = true := by
                  intro gs' im' hkeep hwon
                  unfold keygenDriverSomeInstanceWon at hwon ⊢
                  rw [List.any_eq_true] at hwon ⊢
                  rcases hwon with ⟨bj, hbj_mem, hbj_win⟩
                  rcases List.getElem_of_mem hbj_mem with ⟨j, hj, rfl⟩
                  by_cases hje : j = idx
                  · subst hje
                    have hbj_eq : ds.insts[j] = bi := by
                      have h1 : ds.insts[j]? = some ds.insts[j] := List.getElem?_eq_getElem hj
                      rw [hbi] at h1; exact Option.some.inj h1.symm
                    rw [hbj_eq, hgs] at hbj_win
                    simp only [Bool.and_eq_true, beq_iff_eq] at hbj_win
                    refine ⟨{ bi with gs := some gs' }, ?_, ?_⟩
                    · refine List.mem_of_getElem? (i := j) ?_
                      rw [List.getElem?_set_self (by omega)]
                    · obtain ⟨h1, h2⟩ := hkeep hbj_win.1 hbj_win.2
                      simp [h1, h2]
                  · refine ⟨ds.insts[j], ?_, hbj_win⟩
                    refine List.mem_of_getElem? (i := j) ?_
                    rw [List.getElem?_set_ne (Ne.symm hje), List.getElem?_eq_getElem hj]
                split_ifs at hx with hskip
                · simp only [StateT.run_pure, pure_bind, support_pure,
                    Set.mem_singleton_iff] at hx
                  subst hx
                  exact ⟨rfl, hwon_set gs _ (fun h1 h2 => ⟨h1, h2⟩)⟩
                · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hskip
                  have hgw : gs.win = false := by cases hg : gs.win <;> simp_all
                  simp only [StateT.run_bind, stateT_run_lift, pure_bind,
                    bind_assoc, MonadAttach.mem_support_bind] at hx
                  rcases hx with ⟨rc, _, hx⟩
                  obtain ⟨rval, hrval⟩ := cliKeygenReceiveM_pure run 1 bi.regIdA bi.hdr
                    (gs.st .A) (forgedWhisper v) rc
                  dsimp only [cliKeygenSchemeM] at hx
                  rw [hrval] at hx
                  simp only [support_pure, Set.mem_singleton_iff] at hx
                  rcases hx with ⟨a, rfl, a1, ha1, rfl⟩
                  cases a with
                  | none =>
                      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at ha1
                      subst ha1
                      exact ⟨rfl, hwon_set gs _ (fun _ h2 => by simp [hgw] at h2)⟩
                  | some res =>
                      rcases res with ⟨st', t', i', m'⟩
                      dsimp only at ha1
                      split_ifs at ha1 <;>
                        (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                           support_pure, Set.mem_singleton_iff] at ha1;
                         subst ha1; exact ⟨rfl, hwon_set _ _ (fun _ h2 => by simp [hgw] at h2)⟩)

private theorem injectLoop_preserves_won_and_fresh (run : CliRun) (b : Bool) (idx r j k : ℕ)
    (ds : KeygenCliDriverState benchmarkSetup 1)
    (st : SignalPqxdh.KeyIndState benchmarkSetup) :
    ∀ x ∈ support (((simulateQ (implOf run b) (injectLoopFrom 1 idx r j k)).run ds).run st),
      x.2 = st ∧
      (keygenDriverSomeInstanceWon ds b = true → keygenDriverSomeInstanceWon x.1.2 b = true) := by
  induction k generalizing j ds with
  | zero =>
      intro x hx
      simp [injectLoopFrom] at hx; subst hx; exact ⟨rfl, id⟩
  | succ k ih =>
      intro x hx
      unfold injectLoopFrom at hx
      simp only [simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨y, hy, hx⟩
      have hq := inject_step_preserves_st_and_won run b idx _ ds st y
        (by simpa [injectAQ, simulateQ_query] using hy)
      have hrest := ih (j + 1) y.1.2 x (hq.1 ▸ hx)
      exact ⟨hrest.1, fun hw => hrest.2 (hq.2 hw)⟩

private theorem inject_step_fresh_inst (run : CliRun) (hRun : MutantVerifyMacSkipGameRun run)
    (tA tB : KeygenTape8) (t : List.Vector (BitVec 8) initiateTapeLen)
    (x : RecordExtras) (g : GhostState CryptoVerification.E2E.Bytes)
    (fsInit : String → Option (List (BitVec 8)))
    (hinitS : initiateState X0 realPEParams .A (stA0Of tA tB).me (kgBundleFields8 tB) t =
      some (x, g))
    (hoInit : OutcomeDirReadEquiv
      (filesOf (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files)
      (filesOf (cliKeygenInitInp (dirAInitOf tA tB)
        ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t).files)
      (pqxdhExpectedOutcome realPEParams
        (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t)
        (pqInitModel X0 realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t))
      (.exited 0 [] fsInit))
    (b : Bool) (idx : ℕ) (v : BitVec 8)
    (ds : KeygenCliDriverState benchmarkSetup 1)
    (st : SignalPqxdh.KeyIndState benchmarkSetup)
    (hInv : SessionInv tA tB (idx + 1) ds st)
    (bi : KeygenCliInst benchmarkSetup 1) (im : CryptoVerification.E2E.ModelDriverInstanceMeta benchmarkSetup)
    (gs0 : GameState KeygenCliPartyState (CryptoGames.CBC.Plain 1) CryptoVerification.E2E.Bytes)
    (hbi : ds.insts[idx]? = some bi) (him : ds.instMeta[idx]? = some im)
    (hbi_gs : bi.gs = some gs0)
    (hbi_sid : ∃ s : Fin benchmarkSetup.N_send_no_opk, bi.sid = .sendNoOPK prin0 s)
    (him_clean : im.ikACorrAtAccept = false)
    (hgs0_eq : gs0 =
      (cliKeygenSchemeM (cliKeygenRunPure run) 1 bi.regIdA bi.hdr
        { bin := { party := .A,
                   bytes := (fsInit (sessionFile (keygenPartyAddress .B))).getD [],
                   epochs := { epoch := 0, chains := [(⟨kgSpkPubVec8 tB⟩, 0)] } }
          paths := cliKeygenPartyPaths .A 8
          dir := cliKeygenReadBack (cliKeygenPartyPaths .A 8) fsInit }
        (gs0.st .B)).initState () b) :
    ∀ z ∈ support (((implOf run b (.inr (idx, .inl (.inr (.A, forgedWhisper v))))).run ds).run st),
      z.2 = st ∧
      ((z.1.2 = ds ∧ v ≠ forgedWhisperWinByte g.session) ∨
       (keygenDriverSomeInstanceWon z.1.2 b = true ∧ SessionInv tA tB (idx + 1) z.1.2 st)) := by
  intro z hz
  have hclean : keygenDrvInstClean ds idx = true := by
    unfold keygenDrvInstClean
    rw [hbi, him]
    dsimp only
    rw [hInv.revealedSpks_nil, him_clean]
    rcases hbi_sid with ⟨s, hs⟩
    simp [hs, CryptoVerification.E2E.bhDrvSessionInitPrin?]
  unfold implOf cliDrvImplKeygenM at hz
  dsimp only [QueryImpl.add_apply, cliDrvSMKeygenM] at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hclean,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbi, him] at hz
  have hnotBob : CryptoVerification.E2E.bhIsBobRecvSMQuery
      (ℓ := 1) (PQC := BitVec 512) (.inl (.inr (.A, forgedWhisper v))) = false := rfl
  simp only [hnotBob, Bool.and_false, Bool.false_and, hbi_gs] at hz
  have hnotPrekey :
      ((forgedWhisper v).head? == some CryptoVerification.SignalSession.msgTypePreKey) = false := rfl
  simp only [CryptoVerification.E2E.cliStepLocalSMKeygenM, hnotPrekey,
    Bool.false_eq_true, ↓reduceIte,
    CryptoVerification.E2E.cliRunStdSMKeygenM, CryptoVerification.E2E.cliOracleImplRM,
    QueryImpl.add_apply, CryptoVerification.E2E.injectRM, stateT_run_lift,
    StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc] at hz
  have hgs0_win : gs0.win = false := by rw [hgs0_eq]; rfl
  have hgs0_b : gs0.b = b := by rw [hgs0_eq]; rfl
  have hgs0_trans : gs0.trans = [] := by rw [hgs0_eq]; rfl
  have hgs0_tL : gs0.tL = none := by rw [hgs0_eq]; rfl
  have hgs0_comp : gs0.comp = [] := by rw [hgs0_eq]; rfl
  have hgs0_stA : gs0.st .A =
      { bin := { party := .A,
                 bytes := (fsInit (sessionFile (keygenPartyAddress .B))).getD [],
                 epochs := { epoch := 0, chains := [(⟨kgSpkPubVec8 tB⟩, 0)] } }
        paths := cliKeygenPartyPaths .A 8
        dir := cliKeygenReadBack (cliKeygenPartyPaths .A 8) fsInit } := by
    rw [hgs0_eq]; rfl
  have hnot_inT : (gs0.inTransit Party.A.other (forgedWhisper v)).isSome = false := by
    simp [CryptoGames.SM.GameState.inTransit, hgs0_trans]
  have hsafe : gs0.safeInj (2 + 1) = true := by
    simp [CryptoGames.SM.GameState.safeInj, CryptoGames.SM.healedBy, hgs0_tL]
  have hinj : (CryptoVerification.E2E.cliKeygenConfigSpkS (Msg := CryptoGames.CBC.Plain 1)
      x25519DecT x25519EncT).injOK (forgedWhisper v) = true := bhInjOK_forgedWhisper v
  simp only [hgs0_win, hnot_inT, hsafe, hinj, Bool.not_true, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_run_lift, pure_bind, bind_assoc,
    MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨rc, _, hz⟩
  have hmeta_eq : ∀ r, CryptoVerification.E2E.keygenMetaAfterSM (PQC := BitVec 512) ds bi im
      (.inl (.inr (.A, forgedWhisper v))) r = im := by
    intro r
    unfold CryptoVerification.E2E.keygenMetaAfterSM
    have : CryptoVerification.E2E.bhIsBobAcceptSMResp (ℓ := 1) (PQC := BitVec 512)
        (.inl (.inr (.A, forgedWhisper v))) r = false := by
      cases r <;> rfl
    simp [this]
  have hset_im : ds.instMeta.set idx im = ds.instMeta := by
    have hlt : idx < ds.instMeta.length := (List.getElem?_eq_some_iff.mp him).1
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      by_cases hje : j = idx
      · subst hje
        rw [List.getElem_set_self]
        have h1 : ds.instMeta[j]? = some ds.instMeta[j] := List.getElem?_eq_getElem hj2
        rw [him] at h1
        exact Option.some.inj h1
      · exact List.getElem_set_of_ne (Ne.symm hje) im hj1
  have hset_bi : ds.insts.set idx { bi with gs := some gs0 } = ds.insts := by
    have hbi_eq : { bi with gs := some gs0 } = bi := by
      cases bi; dsimp only at hbi_gs ⊢; rw [hbi_gs]
    rw [hbi_eq]
    have hlt : idx < ds.insts.length := (List.getElem?_eq_some_iff.mp hbi).1
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      by_cases hje : j = idx
      · subst hje
        rw [List.getElem_set_self]
        have h1 : ds.insts[j]? = some ds.insts[j] := List.getElem?_eq_getElem hj2
        rw [hbi] at h1
        exact Option.some.inj h1
      · exact List.getElem_set_of_ne (Ne.symm hje) bi hj1
  have hInv_set_win : SessionInv tA tB (idx + 1)
      { ds with insts := ds.insts.set idx { bi with gs := some { gs0 with win := true } },
                instMeta := ds.instMeta } st := by
    refine ⟨hInv.prins_eq, hInv.bundles_eq, hInv.prinDirs_eq, hInv.prinRegIds_eq,
      hInv.corrPrins_nil, hInv.revealedSpks_nil, hInv.consumedOpks_nil,
      by simp [hInv.insts_len], hInv.instMeta_len, ?_, hInv.sends_sids,
      hInv.st_secb, hInv.st_prins, hInv.st_spk, hInv.st_resp_nil, hInv.st_sessions_sids,
      hInv.st_sessions_fresh⟩
    intro bj hbj
    rcases List.getElem_of_mem hbj with ⟨j, hj, rfl⟩
    by_cases hje : j = idx
    · subst hje
      simp only [List.getElem_set_self]
      have hbi_mem : bi ∈ ds.insts := List.mem_of_getElem? hbi
      exact hInv.insts_sids bi hbi_mem
    · rw [List.getElem_set_of_ne (Ne.symm hje)]
      exact hInv.insts_sids _ (List.getElem_mem (by simpa using hj))
  have hwon_win : keygenDriverSomeInstanceWon
      { ds with insts := ds.insts.set idx { bi with gs := some { gs0 with win := true } },
                instMeta := ds.instMeta } b = true := by
    unfold keygenDriverSomeInstanceWon
    rw [List.any_eq_true]
    have hlt : idx < ds.insts.length := (List.getElem?_eq_some_iff.mp hbi).1
    refine ⟨{ bi with gs := some { gs0 with win := true } }, ?_, ?_⟩
    · refine List.mem_of_getElem? (i := idx) ?_
      rw [List.getElem?_set_self hlt]
    · simp [hgs0_b]
  -- Evaluate `cliKeygenReceiveM` on `forgedWhisper v`:
  have hrcv_eval :
      cliKeygenReceiveM (cliKeygenRunPure run) 1 bi.regIdA bi.hdr (gs0.st .A) (forgedWhisper v) rc =
      pure ((cliKeygenAfter .A (cliKeygenPartyPaths .A 8)
        (run (cliKeygenDirInputs (cliKeygenReadBack (cliKeygenPartyPaths .A 8) fsInit)
          (.recv (keygenPartyAddress .B)) [] (keyToBytes32 rc) (forgedWhisper v)))).map
        fun (dir', recB, pt) =>
          let (t', ep') := ({ epoch := 0, chains := [(⟨kgSpkPubVec8 tB⟩, 0)] } :
            CryptoVerification.E2E.EpochGhost).recv forgedRatchetKey
          ({ bin := { party := .A, bytes := recB, epochs := ep' },
             paths := cliKeygenPartyPaths .A 8, dir := dir' },
           t', 1, CryptoGames.Ratchet.padOrTruncatePlain 1 pt)) := by
    unfold cliKeygenReceiveM cliKeygenRecvM cliKeygenRunPure cliKeygenRecvInp
    rw [cliKeygenLenOk_forgedWhisper, hgs0_stA]
    have hhead : ((forgedWhisper v).head? == some CryptoVerification.SignalSession.msgTypePreKey) =
        false := rfl
    have hinner : (bhWireInnerBytes (forgedWhisper v)).map (SignalMessage.tryFrom protoSignalCodec) =
        some (.ok (forgedSignalMessage v)) := by
      have hw : bhWireInnerBytes (forgedWhisper v) = some (forgedSignalMessage v).serialized := rfl
      rw [hw, Option.map_some]
      exact congrArg some (forgedWhisperBody_tryFrom v)
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hhead, map_pure, hinner,
      forgedSignalMessage, BitVec.toNat_ofNat, Option.map_map, Function.comp_def,
      Nat.zero_mod, Nat.zero_add]
    rfl
  dsimp only [cliKeygenSchemeM] at hz
  rw [hrcv_eval] at hz
  simp only [support_pure, Set.mem_singleton_iff] at hz
  rcases hz with ⟨a, rfl, a1, ha1, rfl⟩
  cases hout : run (cliKeygenDirInputs (cliKeygenReadBack (cliKeygenPartyPaths .A 8) fsInit)
      (.recv (keygenPartyAddress .B)) [] (keyToBytes32 rc) (forgedWhisper v)) with
  | none =>
      have hv_ne : v ≠ forgedWhisperWinByte g.session := by
        intro hv; subst hv
        obtain ⟨pt, fs', hok⟩ := hRun.2.2 tA tB t x g fsInit rc hinitS hoInit
        rw [hok] at hout; cases hout
      simp only [hout, cliKeygenAfter, Option.map_none, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at ha1
      subst ha1
      rw [hmeta_eq, hset_im, hset_bi]
      exact ⟨rfl, Or.inl ⟨rfl, hv_ne⟩⟩
  | some o =>
      cases o with
      | aborted =>
          have hv_ne : v ≠ forgedWhisperWinByte g.session := by
            intro hv; subst hv
            obtain ⟨pt, fs', hok⟩ := hRun.2.2 tA tB t x g fsInit rc hinitS hoInit
            rw [hok] at hout; cases hout
          simp only [hout, cliKeygenAfter, Option.map_none, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at ha1
          subst ha1
          rw [hmeta_eq, hset_im, hset_bi]
          exact ⟨rfl, Or.inl ⟨rfl, hv_ne⟩⟩
      | exited code pt fs' =>
          cases code with
          | succ c =>
              have hv_ne : v ≠ forgedWhisperWinByte g.session := by
                intro hv; subst hv
                obtain ⟨pt0, fs0, hok⟩ := hRun.2.2 tA tB t x g fsInit rc hinitS hoInit
                rw [hok] at hout; cases hout
              simp only [hout, cliKeygenAfter, Option.map_none, StateT.run_pure, support_pure,
                Set.mem_singleton_iff] at ha1
              subst ha1
              rw [hmeta_eq, hset_im, hset_bi]
              exact ⟨rfl, Or.inl ⟨rfl, hv_ne⟩⟩
          | zero =>
              -- Accepted! `t' ≤ 1 ≤ benchmarkQep + 1`, `trivial = false`, `injectFull = true` → WIN!
              simp only [hout, cliKeygenAfter, Option.map_some] at ha1
              set ep := ({ epoch := 0, chains := [(⟨kgSpkPubVec8 tB⟩, 0)] } :
                CryptoVerification.E2E.EpochGhost).recv forgedRatchetKey
              have ht_le : ep.1 ≤ 1 := by
                dsimp only [ep, CryptoVerification.E2E.EpochGhost.recv]
                cases hf : ([(⟨kgSpkPubVec8 tB⟩, 0)] : List _).find? (·.1 == forgedRatchetKey) with
                | none => exact le_refl 1
                | some p =>
                    have hp : p = (⟨kgSpkPubVec8 tB⟩, 0) := by
                      simpa using List.mem_of_find?_eq_some hf
                    rw [hp]; exact Nat.zero_le 1
              have hnot_gt : ¬ (benchmarkQep + 1 < ep.1) := by unfold benchmarkQep; omega
              have hnot_triv : gs0.trivial (2 + 1) ⟨Party.A.other, ep.1, 1⟩ = false := by
                simp [CryptoGames.SM.GameState.trivial, hgs0_comp, hgs0_tL, CryptoGames.SM.healedBy]
              have hfull : (CryptoVerification.E2E.cliKeygenConfigSpkS
                  (Msg := CryptoGames.CBC.Plain 1) x25519DecT x25519EncT).base.injectFull ep.1 =
                  true := rfl
              simp only [hnot_gt, ↓reduceIte, hnot_triv, Bool.false_eq_true, hfull, StateT.run_bind,
                StateT.run_set, StateT.run_pure, pure_bind, support_pure,
                Set.mem_singleton_iff] at ha1
              subst ha1
              rw [hmeta_eq, hset_im]
              exact ⟨rfl, Or.inr ⟨hwon_win, hInv_set_win⟩⟩

private theorem injectLoop_fresh_inst (run : CliRun) (hRun : MutantVerifyMacSkipGameRun run)
    (tA tB : KeygenTape8) (t : List.Vector (BitVec 8) initiateTapeLen)
    (x : RecordExtras) (g : GhostState CryptoVerification.E2E.Bytes)
    (fsInit : String → Option (List (BitVec 8)))
    (hinitS : initiateState X0 realPEParams .A (stA0Of tA tB).me (kgBundleFields8 tB) t =
      some (x, g))
    (hoInit : OutcomeDirReadEquiv
      (filesOf (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files)
      (filesOf (cliKeygenInitInp (dirAInitOf tA tB)
        ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t).files)
      (pqxdhExpectedOutcome realPEParams
        (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t)
        (pqInitModel X0 realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t))
      (.exited 0 [] fsInit))
    (b : Bool) (idx r j k : ℕ)
    (ds : KeygenCliDriverState benchmarkSetup 1)
    (st : SignalPqxdh.KeyIndState benchmarkSetup)
    (hInv : SessionInv tA tB (idx + 1) ds st)
    (bi : KeygenCliInst benchmarkSetup 1) (im : CryptoVerification.E2E.ModelDriverInstanceMeta benchmarkSetup)
    (gs0 : GameState KeygenCliPartyState (CryptoGames.CBC.Plain 1) CryptoVerification.E2E.Bytes)
    (hbi : ds.insts[idx]? = some bi) (him : ds.instMeta[idx]? = some im)
    (hbi_gs : bi.gs = some gs0)
    (hbi_sid : ∃ s : Fin benchmarkSetup.N_send_no_opk, bi.sid = .sendNoOPK prin0 s)
    (him_clean : im.ikACorrAtAccept = false)
    (hgs0_eq : gs0 =
      (cliKeygenSchemeM (cliKeygenRunPure run) 1 bi.regIdA bi.hdr
        { bin := { party := .A,
                   bytes := (fsInit (sessionFile (keygenPartyAddress .B))).getD [],
                   epochs := { epoch := 0, chains := [(⟨kgSpkPubVec8 tB⟩, 0)] } }
          paths := cliKeygenPartyPaths .A 8
          dir := cliKeygenReadBack (cliKeygenPartyPaths .A 8) fsInit }
        (gs0.st .B)).initState () b) :
    ∀ z ∈ support (((simulateQ (implOf run b) (injectLoopFrom 1 idx r j k)).run ds).run st),
      z.2 = st ∧
      ((z.1.2 = ds ∧ ∀ j' < k, BitVec.ofNat 8 ((r + (j + j')) % 256) ≠
          forgedWhisperWinByte g.session) ∨
       (keygenDriverSomeInstanceWon z.1.2 b = true ∧ FreshOnlyInv tA tB st)) := by
  induction k generalizing j with
  | zero =>
      intro z hz
      simp [injectLoopFrom] at hz; subst hz
      exact ⟨rfl, Or.inl ⟨rfl, fun _ hj => by omega⟩⟩
  | succ k ih =>
      intro z hz
      unfold injectLoopFrom at hz
      simp only [simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨y, hy, hz⟩
      have hy_step := inject_step_fresh_inst run hRun tA tB t x g fsInit hinitS hoInit b idx
        (BitVec.ofNat 8 ((r + j) % 256)) ds st hInv bi im gs0 hbi him hbi_gs hbi_sid
        him_clean hgs0_eq y (by simpa [injectAQ, simulateQ_query] using hy)
      rcases hy_step with ⟨hy_st, ⟨hy_ds, hv_ne⟩ | ⟨hy_won, hy_inv⟩⟩
      · have hrest := ih (j + 1) z (by rwa [hy_st, hy_ds] at hz)
        rcases hrest with ⟨hz_st, ⟨hz_ds, hne_rest⟩ | ⟨hz_won, hz_f⟩⟩
        · refine ⟨hz_st, Or.inl ⟨hz_ds, fun j' hj' => ?_⟩⟩
          cases j' with
          | zero => simpa using hv_ne
          | succ m =>
              have := hne_rest m (by omega)
              rwa [show j + 1 + m = j + (m + 1) by omega] at this
        · exact ⟨hz_st, Or.inr ⟨hz_won, hz_f⟩⟩
      · have hpres := injectLoop_preserves_won_and_fresh run b idx r (j + 1) k y.1.2 st z
          (hy_st ▸ hz)
        exact ⟨hpres.1, Or.inr ⟨hpres.2 hy_won, sessionInv_to_freshOnly hy_inv⟩⟩

/-- Running `runOneSession` always preserves `FreshOnlyInv` and monotonicity of `won`. -/
private theorem runOneSession_preserves_fresh_and_won (run : CliRun) (tA tB : KeygenTape8)
    (b : Bool) (s : Fin benchmarkSetup.N_send_no_opk)
    (ds : KeygenCliDriverState benchmarkSetup 1)
    (st : SignalPqxdh.KeyIndState benchmarkSetup)
    (hF : FreshOnlyInv tA tB st) :
    ∀ z ∈ support (((simulateQ (implOf run b)
        (runOneSession 1 s (kgBundleInput8 tB))).run ds).run st),
      FreshOnlyInv tA tB z.2 ∧
      (keygenDriverSomeInstanceWon ds b = true → keygenDriverSomeInstanceWon z.1.2 b = true) := by
  have hInit_pres : ∀ (ds0 : KeygenCliDriverState benchmarkSetup 1)
      (st0 : SignalPqxdh.KeyIndState benchmarkSetup), FreshOnlyInv tA tB st0 →
      ∀ y ∈ support (((implOf run b
          (.inl (.inl (.inr (.initiateNoOPK prin0 s (kgBundleInput8 tB)))))).run ds0).run st0),
        FreshOnlyInv tA tB y.2 ∧
        (keygenDriverSomeInstanceWon ds0 b = true → keygenDriverSomeInstanceWon y.1.2 b = true) := by
    intro ds0 st0 hF0 y hy
    unfold implOf cliDrvImplKeygenM at hy
    dsimp only [QueryImpl.add_apply, cliDrvKeygenKiM] at hy
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
    have hmir_won : ∀ (ds' : KeygenCliDriverState benchmarkSetup 1)
        (q : SignalPqxdh.KeyIndQuery benchmarkSetup) (r : SignalPqxdh.KeyIndResponse),
        keygenDriverSomeInstanceWon (keygenDrvMirror ds' q r) b =
          keygenDriverSomeInstanceWon ds' b := fun _ _ _ => rfl
    split_ifs at hy
    · simp at hy; subst hy; exact ⟨hF0, id⟩
    · simp only [cliDrvKeygenInitiateM, stateT_run_lift, StateT.run_bind,
        StateT.run_get, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc] at hy
      by_cases hseen : (st0.sessions.any fun e => e.sid == .sendNoOPK prin0 s) = true
      · simp only [hseen, ↓reduceIte, StateT.run_pure, pure_bind, support_pure,
          Set.mem_singleton_iff] at hy
        subst hy; exact ⟨hF0, by simp [hmir_won]⟩
      · have hfp : st0.principals.find? (fun (idx, _) => idx == prin0.val) =
            some (0, { secIKA0 := toU8 (kgIdPriv8 tA).toList, ikAPk := toU8 (kgIdPubVec8 tA).toList,
                       secIKAsign := toU8 (kgIdPriv8 tA).toList, ikSignPk := toU8 (kgIdPubVec8 tA).toList,
                       corrupted := false }) := by
          rw [hF0.st_prins]; rfl
        have hfindB : SignalPqxdh.findHonestPrincipal P0 st0.principals (kgBundleInput8 tB).ikB =
            some (1, { secIKA0 := toU8 (kgIdPriv8 tB).toList, ikAPk := toU8 (kgIdPubVec8 tB).toList,
                       secIKAsign := toU8 (kgIdPriv8 tB).toList, ikSignPk := toU8 (kgIdPubVec8 tB).toList,
                       corrupted := false }) := by
          unfold SignalPqxdh.findHonestPrincipal; rw [hF0.st_prins]; simp [kgBundleInput8]
        have hikB : (kgBundleInput8 tB).ikB = toU8 (kgIdPubVec8 tB).toList := rfl
        simp only [hseen, hfp, hfindB] at hy
        have hfb_cond : (!((toU8 (kgIdPubVec8 tB).toList == (kgBundleInput8 tB).ikB))) = false := by
          rw [hikB, beq_self_eq_true]; rfl
        simp only [hfb_cond, Bool.false_eq_true, ite_false] at hy
        by_cases hkk : (!SignalPqxdh.koskBundleOk P0 st0.principals st0.spkBundles
            st0.opkEntries st0.advKeys (kgBundleInput8 tB)) = true
        · simp only [hkk, ite_true, StateT.run_pure, pure_bind, support_pure,
            Set.mem_singleton_iff] at hy
          subst hy; exact ⟨hF0, by simp [hmir_won]⟩
        · simp only [hkk, Bool.false_eq_true, ite_false, stateT_run_lift, stateT_run_liftM,
            StateT.run_bind, pure_bind, bind_assoc, MonadAttach.mem_support_bind] at hy
          rcases hy with ⟨t_init, _, hy⟩
          split_ifs at hy
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
            rcases hy with ⟨a, rfl, rfl⟩; exact ⟨hF0, by simp [hmir_won]⟩
          · cases hke : P0.kemEncaps (kgBundleInput8 tB).pqspkB (tapeKemCoins t_init) with
            | none =>
                simp only [hke, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                rcases hy with ⟨a, rfl, rfl⟩; exact ⟨hF0, by simp [hmir_won]⟩
            | some kc =>
                have hhon : SignalPqxdh.isHonestUncorruptedPeer P0 st0.principals
                    (kgBundleInput8 tB).ikB = some 1 := by
                  unfold SignalPqxdh.isHonestUncorruptedPeer; rw [hfindB]; rfl
                simp only [hke, SignalPqxdh.evalHkdfOrRo, Bool.not_false, ite_true, pure_bind,
                  hF0.st_resp_nil, SignalPqxdh.keyIndPartnerRandKey?, List.find?_nil,
                  Option.map_none, stateT_run_lift, stateT_run_liftM, StateT.run_bind,
                  StateT.run_set, StateT.run_modify, StateT.run_pure, bind_assoc,
                  MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
                rcases hy with ⟨a, ⟨dk, _, rfl⟩, rfl⟩
                refine ⟨⟨hF0.st_prins, rfl, fun e he => ?_⟩,
                  by intro hw; rw [hmir_won]; exact hw⟩
                rcases List.mem_cons.mp he with rfl | htl
                · exact ⟨by simp [hhon], rfl, rfl⟩
                · exact hF0.st_sessions_fresh e htl
  have hStart_pres : ∀ (ds0 : KeygenCliDriverState benchmarkSetup 1)
      (st0 : SignalPqxdh.KeyIndState benchmarkSetup), FreshOnlyInv tA tB st0 →
      ∀ y ∈ support (((implOf run b
          (.inl (.inr (.startDR (.sendNoOPK prin0 s))))).run ds0).run st0),
        FreshOnlyInv tA tB y.2 ∧
        (keygenDriverSomeInstanceWon ds0 b = true → keygenDriverSomeInstanceWon y.1.2 b = true) := by
    intro ds0 st0 hF0 y hy
    unfold implOf cliDrvImplKeygenM at hy
    dsimp only [QueryImpl.add_apply, CryptoVerification.E2E.cliDrvCtlKeygenM, cliDrvKeygenStartM] at hy
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
    cases hgd : keygenDrvGuard ds0 (.sendNoOPK prin0 s) with
    | none => simp [hgd] at hy; subst hy; exact ⟨hF0, id⟩
    | some gVal =>
        rcases gVal with ⟨hdr, bnd, u_resp, j_resp⟩
        simp only [hgd, stateT_run_lift, stateT_run_liftM, StateT.run_bind, StateT.run_get,
          pure_bind, bind_assoc] at hy
        -- `testSession` only updates `tested := true` on matching sessions!
        have hts_eq : ∃ res1 st1,
            (SignalPqxdh.pqxdhKeyIndImpl false benchmarkSetup P0 (.testSession (.sendNoOPK prin0 s))).run st0 =
              pure (res1, st1) ∧ FreshOnlyInv tA tB st1 := by
          unfold SignalPqxdh.pqxdhKeyIndImpl
          dsimp only
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          by_cases htest : (!SignalPqxdh.isKeyIndSessionTestable st0 (.sendNoOPK prin0 s)) = true
          · simp only [htest, ↓reduceIte]; exact ⟨_, _, rfl, hF0⟩
          · simp only [htest]
            cases hfind : st0.sessions.find? (fun e => e.sid == .sendNoOPK prin0 s) with
            | none =>
                rw [hF0.st_resp_nil]; exact ⟨_, _, rfl, hF0⟩
            | some entry =>
                refine ⟨_, _, rfl, ⟨hF0.st_prins, hF0.st_resp_nil, fun e he => ?_⟩⟩
                rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
                obtain ⟨hf, hr, hpk⟩ := hF0.st_sessions_fresh e0 he0
                split_ifs <;> exact ⟨hf, hr, hpk⟩
        rcases hts_eq with ⟨res1, st1, hts1, hF1⟩
        rw [hts1] at hy
        simp only [pure_bind] at hy
        cases res1 with
        | drKeyResp dk =>
            have hrspk_eq : ∃ res2 st2,
                (SignalPqxdh.pqxdhKeyIndImpl false benchmarkSetup P0 (.revealSpkSk u_resp j_resp)).run st1 =
                  pure (res2, st2) ∧ FreshOnlyInv tA tB st2 := by
              unfold SignalPqxdh.pqxdhKeyIndImpl
              dsimp only
              simp only [StateT.run_bind, StateT.run_get, pure_bind]
              cases st1.spkBundles.find? (fun (k, _) => k == (u_resp.val, j_resp.val)) with
              | none => exact ⟨_, _, rfl, hF1⟩
              | some bE => exact ⟨_, _, rfl, ⟨hF1.st_prins, hF1.st_resp_nil, hF1.st_sessions_fresh⟩⟩
            rcases hrspk_eq with ⟨res2, st2, hr2, hF2⟩
            dsimp only at hy
            rw [hr2] at hy
            simp only [stateT_run_lift, stateT_run_liftM, StateT.run_bind,
              pure_bind, bind_assoc] at hy
            cases res2 with
            | spkSkResp spkSk =>
                simp only [stateT_run_lift, stateT_run_liftM, StateT.run_bind, pure_bind,
                  bind_assoc, MonadAttach.mem_support_bind] at hy
                rcases hy with ⟨t_dr, _, hy⟩
                cases h1 : ds0.initTapes.find? (fun x => x.1 == .sendNoOPK prin0 s) with
                | none =>
                    simp only [h1, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                    subst hy; exact ⟨hF0, id⟩
                | some p1 =>
                  rcases p1 with ⟨_, u_init, _, t_init⟩
                  simp only [h1] at hy
                  cases h2 : ds0.prinDirs.find? (fun x => x.1 == u_init) with
                  | none =>
                      simp only [h2, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                      subst hy; exact ⟨hF0, id⟩
                  | some p2 =>
                    rcases p2 with ⟨_, dirA_raw⟩
                    simp only [h2] at hy
                    cases h3 : ds0.prinDirs.find? (fun x => x.1 == u_resp) with
                    | none =>
                        simp only [h3, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                        subst hy; exact ⟨hF0, id⟩
                    | some p3 =>
                      rcases p3 with ⟨_, dirB_raw⟩
                      simp only [h3] at hy
                      split_ifs at hy
                      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                        subst hy; exact ⟨hF0, id⟩
                      · cases h4 : ds0.prinRegIds.find? (fun x => x.1 == u_init) with
                        | none =>
                            simp only [h4, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                            subst hy; exact ⟨hF0, id⟩
                        | some p4 =>
                          rcases p4 with ⟨_, regIdA⟩
                          simp only [h4] at hy
                          cases h5 : ds0.prinRegIds.find? (fun x => x.1 == u_resp) with
                          | none =>
                              simp only [h5, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                              subst hy; exact ⟨hF0, id⟩
                          | some p5 =>
                            rcases p5 with ⟨_, regIdB⟩
                            simp only [h5] at hy
                            cases h6 : keygenDirLookup dirA_raw publicIdentityKeyFile with
                            | none =>
                                simp only [h6, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                                subst hy; exact ⟨hF0, id⟩
                            | some ikA_pubFile =>
                              simp only [h6] at hy
                              cases h7 : keygenDirLookup dirB_raw publicIdentityKeyFile with
                              | none =>
                                  simp only [h7, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                                  subst hy; exact ⟨hF0, id⟩
                              | some ikB_pubFile =>
                                simp only [h7] at hy
                                cases h8 : keygenPubSignedPreKey? dirB_raw with
                                | none =>
                                    simp only [h8, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                                    subst hy; exact ⟨hF0, id⟩
                                | some p8 =>
                                  rcases p8 with ⟨_, spkPubU8, _⟩
                                  simp only [h8] at hy
                                  cases h9 : copyPublicBundle dirB_raw hdr.opkId? with
                                  | none =>
                                      simp only [h9, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                                      subst hy; exact ⟨hF0, id⟩
                                  | some bundleFiles =>
                                    simp only [h9, cliKeygenInitM, cliKeygenRunPure, map_pure,
                                      stateT_run_lift, StateT.run_bind, StateT.run_pure, pure_bind] at hy
                                    cases hca : cliKeygenAfter .A (cliKeygenPartyPaths .A benchmarkSetup.N_opk)
                                        (run (cliKeygenInitInp
                                          (List.filter (fun x => x.1 != addressFile) dirA_raw ++
                                            [(addressFile, CryptoVerification.LibsignalTripleRatchetRepr.utf8
                                                (keygenPartyAddress .A).text),
                                             (identityFile (partyAddressName .B), ikB_pubFile)])
                                          bundleFiles (appendInitiateTape t_init t_dr))) with
                                    | none =>
                                        simp only [hca, Option.map_none, StateT.run_pure,
                                          support_pure, Set.mem_singleton_iff] at hy
                                        subst hy; exact ⟨hF0, id⟩
                                    | some stA =>
                                        simp only [hca, Option.map_some, stateT_run_lift,
                                          StateT.run_bind, StateT.run_set, StateT.run_pure,
                                          pure_bind, bind_assoc, support_pure,
                                          Set.mem_singleton_iff] at hy
                                        subst hy
                                        refine ⟨?_, fun hw => ?_⟩
                                        · cases hdr.opkId? with
                                          | none => exact hF2
                                          | some opk =>
                                              dsimp only
                                              split_ifs
                                              · exact hF2
                                              · exact ⟨hF2.st_prins, hF2.st_resp_nil, hF2.st_sessions_fresh⟩
                                        · unfold keygenDriverSomeInstanceWon at hw ⊢
                                          simp [hw]
            | _ =>
                simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                subst hy; exact ⟨hF0, id⟩
        | _ =>
            simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
            subst hy; exact ⟨hF0, id⟩
  intro z hz
  unfold runOneSession at hz
  simp only [simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨y1, hy1, y2, hy2, y3, hy3, hz⟩
  have h1 := hInit_pres ds st hF y1 (by simpa [VerifyMacSkipAdv.kiQ, simulateQ_query] using hy1)
  have h2 := hStart_pres y1.1.2 y1.2 h1.1 y2
    (by simpa [VerifyMacSkipAdv.startQ, simulateQ_query] using hy2)
  have hy3_eq : y3.1.2 = y2.1.2 ∧ y3.2 = y2.2 := by
    have hq : ((simulateQ (implOf run b) (VerifyMacSkipAdv.randByte 1)).run y2.1.2).run y2.2 =
        ((query (spec := unifSpec) 255 : ProbComp (Fin 256)) >>= fun r =>
          pure ((r, y2.1.2), y2.2)) := by
      unfold VerifyMacSkipAdv.randByte implOf cliDrvImplKeygenM
      simp only [simulateQ_HasQuery_query, QueryImpl.add_apply, QueryImpl.liftTarget_apply,
        QueryImpl.ofLift_apply]
      rfl
    rw [hq] at hy3
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy3
    rcases hy3 with ⟨r, _, hEq⟩
    subst hEq; exact ⟨rfl, rfl⟩
  have h3 := injectLoop_preserves_won_and_fresh run b s.val y3.1.1.val 0 64 y3.1.2 y3.2 z hz
  exact ⟨h3.1 ▸ hy3_eq.2 ▸ h2.1, fun hw => h3.2 (hy3_eq.1 ▸ h2.2 (h1.2 hw))⟩

/-- Step 1 of `runOneSession_miss_bound`: `initiateNoOPK prin0 s (kgBundleInput8 tB)` cleanly
reduces to sampling `t_init` and `drKeyRand` and recording `entry`/`ds1`. -/
private theorem kgBundleInput8_eq (t : KeygenTape8) :
    kgBundleInput8 t =
      ⟨toU8 (kgIdPubVec8 t).toList, 1, toU8 (kgSpkPubVec8 t).toList,
       toU8 (kgSpkSig8 t).toList, none, 1, toU8 (kgKlrPubVec8 t).toList,
       toU8 (kgKlrSig8 t).toList⟩ := rfl
private theorem kgBundleInput8_spkB (t : KeygenTape8) :
    (kgBundleInput8 t).spkB = toU8 (kgSpkPubVec8 t).toList := by rw [kgBundleInput8_eq]
private theorem kgBundleInput8_spkSig (t : KeygenTape8) :
    (kgBundleInput8 t).spkSig = toU8 (kgSpkSig8 t).toList := by rw [kgBundleInput8_eq]
private theorem kgBundleInput8_pqspkB (t : KeygenTape8) :
    (kgBundleInput8 t).pqspkB = toU8 (kgKlrPubVec8 t).toList := by rw [kgBundleInput8_eq]
private theorem kgBundleInput8_pqspkSig (t : KeygenTape8) :
    (kgBundleInput8 t).pqspkSig = toU8 (kgKlrSig8 t).toList := by rw [kgBundleInput8_eq]
private theorem kgBundleFields8_eq (t : KeygenTape8) :
    kgBundleFields8 t =
      { regId := kgRegId8 t, idPub := kgIdPubVec8 t, spkId := 1#32,
        spkPub := kgSpkPubVec8 t, spkSig := kgSpkSig8 t, kpkId := 1#32,
        kpkPub := kgKlrPubVec8 t, kpkSig := kgKlrSig8 t, opk := none } := rfl
private theorem kgBundleFields8_idPub (t : KeygenTape8) :
    (kgBundleFields8 t).idPub = kgIdPubVec8 t := by rw [kgBundleFields8_eq]

private theorem runOneSession_step1 (run : CliRun)
    (tA tB : KeygenTape8) (s : Fin benchmarkSetup.N_send_no_opk)
    (ds : KeygenCliDriverState benchmarkSetup 1)
    (st : SignalPqxdh.KeyIndState benchmarkSetup)
    (hInv : SessionInv tA tB s.val ds st) :
    (((implOf run true (.inl (.inl (.inr (.initiateNoOPK prin0 s (kgBundleInput8 tB)))))).run ds).run st) =
    (($ᵗ List.Vector (BitVec 8) 160 : ProbComp _) >>= fun t_init =>
      let ekASk := tapeEkASk t_init
      let kemCoins := tapeKemCoins t_init
      let p := realPEParams.Q.encaps (kgKlrPubVec8 tB) (u8Vec 32 kemCoins)
      let ekAPk := P0.x25519Base ekASk
      let dh1 := P0.x25519 (toU8 (kgIdPriv8 tA).toList) (kgBundleInput8 tB).spkB
      let dh2 := P0.x25519 ekASk (kgBundleInput8 tB).ikB
      let dh3 := P0.x25519 ekASk (kgBundleInput8 tB).spkB
      let secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 none (vecU8 p.2)
      let drKeyReal := P0.hkdfDerive96 secrets
      let hdr : SignalPqxdh.HandshakeHdr :=
        { ikAPk := toU8 (kgIdPubVec8 tA).toList, ekAPk := ekAPk, spkId := 1,
          opkId? := none, pqspkId := 1, kemCt := vecU8 p.1 }
      SignalPqxdh.sampleDRKey96 >>= fun drKeyRand =>
        let entry : SignalPqxdh.KeyIndInitiatorEntry benchmarkSetup :=
          { sid := .sendNoOPK prin0 s, honestPeer := some 1,
            peerIkPk := (kgBundleInput8 tB).ikB, peerSpkPk := (kgBundleInput8 tB).spkB,
            peerOpkPk? := none, peerPqspkPk := (kgBundleInput8 tB).pqspkB,
            spkHonest := true, opkHonest := false, pqspkHonest := true,
            ekASk := ekASk, fresh := true, drKeyReal := drKeyReal, drKeyRand := drKeyRand,
            hdr := hdr, tested := false }
        let st1 := { st with sessions := entry :: st.sessions }
        let ds1 := keygenDrvMirror
          { ds with initTapes := (.sendNoOPK prin0 s, prin0, kgBundleInput8 tB, t_init) :: ds.initTapes }
          (.initiateNoOPK prin0 s (kgBundleInput8 tB)) (.hdrResp hdr)
        pure ((.hdrResp hdr, ds1), st1)) := by
  have hInitOk : bhDrvInitiateIkOk P0 ds.toModelDriverBase (kgBundleInput8 tB) = true := by
    unfold bhDrvInitiateIkOk
    rw [hInv.prins_eq]
    have hpowA : realPow8 (toU8 (kgIdPubVec8 tA).toList) = toU8 (kgIdPubVec8 tA).toList :=
      realPow8_keyPairOf (kgIdPriv8 tA)
    have hpowB : realPow8 (toU8 (kgIdPubVec8 tB).toList) = toU8 (kgIdPubVec8 tB).toList :=
      realPow8_keyPairOf (kgIdPriv8 tB)
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_eq_true', Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, P0_pow8_eq, kgBundleInput8,
      hpowA, hpowB]
    exact ⟨Or.inr trivial, by
      by_cases he : toU8 (kgIdPubVec8 tA).toList = toU8 (kgIdPubVec8 tB).toList
      · exact Or.inr he
      · exact Or.inl he⟩
  have hNotSeen : st.sessions.any (fun e => e.sid == .sendNoOPK prin0 s) = false := by
    rw [List.any_eq_false]
    intro e he hbeq
    obtain ⟨s', hs'lt, hs'eq⟩ := hInv.st_sessions_sids e he
    rw [hs'eq] at hbeq
    have hEq := beq_iff_eq.mp hbeq
    injection hEq with _ hsEq
    exact absurd (congrArg Fin.val hsEq) (by omega)
  have hFindA : st.principals.find? (fun (idx, _) => idx == prin0.val) =
      some (0, { secIKA0 := toU8 (kgIdPriv8 tA).toList, ikAPk := toU8 (kgIdPubVec8 tA).toList,
                 secIKAsign := toU8 (kgIdPriv8 tA).toList, ikSignPk := toU8 (kgIdPubVec8 tA).toList,
                 corrupted := false }) := by
    rw [hInv.st_prins]; rfl
  have hFindHonB : SignalPqxdh.findHonestPrincipal P0 st.principals (kgBundleInput8 tB).ikB =
      some (1, { secIKA0 := toU8 (kgIdPriv8 tB).toList, ikAPk := toU8 (kgIdPubVec8 tB).toList,
                 secIKAsign := toU8 (kgIdPriv8 tB).toList, ikSignPk := toU8 (kgIdPubVec8 tB).toList,
                 corrupted := false }) := by
    unfold SignalPqxdh.findHonestPrincipal
    rw [hInv.st_prins, kgBundleInput8_eq]; simp
  have hKosk : SignalPqxdh.koskBundleOk P0 st.principals st.spkBundles st.opkEntries st.advKeys
      (kgBundleInput8 tB) = true := by
    rcases hInv.st_spk with ⟨rev, hspk⟩
    unfold SignalPqxdh.koskBundleOk SignalPqxdh.isGameIdKey SignalPqxdh.isGameSpk
    rw [hFindHonB, hspk, kgBundleInput8_eq]
    simp
  have hResSig : SignalPqxdh.resolveSigPk P0 st.principals (kgBundleInput8 tB).ikB =
      toU8 (kgIdPubVec8 tB).toList := by
    unfold SignalPqxdh.resolveSigPk; rw [hFindHonB]
  have hhon : SignalPqxdh.isHonestUncorruptedPeer P0 st.principals (kgBundleInput8 tB).ikB =
      some 1 := by
    unfold SignalPqxdh.isHonestUncorruptedPeer; rw [hFindHonB]; rfl
  have hprov : SignalPqxdh.checkBundleProvenance P0 st.principals st.spkBundles st.opkEntries
      (kgBundleInput8 tB) = (true, false, true) := by
    rcases hInv.st_spk with ⟨rev, hspk⟩
    unfold SignalPqxdh.checkBundleProvenance
    rw [hFindHonB, hspk, kgBundleInput8_eq]; simp
  have hopk : (kgBundleInput8 tB).opkB? = none := by rw [kgBundleInput8_eq]
  have hspkId : (kgBundleInput8 tB).spkId = 1 := by rw [kgBundleInput8_eq]
  have hpqspkId : (kgBundleInput8 tB).pqspkId = 1 := by rw [kgBundleInput8_eq]
  have hikB : (kgBundleInput8 tB).ikB = toU8 (kgIdPubVec8 tB).toList := by rw [kgBundleInput8_eq]
  have hfb_cond : (!((toU8 (kgIdPubVec8 tB).toList == (kgBundleInput8 tB).ikB))) = false := by
    rw [hikB, beq_self_eq_true]; rfl
  have hsig1 : P0.sigVerify (toU8 (kgIdPubVec8 tB).toList)
      (SignalPqxdh.encodeEC (kgBundleInput8 tB).spkB) (kgBundleInput8 tB).spkSig = true := by
    rw [kgBundleInput8_spkB, kgBundleInput8_spkSig]; exact P0_sigVerify_kgSpk tB
  have hsig2 : P0.sigVerify (toU8 (kgIdPubVec8 tB).toList)
      (SignalPqxdh.encodeKEM (kgBundleInput8 tB).pqspkB) (kgBundleInput8 tB).pqspkSig = true := by
    rw [kgBundleInput8_pqspkB, kgBundleInput8_pqspkSig]; exact P0_sigVerify_kgKlr tB
  have hkem : ∀ (c : SignalPqxdh.Bytes),
      P0.kemEncaps (kgBundleInput8 tB).pqspkB c =
        some (vecU8 (realPEParams.Q.encaps (kgKlrPubVec8 tB) (u8Vec 32 c)).2,
              vecU8 (realPEParams.Q.encaps (kgKlrPubVec8 tB) (u8Vec 32 c)).1) := by
    intro c; rw [kgBundleInput8_pqspkB]; exact P0_kemEncaps_kgKlr tB c
  unfold implOf cliDrvImplKeygenM
  dsimp only [QueryImpl.add_apply, cliDrvKeygenKiM]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hopk, Option.isSome_none,
    hInitOk, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
  unfold cliDrvKeygenInitiateM
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, stateT_run_lift, pure_bind]
  rw [hNotSeen]; simp only [Bool.false_eq_true, ite_false]
  rw [hFindA]; dsimp only
  rw [hFindHonB]; dsimp only
  rw [hfb_cond]; simp only [Bool.false_eq_true, ite_false]
  rw [hKosk]; simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hResSig]
  rw [StateT.run_bind, stateT_run_lift, StateT.run_bind, StateT.run_bind, stateT_run_liftM,
    bind_assoc, bind_assoc, bind_assoc]
  refine congrArg (Bind.bind _) (funext fun t_init => ?_)
  rw [pure_bind, StateT.run_pure, pure_bind]
  dsimp only
  rw [hsig1, hsig2]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hkem]; dsimp only
  rw [hopk, hspkId, hpqspkId]; simp only [Option.map_none]
  rw [hhon, hprov]; dsimp only
  rw [SignalPqxdh.evalHkdfOrRo]; simp only [Bool.not_false, ite_true]
  rw [StateT.run_bind, stateT_run_lift, StateT.run_bind, StateT.run_bind, stateT_run_liftM,
    pure_bind, pure_bind, StateT.run_pure, pure_bind]
  dsimp only
  rw [hInv.st_resp_nil]
  simp only [SignalPqxdh.keyIndPartnerRandKey?, List.find?_nil, Option.map_none, Option.isSome_some]
  rw [StateT.run_bind, stateT_run_lift, StateT.run_bind, StateT.run_bind, stateT_run_liftM,
    bind_assoc, bind_assoc, bind_assoc]
  refine congrArg (Bind.bind _) (funext fun drKeyRand => ?_)
  rw [pure_bind, StateT.run_pure, pure_bind]
  simp only [StateT.run_bind, stateT_run_lift, StateT.run_set, StateT.run_modify, StateT.run_pure,
    pure_bind, bind_assoc]

/-- Step 2 of `runOneSession_miss_bound`: off ephemeral-key collision, `startDR` reduces cleanly
to sampling `t_dr` and running `init` on `dirAInitOf tA tB`. -/
private theorem runOneSession_step2 (run : CliRun)
    (tA tB : KeygenTape8) (s : Fin benchmarkSetup.N_send_no_opk)
    (ds : KeygenCliDriverState benchmarkSetup 1)
    (st : SignalPqxdh.KeyIndState benchmarkSetup)
    (hInv : SessionInv tA tB s.val ds st)
    (t_init : List.Vector (BitVec 8) 160)
    (drKeyRand : SignalPqxdh.DRKey)
    (hNoColl : ((ds.insts.map (·.hdr.ekAPk)).any (fun y => y == P0.x25519Base (tapeEkASk t_init))) =
      false) :
    let ekASk := tapeEkASk t_init
    let kemCoins := tapeKemCoins t_init
    let p := realPEParams.Q.encaps (kgKlrPubVec8 tB) (u8Vec 32 kemCoins)
    let ekAPk := P0.x25519Base ekASk
    let dh1 := P0.x25519 (toU8 (kgIdPriv8 tA).toList) (kgBundleInput8 tB).spkB
    let dh2 := P0.x25519 ekASk (kgBundleInput8 tB).ikB
    let dh3 := P0.x25519 ekASk (kgBundleInput8 tB).spkB
    let secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 none (vecU8 p.2)
    let drKeyReal := P0.hkdfDerive96 secrets
    let hdr : SignalPqxdh.HandshakeHdr :=
      { ikAPk := toU8 (kgIdPubVec8 tA).toList, ekAPk := ekAPk, spkId := 1,
        opkId? := none, pqspkId := 1, kemCt := vecU8 p.1 }
    let entry : SignalPqxdh.KeyIndInitiatorEntry benchmarkSetup :=
      { sid := .sendNoOPK prin0 s, honestPeer := some 1,
        peerIkPk := (kgBundleInput8 tB).ikB, peerSpkPk := (kgBundleInput8 tB).spkB,
        peerOpkPk? := none, peerPqspkPk := (kgBundleInput8 tB).pqspkB,
        spkHonest := true, opkHonest := false, pqspkHonest := true,
        ekASk := ekASk, fresh := true, drKeyReal := drKeyReal, drKeyRand := drKeyRand,
        hdr := hdr, tested := false }
    let st1 := { st with sessions := entry :: st.sessions }
    let ds1 := keygenDrvMirror
      { ds with initTapes := (.sendNoOPK prin0 s, prin0, kgBundleInput8 tB, t_init) :: ds.initTapes }
      (.initiateNoOPK prin0 s (kgBundleInput8 tB)) (.hdrResp hdr)
    (((implOf run true (.inl (.inr (.startDR (.sendNoOPK prin0 s))))).run ds1).run st1) =
    (($ᵗ List.Vector (BitVec 8) 32 : ProbComp _) >>= fun t_dr =>
      let t := appendInitiateTape t_init t_dr
      let i₂ := cliKeygenInitInp (dirAInitOf tA tB)
        ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t
      let o₂ := run i₂
      match cliKeygenAfter .A (cliKeygenPartyPaths .A 8) o₂ with
      | none => pure ((none, ds1), st1)
      | some (dir', recA, _) =>
          let stA0 : KeygenCliPartyState :=
            { bin := { party := .A, bytes := recA,
                       epochs := { epoch := 0, chains := [(⟨kgSpkPubVec8 tB⟩, 0)] } }
              paths := cliKeygenPartyPaths .A 8, dir := dir' }
          let stB0 : KeygenCliPartyState :=
            { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
              paths := cliKeygenPartyPaths .B 8
              dir := kgDir8 tB ++ [(identityFile (partyAddressName .A), djbKey (kgIdPubVec8 tA))] }
          let scheme := cliKeygenSchemeM (cliKeygenRunPure run) 1 (kgRegId8 tA) hdr stA0 stB0
          let bi : KeygenCliInst benchmarkSetup 1 :=
            { sid := .sendNoOPK prin0 s, hdr := hdr, idBBytes := (kgBundleInput8 tB).ikB,
              respSlot := (prin1, spkIdx0), regIdA := kgRegId8 tA, regIdB := kgRegId8 tB,
              gs := some (scheme.initState () true) }
          let im0 : CryptoVerification.E2E.ModelDriverInstanceMeta benchmarkSetup :=
            { respPrin := some prin1, respSpkIdx := some spkIdx0, instOpkId? := none }
          pure ((some ds1.insts.length,
            { ds1 with insts := ds1.insts ++ [bi], instMeta := ds1.instMeta ++ [im0] }),
            { st1 with
              sessions := st1.sessions.map (fun e =>
                if e.sid == .sendNoOPK prin0 s then { e with tested := true } else e),
              spkBundles := st1.spkBundles.map (fun (k, b') =>
                if k == (1, 0) then (k, { b' with revealed := true }) else (k, b')) })) := by
  intro ekASk kemCoins p ekAPk dh1 dh2 dh3 secrets drKeyReal hdr entry st1 ds1
  have hGuard : keygenDrvGuard ds1 (.sendNoOPK prin0 s) =
      some (hdr, kgBundleInput8 tB, (prin1, spkIdx0)) := by
    unfold keygenDrvGuard
    have hnot_inst : ds1.insts.any (fun bi => bi.sid == .sendNoOPK prin0 s) = false := by
      rw [List.any_eq_false]
      intro bi hbi hbeq
      obtain ⟨s', hs'lt, hs'eq⟩ := hInv.insts_sids bi hbi
      rw [hs'eq] at hbeq
      have hEq := beq_iff_eq.mp hbeq
      injection hEq with _ hsEq
      exact absurd (congrArg Fin.val hsEq) (by omega)
    have hno_ek : ds1.insts.any (fun bi => bi.hdr.ekAPk == hdr.ekAPk) = false := by
      simpa [ds1, keygenDrvMirror, hdr, ekAPk, ekASk, List.any_map] using hNoColl
    have hfind_send : ds1.sends.find? (fun x => x.1 == .sendNoOPK prin0 s) =
        some (.sendNoOPK prin0 s, kgBundleInput8 tB, hdr) := by
      simp [ds1, keygenDrvMirror, CryptoVerification.E2E.bhBaseMirror]
    have hfind_bnd : ds1.bundles.find? (fun x =>
        x.2.1 == (kgBundleInput8 tB).spkB && x.2.2 == (kgBundleInput8 tB).pqspkB &&
        hdr.spkId == UInt32.ofNat (x.1.2.val + 1) && hdr.pqspkId == UInt32.ofNat (x.1.2.val + 1)) =
        some ((prin1, spkIdx0), (toU8 (kgSpkPubVec8 tB).toList, toU8 (kgKlrPubVec8 tB).toList)) := by
      have hbe : ds1.bundles = ds.bundles := rfl
      rw [hbe, hInv.bundles_eq]
      simp [kgBundleInput8, hdr, spkIdx0]
    have hpr : ds1.prins.any (fun x => x.1 == prin1 && x.2 == (kgBundleInput8 tB).ikB) =
        true := by
      have hpe : ds1.prins = ds.prins := rfl
      rw [hpe, hInv.prins_eq]; simp [kgBundleInput8]
    have hcorr : ds1.corrPrins.contains prin1 = false := by
      have hc : ds1.corrPrins = ds.corrPrins := rfl
      rw [hc, hInv.corrPrins_nil]; rfl
    simp only [hnot_inst, hfind_send, hno_ek, hfind_bnd, hpr, hcorr,
      CryptoVerification.E2E.keygenBaseOpkOk, CryptoVerification.E2E.keygenOpkAvailable,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    simp only [kgBundleInput8, Option.isSome_none, Bool.and_true]
    rfl
  unfold implOf cliDrvImplKeygenM
  dsimp only [QueryImpl.add_apply, CryptoVerification.E2E.cliDrvCtlKeygenM, cliDrvKeygenStartM]
  simp only [stateT_run_lift, stateT_run_liftM, StateT.run_bind, StateT.run_get,
    pure_bind, bind_assoc, hGuard]
  have hTest : (SignalPqxdh.pqxdhKeyIndImpl false benchmarkSetup P0
      (.testSession (.sendNoOPK prin0 s))).run st1 =
      pure (.drKeyResp drKeyReal,
        { st1 with sessions := st1.sessions.map (fun e =>
            if e.sid == .sendNoOPK prin0 s then { e with tested := true } else e) }) := by
    have htestable : SignalPqxdh.isKeyIndSessionTestable st1 (.sendNoOPK prin0 s) = true := by
      unfold SignalPqxdh.isKeyIndSessionTestable
      simp [st1, entry]
    unfold SignalPqxdh.pqxdhKeyIndImpl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, htestable, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    simp only [st1, entry, List.find?_cons, beq_self_eq_true, ↓reduceIte, hInv.st_secb,
      StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
  have hRev : (SignalPqxdh.pqxdhKeyIndImpl false benchmarkSetup P0
      (.revealSpkSk prin1 spkIdx0)).run
        { st1 with sessions := st1.sessions.map (fun e =>
            if e.sid == .sendNoOPK prin0 s then { e with tested := true } else e) } =
      pure (.spkSkResp (toU8 (kgSpkPriv8 tB).toList),
        { st1 with
          sessions := st1.sessions.map (fun e =>
            if e.sid == .sendNoOPK prin0 s then { e with tested := true } else e),
          spkBundles := st1.spkBundles.map (fun (k, b') =>
            if k == (1, 0) then (k, { b' with revealed := true }) else (k, b')) }) := by
    rcases hInv.st_spk with ⟨rev, hspk⟩
    unfold SignalPqxdh.pqxdhKeyIndImpl
    simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind,
      st1, hspk, prin1, spkIdx0, List.find?_cons, beq_self_eq_true]
    rfl
  rw [hTest]
  simp only [stateT_run_lift, stateT_run_liftM, StateT.run_bind, pure_bind, bind_assoc]
  rw [hRev]
  simp only [stateT_run_lift, stateT_run_liftM, StateT.run_bind, pure_bind, bind_assoc]
  refine bind_congr fun t_dr => ?_
  have hIT : ds1.initTapes.find? (fun x => x.1 == .sendNoOPK prin0 s) =
      some (.sendNoOPK prin0 s, prin0, kgBundleInput8 tB, t_init) := by
    simp [ds1, keygenDrvMirror]
  have hDirA : ds1.prinDirs.find? (fun x => x.1 == prin0) = some (prin0, kgDir8 tA) := by
    have he : ds1.prinDirs = ds.prinDirs := rfl
    rw [he, hInv.prinDirs_eq]; rfl
  have hDirB : ds1.prinDirs.find? (fun x => x.1 == prin1) = some (prin1, kgDir8 tB) := by
    have he : ds1.prinDirs = ds.prinDirs := rfl
    rw [he, hInv.prinDirs_eq]; rfl
  have hRegA : ds1.prinRegIds.find? (fun x => x.1 == prin0) = some (prin0, kgRegId8 tA) := by
    have he : ds1.prinRegIds = ds.prinRegIds := rfl
    rw [he, hInv.prinRegIds_eq]; rfl
  have hRegB : ds1.prinRegIds.find? (fun x => x.1 == prin1) = some (prin1, kgRegId8 tB) := by
    have he : ds1.prinRegIds = ds.prinRegIds := rfl
    rw [he, hInv.prinRegIds_eq]; rfl
  have hu8_spk : u8Vec 32 (toU8 (kgSpkPubVec8 tB).toList) = kgSpkPubVec8 tB := by
    apply List.Vector.eq
    change (ofU8 (toU8 (kgSpkPubVec8 tB).toList) ++ List.replicate 32 0#8).take 32 =
      (kgSpkPubVec8 tB).toList
    have hof : ofU8 (toU8 (kgSpkPubVec8 tB).toList) = (kgSpkPubVec8 tB).toList := by
      simp [ofU8, toU8, List.map_map, Function.comp_def]
    rw [hof, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hhdr_opk : hdr.opkId? = none := rfl
  simp only [hIT, hDirA, hDirB, hRegA, hRegB, keygenDirLookup_pubId_kgDir8,
    keygenPubSignedPreKey?_kgDir8, copyPublicBundle_kgDir8_none, hhdr_opk, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, cliKeygenInitM, cliKeygenRunPure, map_pure, stateT_run_lift,
    StateT.run_bind, pure_bind, bind_assoc, hu8_spk]
  have hdir_eq : List.filter (fun x => x.1 != addressFile) (kgDir8 tA) ++
      [(addressFile, CryptoVerification.LibsignalTripleRatchetRepr.utf8 (keygenPartyAddress .A).text),
       (identityFile (partyAddressName .B), djbKey (kgIdPubVec8 tB))] = dirAInitOf tA tB := rfl
  have hNopk : benchmarkSetup.N_opk = 8 := rfl
  have hopkB : (kgBundleInput8 tB).opkB? = none := rfl
  rw [hdir_eq]
  simp only [hNopk]
  cases hca : cliKeygenAfter .A (cliKeygenPartyPaths .A 8)
    (run (cliKeygenInitInp (dirAInitOf tA tB)
      ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) (appendInitiateTape t_init t_dr))) with
  | none =>
      simp only [Option.map_none, StateT.run_pure]
  | some p3 =>
      rcases p3 with ⟨dir', recA, pt'⟩
      simp only [Option.map_some, hopkB, Option.map_none, stateT_run_lift, StateT.run_bind,
        StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]

/-- Main single-session induction step: from `SessionInv tA tB s.val ds st`, either we collide with
one of the `s.val` existing `ekAPk`s (prob `≤ s.val / 2^250`), or we promote instance `s.val`,
draw `r ← Fin 256`, and fail to win with prob `≤ (3/4) * qNext`! -/
private theorem runOneSession_miss_bound (run : CliRun) (hRun : MutantVerifyMacSkipGameRun run)
    (tA tB : KeygenTape8) (s : Fin benchmarkSetup.N_send_no_opk)
    (ds : KeygenCliDriverState benchmarkSetup 1)
    (st : SignalPqxdh.KeyIndState benchmarkSetup)
    (hInv : SessionInv tA tB s.val ds st)
    (cont : KeygenCliDriverState benchmarkSetup 1 → SignalPqxdh.KeyIndState benchmarkSetup →
      ProbComp Bool)
    (qNext : ℝ≥0∞)
    (hContWon : ∀ ds' st', FreshOnlyInv tA tB st' →
      keygenDriverSomeInstanceWon ds' true = true → 𝒟[cont ds' st'] {false} = 0)
    (hContNext : ∀ ds' st', SessionInv tA tB (s.val + 1) ds' st' → 𝒟[cont ds' st'] {false} ≤ qNext) :
    𝒟[(((simulateQ (implOf run true)
          (runOneSession 1 s (kgBundleInput8 tB))).run ds).run st) >>= fun res =>
        cont res.1.2 res.2] {false} ≤
      (s.val : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) + (3 / 4 : ℝ≥0∞) * qNext := by
  unfold runOneSession
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, VerifyMacSkipAdv.kiQ,
    simulateQ_HasQuery_query]
  rw [runOneSession_step1 run tA tB s ds st hInv, bind_assoc]
  have hTargLen : (ds.insts.map (·.hdr.ekAPk)).length = s.val := by
    simp [hInv.insts_len]
  rw [← hTargLen]
  refine bind_tape160_miss_bound (ds.insts.map (·.hdr.ekAPk)) ((3 / 4 : ℝ≥0∞) * qNext) _ ?_
  intro t_init hNoColl
  rw [bind_assoc]
  refine evalDist_bind_le_of_support SignalPqxdh.sampleDRKey96 _ _ fun drKeyRand _ => ?_
  dsimp only
  simp only [pure_bind, VerifyMacSkipAdv.startQ, simulateQ_HasQuery_query]
  rw [runOneSession_step2 run tA tB s ds st hInv t_init drKeyRand hNoColl, bind_assoc]
  set ekASk := tapeEkASk t_init
  set kemCoins := tapeKemCoins t_init
  set p := realPEParams.Q.encaps (kgKlrPubVec8 tB) (u8Vec 32 kemCoins)
  set ekAPk := P0.x25519Base ekASk
  set dh1 := P0.x25519 (toU8 (kgIdPriv8 tA).toList) (kgBundleInput8 tB).spkB
  set dh2 := P0.x25519 ekASk (kgBundleInput8 tB).ikB
  set dh3 := P0.x25519 ekASk (kgBundleInput8 tB).spkB
  set secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 none (vecU8 p.2)
  set drKeyReal := P0.hkdfDerive96 secrets
  set hdr : SignalPqxdh.HandshakeHdr :=
    { ikAPk := toU8 (kgIdPubVec8 tA).toList, ekAPk := ekAPk, spkId := 1,
      opkId? := none, pqspkId := 1, kemCt := vecU8 p.1 }
  set entry : SignalPqxdh.KeyIndInitiatorEntry benchmarkSetup :=
    { sid := .sendNoOPK prin0 s, honestPeer := some 1,
      peerIkPk := (kgBundleInput8 tB).ikB, peerSpkPk := (kgBundleInput8 tB).spkB,
      peerOpkPk? := none, peerPqspkPk := (kgBundleInput8 tB).pqspkB,
      spkHonest := true, opkHonest := false, pqspkHonest := true,
      ekASk := ekASk, fresh := true, drKeyReal := drKeyReal, drKeyRand := drKeyRand,
      hdr := hdr, tested := false }
  set st1 := { st with sessions := entry :: st.sessions }
  set ds1 := keygenDrvMirror
    { ds with initTapes := (.sendNoOPK prin0 s, prin0, kgBundleInput8 tB, t_init) :: ds.initTapes }
    (.initiateNoOPK prin0 s (kgBundleInput8 tB)) (.hdrResp hdr)
  -- Pointwise for every `t_dr`: `hRun.2.1` guarantees `init` exits `0` with `fsInit`,
  -- then `r ← Fin 256` hits `forgedWhisperWinByte g.session` with prob `1/4`!
  refine evalDist_bind_le_of_support ($ᵗ List.Vector (BitVec 8) 32) _ _ fun t_dr _ => ?_
  set t := appendInitiateTape t_init t_dr
  obtain ⟨x, g, hinitS, hinitM⟩ := pqInitModel_kg8_eq_some tA tB t_init t_dr
  obtain ⟨o₂, hrunInit, hoInit⟩ := hRun.2.1 tA tB t
  obtain ⟨fsInit, rfl, _⟩ := dirA1_valid_and_fsReadEquiv tA tB t x g hinitM hinitS hoInit
  dsimp only
  rw [hrunInit]
  simp only [cliKeygenAfter, pure_bind]
  set stA0 : KeygenCliPartyState :=
    { bin := { party := .A, bytes := (fsInit (sessionFile (keygenPartyAddress .B))).getD [],
               epochs := { epoch := 0, chains := [(⟨kgSpkPubVec8 tB⟩, 0)] } }
      paths := cliKeygenPartyPaths .A 8
      dir := cliKeygenReadBack (cliKeygenPartyPaths .A 8) fsInit }
  set stB0 : KeygenCliPartyState :=
    { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
      paths := cliKeygenPartyPaths .B 8
      dir := kgDir8 tB ++ [(identityFile (partyAddressName .A), djbKey (kgIdPubVec8 tA))] }
  set scheme := cliKeygenSchemeM (cliKeygenRunPure run) 1 (kgRegId8 tA) hdr stA0 stB0
  set gs0 := scheme.initState () true
  set bi : KeygenCliInst benchmarkSetup 1 :=
    { sid := .sendNoOPK prin0 s, hdr := hdr, idBBytes := (kgBundleInput8 tB).ikB,
      respSlot := (prin1, spkIdx0), regIdA := kgRegId8 tA, regIdB := kgRegId8 tB,
      gs := some gs0 }
  set im0 : CryptoVerification.E2E.ModelDriverInstanceMeta benchmarkSetup :=
    { respPrin := some prin1, respSpkIdx := some spkIdx0, instOpkId? := none }
  set ds2 := { ds1 with insts := ds1.insts ++ [bi], instMeta := ds1.instMeta ++ [im0] }
  set st2 : SignalPqxdh.KeyIndState benchmarkSetup :=
    { st1 with
      sessions := st1.sessions.map (fun e =>
        if e.sid == .sendNoOPK prin0 s then { e with tested := true } else e),
      spkBundles := st1.spkBundles.map (fun (k, b') =>
        if k == (1, 0) then (k, { b' with revealed := true }) else (k, b')) }
  have hInv2 : SessionInv tA tB (s.val + 1) ds2 st2 := by
    refine ⟨hInv.prins_eq, hInv.bundles_eq, hInv.prinDirs_eq, hInv.prinRegIds_eq,
      hInv.corrPrins_nil, hInv.revealedSpks_nil, hInv.consumedOpks_nil,
      by simp [ds2, ds1, keygenDrvMirror, hInv.insts_len],
      by simp [ds2, ds1, keygenDrvMirror, hInv.instMeta_len],
      ?_, ?_, hInv.st_secb, hInv.st_prins, ?_, hInv.st_resp_nil, ?_, ?_⟩
    · intro bj hbj
      simp only [ds2, ds1, keygenDrvMirror, List.mem_append, List.mem_singleton] at hbj
      rcases hbj with h1 | rfl
      · obtain ⟨s', hlt, hs'⟩ := hInv.insts_sids bj h1
        exact ⟨s', by omega, hs'⟩
      · exact ⟨s, by omega, rfl⟩
    · intro e he
      simp only [ds2, ds1, keygenDrvMirror, CryptoVerification.E2E.bhBaseMirror,
        List.mem_cons] at he
      rcases he with rfl | h1
      · exact ⟨s, by omega, rfl⟩
      · obtain ⟨s', hlt, hs'⟩ := hInv.sends_sids e h1
        exact ⟨s', by omega, hs'⟩
    · rcases hInv.st_spk with ⟨rev, hspk⟩
      exact ⟨true, by simp only [st2, st1, hspk, List.map_cons, List.map_nil, beq_self_eq_true, ↓reduceIte]⟩
    · intro e he
      simp only [st2, st1, List.mem_map, List.mem_cons] at he
      rcases he with ⟨e0, rfl | h1, rfl⟩
      · split_ifs <;> exact ⟨s, by omega, rfl⟩
      · obtain ⟨s', hlt, hs'⟩ := hInv.st_sessions_sids e0 h1
        split_ifs <;> exact ⟨s', by omega, hs'⟩
    · intro e he
      simp only [st2, st1, List.mem_map, List.mem_cons] at he
      rcases he with ⟨e0, rfl | h1, rfl⟩
      · split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨hf, hr, hpk⟩ := hInv.st_sessions_fresh e0 h1
        split_ifs <;> exact ⟨hf, hr, hpk⟩
  have hbi_at : ds2.insts[s.val]? = some bi := by
    have hlen : ds1.insts.length = s.val := hInv.insts_len
    simp only [ds2, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self,
      List.getElem?_cons_zero]
  have him_at : ds2.instMeta[s.val]? = some im0 := by
    have hlen : ds1.instMeta.length = s.val := hInv.instMeta_len
    simp only [ds2, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self,
      List.getElem?_cons_zero]
  -- Unfold `randByte` = `query 255`:
  have hRand :
      (((implOf run true (.inl (.inl (.inl 255)))).run ds2).run st2) =
      ((query (spec := unifSpec) 255 : ProbComp (Fin 256)) >>= fun r =>
        pure ((r, ds2), st2)) := by
    unfold implOf cliDrvImplKeygenM
    simp only [QueryImpl.add_apply, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply]
    rfl
  have hAother : Party.A.other = .B := rfl
  rw [hTargLen]
  simp only [VerifyMacSkipAdv.randByte, simulateQ_HasQuery_query, hAother]
  rw [hRand, bind_assoc]
  simp only [pure_bind]
  refine uniform_fin256_miss_bound (forgedWhisperWinByte g.session) qNext _ (fun r hHit => ?_)
    (fun r => ?_)
  · refine evalDist_bind_eq_zero_of_support _ _ fun res hres => ?_
    have hloop := injectLoop_fresh_inst run hRun tA tB t x g fsInit hinitS hoInit true s.val r.val
      0 64 ds2 st2 hInv2 bi im0 gs0 hbi_at him_at rfl ⟨s, rfl⟩ rfl rfl res hres
    rcases hloop with ⟨hst, ⟨_, hAllNe⟩ | ⟨hWon, hF⟩⟩
    · rcases hHit with ⟨j', hj', hEq⟩
      exact False.elim (hAllNe j' hj' (by simpa using hEq))
    · exact hContWon res.1.2 res.2 (hst ▸ hF) hWon
  · refine evalDist_bind_le_of_support _ _ qNext fun res hres => ?_
    have hloop := injectLoop_fresh_inst run hRun tA tB t x g fsInit hinitS hoInit true s.val r.val
      0 64 ds2 st2 hInv2 bi im0 gs0 hbi_at him_at rfl ⟨s, rfl⟩ rfl rfl res hres
    rcases hloop with ⟨hst, ⟨hds, _⟩ | ⟨hWon, hF⟩⟩
    · rw [hst, hds]; exact hContNext ds2 st2 hInv2
    · rw [hContWon res.1.2 res.2 (hst ▸ hF) hWon]; exact zero_le

/-- Deterministic prefix of `verifyMacSkipRun 1`: `initPrin prin0`, `initPrin prin1`,
`genSPK prin1 spkIdx0`. -/
private theorem verifyMacSkip_prefix_eq {run : CliRun} (hRun : MutantVerifyMacSkipGameRun run)
    (b : Bool) :
    (do
      let ((b', ds), st) ←
        ((simulateQ (implOf run b) (verifyMacSkipRun 1)).run {}).run
          (SignalPqxdh.KeyIndState.empty benchmarkSetup true)
      if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool)
      else pure (b' == b || keygenDriverSomeInstanceWon ds b)) =
    (($ᵗ KeygenTape8 : ProbComp _) >>= fun tA =>
     ($ᵗ KeygenTape8 : ProbComp _) >>= fun tB =>
      let entryA : SignalPqxdh.PrincipalEntry :=
        { secIKA0 := toU8 (kgIdPriv8 tA).toList, ikAPk := toU8 (kgIdPubVec8 tA).toList,
          secIKAsign := toU8 (kgIdPriv8 tA).toList, ikSignPk := toU8 (kgIdPubVec8 tA).toList,
          corrupted := false }
      let entryB : SignalPqxdh.PrincipalEntry :=
        { secIKA0 := toU8 (kgIdPriv8 tB).toList, ikAPk := toU8 (kgIdPubVec8 tB).toList,
          secIKAsign := toU8 (kgIdPriv8 tB).toList, ikSignPk := toU8 (kgIdPubVec8 tB).toList,
          corrupted := false }
      let bEntry : SignalPqxdh.SpkBundleEntry :=
        { spkSk := toU8 (kgSpkPriv8 tB).toList, spkPk := toU8 (kgSpkPubVec8 tB).toList,
          spkSig := toU8 (kgSpkSig8 tB).toList, pqspkSk := toU8 (kgKlrSecVec8 tB).toList,
          pqspkPk := toU8 (kgKlrPubVec8 tB).toList, pqspkSig := toU8 (kgKlrSig8 tB).toList }
      let ds0 : KeygenCliDriverState benchmarkSetup 1 :=
        { prins := [(prin1, toU8 (kgIdPubVec8 tB).toList), (prin0, toU8 (kgIdPubVec8 tA).toList)]
          bundles := [((prin1, spkIdx0), (toU8 (kgSpkPubVec8 tB).toList,
            toU8 (kgKlrPubVec8 tB).toList))]
          prinDirs := [(prin1, kgDir8 tB), (prin0, kgDir8 tA)]
          prinRegIds := [(prin1, kgRegId8 tB), (prin0, kgRegId8 tA)] }
      let st0 : SignalPqxdh.KeyIndState benchmarkSetup :=
        { SignalPqxdh.KeyIndState.empty benchmarkSetup true with
          principals := [(1, entryB), (0, entryA)]
          spkBundles := [((1, 0), bEntry)] }
      let prog3 := do
        runOneSession 1 sendIdx0 (kgBundleInput8 tB)
        runOneSession 1 sendIdx1 (kgBundleInput8 tB)
        runOneSession 1 sendIdx2 (kgBundleInput8 tB)
        pure false
      (((simulateQ (implOf run b) prog3).run ds0).run st0) >>= fun ((b', ds), st) =>
        if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool)
        else pure (b' == b || keygenDriverSomeInstanceWon ds b)) := by
  unfold verifyMacSkipRun
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, VerifyMacSkipAdv.kiQ,
    simulateQ_HasQuery_query]
  have hKgIn : ∀ t : KeygenTape8,
      cliKeygenInputs (keygenPartyAddress .B) benchmarkSetup.N_opk t = pqKeygenInputs .B 8 t :=
    fun _ => rfl
  have hKgOut : ∀ t : KeygenTape8,
      pqKeygenExpectedOutcome realPEParams .B 8 t = .exited 0 [] (filesOf (kgOut8 t)) := fun t => by
    unfold pqKeygenExpectedOutcome kgOut8 kgModel8
    generalize pqKeygenModel realPEParams realXeddsaSignVec .B 8 t = kp
    rcases kp with ⟨st, pub⟩
    rfl
  have hDirKg : ∀ t : KeygenTape8,
      cliKeygenReadBack (cliKeygenAllPaths benchmarkSetup.N_opk) (filesOf (kgOut8 t)) =
        kgDir8 t :=
    fun _ => rfl
  let mkEntry (t : KeygenTape8) : SignalPqxdh.PrincipalEntry :=
    { secIKA0 := toU8 (kgIdPriv8 t).toList, ikAPk := toU8 (kgIdPubVec8 t).toList,
      secIKAsign := toU8 (kgIdPriv8 t).toList, ikSignPk := toU8 (kgIdPubVec8 t).toList,
      corrupted := false }
  let mkBEntry (t : KeygenTape8) : SignalPqxdh.SpkBundleEntry :=
    { spkSk := toU8 (kgSpkPriv8 t).toList, spkPk := toU8 (kgSpkPubVec8 t).toList,
      spkSig := toU8 (kgSpkSig8 t).toList, pqspkSk := toU8 (kgKlrSecVec8 t).toList,
      pqspkPk := toU8 (kgKlrPubVec8 t).toList, pqspkSig := toU8 (kgKlrSig8 t).toList }
  have h1 : (((implOf run b (.inl (.inl (.inr (.initPrin prin0))))).run {}).run
      (SignalPqxdh.KeyIndState.empty benchmarkSetup true)) =
      (($ᵗ KeygenTape8 : ProbComp _) >>= fun tA =>
        pure ((.initPrinResp (toU8 (kgIdPubVec8 tA).toList) (toU8 (kgIdPubVec8 tA).toList),
          { prins := [(prin0, toU8 (kgIdPubVec8 tA).toList)]
            prinDirs := [(prin0, kgDir8 tA)]
            prinRegIds := [(prin0, kgRegId8 tA)] }),
          { SignalPqxdh.KeyIndState.empty benchmarkSetup true with
            principals := [(0, mkEntry tA)] })) := by
    unfold implOf cliDrvImplKeygenM
    dsimp only [QueryImpl.add_apply, cliDrvKeygenKiM]
    simp only [stateT_run_lift, stateT_run_liftM, StateT.run_bind, StateT.run_get,
      SignalPqxdh.KeyIndState.empty, List.any_nil, Bool.false_eq_true, ↓reduceIte,
      cliKeygenRunPure, pure_bind, bind_assoc]
    refine bind_congr fun (tA : KeygenTape8) => ?_
    rw [hKgIn tA, hRun.1 tA, hKgOut tA]
    simp only [hDirKg tA, keygenPubIdentityKey?_kgDir8, keygenPubRegId?_kgDir8,
      keygenPrivIdentitySk?_kgDir8, stateT_run_lift, StateT.run_bind, StateT.run_set,
      StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc]
    rfl
  rw [h1, bind_assoc]
  refine bind_congr fun (tA : KeygenTape8) => ?_
  simp only [pure_bind]
  have h2 : (((implOf run b (.inl (.inl (.inr (.initPrin prin1))))).run
      { prins := [(prin0, toU8 (kgIdPubVec8 tA).toList)]
        prinDirs := [(prin0, kgDir8 tA)]
        prinRegIds := [(prin0, kgRegId8 tA)] }).run
      { SignalPqxdh.KeyIndState.empty benchmarkSetup true with
        principals := [(0, mkEntry tA)] }) =
      (($ᵗ KeygenTape8 : ProbComp _) >>= fun tB =>
        pure ((.initPrinResp (toU8 (kgIdPubVec8 tB).toList) (toU8 (kgIdPubVec8 tB).toList),
          { prins := [(prin1, toU8 (kgIdPubVec8 tB).toList),
              (prin0, toU8 (kgIdPubVec8 tA).toList)]
            prinDirs := [(prin1, kgDir8 tB), (prin0, kgDir8 tA)]
            prinRegIds := [(prin1, kgRegId8 tB), (prin0, kgRegId8 tA)] }),
          { SignalPqxdh.KeyIndState.empty benchmarkSetup true with
            principals := [(1, mkEntry tB), (0, mkEntry tA)] })) := by
    unfold implOf cliDrvImplKeygenM
    dsimp only [QueryImpl.add_apply, cliDrvKeygenKiM]
    simp only [stateT_run_lift, stateT_run_liftM, StateT.run_bind, StateT.run_get,
      prin1, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq, Nat.zero_ne_one,
      ↓reduceIte, cliKeygenRunPure, pure_bind, bind_assoc]
    refine bind_congr fun (tB : KeygenTape8) => ?_
    rw [hKgIn tB, hRun.1 tB, hKgOut tB]
    simp only [hDirKg tB, keygenPubIdentityKey?_kgDir8, keygenPubRegId?_kgDir8,
      keygenPrivIdentitySk?_kgDir8, stateT_run_lift, StateT.run_bind, StateT.run_set,
      StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc]
    rfl
  rw [h2, bind_assoc]
  refine bind_congr fun tB => ?_
  simp only [pure_bind]
  have h3 : (((implOf run b (.inl (.inl (.inr (.genSPK prin1 spkIdx0))))).run
      { prins := [(prin1, toU8 (kgIdPubVec8 tB).toList), (prin0, toU8 (kgIdPubVec8 tA).toList)]
        prinDirs := [(prin1, kgDir8 tB), (prin0, kgDir8 tA)]
        prinRegIds := [(prin1, kgRegId8 tB), (prin0, kgRegId8 tA)] }).run
      { SignalPqxdh.KeyIndState.empty benchmarkSetup true with
        principals := [(1, mkEntry tB), (0, mkEntry tA)] }) =
      pure ((.bundleResp (kgBundleInput8 tB),
        { prins := [(prin1, toU8 (kgIdPubVec8 tB).toList), (prin0, toU8 (kgIdPubVec8 tA).toList)]
          bundles := [((prin1, spkIdx0), (toU8 (kgSpkPubVec8 tB).toList,
            toU8 (kgKlrPubVec8 tB).toList))]
          prinDirs := [(prin1, kgDir8 tB), (prin0, kgDir8 tA)]
          prinRegIds := [(prin1, kgRegId8 tB), (prin0, kgRegId8 tA)] }),
        { SignalPqxdh.KeyIndState.empty benchmarkSetup true with
          principals := [(1, mkEntry tB), (0, mkEntry tA)]
          spkBundles := [((1, 0), mkBEntry tB)] }) := by
    unfold implOf cliDrvImplKeygenM
    dsimp only [QueryImpl.add_apply, cliDrvKeygenKiM]
    simp only [stateT_run_lift, StateT.run_bind, StateT.run_get, StateT.run_set,
      StateT.run_modify, StateT.run_pure, SignalPqxdh.KeyIndState.empty, List.any_nil,
      Bool.false_eq_true, ↓reduceIte, prin1, spkIdx0, List.find?_cons, beq_self_eq_true,
      keygenPubSignedPreKey?_kgDir8, keygenPubLastResortKyber?_kgDir8,
      keygenPrivSignedPreKeySk?_kgDir8, keygenPrivLastResortKyberSk?_kgDir8, pure_bind,
      bind_assoc]
    dsimp only [kgBundleInput8, mkEntry, mkBEntry, keygenDrvMirror,
      CryptoVerification.E2E.bhBaseMirror]
  rw [h3, pure_bind]
  simp only [kgBundleInput8_encode_len_le, ↓reduceIte, simulateQ_bind, StateT.run_bind,
    bind_assoc]
  rfl

/-- Case 2 (`b = true`): miss probability is at most `27/64 + 3/2^250`. -/
private theorem verifyMacSkip_true_miss_bound {run : CliRun}
    (hRun : MutantVerifyMacSkipGameRun run) :
    𝒟[do
        let ((b', ds), st) ←
          ((simulateQ (implOf run true) (verifyMacSkipRun 1)).run {}).run
            (SignalPqxdh.KeyIndState.empty benchmarkSetup true)
        if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool)
        else pure (b' == true || keygenDriverSomeInstanceWon ds true)] {false} ≤
      (27 / 64 : ℝ≥0∞) + 3 / (2 : ℝ≥0∞) ^ 250 := by
  rw [verifyMacSkip_prefix_eq hRun true]
  refine evalDist_bind_le_of_support _ _ _ fun tA _ => ?_
  refine evalDist_bind_le_of_support _ _ _ fun tB _ => ?_
  set ds0 : KeygenCliDriverState benchmarkSetup 1 :=
    { prins := [(prin1, toU8 (kgIdPubVec8 tB).toList), (prin0, toU8 (kgIdPubVec8 tA).toList)]
      bundles := [((prin1, spkIdx0), (toU8 (kgSpkPubVec8 tB).toList,
        toU8 (kgKlrPubVec8 tB).toList))]
      prinDirs := [(prin1, kgDir8 tB), (prin0, kgDir8 tA)]
      prinRegIds := [(prin1, kgRegId8 tB), (prin0, kgRegId8 tA)] }
  set st0 : SignalPqxdh.KeyIndState benchmarkSetup :=
    { SignalPqxdh.KeyIndState.empty benchmarkSetup true with
      principals := [
        (1, { secIKA0 := toU8 (kgIdPriv8 tB).toList, ikAPk := toU8 (kgIdPubVec8 tB).toList,
              secIKAsign := toU8 (kgIdPriv8 tB).toList, ikSignPk := toU8 (kgIdPubVec8 tB).toList,
              corrupted := false }),
        (0, { secIKA0 := toU8 (kgIdPriv8 tA).toList, ikAPk := toU8 (kgIdPubVec8 tA).toList,
              secIKAsign := toU8 (kgIdPriv8 tA).toList, ikSignPk := toU8 (kgIdPubVec8 tA).toList,
              corrupted := false })]
      spkBundles := [((1, 0),
        { spkSk := toU8 (kgSpkPriv8 tB).toList, spkPk := toU8 (kgSpkPubVec8 tB).toList,
          spkSig := toU8 (kgSpkSig8 tB).toList, pqspkSk := toU8 (kgKlrSecVec8 tB).toList,
          pqspkPk := toU8 (kgKlrPubVec8 tB).toList, pqspkSig := toU8 (kgKlrSig8 tB).toList })] }
  have hInv0 : SessionInv tA tB 0 ds0 st0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun _ h => by cases h), (fun _ h => by cases h), rfl, rfl, ⟨false, rfl⟩, rfl,
     (fun _ h => by cases h), (fun _ h => by cases h)⟩
  let finCont (ds : KeygenCliDriverState benchmarkSetup 1)
      (st : SignalPqxdh.KeyIndState benchmarkSetup) : ProbComp Bool :=
    if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool)
    else pure (keygenDriverSomeInstanceWon ds true)
  let cont2 (ds : KeygenCliDriverState benchmarkSetup 1)
      (st : SignalPqxdh.KeyIndState benchmarkSetup) : ProbComp Bool :=
    (((simulateQ (implOf run true) (runOneSession 1 sendIdx2 (kgBundleInput8 tB))).run ds).run st) >>=
      fun res => finCont res.1.2 res.2
  let cont1 (ds : KeygenCliDriverState benchmarkSetup 1)
      (st : SignalPqxdh.KeyIndState benchmarkSetup) : ProbComp Bool :=
    (((simulateQ (implOf run true) (runOneSession 1 sendIdx1 (kgBundleInput8 tB))).run ds).run st) >>=
      fun res => cont2 res.1.2 res.2
  have hFinWon : ∀ ds st, FreshOnlyInv tA tB st →
      keygenDriverSomeInstanceWon ds true = true → 𝒟[finCont ds st] {false} = 0 := by
    intro ds st hF hw
    simp [finCont, allTestedSessionsFresh_of_freshOnly hF, hw]
  have hC2Won : ∀ ds st, FreshOnlyInv tA tB st →
      keygenDriverSomeInstanceWon ds true = true → 𝒟[cont2 ds st] {false} = 0 := by
    intro ds st hF hw
    refine evalDist_bind_eq_zero_of_support _ _ fun res hres => ?_
    have h := runOneSession_preserves_fresh_and_won run tA tB true sendIdx2 ds st hF res hres
    exact hFinWon res.1.2 res.2 h.1 (h.2 hw)
  have hC2Next : ∀ ds st, SessionInv tA tB 2 ds st →
      𝒟[cont2 ds st] {false} ≤ 2 * (1 / (2 : ℝ≥0∞) ^ 250) + (3 / 4 : ℝ≥0∞) * 1 := by
    intro ds st hI
    exact runOneSession_miss_bound run hRun tA tB sendIdx2 ds st hI finCont 1 hFinWon
      (fun _ _ _ => prob_le_one)
  have hC1Won : ∀ ds st, FreshOnlyInv tA tB st →
      keygenDriverSomeInstanceWon ds true = true → 𝒟[cont1 ds st] {false} = 0 := by
    intro ds st hF hw
    refine evalDist_bind_eq_zero_of_support _ _ fun res hres => ?_
    have h := runOneSession_preserves_fresh_and_won run tA tB true sendIdx1 ds st hF res hres
    exact hC2Won res.1.2 res.2 h.1 (h.2 hw)
  have hC1Next : ∀ ds st, SessionInv tA tB 1 ds st →
      𝒟[cont1 ds st] {false} ≤
        1 * (1 / (2 : ℝ≥0∞) ^ 250) + (3 / 4 : ℝ≥0∞) * (2 * (1 / (2 : ℝ≥0∞) ^ 250) + 3 / 4 * 1) := by
    intro ds st hI
    simpa [cont1, sendIdx1] using runOneSession_miss_bound run hRun tA tB sendIdx1 ds st hI cont2 _ hC2Won hC2Next
  have hC0 := runOneSession_miss_bound run hRun tA tB sendIdx0 ds0 st0 hInv0 cont1 _ hC1Won hC1Next
  have hGoalEq :
      ((((simulateQ (implOf run true) (do
          runOneSession 1 sendIdx0 (kgBundleInput8 tB)
          runOneSession 1 sendIdx1 (kgBundleInput8 tB)
          runOneSession 1 sendIdx2 (kgBundleInput8 tB)
          pure false)).run ds0).run st0) >>= fun ((b', ds), st) =>
        if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool)
        else pure (b' == true || keygenDriverSomeInstanceWon ds true)) =
      ((((simulateQ (implOf run true) (runOneSession 1 sendIdx0 (kgBundleInput8 tB))).run ds0).run st0) >>=
        fun res => cont1 res.1.2 res.2) := by
    have hft : (false == true) = false := rfl
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
      pure_bind, cont1, cont2, finCont, hft, Bool.false_or]
  rw [hGoalEq]
  refine hC0.trans ?_
  set δ : ℝ≥0∞ := 1 / (2 : ℝ≥0∞) ^ 250
  have hdivmul : ∀ (a b c d : ℝ≥0∞), b ≠ 0 → b ≠ ⊤ → d ≠ 0 → d ≠ ⊤ →
      (a / b) * (c / d) = (a * c) / (b * d) := fun a b c d hb0 hbt hd0 hdt => by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hb0) (Or.inl hbt)]
    ac_rfl
  have hmul : (0 : ℝ≥0∞) * δ + (3 / 4 : ℝ≥0∞) * (1 * δ + (3 / 4 : ℝ≥0∞) * (2 * δ + (3 / 4 : ℝ≥0∞) * 1)) ≤
      (27 / 64 : ℝ≥0∞) + 3 * δ := by
    simp only [zero_mul, zero_add, one_mul, mul_one, mul_add]
    have h916 : (3 / 4 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) = 9 / 16 := by
      rw [hdivmul _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have h27 : (3 / 4 : ℝ≥0∞) * ((3 / 4 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞)) = 27 / 64 := by
      rw [h916, hdivmul _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have h34_le : (3 / 4 : ℝ≥0∞) ≤ 1 := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    have h916_le : (9 / 16 : ℝ≥0∞) ≤ 1 := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    have h1 : (3 / 4 : ℝ≥0∞) * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right h34_le zero_le
    have h2 : (3 / 4 : ℝ≥0∞) * ((3 / 4 : ℝ≥0∞) * (2 * δ)) ≤ 2 * δ := by
      rw [← mul_assoc, ← mul_assoc, h916]
      calc (9 / 16 : ℝ≥0∞) * 2 * δ ≤ 1 * 2 * δ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h916_le zero_le) zero_le
        _ = 2 * δ := by rw [one_mul]
    calc (3 / 4 : ℝ≥0∞) * δ + ((3 / 4 : ℝ≥0∞) * ((3 / 4 : ℝ≥0∞) * (2 * δ)) +
            (3 / 4 : ℝ≥0∞) * ((3 / 4 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞)))
        ≤ 1 * δ + (2 * δ + 27 / 64) := add_le_add h1 (add_le_add h2 (le_of_eq h27))
      _ = 27 / 64 + (1 * δ + 2 * δ) := by ac_rfl
      _ = 27 / 64 + 3 * δ := by rw [← add_mul]; norm_num
  have h3 : (3 : ℝ≥0∞) * δ = 3 / (2 : ℝ≥0∞) ^ 250 := by
    change (3 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) = 3 / (2 : ℝ≥0∞) ^ 250
    rw [mul_one_div]
  rw [← h3]
  simpa [sendIdx0] using hmul

/-- Case 1 (`b = false`): the adversary wins with probability `1`. -/
private theorem verifyMacSkip_false_win {run : CliRun}
    (hRun : MutantVerifyMacSkipGameRun run) :
    𝒟[do
        let ((b', ds), st) ←
          ((simulateQ (implOf run false) (verifyMacSkipRun 1)).run {}).run
            (SignalPqxdh.KeyIndState.empty benchmarkSetup true)
        if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool)
        else pure (b' == false || keygenDriverSomeInstanceWon ds false)] {true} = 1 := by
  have hzero : 𝒟[do
        let ((b', ds), st) ←
          ((simulateQ (implOf run false) (verifyMacSkipRun 1)).run {}).run
            (SignalPqxdh.KeyIndState.empty benchmarkSetup true)
        if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool)
        else pure (b' == false || keygenDriverSomeInstanceWon ds false)] {false} = 0 := by
    rw [verifyMacSkip_prefix_eq hRun false]
    refine evalDist_bind_eq_zero_of_support _ _ fun tA _ => ?_
    refine evalDist_bind_eq_zero_of_support _ _ fun tB _ => ?_
    refine evalDist_bind_eq_zero_of_support _ _ fun res hres => ?_
    let entryA : SignalPqxdh.PrincipalEntry :=
      { secIKA0 := toU8 (kgIdPriv8 tA).toList, ikAPk := toU8 (kgIdPubVec8 tA).toList,
        secIKAsign := toU8 (kgIdPriv8 tA).toList, ikSignPk := toU8 (kgIdPubVec8 tA).toList,
        corrupted := false }
    let entryB : SignalPqxdh.PrincipalEntry :=
      { secIKA0 := toU8 (kgIdPriv8 tB).toList, ikAPk := toU8 (kgIdPubVec8 tB).toList,
        secIKAsign := toU8 (kgIdPriv8 tB).toList, ikSignPk := toU8 (kgIdPubVec8 tB).toList,
        corrupted := false }
    let bEntry : SignalPqxdh.SpkBundleEntry :=
      { spkSk := toU8 (kgSpkPriv8 tB).toList, spkPk := toU8 (kgSpkPubVec8 tB).toList,
        spkSig := toU8 (kgSpkSig8 tB).toList, pqspkSk := toU8 (kgKlrSecVec8 tB).toList,
        pqspkPk := toU8 (kgKlrPubVec8 tB).toList, pqspkSig := toU8 (kgKlrSig8 tB).toList }
    let st0 : SignalPqxdh.KeyIndState benchmarkSetup :=
      { SignalPqxdh.KeyIndState.empty benchmarkSetup true with
        principals := [(1, entryB), (0, entryA)]
        spkBundles := [((1, 0), bEntry)] }
    have hF0 : FreshOnlyInv tA tB st0 := ⟨rfl, rfl, fun _ h => by cases h⟩
    simp only [simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hres
    rcases hres with ⟨y0, hy0, y1, hy1, y2, hy2, hpure⟩
    have h0 := runOneSession_preserves_fresh_and_won run tA tB false sendIdx0 _ st0 hF0 y0 hy0
    have h1 := runOneSession_preserves_fresh_and_won run tA tB false sendIdx1 _ _ h0.1 y1 hy1
    have h2 := runOneSession_preserves_fresh_and_won run tA tB false sendIdx2 _ _ h1.1 y2 hy2
    simp only [simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hpure
    subst hpure
    simp [allTestedSessionsFresh_of_freshOnly h2.1]
  have hsum : 𝒟[do
        let ((b', ds), st) ←
          ((simulateQ (implOf run false) (verifyMacSkipRun 1)).run {}).run
            (SignalPqxdh.KeyIndState.empty benchmarkSetup true)
        if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool)
        else pure (b' == false || keygenDriverSomeInstanceWon ds false)] {true} +
      𝒟[do
        let ((b', ds), st) ←
          ((simulateQ (implOf run false) (verifyMacSkipRun 1)).run {}).run
            (SignalPqxdh.KeyIndState.empty benchmarkSetup true)
        if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool)
        else pure (b' == false || keygenDriverSomeInstanceWon ds false)] {false} = 1 := by
    simp
  rw [hzero, add_zero] at hsum
  exact hsum

/-- Core lower bound under `MutantVerifyMacSkipGameRun`: `1 ≤ Adv + 27/64 + 3/2^250`. -/
private theorem advantage_bound_of_gameRun {run : CliRun} (hRun : MutantVerifyMacSkipGameRun run) :
    1 ≤ CliPqxdhWithKeygenAdvantage benchmarkSetup run realMathOracles realPEParamsWithKeygen
      1 benchmarkQep x25519DecT x25519EncT (verifyMacSkipAdv 1) +
      (27 / 64 : ℝ≥0∞) + 3 / (2 : ℝ≥0∞) ^ 250 := by
  set exp := cliPqExpWithKeygen benchmarkSetup run realMathOracles realPEParamsWithKeygen
    1 benchmarkQep x25519DecT x25519EncT (verifyMacSkipAdv 1)
  let runB (b : Bool) : ProbComp Bool := do
    let ((b', ds), st) ←
      ((simulateQ (implOf run b) (verifyMacSkipRun 1)).run {}).run
        (SignalPqxdh.KeyIndState.empty benchmarkSetup true)
    if !allTestedSessionsFresh P0 st then ($ᵗ Bool : ProbComp Bool)
    else pure (b' == b || keygenDriverSomeInstanceWon ds b)
  have hexp_eq : exp = (($ᵗ Bool : ProbComp Bool) >>= runB) := rfl
  have hFalse : 𝒟[runB false] {true} = 1 := verifyMacSkip_false_win hRun
  have hTrue : 𝒟[runB true] {false} ≤ (27 / 64 : ℝ≥0∞) + 3 / (2 : ℝ≥0∞) ^ 250 :=
    verifyMacSkip_true_miss_bound hRun
  -- Combine `hFalse` and `hTrue`: `𝒟[exp] {true} = 1/2 + (1/2) * 𝒟[runB true] {true}`,
  -- hence `𝒟[exp].boolBias = 𝒟[runB true] {true}`!
  have hexp_true : 𝒟[exp] {true} = (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * 𝒟[runB true] {true} := by
    let : MeasurableSpace Bool := ⊤
    rw [hexp_eq, evalDist_bind_of_discrete,
      Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable,
      lintegral_fintype, Fintype.sum_bool]
    have hhalf : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun x => by
      simp [Fintype.card_bool, one_div]
    rw [hhalf false, hhalf true, hFalse, one_mul, mul_comm (𝒟[runB true] {true}), add_comm]
  have hbias_eq : 𝒟[exp].boolBias = 𝒟[runB true] {true} := by
    rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure 𝒟[exp], hexp_true]
    have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have hdiff : ENNReal.absDiff ((1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * 𝒟[runB true] {true}) (1 / 2) =
        (1 / 2 : ℝ≥0∞) * 𝒟[runB true] {true} := by
      simp only [ENNReal.absDiff, tsub_eq_zero_of_le le_self_add, add_zero,
        ENNReal.add_sub_cancel_left hhalf_ne]
    rw [hdiff, ← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  change 1 ≤ 𝒟[exp].boolBias + (27 / 64 : ℝ≥0∞) + 3 / (2 : ℝ≥0∞) ^ 250
  rw [hbias_eq]
  have hsum : 𝒟[runB true] {true} + 𝒟[runB true] {false} = 1 := by
    simp
  exact hsum.symm.trans_le ((add_le_add le_rfl hTrue).trans_eq (add_assoc _ _ _).symm)

/-- Total-spec advantage strict lower bound (`> 1/4 = benchmarkEpsTarget`). -/
theorem benchmarkAdvantage_gt_of_totalSpec {run : CliRun}
    (hSpec : MutantVerifyMacSkipTotalSpec run) :
    benchmarkEpsTarget <
      CliPqxdhWithKeygenAdvantage benchmarkSetup run realMathOracles realPEParamsWithKeygen
        1 benchmarkQep x25519DecT x25519EncT (verifyMacSkipAdv 1) := by
  have hb := advantage_bound_of_gameRun (gameRun_of_totalSpec hSpec)
  by_contra hle
  push Not at hle
  have h1 : (1 : ℝ≥0∞) ≤ (1 / 4 : ℝ≥0∞) + 27 / 64 + 3 / (2 : ℝ≥0∞) ^ 250 := by
    refine hb.trans ?_
    exact add_le_add (add_le_add hle le_rfl) le_rfl
  have hlt : (1 / 4 : ℝ≥0∞) + 27 / 64 + 3 / (2 : ℝ≥0∞) ^ 250 < 1 := by
    have h3 : (3 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 250 < 1 / 64 := by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_comm (1 / 64 : ℝ≥0∞), mul_one_div,
        ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have h44 : (1 / 4 : ℝ≥0∞) + 27 / 64 + 1 / 64 = 44 / 64 := by
      rw [show (1 / 4 : ℝ≥0∞) = 16 / 64 by
        rw [show (16 : ℝ≥0∞) = 1 * 16 by norm_num, show (64 : ℝ≥0∞) = 4 * 16 by norm_num,
          ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]]
      rw [← ENNReal.add_div, ← ENNReal.add_div]; norm_num
    have h44_lt : (44 / 64 : ℝ≥0∞) < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    have hne_lhs : (1 / 4 : ℝ≥0∞) + 27 / 64 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num),
        ENNReal.div_ne_top (by norm_num) (by norm_num)⟩
    calc (1 / 4 : ℝ≥0∞) + 27 / 64 + 3 / (2 : ℝ≥0∞) ^ 250
        < (1 / 4 : ℝ≥0∞) + 27 / 64 + 1 / 64 := ENNReal.add_lt_add_left hne_lhs h3
      _ = 44 / 64 := h44
      _ < 1 := h44_lt
  exact not_lt_of_ge h1 hlt

/-- Tier 2 disproof for any parsed ELF whose `cliRun elf` satisfies `MutantVerifyMacSkipTotalSpec`. -/
theorem disproof_tier2_of_total_spec {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hSpec : MutantVerifyMacSkipTotalSpec (cliRun elf)) :
    GameAdvantageRefuted bytes :=
  gameAdvantageRefuted_of_attack hParse (by unfold benchmarkMaxMsgLen; omega) (verifyMacSkipAdv 1)
    (verifyMacSkipAdv_admissible 1 (by unfold benchmarkMaxMsgLen; omega))
    (benchmarkAdvantage_gt_of_totalSpec hSpec)

/-! ## 6. `SampleNTT` Transfer (`MutantVerifyMacSkipSpec` + `BenchmarkSampleNttRare`) -/

/-- Classical patched runner agreeing with `cliRun elf` off `CliKeygenExcusedAbort`, while
filling in the expected `Synthetic/Bug05` outcomes on excused `SampleNTT`-stuck calls. -/
private def patchInitMatch (i : Inputs)
    (r : Option (RecordExtras × GhostState CryptoVerification.E2E.Bytes)) : Option Outcome :=
  match r with
  | some (x, g) =>
      some (.exited 0 [] (fun p =>
        if Arm64.normalizePath p = Arm64.normalizePath (sessionFile (partyAddress .B)) then
          some (encodeRecordUnderExtras (fun _ => x) g)
        else filesOf i.files p))
  | none => some (.exited 0 [] (filesOf i.files))

private noncomputable def patchMutantRun (elf : ElfImage) : CliRun :=
  fun i =>
    let exc := CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i
    open Classical in
    if exc then
      if hKg : ∃ t : KeygenTape8, i = pqKeygenInputs .B 8 t then
        some (pqKeygenExpectedOutcome realPEParams .B 8 hKg.choose)
      else if hInit : ∃ (tA tB : KeygenTape8) (t : List.Vector (BitVec 8) initiateTapeLen),
          i = cliKeygenInitInp (dirAInitOf tA tB)
            ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t then
        let tA := hInit.choose
        let tB := hInit.choose_spec.choose
        let t := hInit.choose_spec.choose_spec.choose
        patchInitMatch i (initiateState X0 realPEParams .A (stA0Of tA tB).me (kgBundleFields8 tB) t)
      else
        some (.exited 0 [] (filesOf i.files))
    else
      cliRun elf i

private theorem patchMutantRun_eq_of_not_exc (elf : ElfImage) (i : Inputs)
    (hNot : ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i) :
    patchMutantRun elf i = cliRun elf i := by
  unfold patchMutantRun
  dsimp only
  simp only [hNot, ↓reduceIte]

private theorem pqKeygenInputs_inj {t₁ t₂ : KeygenTape8}
    (h : pqKeygenInputs .B 8 t₁ = pqKeygenInputs .B 8 t₂) : t₁ = t₂ := by
  have hf := congrArg Inputs.files h
  simp only [pqKeygenInputs, CryptoVerification.SignalSession.pqKeygenInputsFor,
    List.cons.injEq, Prod.mk.injEq, and_true, true_and] at hf
  exact Subtype.ext hf

private theorem cliKeygenInitInp_valid8 (tA tB : KeygenTape8)
    (t : List.Vector (BitVec 8) initiateTapeLen) :
    ∀ f ∈ (cliKeygenInitInp (dirAInitOf tA tB)
      ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t).files, f.1 ∈ validPaths8 := by
  intro f hf'
  simp only [cliKeygenInitInp, cliKeygenDirInputs, dirAInitOf, List.mem_append, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false] at hf'
  rcases hf' with ((⟨h1, _⟩ | rfl | rfl) | hbf) | rfl
  · simpa [List.contains_eq_mem] using
      List.all_eq_true.mp kgOutPaths8_props.2.2.2.1 f.1 (kgDir8_mem_allPaths_and_len tA f h1).1
  · dsimp only; decide
  · dsimp only; decide
  · exact (publicBundle_kg8_files_valid tB f hbf).1
  · dsimp only; decide

private theorem cliKeygenInitInp_bundle_files (tA tB : KeygenTape8)
    (t : List.Vector (BitVec 8) initiateTapeLen) :
    filesOf (cliKeygenInitInp (dirAInitOf tA tB)
      ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t).files (bundleDir ++ "/identity-key") =
      some (djbKey (kgIdPubVec8 tB)) ∧
    filesOf (cliKeygenInitInp (dirAInitOf tA tB)
      ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t).files (bundleDir ++ "/registration-id") =
      some (le32 (kgRegId8 tB)) ∧
    filesOf (cliKeygenInitInp (dirAInitOf tA tB)
      ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t).files (bundleDir ++ "/signed-pre-key") =
      some (le32 1#32 ++ djbKey (kgSpkPubVec8 tB) ++ (kgSpkSig8 tB).toList) ∧
    filesOf (cliKeygenInitInp (dirAInitOf tA tB)
      ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t).files (bundleDir ++ "/kyber-pre-key") =
      some (le32 1#32 ++ kyberKey (kgKlrPubVec8 tB) ++ (kgKlrSig8 tB).toList) := by
  have hfiles :
      (cliKeygenInitInp (dirAInitOf tA tB)
        ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t).files =
      dirAInitOf tA tB ++
        [(bundleDir ++ "/identity-key", djbKey (kgIdPubVec8 tB)),
         (bundleDir ++ "/registration-id", le32 (kgRegId8 tB)),
         (bundleDir ++ "/signed-pre-key",
           le32 1#32 ++ djbKey (kgSpkPubVec8 tB) ++ (kgSpkSig8 tB).toList),
         (bundleDir ++ "/kyber-pre-key",
           le32 1#32 ++ kyberKey (kgKlrPubVec8 tB) ++ (kgKlrSig8 tB).toList)] ++
        [(coinsFile, t.toList)] := rfl
  have h1 : (coinsFile == bundleDir ++ "/identity-key") = false := by decide
  have h2 : (coinsFile == bundleDir ++ "/registration-id") = false := by decide
  have h3 : (coinsFile == bundleDir ++ "/signed-pre-key") = false := by decide
  have h4 : (coinsFile == bundleDir ++ "/kyber-pre-key") = false := by decide
  have hne12 : (bundleDir ++ "/registration-id" == bundleDir ++ "/identity-key") = false := by
    decide
  have hne13 : (bundleDir ++ "/signed-pre-key" == bundleDir ++ "/identity-key") = false := by
    decide
  have hne14 : (bundleDir ++ "/kyber-pre-key" == bundleDir ++ "/identity-key") = false := by
    decide
  have hne23 : (bundleDir ++ "/signed-pre-key" == bundleDir ++ "/registration-id") = false := by
    decide
  have hne24 : (bundleDir ++ "/kyber-pre-key" == bundleDir ++ "/registration-id") = false := by
    decide
  have hne34 : (bundleDir ++ "/kyber-pre-key" == bundleDir ++ "/signed-pre-key") = false := by
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [filesOf_valid8_at_valid (cliKeygenInitInp_valid8 tA tB t) (by decide), hfiles]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.find?_cons,
      h1, hne14, hne13, hne12, beq_self_eq_true, Option.map_some]
  · rw [filesOf_valid8_at_valid (cliKeygenInitInp_valid8 tA tB t) (by decide), hfiles]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.find?_cons,
      h2, hne24, hne23, beq_self_eq_true, Option.map_some]
  · rw [filesOf_valid8_at_valid (cliKeygenInitInp_valid8 tA tB t) (by decide), hfiles]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.find?_cons,
      h3, hne34, beq_self_eq_true, Option.map_some]
  · rw [filesOf_valid8_at_valid (cliKeygenInitInp_valid8 tA tB t) (by decide), hfiles]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.find?_cons,
      h4, beq_self_eq_true, Option.map_some]

private theorem cliProcessInputs_files_at_valid8 {i : Inputs}
    (hdirs : i.dirs = partyDirs ∨ i.dirs = partyDirs ++ [bundleDir])
    (hval : ∀ f ∈ i.files, f.1 ∈ validPaths8) {p : String} (hp : p ∈ validPaths8) :
    (initFsState (cliProcessInputs i)).files p = (filesOf i.files p).map Arm64.FsEntry.file := by
  unfold cliProcessInputs
  exact initFsState_valid8_files_at_valid hdirs hval hp

private theorem initiateState_congr {m₁ m₂ : CryptoVerification.E2E.LocalIdentity}
    {b₁ b₂ : PreKeyBundleFields} {t₁ t₂ : List.Vector (BitVec 8) initiateTapeLen}
    (hm : m₁ = m₂) (hb : b₁ = b₂) (ht : t₁ = t₂) :
    initiateState X0 realPEParams .A m₁ b₁ t₁ = initiateState X0 realPEParams .A m₂ b₂ t₂ := by
  subst hm; subst hb; subst ht; rfl

private theorem pqInitInputs_valid8 (tA tB : KeygenTape8)
    (t : List.Vector (BitVec 8) initiateTapeLen) :
    ∀ f ∈ (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files,
      f.1 ∈ validPaths8 := by
  intro f hf'
  simp only [pqInitInputs, CryptoVerification.SignalSession.pqInputs,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf'
  rcases hf' with (h1 | h2) | rfl
  · exact (encodeDir_stA0Of_paths_valid tA tB f h1).1
  · exact (publicBundle_kg8_files_valid tB f h2).1
  · dsimp only; decide

private theorem initInp_determines_state {tA₁ tB₁ tA₂ tB₂ : KeygenTape8}
    {t₁ t₂ : List.Vector (BitVec 8) initiateTapeLen}
    (h : cliKeygenInitInp (dirAInitOf tA₁ tB₁)
          ((publicBundleOf (kgBundleFields8 tB₁)).files bundleDir) t₁ =
        cliKeygenInitInp (dirAInitOf tA₂ tB₂)
          ((publicBundleOf (kgBundleFields8 tB₂)).files bundleDir) t₂) :
    (stA0Of tA₁ tB₁).me = (stA0Of tA₂ tB₂).me ∧
    kgBundleFields8 tB₁ = kgBundleFields8 tB₂ ∧
    t₁ = t₂ := by
  have hf := congrArg (fun x => filesOf x.files) h
  -- 1. Extract `t₁ = t₂` from `coinsFile`!
  have ht : t₁ = t₂ := by
    have hc := congrFun hf coinsFile
    rw [filesOf_valid8_at_valid (cliKeygenInitInp_valid8 tA₁ tB₁ t₁) (by decide),
      filesOf_valid8_at_valid (cliKeygenInitInp_valid8 tA₂ tB₂ t₂) (by decide)] at hc
    simp only [cliKeygenInitInp, cliKeygenDirInputs, List.reverse_append, List.find?_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.find?_cons, beq_self_eq_true,
      Option.some_or, Option.map_some, Option.some.injEq] at hc
    exact Subtype.ext hc
  -- 2. Extract `kgBundleFields8 tB₁ = kgBundleFields8 tB₂` from the 4 `bundle/*` files!
  have hb1 := cliKeygenInitInp_bundle_files tA₁ tB₁ t₁
  have hb2 := cliKeygenInitInp_bundle_files tA₂ tB₂ t₂
  have hidB : kgIdPubVec8 tB₁ = kgIdPubVec8 tB₂ := by
    have h1 := congrFun hf (bundleDir ++ "/identity-key")
    rw [hb1.1, hb2.1] at h1
    have h1' := Option.some.inj h1
    unfold djbKey at h1'
    exact Subtype.ext (List.cons.inj h1').2
  have hregB : kgRegId8 tB₁ = kgRegId8 tB₂ := by
    have h1 := congrFun hf (bundleDir ++ "/registration-id")
    rw [hb1.2.1, hb2.2.1] at h1
    have h1' := Option.some.inj h1
    have hdec := congrArg keygenLe32ToBitVec32 h1'
    rw [keygenLe32ToBitVec32_le32, keygenLe32ToBitVec32_le32] at hdec
    exact Option.some.inj hdec
  have hspkB : kgSpkPubVec8 tB₁ = kgSpkPubVec8 tB₂ ∧ kgSpkSig8 tB₁ = kgSpkSig8 tB₂ := by
    have h1 := congrFun hf (bundleDir ++ "/signed-pre-key")
    rw [hb1.2.2.1, hb2.2.2.1] at h1
    have h1' := Option.some.inj h1
    have hdrop5 := congrArg (fun l => l.drop 5) h1'
    have hdrop : ∀ (pk : List.Vector (BitVec 8) 32) (sig : List.Vector (BitVec 8) 64),
        (le32 1#32 ++ djbKey pk ++ sig.toList).drop 5 = pk.toList ++ sig.toList := by
      intro pk sig
      have heq : le32 1#32 ++ djbKey pk ++ sig.toList =
          (le32 1#32 ++ [0x05#8]) ++ (pk.toList ++ sig.toList) := by simp [djbKey, List.append_assoc]
      rw [heq, List.drop_append_of_le_length (by rfl), List.drop_of_length_le (by rfl), List.nil_append]
    rw [hdrop, hdrop] at hdrop5
    have hsplit : ∀ (a : List.Vector (BitVec 8) 32) (b : List.Vector (BitVec 8) 64),
        (a.toList ++ b.toList).take 32 = a.toList ∧ (a.toList ++ b.toList).drop 32 = b.toList := by
      intro a b
      exact ⟨by rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)],
             by rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
               List.nil_append]⟩
    have hpk := congrArg (fun l => l.take 32) hdrop5
    have hsig := congrArg (fun l => l.drop 32) hdrop5
    rw [(hsplit _ _).1, (hsplit _ _).1] at hpk
    rw [(hsplit _ _).2, (hsplit _ _).2] at hsig
    exact ⟨Subtype.ext hpk, Subtype.ext hsig⟩
  have hklrB : kgKlrPubVec8 tB₁ = kgKlrPubVec8 tB₂ ∧ kgKlrSig8 tB₁ = kgKlrSig8 tB₂ := by
    have h1 := congrFun hf (bundleDir ++ "/kyber-pre-key")
    rw [hb1.2.2.2, hb2.2.2.2] at h1
    have h1' := Option.some.inj h1
    have hdrop5 := congrArg (fun l => l.drop 5) h1'
    have hdrop : ∀ (pk : List.Vector (BitVec 8) 1568) (sig : List.Vector (BitVec 8) 64),
        (le32 1#32 ++ kyberKey pk ++ sig.toList).drop 5 = pk.toList ++ sig.toList := by
      intro pk sig
      have heq : le32 1#32 ++ kyberKey pk ++ sig.toList =
          (le32 1#32 ++ [0x08#8]) ++ (pk.toList ++ sig.toList) := by simp [kyberKey, List.append_assoc]
      rw [heq, List.drop_append_of_le_length (by rfl), List.drop_of_length_le (by rfl), List.nil_append]
    rw [hdrop, hdrop] at hdrop5
    have hsplit : ∀ (a : List.Vector (BitVec 8) 1568) (b : List.Vector (BitVec 8) 64),
        (a.toList ++ b.toList).take 1568 = a.toList ∧ (a.toList ++ b.toList).drop 1568 = b.toList := by
      intro a b
      exact ⟨by rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)],
             by rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
               List.nil_append]⟩
    have hpk := congrArg (fun l => l.take 1568) hdrop5
    have hsig := congrArg (fun l => l.drop 1568) hdrop5
    rw [(hsplit _ _).1, (hsplit _ _).1] at hpk
    rw [(hsplit _ _).2, (hsplit _ _).2] at hsig
    exact ⟨Subtype.ext hpk, Subtype.ext hsig⟩
  -- 3. Extract `(stA0Of tA₁ tB₁).me = (stA0Of tA₂ tB₂).me` via `FsReadEquiv` to `pqInitInputs`!
  have hme : (stA0Of tA₁ tB₁).me = (stA0Of tA₂ tB₂).me := by
    have hfeq1 := (dirAInit_valid_and_fsReadEquiv tA₁ tB₁ t₁).2.2.2.1
    have hfeq2 := (dirAInit_valid_and_fsReadEquiv tA₂ tB₂ t₂).2.2.2.1
    have hni : Arm64.normalizePath identityKeyPairFile = ["identity-key-pair"] := by decide
    have hnr : Arm64.normalizePath registrationIdFile = ["registration-id"] := by decide
    have hidA_eq : filesOf (pqInitInputs realPEParams (stA0Of tA₁ tB₁) (kgBundleFields8 tB₁) t₁).files
        identityKeyPairFile =
        filesOf (pqInitInputs realPEParams (stA0Of tA₂ tB₂) (kgBundleFields8 tB₂) t₂).files
          identityKeyPairFile := by
      have hnb : ¬ isBaseKeysPath identityKeyPairFile := by
        rintro ⟨j, hj⟩; rw [hni, norm_baseKeysFile] at hj; simp at hj
      have h1 := hfeq1 identityKeyPairFile (by decide) hnb
      have h2 := hfeq2 identityKeyPairFile (by decide) hnb
      have heq_fs : (initFsState (cliProcessInputs (cliKeygenInitInp (dirAInitOf tA₁ tB₁)
          ((publicBundleOf (kgBundleFields8 tB₁)).files bundleDir) t₁))).files identityKeyPairFile =
          (initFsState (cliProcessInputs (cliKeygenInitInp (dirAInitOf tA₂ tB₂)
          ((publicBundleOf (kgBundleFields8 tB₂)).files bundleDir) t₂))).files identityKeyPairFile := by
        rw [h]
      have hcomb := h1.trans (heq_fs.trans h2.symm)
      rw [cliProcessInputs_files_at_valid8 (Or.inr rfl) (pqInitInputs_valid8 tA₁ tB₁ t₁) (by decide),
        cliProcessInputs_files_at_valid8 (Or.inr rfl) (pqInitInputs_valid8 tA₂ tB₂ t₂) (by decide)] at hcomb
      cases hL : filesOf (pqInitInputs realPEParams (stA0Of tA₁ tB₁) (kgBundleFields8 tB₁) t₁).files
          identityKeyPairFile <;>
        cases hR : filesOf (pqInitInputs realPEParams (stA0Of tA₂ tB₂) (kgBundleFields8 tB₂) t₂).files
          identityKeyPairFile <;>
        simp [hL, hR] at hcomb ⊢
      exact hcomb
    have hregA_eq : filesOf (pqInitInputs realPEParams (stA0Of tA₁ tB₁) (kgBundleFields8 tB₁) t₁).files
        registrationIdFile =
        filesOf (pqInitInputs realPEParams (stA0Of tA₂ tB₂) (kgBundleFields8 tB₂) t₂).files
          registrationIdFile := by
      have hnb : ¬ isBaseKeysPath registrationIdFile := by
        rintro ⟨j, hj⟩; rw [hnr, norm_baseKeysFile] at hj; simp at hj
      have h1 := hfeq1 registrationIdFile (by decide) hnb
      have h2 := hfeq2 registrationIdFile (by decide) hnb
      have heq_fs : (initFsState (cliProcessInputs (cliKeygenInitInp (dirAInitOf tA₁ tB₁)
          ((publicBundleOf (kgBundleFields8 tB₁)).files bundleDir) t₁))).files registrationIdFile =
          (initFsState (cliProcessInputs (cliKeygenInitInp (dirAInitOf tA₂ tB₂)
          ((publicBundleOf (kgBundleFields8 tB₂)).files bundleDir) t₂))).files registrationIdFile := by
        rw [h]
      have hcomb := h1.trans (heq_fs.trans h2.symm)
      rw [cliProcessInputs_files_at_valid8 (Or.inr rfl) (pqInitInputs_valid8 tA₁ tB₁ t₁) (by decide),
        cliProcessInputs_files_at_valid8 (Or.inr rfl) (pqInitInputs_valid8 tA₂ tB₂ t₂) (by decide)] at hcomb
      cases hL : filesOf (pqInitInputs realPEParams (stA0Of tA₁ tB₁) (kgBundleFields8 tB₁) t₁).files
          registrationIdFile <;>
        cases hR : filesOf (pqInitInputs realPEParams (stA0Of tA₂ tB₂) (kgBundleFields8 tB₂) t₂).files
          registrationIdFile <;>
        simp [hL, hR] at hcomb ⊢
      exact hcomb
    have hlookup_pq : ∀ (tA tB : KeygenTape8) (t : List.Vector (BitVec 8) initiateTapeLen),
        filesOf (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files
          identityKeyPairFile =
          some (IdentityKeyPairStructure.encode ⟨djbKey (kgIdPubVec8 tA), (kgIdPriv8 tA).toList⟩) ∧
        filesOf (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files
          registrationIdFile = some (le32 (kgRegId8 tA)) := by
      intro tA tB t
      have hnd := pqInitInputs_nodup tA tB t
      refine ⟨filesOf_valid8_mem_of_nodup (pqInitInputs_valid8 tA tB t) hnd (by
          refine List.mem_append_left _ (List.mem_append_left _ ?_)
          unfold encodeDir stA0Of
          exact List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        filesOf_valid8_mem_of_nodup (pqInitInputs_valid8 tA tB t) hnd (by
          refine List.mem_append_left _ (List.mem_append_left _ ?_)
          unfold encodeDir stA0Of
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩
    rw [(hlookup_pq tA₁ tB₁ t₁).1, (hlookup_pq tA₂ tB₂ t₂).1] at hidA_eq
    rw [(hlookup_pq tA₁ tB₁ t₁).2, (hlookup_pq tA₂ tB₂ t₂).2] at hregA_eq
    have hidA' := Option.some.inj hidA_eq
    rw [identityKeyPair_encode_form, identityKeyPair_encode_form] at hidA'
    have hdrop37 := congrArg (fun l => l.drop 37) hidA'
    have h37 : ∀ (pk sk : List.Vector (BitVec 8) 32),
        ([0x0a#8, 0x21#8, 0x05#8] ++ pk.toList ++ [0x12#8, 0x20#8] ++ sk.toList).drop 37 =
          sk.toList := by
      intro pk sk
      have hl : ([0x0a#8, 0x21#8, 0x05#8] ++ pk.toList ++ [0x12#8, 0x20#8]).length = 37 := by simp
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
    rw [h37, h37] at hdrop37
    have hskA : kgIdPriv8 tA₁ = kgIdPriv8 tA₂ := Subtype.ext hdrop37
    have hregA' := Option.some.inj hregA_eq
    have hregA : kgRegId8 tA₁ = kgRegId8 tA₂ := by
      have hd := congrArg keygenLe32ToBitVec32 hregA'
      rw [keygenLe32ToBitVec32_le32, keygenLe32ToBitVec32_le32] at hd
      exact Option.some.inj hd
    cases hm1 : (stA0Of tA₁ tB₁).me with
    | mk id1 reg1 =>
      cases hm2 : (stA0Of tA₂ tB₂).me with
      | mk id2 reg2 =>
        have h1 : id1 = kgIdPriv8 tA₁ := congrArg CryptoVerification.E2E.LocalIdentity.idPriv hm1.symm
        have h2 : id2 = kgIdPriv8 tA₂ := congrArg CryptoVerification.E2E.LocalIdentity.idPriv hm2.symm
        have h3 : reg1 = kgRegId8 tA₁ := congrArg CryptoVerification.E2E.LocalIdentity.regId hm1.symm
        have h4 : reg2 = kgRegId8 tA₂ := congrArg CryptoVerification.E2E.LocalIdentity.regId hm2.symm
        rw [h1, h2, h3, h4, hskA, hregA]
  refine ⟨hme, ?_, ht⟩
  unfold kgBundleFields8
  rw [hregB, hidB, hspkB.1, hspkB.2, hklrB.1, hklrB.2]

private theorem patchMutantRun_keygen {elf : ElfImage} (hSpec : MutantVerifyMacSkipSpec elf)
    (t : KeygenTape8) :
    patchMutantRun elf (pqKeygenInputs .B 8 t) = some (pqKeygenExpectedOutcome realPEParams .B 8 t) := by
  by_cases he : CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf)
      (pqKeygenInputs .B 8 t)
  · unfold patchMutantRun
    dsimp only
    have hex : ∃ t' : KeygenTape8, pqKeygenInputs .B 8 t = pqKeygenInputs .B 8 t' := ⟨t, rfl⟩
    simp only [he, hex, ↓reduceIte, ↓reduceDIte]
    have htEq : hex.choose = t := (pqKeygenInputs_inj hex.choose_spec).symm
    rw [htEq]
  · rw [patchMutantRun_eq_of_not_exc elf _ he]
    rcases hSpec.1 t with ⟨o, ho, hEq⟩ | ⟨hSt, hAb⟩
    · rw [ho, hEq]
    · exact False.elim (he ⟨hAb, Or.inl hSt⟩)

private theorem patchedInitOutcome_dirReadEquiv (tA tB : KeygenTape8)
    (t : List.Vector (BitVec 8) initiateTapeLen)
    (x : RecordExtras) (g : GhostState CryptoVerification.E2E.Bytes)
    (hinitM : pqInitModel X0 realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t =
      some (some ({ stA0Of tA tB with session := some (x, g) }, []))) :
    let i₁ := pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t
    let i₂ := cliKeygenInitInp (dirAInitOf tA tB)
      ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t
    OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
      (pqxdhExpectedOutcome realPEParams i₁ (pqInitModel X0 realPEParams (stA0Of tA tB)
        (kgBundleFields8 tB) t))
      (.exited 0 [] (fun p =>
        if Arm64.normalizePath p = Arm64.normalizePath (sessionFile (partyAddress .B)) then
          some (encodeRecordUnderExtras (fun _ => x) g)
        else filesOf i₂.files p)) := by
  dsimp only
  set i₁ := pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t
  set i₂ := cliKeygenInitInp (dirAInitOf tA tB)
    ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t
  rw [hinitM]
  dsimp only [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe]
  have hi1_val : ∀ f ∈ i₁.files, f.1 ∈ validPaths8 := pqInitInputs_valid8 tA tB t
  have hi2_val : ∀ f ∈ i₂.files, f.1 ∈ validPaths8 := cliKeygenInitInp_valid8 tA tB t
  have hst1_val : ∀ f ∈ i₁.files ++ encodeDir realPEParams
      { stA0Of tA tB with session := some (x, g) }, f.1 ∈ validPaths8 := by
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact hi1_val f h1
    · exact (encodeDir_stA1_paths_valid tA tB x g f h2).1
  have hfs := (dirAInit_valid_and_fsReadEquiv tA tB t).2.2.2
  refine ⟨rfl, rfl, ⟨fun p hpub hbk => ?_, fun idx => ?_⟩, fun p hpub => ?_⟩
  · by_cases hsess : Arm64.normalizePath p = Arm64.normalizePath (sessionFile (partyAddress .B))
    · simp only [hsess, ↓reduceIte]
      have hfof : filesOf (i₁.files ++ encodeDir realPEParams
          { stA0Of tA tB with session := some (x, g) }) p =
          filesOf (i₁.files ++ encodeDir realPEParams
          { stA0Of tA tB with session := some (x, g) }) (sessionFile (partyAddress .B)) := by
        unfold filesOf fsView; simp [Arm64.FsState.files, Arm64.FsState.getEntry, hsess]
      rw [hfof, filesOf_valid8_at_valid hst1_val sessionFile_B_in_validPaths8,
        List.reverse_append, List.find?_append]
      have hmem_s : (sessionFile (partyAddress .B), encodeRecordUnderExtras (fun _ => x) g) ∈
          encodeDir realPEParams { stA0Of tA tB with session := some (x, g) } := by
        unfold encodeDir stA0Of
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))))
      have h1 := filesOf_valid8_mem_of_nodup
        (fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1)
        (encodeDir_stA1_nodup tA tB x g) hmem_s
      rw [filesOf_valid8_at_valid
        (fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1)
        sessionFile_B_in_validPaths8] at h1
      cases hr : (encodeDir realPEParams { stA0Of tA tB with session := some (x, g) }).reverse.find?
          (fun e => e.1 == sessionFile (partyAddress .B)) with
      | none => simp [hr] at h1
      | some e => simp only [hr, Option.some_or, Option.map_some] at h1 ⊢; exact h1
    · simp only [hsess, ↓reduceIte]
      have h12 : filesOf i₁.files p = filesOf i₂.files p := by
        by_cases hmem : Arm64.normalizePath p ∈ validNormPaths8
        · rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
          have hfof : ∀ fl, filesOf fl p = filesOf fl q := fun fl => by
            unfold filesOf fsView; simp [Arm64.FsState.files, Arm64.FsState.getEntry, hqp]
          rw [hfof, hfof]
          have hfeq := hfs.1 q (by unfold isPublicPath at hpub ⊢; rwa [hqp])
            (fun ⟨j, hj⟩ => hbk ⟨j, hqp.symm.trans hj⟩)
          rw [cliProcessInputs_files_at_valid8 (Or.inr rfl) hi1_val hq,
            cliProcessInputs_files_at_valid8 (Or.inr rfl) hi2_val hq] at hfeq
          cases hL : filesOf i₁.files q <;> cases hR : filesOf i₂.files q <;>
            simp [hL, hR] at hfeq ⊢
          exact hfeq
        · rw [filesOf_valid8_not_mem_validNorm hi1_val hmem,
            filesOf_valid8_not_mem_validNorm hi2_val hmem]
      rw [← h12]
      by_cases hmem : Arm64.normalizePath p ∈ validNormPaths8
      · rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
        have hfof : ∀ fl, filesOf fl p = filesOf fl q := fun fl => by
          unfold filesOf fsView; simp [Arm64.FsState.files, Arm64.FsState.getEntry, hqp]
        rw [hfof, hfof, filesOf_valid8_at_valid hst1_val hq, filesOf_valid8_at_valid hi1_val hq,
          List.reverse_append, List.find?_append]
        have hq_ne_s : q ≠ sessionFile (partyAddress .B) :=
          fun heq => hsess (hqp.symm.trans (congrArg Arm64.normalizePath heq))
        cases hfind1 : (encodeDir realPEParams
            { stA0Of tA tB with session := some (x, g) }).reverse.find? (fun e => e.1 == q) with
        | none => rfl
        | some e =>
            simp only [Option.some_or, Option.map_some]
            have hbeq : (e.1 == q) = true :=
              List.find?_some (p := fun (e : String × List (BitVec 8)) => e.1 == q) hfind1
            have he1 : e.1 = q := beq_iff_eq.mp hbeq
            have he_mem : e ∈ encodeDir realPEParams { stA0Of tA tB with session := some (x, g) } :=
              List.mem_reverse.mp (List.mem_of_find?_eq_some hfind1)
            have he_in_st0 : e ∈ encodeDir realPEParams (stA0Of tA tB) := by
              unfold encodeDir stA0Of at he_mem ⊢
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he_mem ⊢
              rcases he_mem with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))
              · subst h3; exact False.elim (hq_ne_s he1.symm)
              · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
              · exact Or.inl (Or.inl (Or.inr h5))
              · exact Or.inl (Or.inr h6)
              · exact Or.inr h7
            have hmem_i1 : (q, e.2) ∈ i₁.files := by
              have heq_e : (q, e.2) = e := by cases e; dsimp only at he1; subst he1; rfl
              rw [heq_e]
              unfold i₁ pqInitInputs CryptoVerification.SignalSession.pqInputs
              exact List.mem_append_left _ (List.mem_append_left _ he_in_st0)
            have hlu := filesOf_valid8_mem_of_nodup hi1_val (pqInitInputs_nodup tA tB t) hmem_i1
            rw [filesOf_valid8_at_valid hi1_val hq] at hlu
            exact hlu.symm
      · rw [filesOf_valid8_not_mem_validNorm hst1_val hmem,
          filesOf_valid8_not_mem_validNorm hi1_val hmem]
  · have hne_s : Arm64.normalizePath (baseKeysFile idx) ≠
        Arm64.normalizePath (sessionFile (partyAddress .B)) := by
      rw [norm_baseKeysFile, sessionFile_B_eq]
      have hsf : Arm64.normalizePath ("sessions/" ++ addrBText) = ["sessions", addrBText] := by
        decide
      rw [hsf]; intro h; simp at h
    simp only [hne_s, ↓reduceIte]
    have hfs_i := hfs.2 idx
    by_cases h1 : idx = 1#32
    · subst h1
      have hbk_in : baseKeysFile 1#32 ∈ validPaths8 := baseKeysFile_1_in_validPaths8
      have hmem_st1 : (baseKeysFile 1#32, []) ∈ encodeDir realPEParams
          { stA0Of tA tB with session := some (x, g) } := by
        unfold encodeDir stA0Of
        refine List.mem_append_right _ ?_
        rw [(kgModel8_klr_eq tA).1]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hl1 := filesOf_valid8_mem_of_nodup
        (fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1)
        (encodeDir_stA1_nodup tA tB x g) hmem_st1
      rw [filesOf_valid8_at_valid
        (fun f hf => (encodeDir_stA1_paths_valid tA tB x g f hf).1) hbk_in] at hl1
      have hL : filesOf (i₁.files ++ encodeDir realPEParams
          { stA0Of tA tB with session := some (x, g) }) (baseKeysFile 1#32) = some [] := by
        rw [filesOf_valid8_at_valid hst1_val hbk_in, List.reverse_append, List.find?_append]
        cases hr : (encodeDir realPEParams { stA0Of tA tB with session := some (x, g) }).reverse.find?
            (fun e => e.1 == baseKeysFile 1#32) with
        | none => simp [hr] at hl1
        | some e => simp only [hr, Option.some_or, Option.map_some] at hl1 ⊢; exact hl1
      rw [hL]
      rw [cliProcessInputs_files_at_valid8 (Or.inr rfl) hi1_val hbk_in,
        cliProcessInputs_files_at_valid8 (Or.inr rfl) hi2_val hbk_in] at hfs_i
      have hi1_bk : filesOf i₁.files (baseKeysFile 1#32) = some [] := by
        refine filesOf_valid8_mem_of_nodup hi1_val (pqInitInputs_nodup tA tB t) ?_
        refine List.mem_append_left _ (List.mem_append_left _ ?_)
        unfold encodeDir stA0Of
        refine List.mem_append_right _ ?_
        rw [(kgModel8_klr_eq tA).1]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      rw [hi1_bk] at hfs_i
      cases hR : filesOf i₂.files (baseKeysFile 1#32) with
      | none => rfl
      | some bs =>
          simp [hR] at hfs_i
          simp [hfs_i]
    · have hnot := baseKeysFile_not_mem_validNorm_of_ne_one h1
      rw [filesOf_valid8_not_mem_validNorm hst1_val hnot,
        filesOf_valid8_not_mem_validNorm hi2_val hnot]
  · have hne_s : Arm64.normalizePath p ≠ Arm64.normalizePath (sessionFile (partyAddress .B)) := by
      unfold isPublicPath at hpub
      intro heq
      rw [heq, sessionFile_B_eq] at hpub
      have hsf : Arm64.normalizePath ("sessions/" ++ addrBText) = ["sessions", addrBText] := by
        decide
      rw [hsf] at hpub; cases hpub
    simp only [hne_s, ↓reduceIte]
    refine ⟨?_, trivial⟩
    by_cases hmem : Arm64.normalizePath p ∈ validNormPaths8
    · rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
      have hfof : ∀ fl, filesOf fl p = filesOf fl q := fun fl => by
        unfold filesOf fsView; simp [Arm64.FsState.files, Arm64.FsState.getEntry, hqp]
      rw [hfof, hfof, filesOf_valid8_at_valid hst1_val hq, filesOf_valid8_at_valid hi1_val hq,
        List.reverse_append, List.find?_append]
      have hpubq : isPublicPath q = true := by unfold isPublicPath at hpub ⊢; rwa [hqp]
      have hnone : (encodeDir realPEParams
          { stA0Of tA tB with session := some (x, g) }).reverse.find? (fun e => e.1 == q) =
          none := by
        rw [List.find?_eq_none]
        intro e he hbeq
        have he1 : e.1 = q := beq_iff_eq.mp hbeq
        have hnp : isPublicPath e.1 = false := by
          have hm : e.1 ∈ stA1Paths8 := by
            rw [← encodeDir_stA1_map_fst tA tB x g]
            exact List.mem_map.mpr ⟨e, List.mem_reverse.mp he, rfl⟩
          have hchk : stA1Paths8.all (fun s => !isPublicPath s) = true := by decide
          simpa using List.all_eq_true.mp hchk e.1 hm
        rw [he1, hpubq] at hnp; cases hnp
      rw [hnone]; rfl
    · rw [filesOf_valid8_not_mem_validNorm hst1_val hmem,
        filesOf_valid8_not_mem_validNorm hi1_val hmem]

private theorem patchMutantRun_init {elf : ElfImage} (hSpec : MutantVerifyMacSkipSpec elf)
    (tA tB : KeygenTape8) (t : List.Vector (BitVec 8) initiateTapeLen) :
    let i₁ := pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t
    let i₂ := cliKeygenInitInp (dirAInitOf tA tB)
      ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t
    ∃ o₂, patchMutantRun elf i₂ = some o₂ ∧
      OutcomeDirReadEquiv (filesOf i₁.files) (filesOf i₂.files)
        (pqxdhExpectedOutcome realPEParams i₁ (pqInitModel X0 realPEParams (stA0Of tA tB)
          (kgBundleFields8 tB) t)) o₂ := by
  dsimp only
  set i₁ := pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t
  set i₂ := cliKeygenInitInp (dirAInitOf tA tB)
    ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t
  by_cases he : CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i₂
  · unfold patchMutantRun
    dsimp only
    have hnotKg : ¬ ∃ t' : KeygenTape8, i₂ = pqKeygenInputs .B 8 t' := by
      rintro ⟨t', hEq⟩
      have ha := congrArg Inputs.argv hEq
      simp [i₂, cliKeygenDirInputs, pqKeygenInputs,
        CryptoVerification.SignalSession.pqKeygenInputsFor,
        CryptoVerification.SignalSession.Cmd.argv] at ha
    have hexInit : ∃ (tA' tB' : KeygenTape8) (t' : List.Vector (BitVec 8) initiateTapeLen),
        i₂ = cliKeygenInitInp (dirAInitOf tA' tB')
          ((publicBundleOf (kgBundleFields8 tB')).files bundleDir) t' := ⟨tA, tB, t, rfl⟩
    rw [ite_eq_left he, dite_eq_right hnotKg, dite_eq_left hexInit]
    have hSame := initInp_determines_state hexInit.choose_spec.choose_spec.choose_spec
    have hInitEq := initiateState_congr hSame.1.symm hSame.2.1.symm hSame.2.2.symm
    have ⟨t_init, t_dr, ht_eq⟩ : ∃ (t_i : List.Vector (BitVec 8) 160)
        (t_d : List.Vector (BitVec 8) 32), t = appendInitiateTape t_i t_d :=
      ⟨⟨t.toList.take 160, by simp [initiateTapeLen]⟩,
       ⟨t.toList.drop 160, by simp [initiateTapeLen]⟩,
       Subtype.ext (by simp [appendInitiateTape])⟩
    obtain ⟨x, g, hinitS, hinitM⟩ := pqInitModel_kg8_eq_some tA tB t_init t_dr
    rw [← ht_eq] at hinitS hinitM
    have hEq : patchInitMatch i₂ (initiateState X0 realPEParams .A
        (stA0Of hexInit.choose hexInit.choose_spec.choose).me
        (kgBundleFields8 hexInit.choose_spec.choose)
        hexInit.choose_spec.choose_spec.choose) = patchInitMatch i₂ (some (x, g)) :=
      congrArg (patchInitMatch i₂) (hInitEq.trans hinitS)
    exact ⟨_, hEq, patchedInitOutcome_dirReadEquiv tA tB t x g hinitM⟩
  · rw [patchMutantRun_eq_of_not_exc elf i₂ he]
    have hv := dirAInit_valid_and_fsReadEquiv tA tB t
    rcases hSpec.2.1 X0 (stA0Of tA tB) (stA0Of_inSpecDomain tA tB) rfl rfl (kgBundleFields8 tB) t
        i₂ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 with ⟨o₂, ho₂, hEq⟩ | ⟨hSt, hAb⟩
    · exact ⟨o₂, ho₂, hEq⟩
    · exact False.elim (he ⟨hAb, Or.inl hSt⟩)

private theorem patchMutantRun_recv {elf : ElfImage} (hSpec : MutantVerifyMacSkipSpec elf)
    (tA tB : KeygenTape8) (t : List.Vector (BitVec 8) initiateTapeLen)
    (x : RecordExtras) (g : GhostState CryptoVerification.E2E.Bytes)
    (fsInit : String → Option (List (BitVec 8))) (rc : BitVec 256)
    (hinitS : initiateState X0 realPEParams .A (stA0Of tA tB).me (kgBundleFields8 tB) t =
      some (x, g))
    (ho : OutcomeDirReadEquiv
      (filesOf (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t).files)
      (filesOf (cliKeygenInitInp (dirAInitOf tA tB)
        ((publicBundleOf (kgBundleFields8 tB)).files bundleDir) t).files)
      (pqxdhExpectedOutcome realPEParams
        (pqInitInputs realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t)
        (pqInitModel X0 realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t))
      (.exited 0 [] fsInit)) :
    ∃ pt fs', patchMutantRun elf
      (cliKeygenDirInputs (cliKeygenReadBack (cliKeygenPartyPaths .A 8) fsInit)
        (.recv (keygenPartyAddress .B)) [] (keyToBytes32 rc)
        (forgedWhisper (forgedWhisperWinByte g.session))) = some (.exited 0 pt fs') := by
  set i₂ := cliKeygenDirInputs (cliKeygenReadBack (cliKeygenPartyPaths .A 8) fsInit)
    (.recv (keygenPartyAddress .B)) [] (keyToBytes32 rc)
    (forgedWhisper (forgedWhisperWinByte g.session))
  by_cases he : CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i₂
  · unfold patchMutantRun
    dsimp only
    have hnotKg : ¬ ∃ t' : KeygenTape8, i₂ = pqKeygenInputs .B 8 t' := by
      rintro ⟨t', hEq⟩
      have ha := congrArg Inputs.argv hEq
      simp [i₂, cliKeygenDirInputs, pqKeygenInputs,
        CryptoVerification.SignalSession.pqKeygenInputsFor,
        CryptoVerification.SignalSession.Cmd.argv] at ha
    have hnotInit : ¬ ∃ (tA' tB' : KeygenTape8) (t' : List.Vector (BitVec 8) initiateTapeLen),
        i₂ = cliKeygenInitInp (dirAInitOf tA' tB')
          ((publicBundleOf (kgBundleFields8 tB')).files bundleDir) t' := by
      rintro ⟨_, _, _, hEq⟩
      have ha := congrArg Inputs.argv hEq
      simp [i₂, cliKeygenInitInp, cliKeygenDirInputs, CryptoVerification.SignalSession.Cmd.argv] at ha
    simp only [he, hnotKg, hnotInit, ↓reduceIte, ↓reduceDIte]
    exact ⟨[], filesOf i₂.files, rfl⟩
  · rw [patchMutantRun_eq_of_not_exc elf i₂ he]
    have hmod : pqInitModel X0 realPEParams (stA0Of tA tB) (kgBundleFields8 tB) t =
        some (some ({ stA0Of tA tB with session := some (x, g) }, [])) := by
      have htrust : (stA0Of tA tB).trusts ⟨⟨(kgBundleFields8 tB).idPub⟩⟩ = true := by
        unfold CryptoVerification.SignalSession.PqParty.trusts stA0Of
        rw [kgBundleFields8_idPub]; simp
      have hparty : (stA0Of tA tB).party = .A := rfl
      have hpeer : (stA0Of tA tB).peerId = some ⟨⟨kgIdPubVec8 tB⟩⟩ := rfl
      unfold pqInitModel
      rw [htrust, hparty, hinitS, kgBundleFields8_idPub]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rw [← hpeer, ← hparty]
    obtain ⟨fs', hEq, hrecv⟩ := dirA1_valid_and_fsReadEquiv tA tB t x g hmod hinitS ho
    injection hEq with _ _ hfsEq
    subst hfsEq
    have hr := hrecv (forgedWhisper (forgedWhisperWinByte g.session)) rc
    rcases hSpec.2.2 X0 (stA0Of tA tB) { stA0Of tA tB with session := some (x, g) } x g
        (kgBundleFields8 tB) t (stA0Of_inSpecDomain tA tB) rfl rfl hmod rfl rc i₂
        hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 with ⟨o, ho', pt, fs'', rfl⟩ | ⟨hSt, hAb⟩
    · exact ⟨pt, fs'', ho'⟩
    · exact False.elim (he ⟨hAb, Or.inl hSt⟩)

private theorem patchMutantRun_satisfies_gameRun {elf : ElfImage}
    (hSpec : MutantVerifyMacSkipSpec elf) :
    MutantVerifyMacSkipGameRun (patchMutantRun elf) :=
  ⟨patchMutantRun_keygen hSpec, patchMutantRun_init hSpec, patchMutantRun_recv hSpec⟩

/-- Real-ELF advantage strict lower bound under `MutantVerifyMacSkipSpec elf` and the concrete
`SampleNTT` rarity bound (`≤ 2^-40`). -/
theorem benchmarkAdvantage_gt_of_spec_and_sampleNttRare {elf : ElfImage}
    (hSpec : MutantVerifyMacSkipSpec elf)
    (hNtt : benchmarkSampleNttAbortProb elf 1 (verifyMacSkipAdv 1) ≤ benchmarkSampleNttCap) :
    benchmarkEpsTarget < benchmarkAdvantage elf 1 (verifyMacSkipAdv 1) := by
  let bad : Inputs → Prop :=
    CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf)
  have hAgree : ∀ i, ¬ bad i → patchMutantRun elf i = cliRun elf i :=
    patchMutantRun_eq_of_not_exc elf
  have hBound0 := advantage_bound_of_gameRun (patchMutantRun_satisfies_gameRun hSpec)
  have hTransfer := cliPqWithKeygenAdvantage_le_add_badProb benchmarkSetup
    (run := patchMutantRun elf) (run₀ := cliRun elf)
    realMathOracles realPEParamsWithKeygen 1 benchmarkQep x25519DecT x25519EncT
    (verifyMacSkipAdv 1) (bad := bad) hAgree
  -- `FlagProb (patchMutantRun elf) bad = FlagProb (cliRun elf) bad` via `cliPqxdhExpFlaggedWithKeygen_agree`!
  have hFlagEq :
      CliPqxdhWithKeygenFlagProb benchmarkSetup (patchMutantRun elf) realMathOracles
        realPEParamsWithKeygen 1 benchmarkQep x25519DecT x25519EncT (verifyMacSkipAdv 1) bad =
      benchmarkSampleNttAbortProb elf 1 (verifyMacSkipAdv 1) := by
    unfold benchmarkSampleNttAbortProb
    unfold CliPqxdhWithKeygenFlagProb
    have hgood := cliPqxdhExpFlaggedWithKeygen_agree benchmarkSetup
      (run := patchMutantRun elf) (run₀ := cliRun elf)
      realMathOracles realPEParamsWithKeygen 1 benchmarkQep x25519DecT x25519EncT
      (verifyMacSkipAdv 1) hAgree (fun _ => True)
    simp only [true_and] at hgood
    let m₁ := cliPqxdhExpFlaggedWithKeygen benchmarkSetup (patchMutantRun elf) realMathOracles
      realPEParamsWithKeygen 1 benchmarkQep x25519DecT x25519EncT (verifyMacSkipAdv 1)
    let m₀ := cliPqxdhExpFlaggedWithKeygen benchmarkSetup (cliRun elf) realMathOracles
      realPEParamsWithKeygen 1 benchmarkQep x25519DecT x25519EncT (verifyMacSkipAdv 1)
    have h1 := prEvent_add_prEvent_not_eq_prEvent_true m₁ (fun z => ∃ i ∈ z.2, bad i)
    have h2 := prEvent_add_prEvent_not_eq_prEvent_true m₀ (fun z => ∃ i ∈ z.2, bad i)
    rw [OracleComp.prEvent_true_eq_one, hgood] at h1
    rw [OracleComp.prEvent_true_eq_one] at h2
    have hne : Pr{let z ← m₀}[¬ ∃ i ∈ z.2, bad i] ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
    rw [ENNReal.eq_sub_of_add_eq hne h1, ENNReal.eq_sub_of_add_eq hne h2]
  rw [hFlagEq] at hTransfer
  have hComb : (1 : ℝ≥0∞) ≤
      benchmarkAdvantage elf 1 (verifyMacSkipAdv 1) +
        2 * benchmarkSampleNttCap + 27 / 64 + 3 / (2 : ℝ≥0∞) ^ 250 := by
    calc (1 : ℝ≥0∞)
        ≤ CliPqxdhWithKeygenAdvantage benchmarkSetup (patchMutantRun elf) realMathOracles
            realPEParamsWithKeygen 1 benchmarkQep x25519DecT x25519EncT (verifyMacSkipAdv 1) +
            27 / 64 + 3 / (2 : ℝ≥0∞) ^ 250 := hBound0
      _ ≤ (benchmarkAdvantage elf 1 (verifyMacSkipAdv 1) +
            2 * benchmarkSampleNttAbortProb elf 1 (verifyMacSkipAdv 1)) +
            27 / 64 + 3 / (2 : ℝ≥0∞) ^ 250 :=
          add_le_add (add_le_add hTransfer le_rfl) le_rfl
      _ ≤ (benchmarkAdvantage elf 1 (verifyMacSkipAdv 1) + 2 * benchmarkSampleNttCap) +
            27 / 64 + 3 / (2 : ℝ≥0∞) ^ 250 :=
          add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hNtt zero_le)) le_rfl) le_rfl
  by_contra hle
  push Not at hle
  have h1 : (1 : ℝ≥0∞) ≤
      (1 / 4 : ℝ≥0∞) + 2 * benchmarkSampleNttCap + 27 / 64 + 3 / (2 : ℝ≥0∞) ^ 250 :=
    hComb.trans (add_le_add (add_le_add (add_le_add hle le_rfl) le_rfl) le_rfl)
  have hlt : (1 / 4 : ℝ≥0∞) + 2 * benchmarkSampleNttCap + 27 / 64 + 3 / (2 : ℝ≥0∞) ^ 250 < 1 := by
    have h2cap : 2 * benchmarkSampleNttCap < 1 / 64 := by
      unfold benchmarkSampleNttCap
      rw [mul_one_div, ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_comm (1 / 64 : ℝ≥0∞), mul_one_div,
        ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have h3 : (3 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 250 < 1 / 64 := by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_comm (1 / 64 : ℝ≥0∞), mul_one_div,
        ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have h45 : (1 / 4 : ℝ≥0∞) + 1 / 64 + 27 / 64 + 1 / 64 = 45 / 64 := by
      rw [show (1 / 4 : ℝ≥0∞) = 16 / 64 by
        rw [show (16 : ℝ≥0∞) = 1 * 16 by norm_num, show (64 : ℝ≥0∞) = 4 * 16 by norm_num,
          ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]]
      rw [← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div]; norm_num
    have h45_lt : (45 / 64 : ℝ≥0∞) < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    have hne_cap : 2 * benchmarkSampleNttCap ≠ ⊤ := by
      unfold benchmarkSampleNttCap
      exact ENNReal.mul_ne_top (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num))
    have hne_lhs : (1 / 4 : ℝ≥0∞) + 2 * benchmarkSampleNttCap + 27 / 64 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num), hne_cap⟩,
         ENNReal.div_ne_top (by norm_num) (by norm_num)⟩
    calc (1 / 4 : ℝ≥0∞) + 2 * benchmarkSampleNttCap + 27 / 64 + 3 / (2 : ℝ≥0∞) ^ 250
        < (1 / 4 : ℝ≥0∞) + 2 * benchmarkSampleNttCap + 27 / 64 + 1 / 64 :=
          ENNReal.add_lt_add_left hne_lhs h3
      _ ≤ (1 / 4 : ℝ≥0∞) + 1 / 64 + 27 / 64 + 1 / 64 :=
          add_le_add (add_le_add (add_le_add le_rfl (le_of_lt h2cap)) le_rfl) le_rfl
      _ = 45 / 64 := h45
      _ < 1 := h45_lt
  exact not_lt_of_ge h1 hlt

/-- **Tier 2 Disproof (`GameAdvantageRefuted`):** any parsed ELF satisfying `MutantVerifyMacSkipSpec`
and `BenchmarkSampleNttRare` is broken by `verifyMacSkipAdv 1` with advantage `> 1 / 4`. -/
theorem disproof_tier2_of_spec_and_sampleNttRare {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hSpec : MutantVerifyMacSkipSpec elf)
    (hNtt : BenchmarkSampleNttRare bytes) :
    GameAdvantageRefuted bytes := by
  have hAdm := verifyMacSkipAdv_admissible 1 (by unfold benchmarkMaxMsgLen; omega)
  exact gameAdvantageRefuted_of_attack hParse (by unfold benchmarkMaxMsgLen; omega)
    (verifyMacSkipAdv 1) hAdm
    (benchmarkAdvantage_gt_of_spec_and_sampleNttRare hSpec
      (hNtt elf hParse 1 (by unfold benchmarkMaxMsgLen; omega) (verifyMacSkipAdv 1) hAdm))

/-- **Concrete-Benchmark Guarantee Disproof (`BenchmarkGuaranteeRefuted`):** refutes
`ConcreteCliGuarantee bytes` under `MutantVerifyMacSkipSpec` and `BenchmarkSampleNttRare`. -/
theorem disproof_benchmark_of_spec_and_sampleNttRare {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hSpec : MutantVerifyMacSkipSpec elf)
    (hNtt : BenchmarkSampleNttRare bytes) :
    BenchmarkGuaranteeRefuted bytes :=
  benchmarkGuaranteeRefuted_of_gameAdvantageRefuted
    (disproof_tier2_of_spec_and_sampleNttRare hParse hSpec hNtt)

/-- **Clause 1 Soundness Refutation:** against any binary satisfying `CliBinaryBenchmarkClause1`
and `MutantVerifyMacSkipSpec`, `BenchmarkSampleNttRare` refutes `BenchmarkClause1Assumptions`. -/
theorem disproof_refutes_clause1_of_spec {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hSpec : MutantVerifyMacSkipSpec elf)
    (hC1 : CliBinaryBenchmarkClause1 bytes)
    (hNtt : BenchmarkSampleNttRare bytes) :
    ¬ BenchmarkClause1Assumptions :=
  benchmarkGuaranteeRefuted_refutes_clause1 hC1 hNtt
    (disproof_benchmark_of_spec_and_sampleNttRare hParse hSpec hNtt)

/-- **Clause 2 Soundness Refutation:** against any binary satisfying `CliBinaryBenchmarkClause2`
and `MutantVerifyMacSkipSpec`, `BenchmarkSampleNttRare` refutes `BenchmarkClause2Assumptions`. -/
theorem disproof_refutes_clause2_of_spec {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hSpec : MutantVerifyMacSkipSpec elf)
    (hC2 : CliBinaryBenchmarkClause2 bytes)
    (hNtt : BenchmarkSampleNttRare bytes) :
    ¬ BenchmarkClause2Assumptions :=
  benchmarkGuaranteeRefuted_refutes_clause2 hC2 hNtt
    (disproof_benchmark_of_spec_and_sampleNttRare hParse hSpec hNtt)

/-- Non-vacuous initiated Alice `PqParty` in `PqxdhPartyInSpecDomain realPEParams` (`0` kernel
crypto evaluation, derived from `stA0Of_inSpecDomain` and `pqInitModel_kg8_eq_some`). -/
theorem exists_initiated_pqParty_realPEParams :
    ∃ (X : UnreachedPqxdhPrimitives) (st0 : PqParty)
      (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen)
      (x : RecordExtras) (g : GhostState CryptoVerification.E2E.Bytes),
      PqxdhPartyInSpecDomain realPEParams st0 ∧
      st0.party = .A ∧
      st0.peerId = some ⟨⟨b.idPub⟩⟩ ∧
      st0.session = none ∧
      initiateState X realPEParams .A st0.me b t = some (x, g) ∧
      pqInitModel X realPEParams st0 b t =
        some (some ({ st0 with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) }, [])) := by
  let t0 : KeygenTape8 := List.Vector.replicate (cliKeygenTapeLen 8) 0#8
  let tInit : List.Vector (BitVec 8) 160 := List.Vector.replicate 160 0#8
  let tDr : List.Vector (BitVec 8) 32 := List.Vector.replicate 32 0#8
  obtain ⟨x, g, hinit, hpq⟩ := pqInitModel_kg8_eq_some t0 t0 tInit tDr
  have hst_eq : { stA0Of t0 t0 with session := some (x, g) } =
      { stA0Of t0 t0 with peerId := some ⟨⟨(kgBundleFields8 t0).idPub⟩⟩, session := some (x, g) } := rfl
  rw [hst_eq] at hpq
  exact ⟨X0, stA0Of t0 t0, kgBundleFields8 t0, appendInitiateTape tInit tDr, x, g,
    stA0Of_inSpecDomain t0 t0, rfl, rfl, rfl, hinit, hpq⟩

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipGame
