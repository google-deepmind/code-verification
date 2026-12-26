/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import Symbolic.Proofs.SpecLemmas.ElfBindingSha256 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Common.CompFitsSatisfiable
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
meta import LibsignalBinary.Proofs.Common.RflKernel
import BugInjection.Proofs.Spec.Common.CompHooks0Eq
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealGuard
import Symbolic.Proofs.Refinement.Composed.Cli.Model
import Symbolic.Proofs.Tests.Refinement.Cli.ExternWitness

/-!
# `Sha256AgreesOnInput compHooks0` Proofs for `Cheval26SmallSubgroupHighBitCli`

Discharges `Sha256AgreesOnInput compHooks0` across **all** matching `PqParty` states in
`PqxdhPartyInSpecDomain` for the 3 concrete witness calls (`hbInp0`, `hbInp1 files0`, `hbInp2`) of
`Cheval26SmallSubgroupHighBitCli`.
-/

namespace Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ShaGuard

open Arm64 (FsPath normalizePath)
open CryptoGames.HKDF (bytesToKey32)
open CryptoVerification.E2E (PreKeyMessageFields fitVec wirePrekey)
open CryptoVerification.SignalSession (coinsFile pqInitInputs pqRecvInputs pqSendInputs)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli (InputsEquiv RealHooksAgreeOnInput Sha256AgreesOnInput)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (preKeyOfBody?)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace (
  ValidCall0Files hbC2Msg hbInp0 hbInp1 hbInp2 sameCliEval scrubList ssC0Coins ssC1Coins ssC1Pt
  ssC2Coins ssCall0 ssCall1 ssInp0 validCall0Files_sameCliEval validCall0Files_scrub_cliFilePath
)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates (
  hbAlice0 hbAlice1 hbAlice1Files hbBob0 hbBundleFields hbTape0
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (
  checkInitEq checkPartyWF checkRecvPrekeyEq checkSendEq checkSendEqAt compP0 compP0RealFast
  dummyX errEqBool exceptEqBool listEqBool optEqBool pqInitInputsFast pqInitInputs_eq_fast
  pqRecvInputsFast pqRecvInputs_eq_fast pqSendInputsFast pqSendInputs_eq_fast
  pqxdhSessionParamsFast prodEqBool sessionStateEqBool sha256AgreesOnInput_of_pqInitInputs
  sha256AgreesOnInput_of_pqRecvPrekey_none sha256AgreesOnInput_of_pqSendInputs signalMsgEqBool
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealGuard (
  checkInitEqReal checkPartyKeysInTable checkRecvPrekeyEqReal checkSendEqReal initiateStateFast
  reachReal_of_init realHooksAgreeOnInput_of_pqInitInputs realHooksAgreeOnInput_of_pqRecvPrekey_none
  realHooksAgreeOnInput_of_pqSendInputs_pending realP0Hybrid sessionPairOptEqBool
)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable (compHooks0)
open Symbolic.BugInjection.Proofs.Common.CompHooks0Eq (compHooks0_eq)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0_eq_fast)
open Symbolic.Proofs.Tests.Refinement.Cli (
  CliFilePath cliEvalAt cliEvalAt_idle cliFilesOf_eq_evalAt
)

public section

set_option autoImplicit false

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
    CryptoVerification.SignalSession.filesOf (l1 ++ extra) p =
      CryptoVerification.SignalSession.filesOf (l2 ++ extra) p := by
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
      exact congrArg (fun v => extra.foldl _ v) (cliEvalAt_eq_of_sameCliEval hsame (normalizePath p))

private theorem inputsEquiv_of_eq {i j j' : CryptoVerification.SignalSession.Inputs}
    (hj : j = j') (h : InputsEquiv i j') : InputsEquiv i j :=
  hj ▸ h

private theorem string_eq_ofList (s : String) (cs : List Char)
    (h : s.toByteArray = cs.utf8Encode) : s = String.ofList cs :=
  String.toByteArray_inj.mp (h.trans String.toByteArray_ofList.symm)

private def pqxdhInfoFast : List UInt8 :=
  [0x57, 0x68, 0x69, 0x73, 0x70, 0x65, 0x72, 0x54, 0x65, 0x78, 0x74, 0x5f, 0x58, 0x32, 0x35,
   0x35, 0x31, 0x39, 0x5f, 0x53, 0x48, 0x41, 0x2d, 0x32, 0x35, 0x36, 0x5f, 0x43, 0x52, 0x59,
   0x53, 0x54, 0x41, 0x4c, 0x53, 0x2d, 0x4b, 0x59, 0x42, 0x45, 0x52, 0x2d, 0x31, 0x30, 0x32, 0x34]

private theorem pqxdhInfoStr_eq :
    ("WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024" : String).toList.flatMap String.utf8EncodeChar =
      pqxdhInfoFast := by
  have hs := string_eq_ofList "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"
    ['W', 'h', 'i', 's', 'p', 'e', 'r', 'T', 'e', 'x', 't', '_', 'X', '2', '5', '5', '1', '9', '_',
     'S', 'H', 'A', '-', '2', '5', '6', '_', 'C', 'R', 'Y', 'S', 'T', 'A', 'L', 'S', '-', 'K', 'Y',
     'B', 'E', 'R', '-', '1', '0', '2', '4'] rfl
  rw [hs, String.toList_ofList]; rfl

private def whisperRatchetInfoFast : HwBytes :=
  [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x52#8, 0x61#8, 0x74#8, 0x63#8,
   0x68#8, 0x65#8, 0x74#8]

private theorem whisperRatchetInfo_eq :
    CryptoGames.Ratchet.whisperRatchetInfo = whisperRatchetInfoFast := by
  have hs := string_eq_ofList "WhisperRatchet"
    ['W', 'h', 'i', 's', 'p', 'e', 'r', 'R', 'a', 't', 'c', 'h', 'e', 't'] rfl
  unfold CryptoGames.Ratchet.whisperRatchetInfo whisperRatchetInfoFast
  rw [hs, String.toList_ofList]; rfl

private def whisperMessageKeysFast : HwBytes :=
  [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8,
   0x73#8, 0x73#8, 0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8]

private theorem whisperMessageKeys_eq :
    CryptoGames.HKDF.whisperMessageKeys = whisperMessageKeysFast := by
  have hs := string_eq_ofList "WhisperMessageKeys"
    ['W', 'h', 'i', 's', 'p', 'e', 'r', 'M', 'e', 's', 's', 'a', 'g', 'e', 'K', 'e', 'y', 's'] rfl
  unfold CryptoGames.HKDF.whisperMessageKeys whisperMessageKeysFast
  rw [hs, String.toList_ofList]; rfl

private def chainStartInfoFast : HwBytes :=
  [0x53#8, 0x69#8, 0x67#8, 0x6e#8, 0x61#8, 0x6c#8, 0x20#8, 0x50#8, 0x51#8, 0x20#8, 0x52#8,
   0x61#8, 0x74#8, 0x63#8, 0x68#8, 0x65#8, 0x74#8, 0x20#8, 0x56#8, 0x31#8, 0x20#8, 0x43#8,
   0x68#8, 0x61#8, 0x69#8, 0x6e#8, 0x20#8, 0x20#8, 0x53#8, 0x74#8, 0x61#8, 0x72#8, 0x74#8]

private theorem chainStartInfo_eq :
    CryptoVerification.LibsignalSpqrV1.chainStartInfo = chainStartInfoFast := by
  have hs := string_eq_ofList "Signal PQ Ratchet V1 Chain  Start"
    ['S', 'i', 'g', 'n', 'a', 'l', ' ', 'P', 'Q', ' ', 'R', 'a', 't', 'c', 'h', 'e', 't', ' ',
     'V', '1', ' ', 'C', 'h', 'a', 'i', 'n', ' ', ' ', 'S', 't', 'a', 'r', 't'] rfl
  unfold CryptoVerification.LibsignalSpqrV1.chainStartInfo CryptoVerification.LibsignalSpqrV1.asciiBytes
    chainStartInfoFast
  rw [hs, String.toList_ofList]; rfl

private def chainNextInfoFast : HwBytes :=
  [0x53#8, 0x69#8, 0x67#8, 0x6e#8, 0x61#8, 0x6c#8, 0x20#8, 0x50#8, 0x51#8, 0x20#8, 0x52#8,
   0x61#8, 0x74#8, 0x63#8, 0x68#8, 0x65#8, 0x74#8, 0x20#8, 0x56#8, 0x31#8, 0x20#8, 0x43#8,
   0x68#8, 0x61#8, 0x69#8, 0x6e#8, 0x20#8, 0x4e#8, 0x65#8, 0x78#8, 0x74#8]

private theorem chainNextInfo_eq :
    CryptoVerification.LibsignalSpqrV1.chainNextInfo = chainNextInfoFast := by
  have hs := string_eq_ofList "Signal PQ Ratchet V1 Chain Next"
    ['S', 'i', 'g', 'n', 'a', 'l', ' ', 'P', 'Q', ' ', 'R', 'a', 't', 'c', 'h', 'e', 't', ' ',
     'V', '1', ' ', 'C', 'h', 'a', 'i', 'n', ' ', 'N', 'e', 'x', 't'] rfl
  unfold CryptoVerification.LibsignalSpqrV1.chainNextInfo CryptoVerification.LibsignalSpqrV1.asciiBytes
    chainNextInfoFast
  rw [hs, String.toList_ofList]; rfl

private def updateLabelFast : HwBytes :=
  [0x53#8, 0x69#8, 0x67#8, 0x6e#8, 0x61#8, 0x6c#8, 0x5f#8, 0x50#8, 0x51#8, 0x43#8, 0x4b#8,
   0x41#8, 0x5f#8, 0x56#8, 0x31#8, 0x5f#8, 0x4d#8, 0x4c#8, 0x4b#8, 0x45#8, 0x4d#8, 0x37#8,
   0x36#8, 0x38#8, 0x3a#8, 0x41#8, 0x75#8, 0x74#8, 0x68#8, 0x65#8, 0x6e#8, 0x74#8, 0x69#8,
   0x63#8, 0x61#8, 0x74#8, 0x6f#8, 0x72#8, 0x20#8, 0x55#8, 0x70#8, 0x64#8, 0x61#8, 0x74#8, 0x65#8]

private theorem updateLabel_eq :
    CryptoVerification.LibsignalSpqrV1.Authenticator.updateLabel = updateLabelFast := by
  have hs := string_eq_ofList "Signal_PQCKA_V1_MLKEM768:Authenticator Update"
    ['S', 'i', 'g', 'n', 'a', 'l', '_', 'P', 'Q', 'C', 'K', 'A', '_', 'V', '1', '_', 'M', 'L',
     'K', 'E', 'M', '7', '6', '8', ':', 'A', 'u', 't', 'h', 'e', 'n', 't', 'i', 'c', 'a', 't',
     'o', 'r', ' ', 'U', 'p', 'd', 'a', 't', 'e'] rfl
  unfold CryptoVerification.LibsignalSpqrV1.Authenticator.updateLabel updateLabelFast
  rw [hs, String.toList_ofList]; rfl

private def hdrLabelFast : HwBytes :=
  [0x53#8, 0x69#8, 0x67#8, 0x6e#8, 0x61#8, 0x6c#8, 0x5f#8, 0x50#8, 0x51#8, 0x43#8, 0x4b#8,
   0x41#8, 0x5f#8, 0x56#8, 0x31#8, 0x5f#8, 0x4d#8, 0x4c#8, 0x4b#8, 0x45#8, 0x4d#8, 0x37#8,
   0x36#8, 0x38#8, 0x3a#8, 0x65#8, 0x6b#8, 0x68#8, 0x65#8, 0x61#8, 0x64#8, 0x65#8, 0x72#8]

private theorem hdrLabel_eq :
    CryptoVerification.LibsignalSpqrV1.Authenticator.hdrLabel = hdrLabelFast := by
  have hs := string_eq_ofList "Signal_PQCKA_V1_MLKEM768:ekheader"
    ['S', 'i', 'g', 'n', 'a', 'l', '_', 'P', 'Q', 'C', 'K', 'A', '_', 'V', '1', '_', 'M', 'L',
     'K', 'E', 'M', '7', '6', '8', ':', 'e', 'k', 'h', 'e', 'a', 'd', 'e', 'r'] rfl
  unfold CryptoVerification.LibsignalSpqrV1.Authenticator.hdrLabel hdrLabelFast
  rw [hs, String.toList_ofList]; rfl

private def authUpdateFast (F : CryptoGames.HMAC.ShaState → HwBytes → CryptoGames.HMAC.ShaState)
    (self : CryptoVerification.LibsignalSpqrV1.Authenticator)
    (ep : CryptoVerification.LibsignalSpqrV1.Epoch) (k : HwBytes) :
    CryptoVerification.LibsignalSpqrV1.Authenticator :=
  let ikm := self.rootKey ++ k
  let info := updateLabelFast ++ CryptoGames.HMAC.toBEBytes 8 ep
  let kdfOut := CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked F (List.replicate 32 0) ikm info 64
  { rootKey := kdfOut.take 32, macKey := kdfOut.drop 32 }

private theorem authUpdate_eq_fast (F : CryptoGames.HMAC.ShaState → HwBytes → CryptoGames.HMAC.ShaState)
    (self : CryptoVerification.LibsignalSpqrV1.Authenticator)
    (ep : CryptoVerification.LibsignalSpqrV1.Epoch) (k : HwBytes) :
    self.update F ep k = authUpdateFast F self ep k := by
  unfold CryptoVerification.LibsignalSpqrV1.Authenticator.update authUpdateFast
  rw [updateLabel_eq]

private def authNewFast (F : CryptoGames.HMAC.ShaState → HwBytes → CryptoGames.HMAC.ShaState)
    (rootKey : HwBytes) (ep : CryptoVerification.LibsignalSpqrV1.Epoch) :
    CryptoVerification.LibsignalSpqrV1.Authenticator :=
  authUpdateFast F { rootKey := List.replicate 32 0, macKey := List.replicate 32 0 } ep rootKey

private theorem authNew_eq_fast (F : CryptoGames.HMAC.ShaState → HwBytes → CryptoGames.HMAC.ShaState)
    (rootKey : HwBytes) (ep : CryptoVerification.LibsignalSpqrV1.Epoch) :
    CryptoVerification.LibsignalSpqrV1.Authenticator.new F rootKey ep = authNewFast F rootKey ep := by
  unfold CryptoVerification.LibsignalSpqrV1.Authenticator.new authNewFast
  exact authUpdate_eq_fast F _ ep rootKey

private def macHdrFast (F : CryptoGames.HMAC.ShaState → HwBytes → CryptoGames.HMAC.ShaState)
    (self : CryptoVerification.LibsignalSpqrV1.Authenticator)
    (ep : CryptoVerification.LibsignalSpqrV1.Epoch) (hdr : HwBytes) :
    Except CryptoVerification.LibsignalSpqrV1.SpqrPanic CryptoVerification.LibsignalSpqrV1.Mac :=
  let ctMacData := hdrLabelFast ++ CryptoGames.HMAC.toBEBytes 8 ep ++ hdr
  if self.macKey.length < 2 ^ 32 ∧ ctMacData.length < 2 ^ 32 then
    .ok ((CryptoGames.HMAC.hmacWith F self.macKey ctMacData).take 32)
  else
    .error CryptoVerification.LibsignalSpqrV1.hmacU32UnwrapPanic

private theorem macHdr_eq_fast (F : CryptoGames.HMAC.ShaState → HwBytes → CryptoGames.HMAC.ShaState)
    (self : CryptoVerification.LibsignalSpqrV1.Authenticator)
    (ep : CryptoVerification.LibsignalSpqrV1.Epoch) (hdr : HwBytes) :
    self.macHdr F ep hdr = macHdrFast F self ep hdr := by
  unfold CryptoVerification.LibsignalSpqrV1.Authenticator.macHdr
    CryptoVerification.LibsignalSpqrV1.Authenticator.macHdrUnchecked macHdrFast
  rw [hdrLabel_eq]

private def spqrAuthApiFast (F : CryptoGames.HMAC.ShaState → HwBytes → CryptoGames.HMAC.ShaState) :
    CryptoVerification.LibsignalSpqrV1.AuthApi :=
  { CryptoVerification.LibsignalSpqrV1.spqrAuthApi F with
    new := fun rootKey ep => .ok (authNewFast F rootKey ep)
    update := fun auth ep k => .ok (authUpdateFast F auth ep k)
    mac_hdr := fun auth ep hdr => macHdrFast F auth ep hdr }

private theorem spqrAuthApi_eq_fast (F : CryptoGames.HMAC.ShaState → HwBytes → CryptoGames.HMAC.ShaState) :
    CryptoVerification.LibsignalSpqrV1.spqrAuthApi F = spqrAuthApiFast F := by
  have h1 : (fun rootKey ep => Except.ok (CryptoVerification.LibsignalSpqrV1.Authenticator.new F rootKey ep)) =
      (fun rootKey ep => Except.ok (authNewFast F rootKey ep) :
        HwBytes → CryptoVerification.LibsignalSpqrV1.Epoch →
          Except CryptoVerification.LibsignalSpqrV1.SpqrPanic CryptoVerification.LibsignalSpqrV1.Authenticator) := by
    funext rootKey ep; exact congrArg Except.ok (authNew_eq_fast F rootKey ep)
  have h2 : (fun (auth : CryptoVerification.LibsignalSpqrV1.Authenticator) ep k => Except.ok (auth.update F ep k)) =
      (fun auth ep k => Except.ok (authUpdateFast F auth ep k) :
        CryptoVerification.LibsignalSpqrV1.Authenticator → CryptoVerification.LibsignalSpqrV1.Epoch → HwBytes →
          Except CryptoVerification.LibsignalSpqrV1.SpqrPanic CryptoVerification.LibsignalSpqrV1.Authenticator) := by
    funext auth ep k; exact congrArg Except.ok (authUpdate_eq_fast F auth ep k)
  have h3 : (fun (auth : CryptoVerification.LibsignalSpqrV1.Authenticator) ep hdr => auth.macHdr F ep hdr) =
      (fun auth ep hdr => macHdrFast F auth ep hdr) := by
    funext auth ep hdr; exact macHdr_eq_fast F auth ep hdr
  unfold CryptoVerification.LibsignalSpqrV1.spqrAuthApi spqrAuthApiFast
  dsimp only
  rw [h1, h2, h3]
  rfl

private def spqrDepsWith (Au : CryptoVerification.LibsignalSpqrV1.AuthApi)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem) : CryptoVerification.LibsignalSpqrV1.SpqrApiDeps where
  V1StatePB := CryptoVerification.LibsignalSpqrV1.V1State
  decodeState := fun bs =>
    match CryptoVerification.LibsignalSpqrV1.Proto.decodeState bs with
    | .ok st => .ok (CryptoVerification.LibsignalSpqrV1.pqRatchetStateToPb st)
    | .error _ => .error ()
  encodeState := fun st =>
    CryptoVerification.LibsignalSpqrV1.Proto.encodeState (CryptoVerification.LibsignalSpqrV1.pbToPqRatchetState st)
  States := CryptoVerification.LibsignalSpqrV1.States CryptoVerification.LibsignalSpqrV1.spqrPolyApi Au
  statesFromPb := fun pb =>
    CryptoVerification.LibsignalSpqrV1.liftStatesResult
      (CryptoVerification.LibsignalSpqrV1.States.from_pb CryptoVerification.LibsignalSpqrV1.spqrPolyApi Au pb)
  statesIntoPb := CryptoVerification.LibsignalSpqrV1.States.into_pb
  MessageV1 := CryptoVerification.LibsignalSpqrV1.Message CryptoVerification.LibsignalSpqrV1.spqrPolyApi
  statesSend := fun st tape =>
    match st.send K tape with
    | .ok (sOut, tape') => (.ok (sOut.msg, sOut.key, sOut.state), tape')
    | .error (.err e) => (.error (.err e), tape)
    | .error (.panic _) => (.error (.panic .v1), tape)
  statesRecv := fun st msg =>
    match st.recv K msg with
    | .ok rOut => .ok (rOut.key, rOut.state)
    | .error (.err e) => .error (.err e)
    | .error (.panic _) => .error (.panic .v1)
  msgSerialize := CryptoVerification.LibsignalSpqrV1.Message.serialize
  msgDeserialize := fun ep rem =>
    match CryptoVerification.LibsignalSpqrV1.Message.deserialize CryptoVerification.LibsignalSpqrV1.spqrPolyApi ep rem with
    | .ok m => .ok m
    | .error e => .error (.err e)
  msgEpoch := CryptoVerification.LibsignalSpqrV1.Message.epoch
  initV1Inner := fun dir authKey =>
    match dir with
    | .a2b =>
      match CryptoVerification.LibsignalSpqrV1.States.init_a CryptoVerification.LibsignalSpqrV1.spqrPolyApi Au authKey with
      | .ok st => .ok st.into_pb
      | .error _ => .error .v1
    | .b2a =>
      match CryptoVerification.LibsignalSpqrV1.States.init_b CryptoVerification.LibsignalSpqrV1.spqrPolyApi Au authKey with
      | .ok st => .ok st.into_pb
      | .error _ => .error .v1

private theorem spqrDeps_eq_fast (F : CryptoGames.HMAC.ShaState → HwBytes → CryptoGames.HMAC.ShaState)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem) :
    CryptoVerification.LibsignalSpqrV1.spqrDeps F K = spqrDepsWith (spqrAuthApiFast F) K := by
  have h0 : CryptoVerification.LibsignalSpqrV1.spqrDeps F K =
      spqrDepsWith (CryptoVerification.LibsignalSpqrV1.spqrAuthApi F) K := by
    unfold CryptoVerification.LibsignalSpqrV1.spqrDeps spqrDepsWith
    congr 1
    · funext st tape
      cases CryptoVerification.LibsignalSpqrV1.States.send K st tape with
      | ok p => cases p; rfl
      | error e => cases e <;> rfl
    · funext st msg
      cases CryptoVerification.LibsignalSpqrV1.States.recv K st msg with
      | ok _ => rfl
      | error e => cases e <;> rfl
  exact h0.trans (congrArg (fun a => spqrDepsWith a K) (spqrAuthApi_eq_fast F))

private def spqrV1InitFast (F : CryptoGames.HMAC.ShaState → HwBytes → CryptoGames.HMAC.ShaState)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (dir : CryptoGames.LibsignalSession.SpqrDirection) (k : BitVec 256) : HwBytes :=
  CryptoVerification.LibsignalSpqrV1.spqrV1InitialStateFor (spqrDepsWith (spqrAuthApiFast F) K) dir k

private theorem spqrV1Init_eq_fast (F : CryptoGames.HMAC.ShaState → HwBytes → CryptoGames.HMAC.ShaState)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem) :
    CryptoVerification.LibsignalSpqrV1.spqrV1Init F K = spqrV1InitFast F K := by
  funext dir k
  unfold CryptoVerification.LibsignalSpqrV1.spqrV1Init spqrV1InitFast
  rw [spqrDeps_eq_fast]

private theorem initiateKeys_skipSigVerify (P : SignalPqxdh.Primitives)
    (inp : SignalPqxdh.InitiateKeysInput)
    (h1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB) inp.bundle.spkSig = true)
    (h2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB) inp.bundle.pqspkSig = true) :
    SignalPqxdh.Model.initiateKeys P inp =
      SignalPqxdh.Model.initiateKeys { P with sigVerify := fun _ _ _ => true } inp := by
  unfold SignalPqxdh.Model.initiateKeys
  rw [h1, h2]

private theorem ps_compP0_eq :
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.compP0 = compP0 := rfl

private theorem sigVerify_modelPrimsFast_eq_of_F512
    (X₁ X₂ : CryptoVerification.E2E.UnreachedPqxdhPrimitives)
    (W₁ W₂ : CryptoVerification.E2E.PEParams)
    (h512 : W₁.Q.F512 = W₂.Q.F512) (pk m sig : List UInt8) :
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.modelPrimsFast X₁ W₁).sigVerify pk m sig =
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.modelPrimsFast X₂ W₂).sigVerify pk m sig := by
  unfold Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.modelPrimsFast
    SignalPqxdh.xeddsaVerifyRef SignalPqxdh.sha512Ref SignalPqxdh.sha512Step
  dsimp only [CryptoVerification.E2E.blockLevelPrims]
  rw [h512]

private theorem sigVerify_ps_eq_guard (W : CryptoVerification.E2E.PEParams) (pk m sig : List UInt8) :
    (Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.modelPrimsFast
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.hbDummyX W).sigVerify pk m sig =
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.modelPrimsFast dummyX W).sigVerify pk m sig := by
  unfold Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.modelPrimsFast
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.modelPrimsFast
    SignalPqxdh.xeddsaVerifyRef SignalPqxdh.sha512Ref SignalPqxdh.sha512Step
  rfl

private abbrev hbSigOk (W : CryptoVerification.E2E.PEParams) (isKem : Bool) : Prop :=
  let b := (CryptoVerification.E2E.initiateInput W hbAlice0.me hbBundleFields hbTape0).bundle
  (Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.modelPrimsFast dummyX W).sigVerify
    b.ikB (if isKem then SignalPqxdh.encodeKEM b.pqspkB else SignalPqxdh.encodeEC b.spkB)
    (if isKem then b.pqspkSig else b.spkSig) = true

private theorem hbSpkSig_compP0 : hbSigOk compP0 false := by unfold hbSigOk; dsimp only; rfl_kernel
private theorem hbKpkSig_compP0 : hbSigOk compP0 true := by unfold hbSigOk; dsimp only; rfl_kernel
private theorem hbSpkSig_real : hbSigOk realP0Hybrid false := by unfold hbSigOk; dsimp only; rfl_kernel
private theorem hbKpkSig_real : hbSigOk realP0Hybrid true := by unfold hbSigOk; dsimp only; rfl_kernel

private theorem hbSpkSig_compP0RealFast : hbSigOk compP0RealFast false := by
  unfold hbSigOk; dsimp only
  rw [sigVerify_modelPrimsFast_eq_of_F512 dummyX dummyX compP0RealFast compP0 rfl]
  exact hbSpkSig_compP0

private theorem hbKpkSig_compP0RealFast : hbSigOk compP0RealFast true := by
  unfold hbSigOk; dsimp only
  rw [sigVerify_modelPrimsFast_eq_of_F512 dummyX dummyX compP0RealFast compP0 rfl]
  exact hbKpkSig_compP0

private theorem hbSpkSig_ps :
    (Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.modelPrimsFast
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.hbDummyX compP0).sigVerify
      (CryptoVerification.E2E.initiateInput compP0 hbAlice0.me hbBundleFields hbTape0).bundle.ikB
      (SignalPqxdh.encodeEC (CryptoVerification.E2E.initiateInput compP0 hbAlice0.me hbBundleFields hbTape0).bundle.spkB)
      (CryptoVerification.E2E.initiateInput compP0 hbAlice0.me hbBundleFields hbTape0).bundle.spkSig = true := by
  rw [sigVerify_ps_eq_guard]; exact hbSpkSig_compP0

private theorem hbKpkSig_ps :
    (Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.modelPrimsFast
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.hbDummyX compP0).sigVerify
      (CryptoVerification.E2E.initiateInput compP0 hbAlice0.me hbBundleFields hbTape0).bundle.ikB
      (SignalPqxdh.encodeKEM (CryptoVerification.E2E.initiateInput compP0 hbAlice0.me hbBundleFields hbTape0).bundle.pqspkB)
      (CryptoVerification.E2E.initiateInput compP0 hbAlice0.me hbBundleFields hbTape0).bundle.pqspkSig = true := by
  rw [sigVerify_ps_eq_guard]; exact hbKpkSig_compP0

private def hbAlice1Fast : CryptoVerification.SignalSession.PqParty :=
  let Pbase := Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.modelPrimsFast
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.hbDummyX compP0
  let P : SignalPqxdh.Primitives :=
    { Pbase with
      sigVerify := fun _ _ _ => true
      hkdfDerive96 := fun sec =>
        SignalPqxdh.hkdfExpand96Ref Pbase (SignalPqxdh.hkdfExtractRef Pbase none sec) pqxdhInfoFast }
  match SignalPqxdh.Model.initiateKeys P
      (CryptoVerification.E2E.initiateInput compP0 hbAlice0.me hbBundleFields hbTape0) with
  | some (dk, hdr) =>
    let idA := CryptoVerification.E2E.keyPairOf compP0.C hbAlice0.me.idPriv
    let kp := CryptoGames.LibsignalSession.KeyPair.generate compP0.C
      (bytesToKey32 ((hbTape0.toList.drop 160).take 32))
    let ss := compP0.C.X (CryptoGames.Ratchet.clampScalar kp.privateKey.bytes) hbBundleFields.spkPub
    if ss.toList = List.replicate 32 0#8 then hbAlice0
    else
      let okm := CryptoGames.HKDF.hkdf compP0.C.F
        (CryptoGames.Ratchet.rootSalt (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey)))
        ss.toList whisperRatchetInfoFast 64
      let rk' := bytesToKey32 (okm.take 32)
      let ck' := bytesToKey32 ((okm.drop 32).take 32)
      let s0 := (CryptoGames.LibsignalSession.SessionState.new
        CryptoGames.LibsignalSession.currentVersion ⟨idA.publicKey⟩ ⟨⟨hbBundleFields.idPub⟩⟩ rk'
        (spqrV1InitFast compP0.C.F compP0.Q.K .a2b
          (bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey)))).addReceiverChain
        ⟨hbBundleFields.spkPub⟩ ⟨bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey), 0⟩
      let s := s0.setSenderChain kp ⟨ck', 0⟩
      { hbAlice0 with
        peerId := some ⟨⟨hbBundleFields.idPub⟩⟩,
        session := some (CryptoVerification.E2E.initiatorRecordExtras hbAlice0.me hbBundleFields
          ⟨CryptoVerification.E2E.u8Vec 32 hdr.ekAPk⟩ (CryptoVerification.E2E.u8Vec 1568 hdr.kemCt),
          ⟨.A, s.setUnacknowledgedPreKeyMessage, 0, [0]⟩) }
  | none => hbAlice0

private theorem hbAlice1_eq_fast : hbAlice1 = hbAlice1Fast := by
  unfold hbAlice1
  rw [ps_compP0_eq, initiateKeys_skipSigVerify _ _ hbSpkSig_ps hbKpkSig_ps]
  unfold hbAlice1Fast
  dsimp only
  have hP :
      { Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.modelPrimsFast
          Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.hbDummyX compP0 with
        sigVerify := fun _ _ _ => true } =
      { Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.modelPrimsFast
          Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.hbDummyX compP0 with
        sigVerify := fun _ _ _ => true
        hkdfDerive96 := fun sec =>
          SignalPqxdh.hkdfExpand96Ref
            (Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.modelPrimsFast
              Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.hbDummyX compP0)
            (SignalPqxdh.hkdfExtractRef
              (Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.modelPrimsFast
                Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.hbDummyX compP0) none sec)
            pqxdhInfoFast } := by
    unfold Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.modelPrimsFast
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.u8StrFast
    dsimp only; congr 1
  rw [hP]
  cases SignalPqxdh.Model.initiateKeys _ _ with
  | none => rfl
  | some p =>
    rcases p with ⟨dk, hdr⟩
    unfold CryptoGames.LibsignalSession.initializeInitiatorSession
      CryptoGames.LibsignalSession.rootCreateChain
      CryptoGames.Ratchet.createChain
      CryptoGames.Ratchet.rootKdf
      CryptoVerification.E2E.pqxdhSpqrSession
      CryptoVerification.LibsignalSpqrV1.spqrV1Session
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    rw [whisperRatchetInfo_eq, spqrV1Init_eq_fast]
    dsimp only [Bind.bind, Except.bind, pure, Except.pure]
    by_cases hss :
        (compP0.C.X
          (CryptoGames.Ratchet.clampScalar
            (CryptoGames.LibsignalSession.KeyPair.generate compP0.C
              (bytesToKey32 ((hbTape0.toList.drop 160).take 32))).privateKey.bytes)
          hbBundleFields.spkPub).toList = List.replicate 32 0#8
    · simp only [hss, ↓reduceIte]
    · simp only [hss, ↓reduceIte]

private theorem hbAlice1_party : hbAlice1.party = hbAlice0.party := by
  unfold hbAlice1
  cases SignalPqxdh.Model.initiateKeys _ _ with
  | none => rfl
  | some p =>
    rcases p with ⟨dk, hdr⟩
    dsimp only
    cases CryptoGames.LibsignalSession.initializeInitiatorSession _ _ _ _ _ _ _ _ _ with
    | error _ => rfl
    | ok _ => rfl

private theorem hbAlice1_me : hbAlice1.me = hbAlice0.me := by
  unfold hbAlice1
  cases SignalPqxdh.Model.initiateKeys _ _ with
  | none => rfl
  | some p =>
    rcases p with ⟨dk, hdr⟩
    dsimp only
    cases CryptoGames.LibsignalSession.initializeInitiatorSession _ _ _ _ _ _ _ _ _ with
    | error _ => rfl
    | ok _ => rfl

private theorem hb0_init_eq : checkInitEq hbAlice0 hbBundleFields hbTape0 = true := by
  unfold checkInitEq Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.checkInitEqAt
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.initiateCoreFast
  rw [initiateKeys_skipSigVerify _ _ hbSpkSig_compP0 hbKpkSig_compP0,
      initiateKeys_skipSigVerify _ _ hbSpkSig_compP0RealFast hbKpkSig_compP0RealFast]
  unfold Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.modelPrimsFast
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.u8StrFast
    CryptoGames.LibsignalSession.initializeInitiatorSession
    CryptoGames.LibsignalSession.rootCreateChain
    CryptoGames.Ratchet.createChain
    CryptoGames.Ratchet.rootKdf
    CryptoVerification.E2E.pqxdhSpqrSession
    CryptoVerification.LibsignalSpqrV1.spqrV1Session
    CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
  rw [pqxdhInfoStr_eq, whisperRatchetInfo_eq, spqrV1Init_eq_fast, spqrV1Init_eq_fast]
  rfl_kernel

private theorem hbInp0_files_eq :
    hbInp0.files = (pqInitInputsFast compP0 hbAlice0 hbBundleFields hbTape0).files := by
  unfold hbInp0 ssInp0 ssCall0 DY.Libsignal.Composed.Refinement.Cli.CliCall.extra ssC0Coins
  rw [cliCoins0_eq_fast]
  rfl_kernel

private theorem hbInp0_inputsEquiv :
    InputsEquiv hbInp0 (pqInitInputs compP0 hbAlice0 hbBundleFields hbTape0) :=
  inputsEquiv_of_eq (pqInitInputs_eq_fast compP0 hbAlice0 hbBundleFields hbTape0)
    ⟨by rfl_kernel, by rfl_kernel, rfl,
     fun p => congrArg (fun fs => CryptoVerification.SignalSession.filesOf fs p) hbInp0_files_eq⟩

theorem sha256AgreesOnInput_hbInp0 : Sha256AgreesOnInput compHooks0 hbInp0 := by
  rw [← compHooks0_eq]
  exact sha256AgreesOnInput_of_pqInitInputs
    (st₀ := hbAlice0) (b₀ := hbBundleFields) (t₀ := hbTape0)
    (by rfl_kernel) rfl hbInp0_inputsEquiv hb0_init_eq

private def hbCoins1Vec : List.Vector (BitVec 8) 64 := fitVec 64 ssC1Coins

private theorem encodeDirFast_eq_ps (W : CryptoVerification.E2E.PEParams)
    (st : CryptoVerification.SignalSession.PqParty) :
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.encodeDirFast W st =
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.encodeDirFast W st :=
  rfl

private theorem hbAlice1Files_cliFilePath : ∀ x ∈ hbAlice1Files, CliFilePath x.1 := by
  have h : (hbAlice1Files.all fun f => decide (CliFilePath f.1)) = true := by decide +kernel
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

private theorem coinsFile_cliFilePath (c : HwBytes) :
    ∀ x ∈ ([(coinsFile, c)] : List (String × HwBytes)), CliFilePath x.1 := by
  have h : decide (CliFilePath coinsFile) = true := by decide +kernel
  intro x hx
  rcases List.mem_singleton.mp hx with rfl
  exact of_decide_eq_true h

private def hbAlice1PropsB (st : CryptoVerification.SignalSession.PqParty) : Bool :=
  checkPartyWF compP0 st && st.session.isSome && checkPartyKeysInTable st &&
    match st.session with | some (_, g) => g.session.pendingPreKey | none => false

private theorem hbAlice1_props : hbAlice1PropsB hbAlice1Fast = true := by
  rfl_kernel

private theorem hbAlice1_wf : checkPartyWF compP0 hbAlice1 = true := by
  rw [hbAlice1_eq_fast]; have h := hbAlice1_props
  unfold hbAlice1PropsB at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1

private theorem hbAlice1_isSome : hbAlice1.session.isSome = true := by
  rw [hbAlice1_eq_fast]; have h := hbAlice1_props
  unfold hbAlice1PropsB at h; simp only [Bool.and_eq_true] at h; exact h.1.1.2

private theorem hbAlice1_keys : checkPartyKeysInTable hbAlice1 = true := by
  rw [hbAlice1_eq_fast]; have h := hbAlice1_props
  unfold hbAlice1PropsB at h; simp only [Bool.and_eq_true] at h; exact h.1.2

private theorem hbAlice1_pending_some :
    (hbAlice1.session.map fun (_, g) => g.session.pendingPreKey) = some true := by
  rw [hbAlice1_eq_fast]; have h := hbAlice1_props
  unfold hbAlice1PropsB at h; simp only [Bool.and_eq_true] at h
  have hp := h.2
  cases hs : hbAlice1Fast.session with
  | none => rw [hs] at hp; cases hp
  | some xg => rw [hs] at hp; simp only [Option.map_some, hp]

private theorem hbAlice1_argv :
    ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] =
      (pqSendInputsFast compP0 hbAlice1 ssC1Pt hbCoins1Vec).argv := by
  unfold pqSendInputsFast
  dsimp only
  rw [hbAlice1_party]
  rfl_kernel

private def spqrConst (newPqrState : HwBytes) (salt : CryptoGames.HKDF.Salt) (pqrMsg : HwBytes) :
    CryptoGames.LibsignalSession.Spqr HwBytes HwBytes :=
  { init := fun _ _ => []
    send := fun _ _ => some (newPqrState, salt, pqrMsg)
    recv := fun _ _ => .error false
    sendPanics := fun _ _ => false
    recvPanics := fun _ _ => false }

private def encryptAfterSpqr (W : CryptoVerification.E2E.PEParams)
    (addresses : Option HwBytes) (ptext coins : HwBytes)
    (record : CryptoGames.LibsignalSession.SessionState HwBytes)
    (newPqrState : HwBytes) (salt : CryptoGames.HKDF.Salt) (pqrMsg : HwBytes) :
    Except CryptoGames.LibsignalSession.SignalProtocolError CryptoGames.LibsignalSession.SignalMessage ×
      CryptoGames.LibsignalSession.SessionState HwBytes :=
  CryptoGames.LibsignalSession.SessionState.messageEncrypt W.C
    CryptoVerification.LibsignalProtoCodec.protoSignalCodec (spqrConst newPqrState salt pqrMsg)
    addresses ptext coins record

private theorem mut_exec_pure {σ α : Type} (a : α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec
      (pure a : CryptoGames.LibsignalSession.Mut σ α) s = (.ok a, s) := rfl

private theorem mut_exec_throw {σ α : Type}
    (e : CryptoGames.LibsignalSession.SignalProtocolError) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec
      (throw e : CryptoGames.LibsignalSession.Mut σ α) s = (.error e, s) := rfl

private theorem mut_exec_get {σ : Type} (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec
      (get : CryptoGames.LibsignalSession.Mut σ σ) s = (.ok s, s) := rfl

private theorem mut_exec_liftE {σ α : Type}
    (e : Except CryptoGames.LibsignalSession.SignalProtocolError α) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec
      (CryptoGames.LibsignalSession.liftE e : CryptoGames.LibsignalSession.Mut σ α) s = (e, s) := by
  cases e <;> rfl

private theorem mut_exec_bind {σ α β : Type}
    (m : CryptoGames.LibsignalSession.Mut σ α)
    (f : α → CryptoGames.LibsignalSession.Mut σ β) (s : σ) :
    CryptoGames.LibsignalSession.Mut.exec (m >>= f) s =
      match CryptoGames.LibsignalSession.Mut.exec m s with
      | (.ok a, s') => CryptoGames.LibsignalSession.Mut.exec (f a) s'
      | (.error e, s') => (.error e, s') := by
  unfold CryptoGames.LibsignalSession.Mut.exec
  simp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, StateT.run, StateT.bind,
    ExceptT.bindCont]
  cases m s with
  | mk r _ => cases r <;> rfl

private theorem mut_exec_takePqRatchetState
    (s : CryptoGames.LibsignalSession.SessionState HwBytes) :
    CryptoGames.LibsignalSession.Mut.exec
      CryptoGames.LibsignalSession.SessionState.takePqRatchetState s =
      (.ok s.pqRatchetState, { s with pqRatchetState := [] }) := rfl

private theorem mut_exec_outgoingEncrypt
    (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (spqr : CryptoGames.LibsignalSession.Spqr HwBytes HwBytes)
    (ptext : HwBytes) (addresses : Option HwBytes) (coins : HwBytes)
    (o : CryptoGames.LibsignalSession.OutgoingTripleRatchet HwBytes)
    (newPqrState : HwBytes) (pqrKey : CryptoGames.HKDF.Salt) (pqrMsg : HwBytes)
    (hnp : spqr.sendPanics o.pqrState coins = false)
    (hsend : spqr.send o.pqrState coins = some (newPqrState, pqrKey, pqrMsg)) :
    CryptoGames.LibsignalSession.Mut.exec
      (CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt C codec spqr ptext addresses coins) o =
    let messageKeys := (o.senderChainKey.messageKeys C.F).generateKeys C.F pqrKey
    let ctext := CryptoGames.LibsignalSession.aesCbcEncrypt C.E messageKeys.cipherKey messageKeys.iv ptext
    let message := CryptoGames.LibsignalSession.SignalMessage.new C.F codec o.sessionVersion
      messageKeys.macKey addresses o.senderRatchetKey.publicKey o.senderChainKey.index
      o.previousCounter ctext o.localIdentityKey o.remoteIdentityKey pqrMsg
    match o.senderChainKey.nextChainKey C.F with
    | .error e => (.error e, o)
    | .ok next => (.ok message, { o with senderChainKey := next, pqrState := newPqrState }) := by
  unfold CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt
  simp only [mut_exec_bind, mut_exec_get, hnp, Bool.false_eq_true, ↓reduceIte, hsend,
    mut_exec_liftE]
  cases o.senderChainKey.nextChainKey C.F <;> rfl

private theorem fromSessionState_pqrState
    (record : CryptoGames.LibsignalSession.SessionState HwBytes)
    {session : CryptoGames.LibsignalSession.OutgoingTripleRatchet HwBytes}
    {taken : CryptoGames.LibsignalSession.SessionState HwBytes}
    (hf : CryptoGames.LibsignalSession.Mut.exec
      CryptoGames.LibsignalSession.OutgoingTripleRatchet.fromSessionState record = (.ok session, taken)) :
    session.pqrState = record.pqRatchetState := by
  unfold CryptoGames.LibsignalSession.OutgoingTripleRatchet.fromSessionState at hf
  simp only [mut_exec_bind, mut_exec_get] at hf
  cases hsc : record.senderChain with
  | none =>
    simp only [hsc, mut_exec_throw] at hf
    cases hf
  | some sc =>
    simp only [hsc, mut_exec_bind, mut_exec_takePqRatchetState, mut_exec_get] at hf
    split at hf
    · simp only [mut_exec_bind, mut_exec_throw] at hf; cases hf
    · cases hrem : record.remoteIdentity with
      | none =>
        simp only [hrem, mut_exec_throw] at hf
        cases hf
      | some rid =>
        simp only [hrem, mut_exec_pure] at hf
        injection hf with hok _
        injection hok with hsess
        rw [← hsess]

private theorem messageEncrypt_of_spqr_ok
    (W : CryptoVerification.E2E.PEParams)
    (addresses : Option HwBytes) (ptext coins : HwBytes)
    (record : CryptoGames.LibsignalSession.SessionState HwBytes)
    (s : CryptoVerification.LibsignalSpqrV1.Send) (salt : CryptoGames.HKDF.Salt)
    (hsend : (CryptoVerification.LibsignalSpqrV1.send
      (CryptoVerification.LibsignalSpqrV1.spqrDeps W.C.F W.Q.K)
      (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith W.C.F)
      record.pqRatchetState coins).1 = .ok s)
    (hsalt : CryptoVerification.LibsignalSpqrV1.messageKeyToSalt? s.key = some salt) :
    CryptoGames.LibsignalSession.SessionState.messageEncrypt W.C
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec
      (CryptoVerification.E2E.pqxdhSpqrSession W) addresses ptext coins record =
    encryptAfterSpqr W addresses ptext coins record s.state salt s.msg := by
  unfold encryptAfterSpqr CryptoGames.LibsignalSession.SessionState.messageEncrypt
  cases hf : CryptoGames.LibsignalSession.Mut.exec
      CryptoGames.LibsignalSession.OutgoingTripleRatchet.fromSessionState record with
  | mk res taken =>
    cases res with
    | error e => rfl
    | ok session =>
      have hp := fromSessionState_pqrState record hf
      have hnp : (CryptoVerification.E2E.pqxdhSpqrSession W).sendPanics session.pqrState coins = false := by
        unfold CryptoVerification.E2E.pqxdhSpqrSession
          CryptoVerification.LibsignalSpqrV1.spqrV1Session
          CryptoVerification.LibsignalSpqrV1.spqrV1
          CryptoVerification.LibsignalSpqrV1.spqrV1Assembled
          CryptoVerification.LibsignalSpqrV1.toSpqrModel
          CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
          CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
        simp only [hp, hsend]
      have hsd : (CryptoVerification.E2E.pqxdhSpqrSession W).send session.pqrState coins =
          some (s.state, salt, s.msg) := by
        unfold CryptoVerification.E2E.pqxdhSpqrSession
          CryptoVerification.LibsignalSpqrV1.spqrV1Session
          CryptoVerification.LibsignalSpqrV1.spqrV1
          CryptoVerification.LibsignalSpqrV1.spqrV1Assembled
          CryptoVerification.LibsignalSpqrV1.toSpqrModel
          CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
        simp only [hp, hsend, hsalt]
      dsimp only
      rw [mut_exec_outgoingEncrypt W.C _ (CryptoVerification.E2E.pqxdhSpqrSession W)
            ptext (record.encryptAddresses addresses) coins session s.state salt s.msg hnp hsd,
          mut_exec_outgoingEncrypt W.C _ (spqrConst s.state salt s.msg)
            ptext (record.encryptAddresses addresses) coins session s.state salt s.msg rfl rfl]

private theorem sessionStateEqBool_withPqr
    (a b : CryptoGames.LibsignalSession.SessionState HwBytes) (st : HwBytes)
    (h : Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sessionStateEqBool
      { a with pqRatchetState := [] } { b with pqRatchetState := [] } = true) :
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sessionStateEqBool
      { a with pqRatchetState := st } { b with pqRatchetState := st } = true := by
  unfold Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sessionStateEqBool at h ⊢
  simp only [Bool.and_eq_true, beq_self_eq_true, and_true] at h ⊢
  exact h

private theorem encryptAfterSpqr_eqBool_withPqr
    (W₁ W₂ : CryptoVerification.E2E.PEParams)
    (addr₁ addr₂ : Option HwBytes) (ptext coins : HwBytes)
    (record : CryptoGames.LibsignalSession.SessionState HwBytes)
    (salt : CryptoGames.HKDF.Salt) (pqrMsg newPqrState : HwBytes)
    (h : Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.prodEqBool
        (Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.exceptEqBool
          Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.errEqBool
          Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.signalMsgEqBool)
        Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sessionStateEqBool
        (encryptAfterSpqr W₁ addr₁ ptext coins record [] salt pqrMsg)
        (encryptAfterSpqr W₂ addr₂ ptext coins record [] salt pqrMsg) = true) :
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.prodEqBool
        (Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.exceptEqBool
          Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.errEqBool
          Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.signalMsgEqBool)
        Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sessionStateEqBool
        (encryptAfterSpqr W₁ addr₁ ptext coins record newPqrState salt pqrMsg)
        (encryptAfterSpqr W₂ addr₂ ptext coins record newPqrState salt pqrMsg) = true := by
  unfold encryptAfterSpqr CryptoGames.LibsignalSession.SessionState.messageEncrypt at h ⊢
  cases hf : CryptoGames.LibsignalSession.Mut.exec
      CryptoGames.LibsignalSession.OutgoingTripleRatchet.fromSessionState record with
  | mk res taken =>
    simp only [hf] at h ⊢
    cases res with
    | error e => exact h
    | ok session =>
      dsimp only at h ⊢
      rw [mut_exec_outgoingEncrypt W₁.C _ (spqrConst [] salt pqrMsg)
            ptext (record.encryptAddresses addr₁) coins session [] salt pqrMsg rfl rfl,
          mut_exec_outgoingEncrypt W₂.C _ (spqrConst [] salt pqrMsg)
            ptext (record.encryptAddresses addr₂) coins session [] salt pqrMsg rfl rfl] at h
      rw [mut_exec_outgoingEncrypt W₁.C _ (spqrConst newPqrState salt pqrMsg)
            ptext (record.encryptAddresses addr₁) coins session newPqrState salt pqrMsg rfl rfl,
          mut_exec_outgoingEncrypt W₂.C _ (spqrConst newPqrState salt pqrMsg)
            ptext (record.encryptAddresses addr₂) coins session newPqrState salt pqrMsg rfl rfl]
      dsimp only at h ⊢
      cases hn1 : session.senderChainKey.nextChainKey W₁.C.F with
      | error e1 =>
        cases hn2 : session.senderChainKey.nextChainKey W₂.C.F with
        | error e2 => simpa only [hn1, hn2] using h
        | ok n2 =>
          simp only [hn1, hn2, Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.prodEqBool,
            Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.exceptEqBool,
            Bool.false_and] at h
          cases h
      | ok n1 =>
        cases hn2 : session.senderChainKey.nextChainKey W₂.C.F with
        | error e2 =>
          simp only [hn1, hn2, Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.prodEqBool,
            Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.exceptEqBool,
            Bool.false_and] at h
          cases h
        | ok n2 =>
          simp only [hn1, hn2,
            CryptoGames.LibsignalSession.OutgoingTripleRatchet.applyToSessionState,
            Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.prodEqBool,
            Bool.and_eq_true] at h ⊢
          exact ⟨h.1, sessionStateEqBool_withPqr
            { taken with senderChain := taken.senderChain.map fun sc => { sc with chainKey := n1 } }
            { taken with senderChain := taken.senderChain.map fun sc => { sc with chainKey := n2 } }
            newPqrState h.2⟩

private def hb1PqrMsg : HwBytes :=
  match DY.Libsignal.Composed.Refinement.sentBody
      Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace.sentWireFast with
  | some b0 =>
    match CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec b0 with
    | .ok sm => sm.pqRatchet
    | .error _ => []
  | none => []

private def spqrChainKey0 (F : CryptoGames.HMAC.ShaState → HwBytes → CryptoGames.HMAC.ShaState)
    (st : HwBytes) : Option HwBytes :=
  match CryptoVerification.LibsignalSpqrV1.Proto.decodeState st with
  | .error _ => none
  | .ok raw =>
    match (CryptoVerification.LibsignalSpqrV1.pqRatchetStateToPb raw).versionNegotiation with
    | none => none
    | some vn =>
      match CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation
          (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith F) vn with
      | .error _ => none
      | .ok c0 =>
        match c0.sendKey (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith F) 0#64 with
        | .ok (_, (_, mk)) => some mk
        | .error _ => none

private def spqrSendResMatches (expMsg : HwBytes) (expKey : Option HwBytes) :
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult CryptoVerification.LibsignalSpqrV1.Send →
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult CryptoVerification.LibsignalSpqrV1.Send → Bool
  | .ok a, .ok b =>
    a.state == b.state && a.msg == expMsg && b.msg == expMsg &&
      a.key == expKey && b.key == expKey &&
      (CryptoVerification.LibsignalSpqrV1.messageKeyToSalt? expKey).isSome
  | _, _ => false

private def spqrEqGoalAt (W₁ W₂ : CryptoVerification.E2E.PEParams)
    (st₀ : CryptoVerification.SignalSession.PqParty) (r₀ : List.Vector (BitVec 8) 64)
    (expMsg : HwBytes) : Bool :=
  match st₀.session with
  | none => true
  | some p =>
    spqrSendResMatches expMsg (spqrChainKey0 W₁.C.F p.2.session.pqRatchetState)
      (CryptoVerification.LibsignalSpqrV1.send (CryptoVerification.LibsignalSpqrV1.spqrDeps W₁.C.F W₁.Q.K)
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith W₁.C.F) p.2.session.pqRatchetState r₀.toList).1
      (CryptoVerification.LibsignalSpqrV1.send (CryptoVerification.LibsignalSpqrV1.spqrDeps W₂.C.F W₂.Q.K)
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith W₂.C.F) p.2.session.pqRatchetState r₀.toList).1

private def postSpqrEqGoalAt (W₁ W₂ : CryptoVerification.E2E.PEParams)
    (st₀ : CryptoVerification.SignalSession.PqParty) (m₀ : HwBytes) (r₀ : List.Vector (BitVec 8) 64)
    (expMsg : HwBytes) : Bool :=
  match st₀.session with
  | none => true
  | some p =>
    match CryptoVerification.LibsignalSpqrV1.messageKeyToSalt?
        (spqrChainKey0 W₁.C.F p.2.session.pqRatchetState) with
    | none => false
    | some salt =>
      prodEqBool (exceptEqBool errEqBool signalMsgEqBool) sessionStateEqBool
        (encryptAfterSpqr W₁ ((pqxdhSessionParamsFast W₁).sendAddrs p.2.party) m₀ r₀.toList p.2.session [] salt expMsg)
        (encryptAfterSpqr W₂ ((pqxdhSessionParamsFast W₂).sendAddrs p.2.party) m₀ r₀.toList p.2.session [] salt expMsg)

private theorem checkSendEqAt_of_spqr_and_post (W₁ W₂ : CryptoVerification.E2E.PEParams)
    (st₀ : CryptoVerification.SignalSession.PqParty) (m₀ : HwBytes) (r₀ : List.Vector (BitVec 8) 64)
    (expMsg : HwBytes)
    (hspqr : spqrEqGoalAt W₁ W₂ st₀ r₀ expMsg = true)
    (hpost : postSpqrEqGoalAt W₁ W₂ st₀ m₀ r₀ expMsg = true) :
    checkSendEqAt W₁ W₂ st₀ m₀ r₀ = true := by
  unfold spqrEqGoalAt at hspqr
  unfold postSpqrEqGoalAt at hpost
  unfold checkSendEqAt
  cases hs : st₀.session with
  | none => rfl
  | some p =>
    rw [hs] at hspqr hpost
    dsimp only [Option.map_some, optEqBool] at hspqr hpost ⊢
    cases h1 : (CryptoVerification.LibsignalSpqrV1.send
        (CryptoVerification.LibsignalSpqrV1.spqrDeps W₁.C.F W₁.Q.K)
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith W₁.C.F)
        p.2.session.pqRatchetState r₀.toList).1 with
    | error _ => rw [h1] at hspqr; cases hspqr
    | ok s1 =>
      cases h2 : (CryptoVerification.LibsignalSpqrV1.send
          (CryptoVerification.LibsignalSpqrV1.spqrDeps W₂.C.F W₂.Q.K)
          (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith W₂.C.F)
          p.2.session.pqRatchetState r₀.toList).1 with
      | error _ => rw [h1, h2] at hspqr; cases hspqr
      | ok s2 =>
        rw [h1, h2] at hspqr
        unfold spqrSendResMatches at hspqr
        simp only [Bool.and_eq_true, beq_iff_eq] at hspqr
        obtain ⟨⟨⟨⟨⟨hst_eq, hm1⟩, hm2⟩, hk1⟩, hk2⟩, _⟩ := hspqr
        cases hsalt : CryptoVerification.LibsignalSpqrV1.messageKeyToSalt?
            (spqrChainKey0 W₁.C.F p.2.session.pqRatchetState) with
        | none => simp only [hsalt] at hpost; cases hpost
        | some salt =>
          simp only [hsalt] at hpost
          rw [messageEncrypt_of_spqr_ok W₁ _ m₀ r₀.toList p.2.session s1 salt h1 (hk1.symm ▸ hsalt),
              messageEncrypt_of_spqr_ok W₂ _ m₀ r₀.toList p.2.session s2 salt h2 (hk2.symm ▸ hsalt),
              hm1, hm2, hst_eq]
          exact encryptAfterSpqr_eqBool_withPqr W₁ W₂ _ _ m₀ r₀.toList p.2.session salt expMsg s2.state hpost

private theorem hb1_spqr_eq_realFast :
    spqrEqGoalAt compP0 compP0RealFast hbAlice1 hbCoins1Vec hb1PqrMsg = true := by
  unfold spqrEqGoalAt
  rw [hbAlice1_eq_fast, spqrDeps_eq_fast, spqrDeps_eq_fast]
  unfold spqrChainKey0 CryptoVerification.LibsignalSpqrV1.send
    CryptoVerification.LibsignalSpqrV1.sendAfterStates
    CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation
    CryptoVerification.LibsignalSpqrV1.Chain.new CryptoVerification.LibsignalSpqrV1.Chain.sendKey
    CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKey
    CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKeyInternal
  rw [chainStartInfo_eq, chainNextInfo_eq]; rfl_kernel

private theorem hb1_postSpqr_eq_realFast :
    postSpqrEqGoalAt compP0 compP0RealFast hbAlice1 ssC1Pt hbCoins1Vec hb1PqrMsg = true := by
  unfold postSpqrEqGoalAt
  rw [hbAlice1_eq_fast]
  unfold spqrChainKey0 encryptAfterSpqr
    CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation
    CryptoVerification.LibsignalSpqrV1.Chain.new CryptoVerification.LibsignalSpqrV1.Chain.sendKey
    CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKey
    CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKeyInternal
    CryptoGames.LibsignalSession.SessionState.messageEncrypt
    CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt
    CryptoGames.LibsignalSession.MessageKeyGenerator.generateKeys CryptoGames.HKDF.deriveMessageKeys
  rw [chainStartInfo_eq, chainNextInfo_eq, whisperMessageKeys_eq]; rfl_kernel

private theorem hb1_send_eq : checkSendEq hbAlice1 ssC1Pt hbCoins1Vec = true :=
  checkSendEqAt_of_spqr_and_post compP0 compP0RealFast hbAlice1 ssC1Pt hbCoins1Vec hb1PqrMsg
    hb1_spqr_eq_realFast hb1_postSpqr_eq_realFast

private theorem hbInp1_inputsEquiv {files0 : List (String × HwBytes)}
    (hValid0 : ValidCall0Files files0 = true) :
    InputsEquiv (hbInp1 files0) (pqSendInputs compP0 hbAlice1 ssC1Pt hbCoins1Vec) := by
  have hf_inp : (hbInp1 files0).files = scrubList files0 ++ [(coinsFile, ssC1Coins)] :=
    congrArg (scrubList files0 ++ ·) (by rfl_kernel : ssCall1.extra = [(coinsFile, ssC1Coins)])
  have hf_eq : (pqSendInputsFast compP0 hbAlice1 ssC1Pt hbCoins1Vec).files =
      hbAlice1Files ++ [(coinsFile, ssC1Coins)] :=
    congrArg₂ List.append (encodeDirFast_eq_ps compP0 hbAlice1)
      (congrArg (fun c => [(coinsFile, c)]) (by rfl_kernel : hbCoins1Vec.toList = ssC1Coins))
  exact inputsEquiv_of_eq (pqSendInputs_eq_fast compP0 hbAlice1 ssC1Pt hbCoins1Vec)
    ⟨hbAlice1_argv, rfl, rfl, fun p =>
      (congrArg (fun fs => CryptoVerification.SignalSession.filesOf fs p) hf_inp).trans
        ((filesOf_append_eq_of_sameCliEval
            (validCall0Files_scrub_cliFilePath hValid0)
            hbAlice1Files_cliFilePath
            (coinsFile_cliFilePath ssC1Coins)
            (validCall0Files_sameCliEval hValid0) p).trans
          (congrArg (fun fs => CryptoVerification.SignalSession.filesOf fs p) hf_eq.symm))⟩

theorem sha256AgreesOnInput_hbInp1 {files0 : List (String × HwBytes)}
    (hValid0 : ValidCall0Files files0 = true) :
    Sha256AgreesOnInput compHooks0 (hbInp1 files0) := by
  rw [← compHooks0_eq]
  exact sha256AgreesOnInput_of_pqSendInputs
    (st₀ := hbAlice1) (m₀ := ssC1Pt) (r₀ := hbCoins1Vec)
    hbAlice1_wf hbAlice1_isSome (hbInp1_inputsEquiv hValid0) hb1_send_eq

private def hbBody2 : HwBytes := hbC2Msg.drop 1

private def hbDummyMsg : PreKeyMessageFields where
  regId := 0
  opkId := none
  spkId := 0
  kpkId := 0
  kyberCt := List.Vector.replicate 1568 0#8
  baseKey := List.Vector.replicate 32 0#8
  idPub := List.Vector.replicate 32 0#8
  inner := []

private def hbMsg2 : PreKeyMessageFields := (preKeyOfBody? hbBody2).getD hbDummyMsg

private def hbRc2 : BitVec 256 := bytesToKey32 ssC2Coins

theorem sha256AgreesOnInput_hbInp2 : Sha256AgreesOnInput compHooks0 hbInp2 := by
  rw [← compHooks0_eq]
  have heq : InputsEquiv hbInp2 (pqRecvInputs compP0 hbBob0 (wirePrekey :: hbBody2) hbRc2) :=
    inputsEquiv_of_eq (pqRecvInputs_eq_fast compP0 hbBob0 (wirePrekey :: hbBody2) hbRc2)
      ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel,
       fun p => congrArg (fun fs => CryptoVerification.SignalSession.filesOf fs p)
         (by rfl_kernel : hbInp2.files =
           (pqRecvInputsFast compP0 hbBob0 (wirePrekey :: hbBody2) hbRc2).files)⟩
  exact sha256AgreesOnInput_of_pqRecvPrekey_none
    (st₀ := hbBob0) (body₀ := hbBody2) (m₀ := hbMsg2) (rc₀ := hbRc2)
    (by rfl_kernel) rfl heq (by rfl_kernel) (by rfl_kernel)

private theorem hb0_init_eq_real : checkInitEqReal hbAlice0 hbBundleFields hbTape0 = true := by
  unfold checkInitEqReal Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.checkInitEqAt
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.initiateCoreFast
  rw [initiateKeys_skipSigVerify _ _ hbSpkSig_compP0 hbKpkSig_compP0,
      initiateKeys_skipSigVerify _ _ hbSpkSig_real hbKpkSig_real]
  unfold Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.modelPrimsFast
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.u8StrFast
    CryptoGames.LibsignalSession.initializeInitiatorSession
    CryptoGames.LibsignalSession.rootCreateChain
    CryptoGames.Ratchet.createChain
    CryptoGames.Ratchet.rootKdf
    CryptoVerification.E2E.pqxdhSpqrSession
    CryptoVerification.LibsignalSpqrV1.spqrV1Session
    CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
  rw [pqxdhInfoStr_eq, whisperRatchetInfo_eq, spqrV1Init_eq_fast, spqrV1Init_eq_fast]
  rfl_kernel

theorem realHooksAgreeOnInput_hbInp0 : RealHooksAgreeOnInput compHooks0 hbInp0 := by
  rw [← compHooks0_eq]
  exact realHooksAgreeOnInput_of_pqInitInputs
    (st₀ := hbAlice0) (b₀ := hbBundleFields) (t₀ := hbTape0)
    (by rfl_kernel) rfl (by rfl_kernel) hbInp0_inputsEquiv hb0_init_eq_real

private theorem optEqBool_refl {α : Type} {f : α → α → Bool} (hf : ∀ x, f x x = true)
    (o : Option α) : Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.optEqBool f o o = true := by
  cases o with
  | none => rfl
  | some x => exact hf x

private theorem listEqBool_refl {α : Type} {f : α → α → Bool} (hf : ∀ x, f x x = true)
    (l : List α) : Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.listEqBool f l l = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.listEqBool]
    rw [hf x, ih]; rfl

private theorem sessionPairOptEqBool_refl
    (x : Option (CryptoVerification.E2E.RecordExtras × CryptoGames.LibsignalSession.GhostState HwBytes)) :
    sessionPairOptEqBool x x = true := by
  apply optEqBool_refl
  intro ⟨r, g⟩
  dsimp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.prodEqBool,
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealGuard.recordExtrasEqBool,
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealGuard.ghostStateEqBool,
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.sessionStateEqBool]
  have hr : Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.optEqBool
      (fun k1 k2 => (k1.preKeyId == k2.preKeyId) && (k1.ciphertext == k2.ciphertext)) r.kyber r.kyber = true :=
    optEqBool_refl (fun k => by simp only [beq_self_eq_true, Bool.and_self]) r.kyber
  have hid : ∀ k, Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.idKeyEqBool k k = true := fun k => by
    simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.idKeyEqBool,
      Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.pubKeyEqBool, beq_self_eq_true]
  have hck : ∀ k, Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.chainKeyEqBool k k = true := fun k => by
    simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.chainKeyEqBool, beq_self_eq_true, Bool.and_self]
  have hsc : ∀ k, Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.senderChainEqBool k k = true := fun k => by
    simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.senderChainEqBool,
      Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.keyPairEqBool,
      Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.pubKeyEqBool,
      Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.privKeyEqBool,
      hck, beq_self_eq_true, Bool.and_self]
  have hrc : ∀ k, Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.recvChainEqBool k k = true := fun k => by
    simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.recvChainEqBool,
      Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.pubKeyEqBool,
      optEqBool_refl hck, beq_self_eq_true, Bool.and_self, Bool.true_and]
    exact listEqBool_refl (fun m => by
      simp only [Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.msgKeyGenEqBool, beq_self_eq_true, Bool.and_self]) _
  simp only [hr, hid, optEqBool_refl hid, optEqBool_refl hsc, listEqBool_refl hrc,
    beq_self_eq_true, Bool.and_self]

private theorem initiateKeys_modelPrimsFast_eq_X
    (X₁ X₂ : CryptoVerification.E2E.UnreachedPqxdhPrimitives)
    (W : CryptoVerification.E2E.PEParams) (inp : SignalPqxdh.InitiateKeysInput) :
    SignalPqxdh.Model.initiateKeys
      (Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.modelPrimsFast X₁ W) inp =
    SignalPqxdh.Model.initiateKeys
      (Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.modelPrimsFast X₂ W) inp := by
  unfold SignalPqxdh.Model.initiateKeys
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.modelPrimsFast
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.modelPrimsFast
    SignalPqxdh.xeddsaVerifyRef SignalPqxdh.sha512Ref SignalPqxdh.sha512Step
    SignalPqxdh.hkdfExpand96Ref SignalPqxdh.hkdfExtractRef SignalPqxdh.hmacSha256Ref
    SignalPqxdh.sha256Ref SignalPqxdh.sha256Step
  dsimp only [CryptoVerification.E2E.blockLevelPrims]
  rfl

private theorem hbAlice0_party : hbAlice0.party = .A := rfl

private theorem hbAlice0_session : hbAlice0.session = none := rfl

private theorem hb1_init_step :
    sessionPairOptEqBool
      (initiateStateFast compP0 hbAlice0.party hbAlice0.me hbBundleFields hbTape0)
      hbAlice1.session = true := by
  have heq : initiateStateFast compP0 hbAlice0.party hbAlice0.me hbBundleFields hbTape0 = hbAlice1.session := by
    unfold initiateStateFast Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.initiateCoreFast hbAlice1
    rw [ps_compP0_eq, initiateKeys_modelPrimsFast_eq_X _ Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates.hbDummyX]
    cases SignalPqxdh.Model.initiateKeys _ _ with
    | none => exact hbAlice0_session.symm
    | some p =>
      dsimp only
      cases CryptoGames.LibsignalSession.initializeInitiatorSession _ _ _ _ _ _ _ _ _ with
      | error _ => exact hbAlice0_session.symm
      | ok _ => dsimp only [Option.map_some]; rw [hbAlice0_party]
  rw [heq]
  exact sessionPairOptEqBool_refl hbAlice1.session

private theorem hb1_spqr_eq_realHybrid :
    spqrEqGoalAt compP0 realP0Hybrid hbAlice1 hbCoins1Vec hb1PqrMsg = true := by
  unfold spqrEqGoalAt
  rw [hbAlice1_eq_fast, spqrDeps_eq_fast, spqrDeps_eq_fast]
  unfold spqrChainKey0 CryptoVerification.LibsignalSpqrV1.send
    CryptoVerification.LibsignalSpqrV1.sendAfterStates
    CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation
    CryptoVerification.LibsignalSpqrV1.Chain.new CryptoVerification.LibsignalSpqrV1.Chain.sendKey
    CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKey
    CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKeyInternal
  rw [chainStartInfo_eq, chainNextInfo_eq]; rfl_kernel

private theorem postSpqrEqGoalAt_eq_of_FE (W₁ W₂ W₂' : CryptoVerification.E2E.PEParams)
    (hF : W₂.C.F = W₂'.C.F) (hE : W₂.C.E = W₂'.C.E)
    (st₀ : CryptoVerification.SignalSession.PqParty) (m₀ : HwBytes) (r₀ : List.Vector (BitVec 8) 64)
    (expMsg : HwBytes) :
    postSpqrEqGoalAt W₁ W₂ st₀ m₀ r₀ expMsg = postSpqrEqGoalAt W₁ W₂' st₀ m₀ r₀ expMsg := by
  unfold postSpqrEqGoalAt encryptAfterSpqr pqxdhSessionParamsFast
    CryptoGames.LibsignalSession.Params.sendAddrs
    CryptoGames.LibsignalSession.SessionState.messageEncrypt
    CryptoGames.LibsignalSession.OutgoingTripleRatchet.encrypt
  dsimp only
  rw [hF, hE]

private theorem hb1_postSpqr_eq_realHybrid :
    postSpqrEqGoalAt compP0 realP0Hybrid hbAlice1 ssC1Pt hbCoins1Vec hb1PqrMsg = true := by
  rw [postSpqrEqGoalAt_eq_of_FE compP0 realP0Hybrid compP0RealFast rfl rfl]
  exact hb1_postSpqr_eq_realFast

private theorem hb1_send_eq_real : checkSendEqReal hbAlice1 ssC1Pt hbCoins1Vec = true :=
  checkSendEqAt_of_spqr_and_post compP0 realP0Hybrid hbAlice1 ssC1Pt hbCoins1Vec hb1PqrMsg
    hb1_spqr_eq_realHybrid hb1_postSpqr_eq_realHybrid

theorem realHooksAgreeOnInput_hbInp1 {files0 : List (String × HwBytes)}
    (hValid0 : ValidCall0Files files0 = true) :
    RealHooksAgreeOnInput compHooks0 (hbInp1 files0) := by
  rw [← compHooks0_eq]
  have hppkOpt := hbAlice1_pending_some
  cases hs1 : hbAlice1.session with
  | none => rw [hs1] at hppkOpt; nomatch hppkOpt
  | some xg =>
    rcases xg with ⟨x1, g1⟩
    rw [hs1] at hppkOpt
    injection hppkOpt with hppk1
    have hReach1 := reachReal_of_init hb0_init_eq_real hs1 hbAlice1_me hb1_init_step
    exact realHooksAgreeOnInput_of_pqSendInputs_pending
      (st₀ := hbAlice1) (x₀ := x1) (g₀ := g1) (m₀ := ssC1Pt) (r₀ := hbCoins1Vec)
      hbAlice1_wf hs1 hppk1 hbAlice1_keys hReach1 (hbInp1_inputsEquiv hValid0) hb1_send_eq_real

theorem realHooksAgreeOnInput_hbInp2 : RealHooksAgreeOnInput compHooks0 hbInp2 := by
  rw [← compHooks0_eq]
  have heq : InputsEquiv hbInp2 (pqRecvInputs compP0 hbBob0 (wirePrekey :: hbBody2) hbRc2) :=
    inputsEquiv_of_eq (pqRecvInputs_eq_fast compP0 hbBob0 (wirePrekey :: hbBody2) hbRc2)
      ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel,
       fun p => congrArg (fun fs => CryptoVerification.SignalSession.filesOf fs p)
         (by rfl_kernel : hbInp2.files =
           (pqRecvInputsFast compP0 hbBob0 (wirePrekey :: hbBody2) hbRc2).files)⟩
  exact realHooksAgreeOnInput_of_pqRecvPrekey_none
    (st₀ := hbBob0) (body₀ := hbBody2) (m₀ := hbMsg2) (rc₀ := hbRc2)
    (by rfl_kernel) rfl (by rfl_kernel) heq (by rfl_kernel) (by rfl_kernel)

end

end Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ShaGuard
