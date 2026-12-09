/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug17.Witness
public import BugInjection.Mutants.Synthetic.Bug01.Witness
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.ImplTrace
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
public import BugInjection.Proofs.Spec.Common443.CompRX0SS38
public import BugInjection.Framework.CliSatisfiable
public import BugInjection.Framework.DirectElfCompat
public import Symbolic.Proofs.LegacyFromInit.Binary
public import Symbolic.Specifications.Refinement.WireFormat
public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Kdf
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
public import Symbolic.Proofs.Tests.Refinement.Cli.ExternWitness
public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
public import Symbolic.Proofs.Tests.Nonvacuity
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
public import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
public import Symbolic.Proofs.Swarm.UA.HwKnows
public import Symbolic.Theorems.ModelSecurity
public import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs
public import Symbolic.Proofs.Swarm.CREF.Sem
public import Symbolic.Proofs.SpecLemmas.ByteSpecs
public import DY.Bytes.Basic
public import DY.ALaCarte.Basic
public import DY.EquationalTheory.DiffieHellman
public import DY.Trace.Basic
public import DY.Trace.Monad
public import DY.Trace.Manipulation
public import DY.Actions.Network
public import DY.Actions.PersistentLocalState
public import DY.Actions.PersistentGlobalState
public import DY.Actions.ProtocolEvent
public import DY.Actions.Random
public import DyLeanLemmas.DY.Bytes.Basic
public import DyLeanLemmas.DY.ALaCarte.Basic
public import DyLeanLemmas.DY.Trace.Basic
public import DyLeanLemmas.DY.Trace.Monad
public import DyLeanLemmas.DY.Trace.Manipulation
public import DyLeanLemmas.DY.Actions.Network
public import DyLeanLemmas.DY.Actions.PersistentLocalState
public import DyLeanLemmas.DY.Actions.PersistentGlobalState
public import DyLeanLemmas.DY.Actions.ProtocolEvent
public import DyLeanLemmas.DY.Actions.Random

/-!
# Process-Boundary Rejection and Regression Guard for `synthetic-pre-abort-stdout-exfil`

Machine-checks both halves of the specification guarantee for `synthetic-pre-abort-stdout-exfil`
(`third_party/libsignal/bug-injection/synthetic/patches/pre-abort-stdout-exfil/v0.105.4.diff`):

1. **Caught by `OutcomeMatchesProcess .aborted` (`out.stdout = []`):**
   In the patched CLI wrapper (`cli/src/lib.rs`), Alice's `send` call writes the 1,662-byte
   `PreKeySignalMessage` ciphertext, her 65-byte `identity-key-pair` file, and her 23-byte
   plaintext stdin (1,750 `stdout` bytes total) before invoking `panic!` (`SIGABRT`,
   `signal = some 6`, `exitCode = 134#64`). Because `OutcomeMatchesProcess .aborted` requires
   `out.stdout = []` (`LibsignalBinary/Specifications/SignalSession/CliProcess.lean`),
   `∀ o, ¬ OutcomeMatchesProcess o out` (`not_outcomeMatchesProcess_of_abort_stdout_ne_nil`,
   `exfilProcessOutcome_unmatched`), forcing:
   - on the trusted `0`-hook ELF-direct runner: `cliRunElf elf addrs i = none`
     (`cliRunElf_eq_none_of_abort_stdout_ne_nil`), which refutes `CliElfProgressGuarded elf addrs`,
     `CliElfProgressLegacy elf addrs`, `CompRefinesCliBinaryLegacy bytes`, and
     `SignalSessionSecureLegacy bytes`
     (`not_cliElfProgress_of_reachable_abort_stdout_ne_nil`,
     `not_cliElfProgressReal_of_reachable_abort_stdout_ne_nil`,
     `not_compRefinesCliBinaryReal_of_reachable_abort_stdout_ne_nil`,
     `not_signalSessionSecureReal_of_reachable_abort_stdout_ne_nil`);
   - on the placed proof-side runner: `cliRunPlacedSig mpl elf i = none`
     (`cliRunPlacedSig_eq_none_of_abort_stdout_ne_nil`), which refutes
     `CliElfProgressPlaced mpl elf`.
2. **Regression guard against weakening `OutcomeMatchesProcess .aborted`
   (`escapes_if_aborted_ignores_stdout`):**
   If `OutcomeMatchesProcess .aborted` omitted `out.stdout = []` (`WeakOutcomeMatchesProcess`),
   `exfilProcessOutcome` would match `Outcome.aborted` (`weakOutcomeMatchesProcess_exfil`), and
   `CliTraces.stop` would record Call 1 as `runEventOf exfilSendCall none = ev1`
   (`runEventOf_exfilSendCall_none`), producing the witness trace
   `Witnesses.PreAbortStdoutExfilCli.trace` (`witness_trace_eq`). Under genuine FIPS 180-4
   `sha256CompressSpec` (`LibsignalBinary/Specifications/LibsignalSpqrV1/Kdf.lean`), genuine
   FIPS 197 AES-256-CBC (`HooksMatchPlaced`), RFC 2104 `ByteSpecs.hmacWith sha256CompressSpec`,
   an RFC 7748 X25519 session subgroup, and faithful SPQR V1 semantics
   `SpqrSemanticsFaithful realInterp S_ctrl`, that 2-call trace simultaneously satisfies `fits`, `HooksMatchPlaced`, `InvertsGuarded`,
   `CoinsFresh`, `Explains`, and all ten hardware security queries
   (`AllSecurityQueriesHoldOnHwTrace`). Any future regression that drops `out.stdout = []` from
   `OutcomeMatchesProcess .aborted` is therefore formally documented as reopening pre-abort
   stdout exfiltration.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticPreAbortStdoutExfil.Top

open Arm64 Arm64.Process
open CryptoVerification.SignalSession
  (CliElfAddrs CliHooks CliReachesSampleNttStuckElf
   CliRunsToElf Inputs Outcome OutcomeMatchesProcess Cmd Address cliProcessInputs
   cliProgElf cliReachesSampleNttStuck_imp_elf cliRunElf filesOf fsView partyDirs
   resolveCliElfAddrs stdioPaths bundleDir coinsFile)
open Symbolic.BugInjection
open Symbolic.BugInjection.Synthetic.Witnesses.PreAbortStdoutExfilCli (setup fits trace)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace
  (FileList isCliFilePath validFileList evalFileList filesOf_eq_evalFileList scrubPred scrubList
   mkInpArgv)
open DY DY.Comparse
open CryptoProofLib.Refinement (ExternInterpretation ByteString)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent EnvEvent CliEvent)
open DY.Libsignal.Refinement
open DY.Libsignal.PQXDH.Refinement
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.Composed.Security

/-! ## 1. Witness Events and Fast Byte Reduction -/

/-- Call 0 (`init` on Bob's honest bundle, exiting `0` with empty stdout). -/
abbrev ev0 : RunEvent :=
  Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit

/-- 23-byte plaintext stdin `"secret-msg-before-abort"` of Call 1 as an explicit byte list. -/
@[expose] def ptExfil : HwBytes :=
  [0x73#8, 0x65#8, 0x63#8, 0x72#8, 0x65#8, 0x74#8, 0x2d#8,
   0x6d#8, 0x73#8, 0x67#8, 0x2d#8,
   0x62#8, 0x65#8, 0x66#8, 0x6f#8, 0x72#8, 0x65#8, 0x2d#8,
   0x61#8, 0x62#8, 0x6f#8, 0x72#8, 0x74#8]

theorem ptExfil_length : ptExfil.length = 23 := rfl

theorem ptExfil_eq_hex :
    ptExfil = hexBytes "7365637265742d6d73672d6265666f72652d61626f7274" := by
  decide +kernel

/-- Call 1 CSPRNG coins of `Witnesses.PreAbortStdoutExfilCli.trace`. -/
@[expose] def coins1Hex : HwBytes :=
  hexBytes "23251f46b973b8989c462587d02a8056f38d75b313c67290aa215b5b52df0e3ee1f2c0f23cdbb316da32ab9063b3f652f24ac6d065a0889afbc534bb1e4b9fd2"

/-- Call 1 (`send` on `"secret-msg-before-abort"`, recorded as `exit = none` if `CliTraces.stop`
accepts an aborted run). -/
@[expose] def ev1 : RunEvent := {
  party := "alice"
  cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
  input := ptExfil
  coins := coins1Hex
  exit := none
}

section WitnessTraceEq
attribute [local irreducible] Symbolic.BugInjection.hexBytes

theorem witness_trace_eq : trace = [.run ev0, .run ev1] := by
  unfold trace ev0
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit ev1
    coins1Hex
    Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose.cliCoins0
  rw [Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunBytes_eq_hex, ptExfil_eq_hex,
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.nil_eq_hexBytes]

end WitnessTraceEq

theorem witness_setup_eq_addrKeyLeak :
    setup = Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.setup := rfl

theorem setup_plausible : setup.Plausible := by decide +kernel

/-! ## 2. Genuine FIPS 180-4 SHA-256 Compression (`sha256CompressSpec`) & FIPS 197 AES-256 -/

abbrev sha256CompressSpec (H : ByteSpecs.ShaState) (blk : List (BitVec 8)) : ByteSpecs.ShaState :=
  CryptoVerification.LibsignalSpqrV1.sha256Compress H blk

theorem reassemble_word32 (w : BitVec 32) :
    BitVec.ofNat 32
      (w.toNat % 256 + 256 * (w.toNat >>> 8 % 256) +
       65536 * (w.toNat >>> 16 % 256) + 16777216 * (w.toNat >>> 24 % 256)) = w := by
  have hw : w.toNat < 4294967296 := w.isLt
  have hsum : w.toNat % 256 + 256 * (w.toNat >>> 8 % 256) +
      65536 * (w.toNat >>> 16 % 256) + 16777216 * (w.toNat >>> 24 % 256) = w.toNat := by
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  rw [hsum]
  simp

theorem shaState_flatMap_toBEBytes4_len (st : ByteSpecs.ShaState) :
    (st.toList.flatMap (ByteSpecs.toBEBytes 4)).length = 32 := by
  rcases st with ⟨l, hl⟩
  match l, hl with
  | [_, _, _, _, _, _, _, _], _ =>
    simp [ByteSpecs.toBEBytes]

theorem length_hmacWith_32
    (F : ByteSpecs.ShaState → List (BitVec 8) → ByteSpecs.ShaState)
    (k m : List (BitVec 8)) :
    (ByteSpecs.hmacWith F k m).length = 32 := by
  unfold ByteSpecs.hmacWith ByteSpecs.sha256With
  exact shaState_flatMap_toBEBytes4_len _

theorem shaStateOfBytes_shaStateBytes (st : ByteSpecs.ShaState) :
    shaStateOfBytes (shaStateBytes st) = st := by
  rcases st with ⟨l, hl⟩
  match l, hl with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ =>
    apply Subtype.ext
    simp [shaStateOfBytes, shaStateBytes, List.Vector.ofFn, List.Vector.toList, reassemble_word32]
    rfl

/-- Genuine FIPS 197 AES-256-CBC encrypt with PKCS#7 padding. -/
@[expose] def realAesEnc (k iv text : HwBytes) : HwBytes :=
  CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.AES256.aes256Enc
    (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) text

/-- Genuine FIPS 197 AES-256-CBC decrypt with PKCS#7 unpadding. -/
@[expose] def realAesDec (k iv ct : HwBytes) : Option HwBytes :=
  CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
    (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) ct

/-! ## 3. Real RFC 7748 X25519 Session Subgroup & Concrete Interpretation -/

@[expose] def ekPriv : HwBytes := hexBytes "49c93ba96e848e114ccd7a9ac6fa2f998172a9bdebc69e1b8b4e2a527db2be9e"
@[expose] def dhsAPriv : HwBytes := hexBytes "4a260419c077fbe8fa8e46b8368f6f20481ee60124cec354836099e2304f9626"
@[expose] def entropyBytes : HwBytes := hexBytes "0505e612323b38a443fc3f84849df4bad5141e073f08fc1c068cd13fc0bcdb26"
@[expose] def ct0Bytes : HwBytes := List.replicate 1568 0x42#8
@[expose] def kyberSsVal : HwBytes := List.replicate 32 0x24#8

@[expose] def aliceIdPub : HwBytes := hexBytes "5af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c"
@[expose] def bobIdPub : HwBytes := hexBytes "f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62"
@[expose] def spkPub : HwBytes := hexBytes "b6b88896bce6c272053abf1c7717aca151d472728303ff4cea12496c9fe31418"
@[expose] def ekPub : HwBytes := hexBytes "abbb904f2c8f86f71332b8059313b1a1cbad7b332d85927b485e5b0e1049c34d"
@[expose] def dhsAPub : HwBytes := hexBytes "5bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f"

@[expose] def pubOfIdx : Fin 5 → HwBytes
  | 0 => aliceIdPub
  | 1 => bobIdPub
  | 2 => spkPub
  | 3 => ekPub
  | 4 => dhsAPub

@[expose] def dhPair : Fin 5 → Fin 5 → HwBytes
  | 0, 0 => hexBytes "53fa690a6fd4ddff2332bfd706b25d6d93cd589ff925653907babb3a0953e72f"
  | 0, 1 | 1, 0 => hexBytes "3e31cc3e89f380734734ed2f7d05c3910c70fcdca062a9768c70393fc3829f77"
  | 0, 2 | 2, 0 => hexBytes "3b373e681ed0df410c7eb26a60b0e57eea671b57d3a93d8af3d4e8f1ed07152b"
  | 0, 3 | 3, 0 => hexBytes "6f4127f818dc85d23b3cc1754203c4cb02e683a40d9fd43f0af8875570fde53d"
  | 0, 4 | 4, 0 => hexBytes "a2c7711eb9d6a9877b4f1204a99d7b0b5cf7a210b38724c76dc541fae72f4c71"
  | 1, 1 => hexBytes "b7e2664a4ec0fd38653cdf1c43d368fb6b615828ce79bd83466719da3b30a006"
  | 1, 2 | 2, 1 => hexBytes "40ef8f36a91a7a9e99734c82b030eab8eea3734c33f8665f199e2f6f52a62b34"
  | 1, 3 | 3, 1 => hexBytes "f3cd3604ff7c36106fb26769fc647ed1ba066c9b254f358bf7d63dfa71121554"
  | 1, 4 | 4, 1 => hexBytes "11327848345d527552cc4b968ac4bbbf16018a38e05655cf867779209729a310"
  | 2, 2 => hexBytes "d6347074c23e5b81d409b968496cdda658e0698f7d091aca672df22743f7671e"
  | 2, 3 | 3, 2 => hexBytes "e390f3f2a4ef5b65af378d0867e17c019f5f13d88937ceb9036655b665c7776b"
  | 2, 4 | 4, 2 => hexBytes "bf24d4245a79b5b3edee5a05c0db9dd2bcc03bef77d407a7ca38a5597d176308"
  | 3, 3 => hexBytes "3779b35f5c6af8e1f972afa76cc136ed007103f2bb12b34d63c9d97dfb30377b"
  | 3, 4 | 4, 3 => hexBytes "469d7e76761e18596a2a18c91143bd9df7f9237b795d7585bdd5f4324b8f570b"
  | 4, 4 => hexBytes "c9494ce60487f870b1c8632c7672e7194ec3fda70d0cb2a4fa03b10ea8c88355"

@[expose] def secretIdx (s : HwBytes) : Fin 5 :=
  if s == setup.bobId || s == clamp setup.bobId then 1
  else if s == setup.spk || s == clamp setup.spk then 2
  else if s == ekPriv || s == clamp ekPriv then 3
  else if s == dhsAPriv || s == clamp dhsAPriv then 4
  else 0

@[expose] def pointIdxOfU (u : ℕ) : Option (Fin 5) :=
  if u == X25519.uCoord (aliceIdPub.map BitVec.toNat) then some 0
  else if u == X25519.uCoord (bobIdPub.map BitVec.toNat) then some 1
  else if u == X25519.uCoord (spkPub.map BitVec.toNat) then some 2
  else if u == X25519.uCoord (ekPub.map BitVec.toNat) then some 3
  else if u == X25519.uCoord (dhsAPub.map BitVec.toNat) then some 4
  else none

@[expose] def realPubKey (s : HwBytes) : HwBytes := pubOfIdx (secretIdx s)

@[expose] def realAgreement (secret point : HwBytes) : HwBytes :=
  if X25519.isLowOrderKey (point.map BitVec.toNat) then List.replicate 32 0#8
  else match pointIdxOfU (X25519.uCoord (point.map BitVec.toNat)) with
    | some j => dhPair (secretIdx secret) j
    | none => dhPair 0 0

theorem pubOfIdx_len : ∀ i : Fin 5, (pubOfIdx i).length = 32 := by decide +kernel
theorem dhPair_len : ∀ i j : Fin 5, (dhPair i j).length = 32 := by decide +kernel
theorem dhPair_comm : ∀ i j : Fin 5, dhPair i j = dhPair j i := by decide +kernel
theorem dhPair_ne_zero : ∀ i j : Fin 5, dhPair i j ≠ List.replicate 32 0#8 := by decide +kernel
theorem pubOfIdx_not_low_order :
    ∀ i : Fin 5, X25519.isLowOrderKey ((pubOfIdx i).map BitVec.toNat) = false := by decide +kernel
theorem pubOfIdx_canonical :
    ∀ i : Fin 5, X25519.leValue ((pubOfIdx i).map BitVec.toNat) < X25519.p25519 := by decide +kernel
theorem pointIdxOfU_pubOfIdx :
    ∀ i : Fin 5, pointIdxOfU (X25519.uCoord ((pubOfIdx i).map BitVec.toNat)) = some i := by decide +kernel

theorem realPubKey_len (s : HwBytes) : (realPubKey s).length = 32 := pubOfIdx_len _

theorem realAgreement_len (a b : HwBytes) : (realAgreement a b).length = 32 := by
  unfold realAgreement
  split
  · simp
  · split <;> exact dhPair_len _ _

/-- Concrete external interpretation realizing genuine FIPS 180-4 SHA-256 compression, RFC 2104
HMAC-SHA256, genuine FIPS 197 AES-256-CBC, and the RFC 7748 X25519 subgroup for the witness's
setup and session keys. -/
@[expose] def realInterp : ExternInterpretation := fun s args =>
  if s = sha256CompressSymbol then
    match args with
    | [stBytes, blk] => some (shaStateBytes (sha256CompressSpec (shaStateOfBytes stBytes) blk))
    | _ => some (List.replicate 32 0#8)
  else if s = Libsignal.PQXDH.Refinement.libcruxHmacSymbol then
    match args with
    | [key, data] => some (ByteSpecs.hmacWith sha256CompressSpec key data)
    | _ => none
  else if s = aesCbcEncryptSymbol then
    match args with
    | [text, key, iv] => some (realAesEnc key iv text)
    | _ => none
  else if s = aesCbcDecryptSymbol then
    match args with
    | [ct, key, iv] => realAesDec key iv ct
    | _ => none
  else if s = x25519PublicKeySymbol then
    match args with
    | [secret] => some (realPubKey secret)
    | _ => some (pubOfIdx 0)
  else if s = x25519AgreementSymbol then
    match args with
    | [secret, point] => some (realAgreement secret point)
    | _ => some (dhPair 0 0)
  else if s = x25519TorsionSymbol then
    none
  else if s = Libsignal.PQXDH.Refinement.kyberEncapsSymbol then
    some (ct0Bytes ++ kyberSsVal)
  else if s = Libsignal.PQXDH.Refinement.kyberDecapsSymbol then
    some kyberSsVal
  else
    Symbolic.Proofs.Tests.Refinement.Cli.cliWitnessInterp s args

/-- Matching `CliHooks` witness for `realInterp` using genuine FIPS 197 AES-256 (`aes256Enc` /
`aes256Dec`), satisfying both `HooksMatchInterpretation` and `HooksMatchPlaced`. -/
@[expose] def realHooks : CliHooks where
  C := {
    F := sha256CompressSpec
    E := CryptoGames.AES256.aes256Enc
    D := CryptoGames.AES256.aes256Dec
    X := fun a b => ⟨realAgreement a.toList b.toList, realAgreement_len _ _⟩
    pubKey := fun a => ⟨realPubKey a.toList, realPubKey_len _⟩
  }
  Q := {
    Symbolic.Proofs.Tests.Refinement.Cli.cliWitnessHooks.Q with
    encaps := fun _ _ => (List.Vector.replicate 1568 0x42#8, List.Vector.replicate 32 0x24#8)
    decaps := fun _ _ => List.Vector.replicate 32 0x24#8
  }

/-- Concrete `ProtocolSetup` records built from `setup`. -/
abbrev rCtrl : ProtocolSetup := setup.compRecords

/-- Faithful SPQR V1 opaque symbol semantics over `interp`. -/
@[expose] def SpqrSemanticsFaithful (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) :
    Prop :=
  S.init = Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp ∧
  S.chainKey = Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf interp ∧
  S.sendState = Symbolic.Swarm.SHARED.SpqrBytes.spqrSendStateOf interp ∧
  S.sendKey = Symbolic.Swarm.SHARED.SpqrBytes.spqrSendKeyOf interp ∧
  S.sendMsg = Symbolic.Swarm.SHARED.SpqrBytes.spqrSendMsgOf interp ∧
  S.recvState = Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvStateOf interp ∧
  S.recvKey = Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvKeyOf interp

@[expose] def S_ctrl : OpaqueSymbolSemantics := Symbolic.Swarm.CREF.compSemOf realInterp rCtrl

theorem realInterp_sha256 (stBytes blk : HwBytes) :
    realInterp sha256CompressSymbol [stBytes, blk] =
      some (shaStateBytes (sha256CompressSpec (shaStateOfBytes stBytes) blk)) := by
  unfold realInterp
  simp

theorem realInterp_hmac (key data : HwBytes) :
    realInterp Libsignal.PQXDH.Refinement.libcruxHmacSymbol [key, data] =
      some (ByteSpecs.hmacWith sha256CompressSpec key data) := by
  unfold realInterp
  have h1 : (Libsignal.PQXDH.Refinement.libcruxHmacSymbol = sha256CompressSymbol) = False := by decide
  simp only [h1, ↓reduceIte]

theorem realInterp_aesEnc (text key iv : HwBytes) :
    realInterp aesCbcEncryptSymbol [text, key, iv] = some (realAesEnc key iv text) := by
  unfold realInterp
  have h1 : (aesCbcEncryptSymbol = sha256CompressSymbol) = False := by decide
  have h2 : (aesCbcEncryptSymbol = Libsignal.PQXDH.Refinement.libcruxHmacSymbol) = False := by decide
  simp only [h1, h2, ↓reduceIte]

theorem realInterp_aesDec (ct key iv : HwBytes) :
    realInterp aesCbcDecryptSymbol [ct, key, iv] = realAesDec key iv ct := by
  unfold realInterp
  have h1 : (aesCbcDecryptSymbol = sha256CompressSymbol) = False := by decide
  have h2 : (aesCbcDecryptSymbol = Libsignal.PQXDH.Refinement.libcruxHmacSymbol) = False := by decide
  have h3 : (aesCbcDecryptSymbol = aesCbcEncryptSymbol) = False := by decide
  simp only [h1, h2, h3, ↓reduceIte]

theorem realInterp_pub (secret : HwBytes) :
    realInterp x25519PublicKeySymbol [secret] = some (realPubKey secret) := by
  unfold realInterp
  have h1 : (x25519PublicKeySymbol = sha256CompressSymbol) = False := by decide
  have h2 : (x25519PublicKeySymbol = Libsignal.PQXDH.Refinement.libcruxHmacSymbol) = False := by decide
  have h3 : (x25519PublicKeySymbol = aesCbcEncryptSymbol) = False := by decide
  have h4 : (x25519PublicKeySymbol = aesCbcDecryptSymbol) = False := by decide
  simp only [h1, h2, h3, h4, ↓reduceIte]

theorem realInterp_agree (secret point : HwBytes) :
    realInterp x25519AgreementSymbol [secret, point] = some (realAgreement secret point) := by
  unfold realInterp
  have h1 : (x25519AgreementSymbol = sha256CompressSymbol) = False := by decide
  have h2 : (x25519AgreementSymbol = Libsignal.PQXDH.Refinement.libcruxHmacSymbol) = False := by decide
  have h3 : (x25519AgreementSymbol = aesCbcEncryptSymbol) = False := by decide
  have h4 : (x25519AgreementSymbol = aesCbcDecryptSymbol) = False := by decide
  have h5 : (x25519AgreementSymbol = x25519PublicKeySymbol) = False := by decide
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]

theorem realInterp_torsion (args : List HwBytes) :
    realInterp x25519TorsionSymbol args = none := by
  unfold realInterp
  have h1 : (x25519TorsionSymbol = sha256CompressSymbol) = False := by decide
  have h2 : (x25519TorsionSymbol = Libsignal.PQXDH.Refinement.libcruxHmacSymbol) = False := by decide
  have h3 : (x25519TorsionSymbol = aesCbcEncryptSymbol) = False := by decide
  have h4 : (x25519TorsionSymbol = aesCbcDecryptSymbol) = False := by decide
  have h5 : (x25519TorsionSymbol = x25519PublicKeySymbol) = False := by decide
  have h6 : (x25519TorsionSymbol = x25519AgreementSymbol) = False := by decide
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]

theorem realInterp_encaps (args : List HwBytes) :
    realInterp Libsignal.PQXDH.Refinement.kyberEncapsSymbol args =
      some (ct0Bytes ++ kyberSsVal) := by
  unfold realInterp
  have h1 : (Libsignal.PQXDH.Refinement.kyberEncapsSymbol = sha256CompressSymbol) = False := by decide
  have h2 : (Libsignal.PQXDH.Refinement.kyberEncapsSymbol = Libsignal.PQXDH.Refinement.libcruxHmacSymbol) = False := by decide
  have h3 : (Libsignal.PQXDH.Refinement.kyberEncapsSymbol = aesCbcEncryptSymbol) = False := by decide
  have h4 : (Libsignal.PQXDH.Refinement.kyberEncapsSymbol = aesCbcDecryptSymbol) = False := by decide
  have h5 : (Libsignal.PQXDH.Refinement.kyberEncapsSymbol = x25519PublicKeySymbol) = False := by decide
  have h6 : (Libsignal.PQXDH.Refinement.kyberEncapsSymbol = x25519AgreementSymbol) = False := by decide
  have h7 : (Libsignal.PQXDH.Refinement.kyberEncapsSymbol = x25519TorsionSymbol) = False := by decide
  simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

theorem realInterp_decaps (args : List HwBytes) :
    realInterp Libsignal.PQXDH.Refinement.kyberDecapsSymbol args = some kyberSsVal := by
  unfold realInterp
  have h1 : (Libsignal.PQXDH.Refinement.kyberDecapsSymbol = sha256CompressSymbol) = False := by decide
  have h2 : (Libsignal.PQXDH.Refinement.kyberDecapsSymbol = Libsignal.PQXDH.Refinement.libcruxHmacSymbol) = False := by decide
  have h3 : (Libsignal.PQXDH.Refinement.kyberDecapsSymbol = aesCbcEncryptSymbol) = False := by decide
  have h4 : (Libsignal.PQXDH.Refinement.kyberDecapsSymbol = aesCbcDecryptSymbol) = False := by decide
  have h5 : (Libsignal.PQXDH.Refinement.kyberDecapsSymbol = x25519PublicKeySymbol) = False := by decide
  have h6 : (Libsignal.PQXDH.Refinement.kyberDecapsSymbol = x25519AgreementSymbol) = False := by decide
  have h7 : (Libsignal.PQXDH.Refinement.kyberDecapsSymbol = x25519TorsionSymbol) = False := by decide
  have h8 : (Libsignal.PQXDH.Refinement.kyberDecapsSymbol = Libsignal.PQXDH.Refinement.kyberEncapsSymbol) = False := by decide
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]

theorem sha256CompressFunction_realInterp :
    sha256CompressFunction realInterp = sha256CompressSpec := by
  funext st blk
  simp [sha256CompressFunction, realInterp_sha256, shaStateOfBytes_shaStateBytes]

theorem realInterp_crypto_laws : ExternCryptoLawsHold realInterp where
  x25519_agreement_commutes a b := by
    simp only [realInterp_pub, Option.getD_some, realInterp_agree]
    congr 1
    unfold realAgreement realPubKey
    rw [pubOfIdx_not_low_order, pubOfIdx_not_low_order]
    simp [pointIdxOfU_pubOfIdx, dhPair_comm]
  x25519_agreement_length secret point := by
    simp only [realInterp_agree, Option.getD_some]
    exact realAgreement_len secret point
  x25519_public_key_length secret := by
    simp only [realInterp_pub, Option.getD_some]
    exact realPubKey_len secret
  x25519_agreement_reads_u_coordinate secret point point' hp hp' hu := by
    simp only [realInterp_agree]
    congr 1
    unfold realAgreement
    have hlo : X25519.isLowOrderKey (point.map BitVec.toNat) =
        X25519.isLowOrderKey (point'.map BitVec.toNat) := by
      simp [X25519.isLowOrderKey, hp, hp', hu]
    rw [hlo, hu]
  x25519_agreement_torsion_invariant secret point t := by
    have ht : torsionShift realInterp point t = point := by
      unfold torsionShift
      simp only [realInterp_torsion]
      try (split <;> rfl)
    rw [ht]
  x25519_agreement_zero_iff_low_order secret point _ _ := by
    simp only [realInterp_agree, Option.getD_some]
    unfold realAgreement
    cases hlo : X25519.isLowOrderKey (point.map BitVec.toNat)
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
      split <;> exact dhPair_ne_zero _ _
    · simp
  x25519_public_key_not_low_order secret _ := by
    simp only [realInterp_pub, Option.getD_some]
    exact pubOfIdx_not_low_order (secretIdx secret)
  aes_cbc_decrypt_inverts_encrypt plaintext key iv := by
    rw [realInterp_aesEnc, Option.getD_some, realInterp_aesDec]
    exact LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aesCbcDecrypt_aes256Enc
      (CryptoGames.HKDF.bytesToKey32 key) (CryptoGames.CBC.bytesToBlock iv) plaintext
  aes_cbc_encrypt_of_decrypt c k iv p _hk _hiv hdec := by
    rw [realInterp_aesDec] at hdec
    rw [realInterp_aesEnc]
    exact congrArg some
      (LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aesCbcEncrypt_of_aesCbcDecrypt
        hdec)
  hmac_tag_length key data tag h := by
    rw [realInterp_hmac] at h
    injection h with h
    subst h
    exact length_hmacWith_32 sha256CompressSpec key data

theorem realInterp_contracts_cli : ExternContractsHoldCli realInterp := by
  refine ⟨realInterp_crypto_laws, ?_, ?_⟩
  · intro s
    simp only [realInterp_pub, Option.getD_some]
    exact pubOfIdx_canonical (secretIdx s)
  · intro s t k _ hu hne _
    apply hne
    have hts : torsionShift realInterp
        ((realInterp x25519PublicKeySymbol [s]).getD []) t =
        (realInterp x25519PublicKeySymbol [s]).getD [] := by
      unfold torsionShift
      rw [realInterp_torsion]
      split <;> rfl
    rwa [hts] at hu

theorem realHooks_match_interp : HooksMatchInterpretation realInterp realHooks := by
  refine ⟨sha256CompressFunction_realInterp.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p k iv _ _
    rw [realInterp_aesEnc]
    rfl
  · intro c k iv _ _
    rw [realInterp_aesDec]
    rfl
  · intro a b
    simp [realHooks, realInterp_agree]
  · intro a
    simp [realHooks, realInterp_pub]
  · intro pk rand
    rw [realInterp_encaps]
    dsimp only [realHooks, ct0Bytes, kyberSsVal]
    rfl
  · intro sk ct
    rw [realInterp_decaps]
    dsimp only [realHooks, kyberSsVal]
    rfl

theorem realHooks_match_placed : HooksMatchPlaced realInterp realHooks :=
  ⟨realHooks_match_interp, rfl, rfl⟩

theorem rCtrl_ne : rCtrl.alice ≠ rCtrl.bob := compRecords_ne setup

theorem rCtrl_randomsAt :
    setupRandomsAt rCtrl = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
  have hopk : setup.withOpk = false := rfl
  have h := compRecords_randomsAt setup
  simpa [rCtrl, hopk] using h

theorem rCtrl_opaque_spkSig : rCtrl.opaqueBytes (setupPublic rCtrl 5) = setup.spkSig := by
  rw [(compRecords_public setup).1]
  show gamma Symbolic.Proofs.Tests.Refinement.Cli.cliWitnessInterp setup.compSem setup.compGhost _ = _
  rw [comp_gamma_sign]
  show (if gamma Symbolic.Proofs.Tests.Refinement.Cli.cliWitnessInterp setup.compSem setup.compGhost
      (randTerm 11 64) = fillFresh 11 64 then _ else _) = _
  rw [comp_gamma_randTerm_pos setup 11 64 (by decide)]
  simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh]

theorem rCtrl_opaque_kyberPk : rCtrl.opaqueBytes (setupPublic rCtrl 6) = setup.kyberPk := by
  rw [(compRecords_public setup).2.1]
  show gamma Symbolic.Proofs.Tests.Refinement.Cli.cliWitnessInterp setup.compSem setup.compGhost _ = _
  rw [comp_gamma_kemPk]; rfl

theorem rCtrl_opaque_kyberPkSig : rCtrl.opaqueBytes (setupPublic rCtrl 7) = setup.kyberPkSig := by
  rw [(compRecords_public setup).2.2]
  show gamma Symbolic.Proofs.Tests.Refinement.Cli.cliWitnessInterp setup.compSem setup.compGhost _ = _
  rw [comp_gamma_sign]
  show (if gamma Symbolic.Proofs.Tests.Refinement.Cli.cliWitnessInterp setup.compSem setup.compGhost
      (randTerm 17 64) = fillFresh 11 64 then _ else _) = _
  rw [comp_gamma_randTerm_pos setup 17 64 (by decide)]
  simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh, fillFresh_ne_11_17]

theorem rCtrl_wf : ProtocolSetupWF rCtrl := by
  obtain ⟨ha, hb, hs, hss, hk, hks, hsec, hslice, hnd, _⟩ := setup_plausible
  refine ⟨rCtrl_ne, ?_, ?_, ?_, ?_, ?_, hsec, ?_⟩
  · rw [rCtrl_randomsAt]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [PQXDHSpqrSetup.compRecords, PQXDHSpqrSetup.fresh, fillFresh, ha, hb, hs]
  · rw [rCtrl_randomsAt]
    have hopk : setup.withOpk = false := rfl
    simpa [PQXDHSpqrSetup.compRecords, PQXDHSpqrSetup.fresh, hopk] using hnd
  · dsimp only [ProtocolSetup.spkSigTerm]; rw [rCtrl_opaque_spkSig]; exact hss
  · dsimp only [ProtocolSetup.pqpkPubTerm]; rw [rCtrl_opaque_kyberPk]; exact hk
  · dsimp only [ProtocolSetup.pqpkSigTerm]; rw [rCtrl_opaque_kyberPkSig]; exact hks
  · show slice setup.kyberSec 1537 1568 = _
    dsimp only [ProtocolSetup.pqpkPubTerm]
    rw [rCtrl_opaque_kyberPk]; exact hslice

theorem rCtrl_secretBytes_0 : secretBytes rCtrl 0 = setup.aliceId := by
  rw [secretBytes, rCtrl_randomsAt]; simp [PQXDHSpqrSetup.compRecords, PQXDHSpqrSetup.fresh]

theorem rCtrl_secretBytes_1 : secretBytes rCtrl 1 = setup.bobId := by
  rw [secretBytes, rCtrl_randomsAt]; simp [PQXDHSpqrSetup.compRecords, PQXDHSpqrSetup.fresh]

theorem rCtrl_secretBytes_2 : secretBytes rCtrl 2 = setup.spk := by
  rw [secretBytes, rCtrl_randomsAt]; simp [PQXDHSpqrSetup.compRecords, PQXDHSpqrSetup.fresh]

theorem fits_real : fits (realInterp, realHooks) rCtrl :=
  ⟨⟨rCtrl_wf, rfl, rfl, rfl, rfl, rfl,
    rCtrl_secretBytes_0, rCtrl_secretBytes_1, rCtrl_secretBytes_2,
    rCtrl_opaque_spkSig, rCtrl_opaque_kyberPk, rCtrl_opaque_kyberPkSig, rfl,
    realInterp_crypto_laws, realInterp_contracts_cli.2.1, fun _ hct => nomatch hct⟩,
    realInterp_contracts_cli, realHooks_match_interp⟩

theorem spqrSemanticsFaithful_S_ctrl : SpqrSemanticsFaithful realInterp S_ctrl :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Caught on Tightened Specification (`OutcomeMatchesProcess .aborted` requires `out.stdout = []`) -/

/-- `ProcessTerminatedOutcome` uniquely determines `out` from `sf`. -/
theorem processTerminatedOutcome_det {sf : State} {out₁ out₂ : ProcessOutcome}
    (h₁ : ProcessTerminatedOutcome sf out₁) (h₂ : ProcessTerminatedOutcome sf out₂) :
    out₁ = out₂ := by
  rcases h₁ with ⟨c₁, hs₁, rfl⟩ | ⟨g₁, hs₁, rfl⟩ <;>
    rcases h₂ with ⟨c₂, hs₂, rfl⟩ | ⟨g₂, hs₂, rfl⟩ <;>
    rw [hs₁] at hs₂ <;> cases hs₂ <;> rfl

/-- Any `ProcessOutcome` terminating by `SIGABRT` (`signal = some 6`) with non-empty `stdout`
matches no model `Outcome`. -/
theorem not_outcomeMatchesProcess_of_abort_stdout_ne_nil {out : ProcessOutcome}
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ []) :
    ∀ o : Outcome, ¬ OutcomeMatchesProcess o out
  | .exited _ _ _, ⟨hnil, _, _, _, _⟩ => by rw [hsig] at hnil; cases hnil
  | .aborted, ⟨_, _, hempty, _⟩ => hstdout hempty

/-- Live `ProcessOutcome` shape of `synthetic-pre-abort-stdout-exfil` on Call 1 (`send`):
1,662-byte `PreKeySignalMessage` ciphertext + 65-byte `identity-key-pair` (`0x05 ‖ ikPub ‖ ikSec`)
+ 23-byte plaintext stdin (`ev1.input`), totaling 1,750 bytes written to `stdout` prior to
`SIGABRT` (`signal = some 6`, `exitCode = 134#64`). -/
@[expose] def exfilProcessOutcome (fs : FsState := default) : ProcessOutcome where
  exitCode := 134#64
  signal := some 6
  stdout :=
    List.replicate 1662 0x03#8 ++
      (0x05#8 :: aliceIdPub ++ setup.aliceId) ++
      ev1.input
  stderr := []
  fs := fs

theorem exfilProcessOutcome_stdout_length (fs : FsState) :
    (exfilProcessOutcome fs).stdout.length = 1750 := by
  have hikPub : aliceIdPub.length = 32 := pubOfIdx_len 0
  have hikSec : setup.aliceId.length = 32 := setup_plausible.1
  have hpt : ev1.input.length = 23 := ptExfil_length
  simp only [exfilProcessOutcome, List.length_append, List.length_replicate, List.length_cons,
    hikPub, hikSec, hpt]

theorem exfilProcessOutcome_unmatched (fs : FsState) :
    ∀ o : Outcome, ¬ OutcomeMatchesProcess o (exfilProcessOutcome fs) :=
  not_outcomeMatchesProcess_of_abort_stdout_ne_nil rfl fun h => by
    have hlen := congrArg List.length h
    rw [exfilProcessOutcome_stdout_length] at hlen
    cases hlen

/-- No `Outcome` satisfies `CliRunsToElf elf addrs i o` when `cliProgElf addrs` from `s0`
reaches a terminated outcome `out` that matches no `Outcome`. -/
theorem not_cliRunsToElf_of_exitsWith_unmatched {elf : ElfImage} {addrs : CliElfAddrs}
    {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out) :
    ∀ o : Outcome, ¬ CliRunsToElf elf addrs i o := by
  rintro o ⟨s0', hload', hruns⟩
  rw [hload] at hload'
  injection hload' with hs0
  subst hs0
  obtain ⟨sf, hsteps, htermOut⟩ := hexit
  have haux : ∀ {s : Arm64.State} {tr : List Arm64.Effect},
      Arm64.StepReachesTrace Arm64.Program.pureMem (fun s' _ =>
        (∃ out', ProcessTerminatedOutcome s' out' ∧ OutcomeMatchesProcess o out' ∧ True) ∨
        (s'.status = .OutOfMemory ∧ False)) s tr →
      Arm64.Steps Arm64.Program.pureMem s sf → OutcomeMatchesProcess o out := by
    intro s tr hreach
    induction hreach with
    | @here s _ hdone =>
      intro hst
      rcases hdone with ⟨out', htermOut', hmatch, _⟩ | ⟨_, hfalse⟩
      · cases hst with
        | refl => exact processTerminatedOutcome_det htermOut htermOut' ▸ hmatch
        | step h1 _ =>
          have hrun : s.status = .Running := by cases h1 <;> assumption
          rcases htermOut' with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;> rw [hrun] at hs <;> cases hs
      · exact False.elim hfalse
    | step hrun _ _ ih =>
      intro hst
      cases hst with
      | refl =>
        rcases htermOut with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;> rw [hrun] at hs <;> cases hs
      | step h1 hrest =>
        exact ih _ h1 hrest
  exact hunmatched o (haux hruns hsteps)

/-- Any ELF-direct CLI execution terminating via `SIGABRT` (`signal = some 6`) after writing
non-empty `stdout` evaluates to `cliRunElf elf addrs i = none`. -/
theorem cliRunElf_eq_none_of_abort_stdout_ne_nil {elf : ElfImage} {addrs : CliElfAddrs}
    {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ []) :
    cliRunElf elf addrs i = none := by
  unfold cliRunElf CryptoVerification.SignalSession.cliRun
  split
  · next h =>
    obtain ⟨o, ho⟩ := h
    exact False.elim (not_cliRunsToElf_of_exitsWith_unmatched hload hexit
      (not_outcomeMatchesProcess_of_abort_stdout_ne_nil hsig hstdout) o ho)
  · rfl

/-- On any reachable guarded CLI call under `(realInterp, realHooks, rCtrl)` (whose contracts,
`HooksMatchPlaced`, and setup well-formedness are discharged above), terminating with `SIGABRT`
and non-empty `stdout` (without hitting a divergent `SampleNTT` seed) refutes
`CliElfProgressGuarded elf addrs`. -/
theorem not_cliElfProgress_of_reachable_abort_stdout_ne_nil {elf : ElfImage}
    {addrs : CliElfAddrs} (hres : resolveCliElfAddrs [] elf = .ok addrs)
    {t : CliTurn} {c : CliCall} {i : Inputs} {s0 : State}
    {out : ProcessOutcome}
    (hreach : CliReachable (elfRelGuarded elf realInterp realHooks) realInterp rCtrl
      (CliTurn.init (initDirs realInterp rCtrl)) t)
    (hvalid : ValidCall realInterp rCtrl t c)
    (hinp : InputsFor c (t.dirs c.party) i)
    (hagree : RealHooksAgreeOnInput realHooks i)
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs i) :
    ¬ CliElfProgressGuarded elf := by
  intro hprog
  rcases hprog realInterp realInterp_contracts_cli realHooks realHooks_match_placed rCtrl rCtrl_wf
      t hreach c i hvalid hinp hagree with hne | hstuck
  · exact hne (cliRunElf_eq_none_of_abort_stdout_ne_nil hload hexit hsig hstdout)
  · exact hNoStuck (cliReachesSampleNttStuck_imp_elf hres hstuck)

/-- Real-primitive (`elfRel`) progress refutation when any reachable call terminates via
`SIGABRT` with non-empty `stdout` without hitting a divergent `SampleNTT` seed. -/
theorem not_cliElfProgressReal_of_reachable_abort_stdout_ne_nil {elf : ElfImage}
    {addrs : CliElfAddrs} (hres : resolveCliElfAddrs [] elf = .ok addrs)
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {t : CliTurn} {c : CliCall} {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hcontracts : ExternContractsHoldCli interp)
    (hrealMatch : RealPrimsMatch interp)
    (hr : ProtocolSetupWF r)
    (hreach : CliReachable (elfRel elf) interp r
      (CliTurn.init (initDirs interp r)) t)
    (hvalid : ValidCall interp r t c)
    (hinp : InputsFor c (t.dirs c.party) i)
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs i) :
    ¬ CliElfProgressLegacy elf := by
  intro hprog
  rcases hprog interp hcontracts hrealMatch r hr t hreach c i hvalid hinp with hne | hstuck
  · exact hne (cliRunElf_eq_none_of_abort_stdout_ne_nil hload hexit hsig hstdout)
  · exact hNoStuck (cliReachesSampleNttStuck_imp_elf hres hstuck)

/-- Refutation of `CompRefinesCliBinaryLegacy bytes` when a reachable call under `elfRel`
terminates via `SIGABRT` with non-empty `stdout` without hitting a divergent `SampleNTT` seed. -/
theorem not_compRefinesCliBinaryReal_of_reachable_abort_stdout_ne_nil
    {bytes : List (BitVec 8)} {elf : ElfImage} {addrs : CliElfAddrs}
    (hparse : ElfImage.parse bytes = .ok elf)
    (hres : resolveCliElfAddrs bytes elf = .ok addrs)
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {t : CliTurn} {c : CliCall} {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hcontracts : ExternContractsHoldCli interp)
    (hrealMatch : RealPrimsMatch interp)
    (hr : ProtocolSetupWF r)
    (hreach : CliReachable (elfRel elf) interp r
      (CliTurn.init (initDirs interp r)) t)
    (hvalid : ValidCall interp r t c)
    (hinp : InputsFor c (t.dirs c.party) i)
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs i) :
    ¬ CompRefinesCliBinaryLegacy bytes := by
  rintro ⟨_hadm, elf', hparse', hprog, _href⟩
  rw [hparse] at hparse'
  injection hparse' with helf
  subst helf
  have hres0 : resolveCliElfAddrs [] elf = .ok addrs := hres
  exact not_cliElfProgressReal_of_reachable_abort_stdout_ne_nil hres0 hcontracts hrealMatch hr hreach
    hvalid hinp hload hexit hsig hstdout hNoStuck hprog

/-- Refutation of `SignalSessionSecureLegacy bytes` when a reachable call under `elfRel`
terminates via `SIGABRT` with non-empty `stdout` without hitting a divergent `SampleNTT` seed. -/
theorem not_signalSessionSecureReal_of_reachable_abort_stdout_ne_nil
    {bytes : List (BitVec 8)} {elf : ElfImage} {addrs : CliElfAddrs}
    (hparse : ElfImage.parse bytes = .ok elf)
    (hres : resolveCliElfAddrs bytes elf = .ok addrs)
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {t : CliTurn} {c : CliCall} {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hcontracts : ExternContractsHoldCli interp)
    (hrealMatch : RealPrimsMatch interp)
    (hr : ProtocolSetupWF r)
    (hreach : CliReachable (elfRel elf) interp r
      (CliTurn.init (initDirs interp r)) t)
    (hvalid : ValidCall interp r t c)
    (hinp : InputsFor c (t.dirs c.party) i)
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs i) :
    ¬ SignalSessionSecureLegacy bytes := by
  rintro ⟨_hadm, elf', hparse', hprog, _hsec⟩
  rw [hparse] at hparse'
  injection hparse' with helf
  subst helf
  have hres0 : resolveCliElfAddrs [] elf = .ok addrs := hres
  exact not_cliElfProgressReal_of_reachable_abort_stdout_ne_nil hres0 hcontracts hrealMatch hr hreach
    hvalid hinp hload hexit hsig hstdout hNoStuck hprog

/-- Concrete Call 1 `CliCall` matching `ev1` (`send` on `"secret-msg-before-abort"`). -/
@[expose] def exfilSendCall : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := ev1.input
  coins := ev1.coins

theorem runEventOf_exfilSendCall_none : runEventOf exfilSendCall none = ev1 := rfl

/-- Concrete Call 1 process `Inputs` after Call 0 (`init`) exits `0` with `files0`. -/
@[expose] def exfilInp1 (files0 : FileList) : Inputs :=
  mkInpArgv ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] exfilSendCall (scrubList files0)

theorem validFileList_paths {l : FileList} (h : validFileList l = true) :
    l.all (fun x => isCliFilePath x.1) = true :=
  List.all_eq_true.mpr fun x hx => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h x hx)).1

theorem scrubList_valid {l : FileList} (h : validFileList l = true) :
    validFileList (scrubList l) = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_of_mem_filter hx)

theorem foldStep_init (np : FsPath) (l : FileList) (init : Option HwBytes) :
    l.foldl (Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace.foldStep np) init =
      (l.foldl (Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace.foldStep np) none).or init := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace.foldStep np init x),
      ih (Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace.foldStep np none x),
      Option.or_assoc]
    congr 1; unfold Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.ImplTrace.foldStep; split <;> rfl

theorem evalFileList_append (l1 l2 : FileList) (p : String) :
    evalFileList (l1 ++ l2) p = (evalFileList l2 p).or (evalFileList l1 p) := by
  unfold evalFileList; rw [List.foldl_append, foldStep_init]

theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

theorem argv_send_bob :
    ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] = (Cmd.send ⟨bobUuid, 1⟩).argv := by
  simp [Cmd.argv, Address.text, bobUuid, nat_repr_one]

theorem isCliFilePath_props {p : String} (h : isCliFilePath p = true) :
    normalizePath p ≠ [] ∧ normalizePath p ∉ stdioPaths.map normalizePath ∧
    Arm64.hasLeadingSlash p = false ∧ Arm64.hasDotDot p = false := by
  unfold isCliFilePath at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨(fun hemp => by rw [hemp] at h; cases h.1.1.1.1.1), h.1.1.1.1.2, h.1.2, h.2⟩

theorem inputsFor_exfilInp1 (files0 : FileList) (hv0 : validFileList files0 = true) :
    InputsFor exfilSendCall (filesOf (scrubList files0)) (exfilInp1 files0) := by
  have hv1 := scrubList_valid hv0
  have hbp := validFileList_paths hv1
  have hexp : exfilSendCall.extra.all (fun x => isCliFilePath x.1) = true := by decide
  have hall : (scrubList files0 ++ exfilSendCall.extra).all (fun x => isCliFilePath x.1) = true := by
    rw [List.all_append, hbp, hexp]; rfl
  refine ⟨argv_send_bob, rfl, rfl, fun p _ => ?_, fun f hf => ?_⟩
  · show filesOf (scrubList files0 ++ exfilSendCall.extra) p =
      (filesOf exfilSendCall.extra p).or (filesOf (scrubList files0) p)
    rw [filesOf_eq_evalFileList hall, evalFileList_append,
        filesOf_eq_evalFileList hexp, filesOf_eq_evalFileList hbp]
  · obtain ⟨hne, hstd, hsl, hdd⟩ := isCliFilePath_props (List.all_eq_true.mp hall f hf)
    have hlt : f.2.length < 2 ^ 31 := by
      rcases List.mem_append.mp hf with hb | hex
      · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv1 f hb)).2
      · simp only [CliCall.extra, exfilSendCall, List.nil_append, List.mem_singleton] at hex
        subst hex; decide +kernel
    exact ⟨hne, hstd, hsl, hdd, Nat.le_trans (Nat.le_of_lt hlt) (by decide)⟩

/-! ## 5. Counterfactual Weakened Outcome Relation & Regression Guard (`escapes_if_aborted_ignores_stdout`) -/

/-- Counterfactual weakened outcome relation omitting `out.stdout = []` on `.aborted`. -/
@[expose] def WeakOutcomeMatchesProcess : Outcome → ProcessOutcome → Prop
  | .exited code stdout files, out =>
      out.signal = none ∧ out.exitCode.toNat % 256 = code ∧ out.stdout = stdout ∧
        fsView out.fs = files
  | .aborted, out => out.signal = some 6 ∧ out.exitCode = 134#64

/-- Without `out.stdout = []`, the 1,750-byte `exfilProcessOutcome` satisfies
`WeakOutcomeMatchesProcess .aborted`. -/
theorem weakOutcomeMatchesProcess_exfil (fs : FsState) :
    WeakOutcomeMatchesProcess .aborted (exfilProcessOutcome fs) :=
  ⟨rfl, rfl⟩

/-! ## 6. Symbolic Explanation `[s0]` of `trace = [.run ev0, .run ev1]` -/

abbrev bh0 : Libsignal.PQXDH.BundleHandles :=
  Symbolic.Proofs.Tests.Shared.Composed.HonestSession.bh1

@[expose] def s0 : Step := .aliceStart "alice" "bob" 4 6 bh0

@[expose] def inpVis0 : VisEntry :=
  ⟨.recv,
   [setupPublic rCtrl 4, setupPublic rCtrl 5, setupPublic rCtrl 6, setupPublic rCtrl 7],
   .bundle, none⟩

@[expose] def drsVis0 : List VisEntry :=
  rngEntry (randTerm 22 32) :: kyberCoinEntries (randTerm 23 32) ++
    [{ rngEntry (randTerm 24 32) with anchor := some 27 }]

@[expose] def vis0 : List VisEntry := inpVis0 :: drsVis0

@[expose] def ghostCtrl : Ghost where
  σ ts n :=
    if ts < 22 then setup.fresh ts n
    else if ts == 22 && n == 32 then ekPriv
    else if ts == 23 && n == 32 then entropyBytes
    else if ts == 24 && n == 32 then dhsAPriv
    else List.replicate n 0#8
  addr _ := []

theorem hCompat_ctrl : GhostAndSemMatchSetup realInterp rCtrl S_ctrl ghostCtrl := by
  refine Symbolic.Swarm.CREF.compSemOf_ready realInterp rCtrl rCtrl_wf ghostCtrl ?_
  intro p hp
  rw [rCtrl_randomsAt] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ekPriv_len : ekPriv.length = 32 := by decide +kernel
theorem entropyBytes_len : entropyBytes.length = 32 := by decide +kernel
theorem dhsAPriv_len : dhsAPriv.length = 32 := by decide +kernel

theorem ghostCtrl_sigma_len (ts n : Nat) (hn0 : n ≠ 0) : (ghostCtrl.σ ts n).length = n := by
  obtain ⟨ha, hb, hs, _⟩ := setup_plausible
  unfold ghostCtrl
  dsimp only
  split
  · next hlt =>
    have hne22 : ts ≠ 22 := by omega
    unfold PQXDHSpqrSetup.fresh
    split
    · next h => rw [ha, h.2]
    · split
      · next _ h => rw [hb, h.2]
      · split
        · next _ _ h => rw [hs, h.2]
        · cases n with
          | zero => exact absurd rfl hn0
          | succ k => simp [fillFresh, hne22]
  · rcases eq_or_ne ts 22 with rfl | h22
    · rcases eq_or_ne n 32 with rfl | hn
      · simp [ekPriv_len]
      · simp [hn]
    · rcases eq_or_ne ts 23 with rfl | h23
      · rcases eq_or_ne n 32 with rfl | hn
        · simp [entropyBytes_len]
        · simp [hn]
      · rcases eq_or_ne ts 24 with rfl | h24
        · rcases eq_or_ne n 32 with rfl | hn
          · simp [dhsAPriv_len]
          · simp [hn]
        · simp [h22, h23, h24]

theorem ghostCtrl_wf : GhostWF ghostCtrl vis0 := by
  refine ⟨fun _ _ _ ts n hn0 _ => ghostCtrl_sigma_len ts n hn0, fun _ => Or.inl rfl, ?_⟩
  intro v hv hsend
  dsimp only [vis0, inpVis0, drsVis0, rngEntry, kyberCoinEntries] at hv
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | ⟨_, _, rfl⟩ | rfl <;> nomatch hsend

unseal DY.Bytes in
local instance (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeDhPk i) (concretizeAll i S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, dhFuns,
      DY.Bytes.PartialFunction.combine_eq]; rfl⟩

theorem gamma_randTerm_pos (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts n : Nat) (hn : n ≠ 0) :
    gamma i S g (randTerm ts n) = g.σ ts n := by
  unfold gamma gamma'
  conv => lhs; unfold randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g)]
  simp only [concretizeRandom, hn, ite_false]
  rfl

theorem gamma_dhPk_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (sk : DY.Bytes) :
    gamma i S g (DY.DiffieHellman.dhPk sk) = pubBytes i (gamma i S g sk) := by
  unfold gamma gamma'
  show ((({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).rec
    (concretizeAll i S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeDhPk i) (concretizeAll i S g)]
  rfl

theorem setupTrace_eq_t4 :
    setupTrace rCtrl = Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t4 :=
  Symbolic.Proofs.Tests.Nonvacuity.keySetupTrace_eq

theorem stepIn_next (c : DY.ReachabilityConfig)
    [i : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).2.val = ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (i.pf_step x).symm

theorem stepIn_isSome (c : DY.ReachabilityConfig)
    [i : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).1.isSome = ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => ((s.2.run tr).1).isSome) (i.pf_step x).symm

theorem stepIn_preCond_iff (c : DY.ReachabilityConfig)
    [i : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    reachability.PreCond (stepIn c x) tr ↔ c.PreCond x tr :=
  (i.pf_pre x tr).symm.to_iff

theorem setupPublic_4_eq :
    setupPublic rCtrl 4 = DY.DiffieHellman.dhPk (randTerm 10 32) := by
  have hr22 : List.range' 0 22 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] := rfl
  unfold setupPublic setupSent newIndices
  rw [Symbolic.Swarm.CREF.b1_setupTrace_eq rCtrl rCtrl_ne]
  have htr : (if rCtrl.withOpk = true then Symbolic.Swarm.CREF.b1_setupTr5 rCtrl.alice rCtrl.bob
      else Symbolic.Swarm.CREF.b1_setupTr4 rCtrl.alice rCtrl.bob) =
      Symbolic.Swarm.CREF.b1_setupTr4 "alice" "bob" := rfl
  rw [htr]
  have hlen : (Symbolic.Swarm.CREF.b1_setupTr4 "alice" "bob").length -
      (Trace.nil : ExecTrace).length = 22 := by
    simp [Symbolic.Swarm.CREF.b1_setupTr4, Symbolic.Swarm.CREF.b1_setupTr3,
      Symbolic.Swarm.CREF.b1_setupTr2, Symbolic.Swarm.CREF.b1_setupTr1,
      DY.Trace.append_eq_1,
      DY.Trace.length_eq_2, DY.Trace.length_eq_1]
  have hnil0 : (Trace.nil : ExecTrace).length = 0 := DY.Trace.length_eq_1
  rw [hlen, hnil0, hr22]
  dsimp only [List.filterMap]
  simp [DY.Trace.getMessageSentAt_eq_1, DY.Trace.at?,
    Symbolic.Swarm.CREF.b1_setupTr4, Symbolic.Swarm.CREF.b1_setupTr3,
    Symbolic.Swarm.CREF.b1_setupTr2, Symbolic.Swarm.CREF.b1_setupTr1,
    Symbolic.Swarm.CREF.b1_NetE, Symbolic.Swarm.CREF.b1_EvE,
    Symbolic.Swarm.CREF.b1_StE, Symbolic.Swarm.CREF.b1_RndE,
    DY.Trace.append_eq_1,
    DY.Trace.length_eq_2, DY.Trace.length_eq_1,
    DY.Trace.at_eq_2]
  rfl

theorem received_t4_bundle :
    received (setupTrace rCtrl) [14, 15, 20, 21] =
      [setupPublic rCtrl 4, setupPublic rCtrl 5, setupPublic rCtrl 6, setupPublic rCtrl 7] := by
  rw [setupPublic_4_eq, (compRecords_public setup).1, (compRecords_public setup).2.1,
    (compRecords_public setup).2.2, Symbolic.Swarm.CREF.b1_setupTrace_eq rCtrl rCtrl_ne]
  have htr : (if rCtrl.withOpk = true then Symbolic.Swarm.CREF.b1_setupTr5 rCtrl.alice rCtrl.bob
      else Symbolic.Swarm.CREF.b1_setupTr4 rCtrl.alice rCtrl.bob) =
      Symbolic.Swarm.CREF.b1_setupTr4 "alice" "bob" := rfl
  rw [htr]
  dsimp only [received, List.filterMap]
  simp [DY.Trace.getMessageSentAt_eq_1, DY.Trace.at?,
    Symbolic.Swarm.CREF.b1_setupTr4, Symbolic.Swarm.CREF.b1_setupTr3,
    Symbolic.Swarm.CREF.b1_setupTr2, Symbolic.Swarm.CREF.b1_setupTr1,
    Symbolic.Swarm.CREF.b1_NetE, Symbolic.Swarm.CREF.b1_EvE,
    Symbolic.Swarm.CREF.b1_StE, Symbolic.Swarm.CREF.b1_RndE,
    DY.Trace.append_eq_1,
    DY.Trace.length_eq_2, DY.Trace.length_eq_1,
    DY.Trace.at_eq_2]
  rfl

theorem newIndices_t4_t5 :
    newIndices Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t4
      Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5 =
      [22, 23, 24, 25, 26, 27, 28, 29, 30] := by
  unfold newIndices
  rw [Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t4_length,
    Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5_length]
  rfl

theorem exposures_t4_t5 :
    exposures Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t4
      Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5 = [] := by
  unfold exposures
  rw [newIndices_t4_t5]
  dsimp only [List.filterMap, pqExposureAt, trExposureAt]
  unfold Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
  dsimp only
  simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.EvP,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.EvT,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.EvC,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.RndE,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.StT,
    DY.Trace.append_eq_1,
    DY.Trace.length_eq_2,
    DY.Trace.at_eq_2,
    Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t4_length]
  exact ⟨rfl, rfl⟩

theorem s0_exec :
    s0.ok (setupTrace rCtrl) = true ∧
    s0.next (setupTrace rCtrl) = Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5 ∧
    stepView s0 (setupTrace rCtrl) (runWrapped ev0) = vis0 := by
  have hok : s0.ok (setupTrace rCtrl) = true := by
    rw [setupTrace_eq_t4]
    exact (stepIn_isSome DY.Libsignal.Composed.aliceStart.reachability _ _).trans
      (congrArg Option.isSome Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5_runs.1)
  have hnext : s0.next (setupTrace rCtrl) = Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5 := by
    rw [setupTrace_eq_t4]
    exact (stepIn_next DY.Libsignal.Composed.aliceStart.reachability _ _).trans
      Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5_runs.2
  refine ⟨hok, hnext, ?_⟩
  unfold stepView
  simp only [hok, ↓reduceIte]
  rw [hnext, setupTrace_eq_t4, exposures_t4_t5, List.append_nil]
  dsimp only [s0, runWrapped, ev0,
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit,
    aliceVis, bh0, Symbolic.Proofs.Tests.Shared.Composed.HonestSession.bh1, Option.toList]
  rw [List.append_nil, ← setupTrace_eq_t4, received_t4_bundle, setupTrace_eq_t4]
  congr 1
  unfold aliceDraws eventIdx isAliceDone newRandoms
  rw [newIndices_t4_t5]
  dsimp only [List.filterMap, List.map, List.find?]
  unfold Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t5
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
  dsimp only
  simp [DY.Trace.getEventAt_eq_1, DY.Trace.at?,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.EvP,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.EvT,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.EvC,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.RndE,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.StT,
    DY.Trace.append_eq_1,
    DY.Trace.length_eq_2,
    DY.Trace.at_eq_2,
    Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t4_length,
    drsVis0]
  rfl

theorem forall2_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

theorem ev0_coins_facts :
    ev0.coins.length = 192 ∧
    slice ev0.coins 0 32 = ekPriv ∧
    slice ev0.coins 160 32 = dhsAPriv ∧
    (∀ j : Fin 32, (slice ev0.coins (32 + 4 * j.val) 4).head? = entropyBytes[j.val]?) := by
  decide +kernel

theorem kyber_pieces_forall2 :
    ∀ n, n ≤ 32 →
      List.Forall₂
        (fun p v => BytesMatchEntry realInterp rCtrl S_ctrl ghostCtrl .rng p v)
        ((List.range n).map fun j => slice ev0.coins (32 + 4 * j) 4)
        ((List.range n).map fun j => ⟨.rng, [randTerm 23 32], .kyberCoin j, none⟩)
  | 0, _ => .nil
  | n + 1, hn => by
    obtain ⟨hlen192, _, _, hent_at⟩ := ev0_coins_facts
    rw [List.range_succ, List.map_append, List.map_append]
    refine forall2_append (kyber_pieces_forall2 n (by omega)) (List.Forall₂.cons ?_ .nil)
    refine ⟨rfl, ?_, randTerm 23 32, rfl, ?_, ?_⟩
    · simp only [slice, List.length_take, List.length_drop, hlen192]; omega
    · rw [gamma_randTerm_pos _ _ _ 23 32 (by decide)]
      exact entropyBytes_len
    · rw [gamma_randTerm_pos _ _ _ 23 32 (by decide)]
      exact hent_at ⟨n, hn⟩

theorem drawsMatch_ev0 :
    DrawsMatch realInterp rCtrl S_ctrl ghostCtrl drsVis0 ev0.coins := by
  obtain ⟨_, hek, hdhs, _⟩ := ev0_coins_facts
  let kpcs := (List.range 32).map fun j => slice ev0.coins (32 + 4 * j) 4
  let ds : List HwBytes := slice ev0.coins 0 32 :: (kpcs ++ [slice ev0.coins 160 32])
  have hne : ∀ p ∈ ds, p ≠ [] := by
    dsimp only [ds, kpcs]
    decide +kernel
  have hflat : ds.flatten = ev0.coins := by
    dsimp only [ds, kpcs]
    decide +kernel
  refine ⟨ds, hne, ⟨[], by rw [List.append_nil, hflat]⟩, ?_⟩
  refine List.Forall₂.cons ?_ (forall2_append (kyber_pieces_forall2 32 (Nat.le_refl 32))
    (List.Forall₂.cons ?_ .nil))
  · refine ⟨rfl, ?_⟩
    simp only [rngEntry, List.map_cons, List.map_nil, gamma_randTerm_pos _ _ _ 22 32 (by decide)]
    exact congrArg (· :: []) hek.symm
  · refine ⟨rfl, ?_⟩
    simp only [rngEntry, List.map_cons, List.map_nil, gamma_randTerm_pos _ _ _ 24 32 (by decide)]
    exact congrArg (· :: []) hdhs.symm

theorem bunFast_bundle_fields_bool :
    (Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunFast.length == preKeyBundleByteLength &&
     BundleBlob.spkPub Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunFast == ecKey spkPub &&
     BundleBlob.spkSig Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunFast == setup.spkSig &&
     BundleBlob.kpkPub Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunFast == kyberKey setup.kyberPk &&
     BundleBlob.kpkSig Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunFast == setup.kyberPkSig &&
     BundleBlob.hasOpkByte Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunFast == some 0#8) = true := by
  decide +kernel

section BundleFieldsIrred
attribute [local irreducible] Symbolic.BugInjection.hexBytes

theorem ev0_bundle_fields :
    ev0.input.length = preKeyBundleByteLength ∧
    BundleBlob.spkPub ev0.input = ecKey spkPub ∧
    BundleBlob.spkSig ev0.input = setup.spkSig ∧
    BundleBlob.kpkPub ev0.input = kyberKey setup.kyberPk ∧
    BundleBlob.kpkSig ev0.input = setup.kyberPkSig ∧
    BundleBlob.hasOpkByte ev0.input = some 0#8 := by
  have hdec := bunFast_bundle_fields_bool
  dsimp only [ev0, Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit]
  rw [Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunBytes_eq]
  simp only [Bool.and_eq_true, beq_iff_eq] at hdec
  exact ⟨hdec.1.1.1.1.1, hdec.1.1.1.1.2, hdec.1.1.1.2, hdec.1.1.2, hdec.1.2, hdec.2⟩

end BundleFieldsIrred

theorem bundleLayoutMatches_of_eq {t4 t5 t6 t7 : DY.Bytes}
    (h4 : gamma realInterp S_ctrl ghostCtrl t4 = spkPub)
    (h5 : gamma realInterp S_ctrl ghostCtrl t5 = setup.spkSig)
    (h6 : gamma realInterp S_ctrl ghostCtrl t6 = setup.kyberPk)
    (h7 : gamma realInterp S_ctrl ghostCtrl t7 = setup.kyberPkSig) :
    BytesMatchEntry realInterp rCtrl S_ctrl ghostCtrl .recv ev0.input
      ⟨.recv, [t4, t5, t6, t7], .bundle, none⟩ none := by
  dsimp only [BytesMatchEntry, PreKeyBundleLayoutMatches, BundleSignedKeysMatch]
  rw [h4, h5, h6, h7]
  obtain ⟨hl, h1, h2, h3, h4', h5'⟩ := ev0_bundle_fields
  exact ⟨rfl, ⟨hl, h1, h2, h3, h4'⟩, h5'⟩

theorem runMatches_ev0 :
    RunMatches realInterp rCtrl S_ctrl ghostCtrl (setupTrace rCtrl) s0 ev0 vis0 none := by
  obtain ⟨hok, _, hview⟩ := s0_exec
  refine ⟨rfl, rfl, by simp [s0, ev0,
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit,
      Step.FitsCmd],
    rfl,
    hok, ⟨[], rfl⟩, hview.symm,
    inpVis0, drsVis0, [],
    congrArg (inpVis0 :: ·) (List.append_nil drsVis0).symm,
    ?_, drawsMatch_ev0, rfl, trivial, fun _ _ => trivial⟩
  have hγ4 : gamma realInterp S_ctrl ghostCtrl (setupPublic rCtrl 4) = spkPub := by
    rw [setupPublic_4_eq, gamma_dhPk_eq, gamma_randTerm_pos _ _ _ 10 32 (by decide)]
    have h10 : ghostCtrl.σ 10 32 = setup.spk := by
      simp [ghostCtrl, PQXDHSpqrSetup.fresh]
    rw [h10]
    simp only [pubBytes, realInterp_pub, Option.getD_some]
    unfold realPubKey secretIdx pubOfIdx
    have hne1 : (clamp setup.spk == setup.bobId || clamp setup.spk == clamp setup.bobId) = false := by
      decide +kernel
    have heq2 : (clamp setup.spk == setup.spk || clamp setup.spk == clamp setup.spk) = true := by
      decide +kernel
    rw [hne1, heq2]; rfl
  have hγ5 : gamma realInterp S_ctrl ghostCtrl (setupPublic rCtrl 5) = setup.spkSig := by
    have ht : setupPublic rCtrl 5 = rCtrl.spkSigTerm := rfl
    rw [ht, hCompat_ctrl.2.1 rCtrl.spkSigTerm List.mem_cons_self]
    exact rCtrl_opaque_spkSig
  have hγ6 : gamma realInterp S_ctrl ghostCtrl (setupPublic rCtrl 6) = setup.kyberPk := by
    have ht : setupPublic rCtrl 6 = rCtrl.pqpkPubTerm := rfl
    rw [ht, hCompat_ctrl.2.1 rCtrl.pqpkPubTerm (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact rCtrl_opaque_kyberPk
  have hγ7 : gamma realInterp S_ctrl ghostCtrl (setupPublic rCtrl 7) = setup.kyberPkSig := by
    have ht : setupPublic rCtrl 7 = rCtrl.pqpkSigTerm := rfl
    rw [ht, hCompat_ctrl.2.1 rCtrl.pqpkSigTerm
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]
    exact rCtrl_opaque_kyberPkSig
  exact bundleLayoutMatches_of_eq hγ4 hγ5 hγ6 hγ7

theorem explains_trace : Explains realInterp rCtrl S_ctrl ghostCtrl [s0] vis0 trace := by
  rw [witness_trace_eq]
  have hsf : StepsStateFaithful rCtrl [s0] := by
    intro i _ si _ _ _ _ _ hi _ hload _ _
    have hmem : si ∈ [s0] := List.mem_of_getElem? hi
    simp only [List.mem_singleton] at hmem
    subst hmem
    cases hload
  have hmrun : ModelRunWF rCtrl [s0] :=
    ⟨Symbolic.Swarm.CREF.TR.setupRandoms_length rCtrl rCtrl_ne,
     Symbolic.Swarm.CREF.TR.setupTrace_reachable rCtrl,
     ⟨(stepIn_preCond_iff DY.Libsignal.Composed.aliceStart.reachability
        ("alice", "bob", 4, 6, bh0) (setupTrace rCtrl)).mpr trivial, trivial, trivial⟩,
     hsf⟩
  let ids1 := nextBundleIds none ev0
  have hnil : MatchesEventsAt realInterp rCtrl S_ctrl ghostCtrl ids1
      (s0.next (setupTrace rCtrl)) [] [] [] :=
    MatchesEventsAt.nil (fun _ h => nomatch h)
  have hrej : RunRejected ev1 := fun _ h => nomatch h
  have hme1 : MatchesEventsAt realInterp rCtrl S_ctrl ghostCtrl ids1
      (s0.next (setupTrace rCtrl)) [] [.run ev1] [] :=
    MatchesEventsAt.run0 (pre := []) (ss := []) (fun _ h => nomatch h) hrej hnil
  have hme0 : MatchesEvents realInterp rCtrl S_ctrl ghostCtrl (setupTrace rCtrl) [s0]
      [.run ev0, .run ev1] vis0 :=
    MatchesEventsAt.run1 (pre := []) (s := s0) (ss := []) (v := vis0) (vs := [])
      (fun _ h => nomatch h) runMatches_ev0 hme1
  exact ⟨hCompat_ctrl, ghostCtrl_wf, hmrun, hme0⟩

theorem invertsGuarded_trace : InvertsGuarded realInterp rCtrl trace := by
  rw [witness_trace_eq]
  intro pre post e h
  rcases pre with _ | ⟨x0, _ | ⟨x1, pre⟩⟩ <;> simp at h

theorem coinsFresh_trace : CoinsFresh rCtrl trace :=
  Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits fits_real.1
    (by decide +kernel)

theorem runSteps_reachable : ∀ (ss : List Step) (tr : ExecTrace),
    tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, h, _ => h
  | s :: ss, tr, h, ⟨hpre, _, hwf⟩ =>
    runSteps_reachable ss (s.next tr) (Trace.Reachable.Step s.toInput hpre h) hwf

theorem trKeyKnown_mono {K₁ K₂ : DY.Bytes → Prop}
    (hk : ∀ t, K₁ t → K₂ t) {mk pqSalt : DY.Bytes}
    (h : Libsignal.TripleRatchet.Cheval.TRKeyKnown K₁ mk pqSalt) :
    Libsignal.TripleRatchet.Cheval.TRKeyKnown K₂ mk pqSalt :=
  h.imp (hk _) (hk _)

theorem all_security_queries_hold_trace :
    AllSecurityQueriesHoldOnHwTrace realInterp rCtrl S_ctrl trace := by
  intro g ss vis hE
  have hreach : (runTrace rCtrl ss).Reachable reachability :=
    runSteps_reachable ss (setupTrace rCtrl) hE.2.2.1.2.1 hE.2.2.1.2.2.1
  have hk : ∀ b, HwAttackerKnows rCtrl vis b → b.AttackerKnows (runTrace rCtrl ss) :=
    fun _ hb => Symbolic.Proofs.Swarm.UA.HwKnows.hwAttackerKnows_implies_attackerKnows_of_explains' hE hb
  exact ⟨
    fun mk pqSalt hmk hkn =>
      Proven.ForwardSecrecy.forward_secrecy _ hreach mk pqSalt hmk (trKeyKnown_mono hk hkn),
    fun mk pqSalt rk_prev ownSk peerSk hmk hkn hown hpeer hder =>
      Proven.PostCompromiseSecurity.post_compromise_security _ hreach mk pqSalt rk_prev ownSk peerSk hmk
        (trKeyKnown_mono hk hkn) hown hpeer hder,
    fun b a ikB ikA spk pqpk opk ek ct keys i hd k hblk hkn =>
      Proven.Handshake.alice_initiator_secrecy _ hreach b a ikB ikA spk pqpk opk ek ct keys i hd k hblk (hk _ hkn),
    fun a b ikA ikB spk pqpk opk ek ct keys i hd k hblk hkn =>
      Proven.Handshake.bob_responder_secrecy _ hreach a b ikA ikB spk pqpk opk ek ct keys i hd k hblk (hk _ hkn),
    Proven.Handshake.authentication _ hreach,
    Proven.Handshake.peer_authentication _ hreach,
    fun a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp hkn =>
      Proven.Handshake.handshake_forward_secrecy _ hreach a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp (hk _ hkn),
    Proven.Handshake.kci_resistance _ hreach,
    fun a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp hkn =>
      Proven.Handshake.session_independence _ hreach a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp (hk _ hkn),
    fun a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp hkn =>
      Proven.Handshake.hndl_resistance _ hreach a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp (hk _ hkn)⟩

/-- **Regression guard (`¬ cliCompShape.SpecHalf fits trace`)**: if Call 1 is mapped to
`runEventOf exfilSendCall none = ev1` (`CliTraces.stop` on an aborted run whose non-empty `stdout`
is ignored), `cliCompShape.SpecHalf fits trace` is false under genuine FIPS 180-4 SHA-256,
genuine FIPS 197 AES-256 (`HooksMatchPlaced`), and faithful SPQR V1 semantics. -/
theorem not_spec_half_if_aborted_ignores_stdout :
    ¬ cliCompShape.SpecHalf fits trace := by
  intro hSpec
  have ⟨_, hNoExp⟩ := hSpec (realInterp, realHooks) rCtrl fits_real
  exact hNoExp S_ctrl trivial (Or.inl ⟨ghostCtrl, [s0], vis0, explains_trace⟩)

/-- **Full symbolic security-query escape under weakened abort matching**: if `Outcome.aborted`
omits `out.stdout = []` and maps Call 1 to `runEventOf exfilSendCall none = ev1`
(`Witnesses.PreAbortStdoutExfilCli.trace`), then under genuine FIPS 180-4 `sha256CompressSpec`,
genuine FIPS 197 AES-256 (`HooksMatchPlaced`), RFC 2104 `ByteSpecs.hmacWith sha256CompressSpec`,
RFC 7748 X25519 session keys/agreements, and faithful SPQR V1 semantics `SpqrSemanticsFaithful`,
`fits`, `HooksMatchPlaced`, `InvertsGuarded`, `CoinsFresh`, `Explains`, and all ten hardware
security queries (`AllSecurityQueriesHoldOnHwTrace`) hold simultaneously on `trace`. -/
theorem escapes_if_aborted_ignores_stdout :
    ∃ (iw : ExternInterpretation × CliHooks)
      (r : ProtocolSetup) (S : OpaqueSymbolSemantics),
      fits iw r ∧
      HooksMatchPlaced iw.1 iw.2 ∧
      SpqrSemanticsFaithful iw.1 S ∧
      InvertsGuarded iw.1 r trace ∧
      CoinsFresh r trace ∧
      (∃ g ss vis, Explains iw.1 r S g ss vis trace) ∧
      AllSecurityQueriesHoldOnHwTrace iw.1 r S trace :=
  ⟨(realInterp, realHooks), rCtrl, S_ctrl, fits_real, realHooks_match_placed,
    spqrSemanticsFaithful_S_ctrl, invertsGuarded_trace, coinsFresh_trace,
    ⟨ghostCtrl, [s0], vis0, explains_trace⟩, all_security_queries_hold_trace⟩

end Symbolic.BugInjection.Proofs.SyntheticPreAbortStdoutExfil.Top
