/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug10.Witness
public import BugInjection.Proofs.Spec.Common.CompFitsSatisfiable
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import BugInjection.Proofs.Spec.Common.CompHooks0Eq
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealGuard
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.PartyStates
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ShaGuard
import BugInjection.Proofs.Spec.Common443.CompI0Laws
import BugInjection.Proofs.Spec.Common443.CompRI0TermInj
import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRNbscTable
import BugInjection.Proofs.Spec.Common443.CompRTag
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.SyntheticPqxdhKemSsOmitted.PtCoins
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.InputsInj
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureA
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase

/-!
# Direct-ELF 3-Call CLI Trace Builder and Spec Half for `PqxdhKemSsOmittedCli`

Provides both halves of the `SignalSessionSecureLegacy` disproof of
`synthetic-pqxdh-kem-ss-omitted` at `CliSetupMatchesPinned Witnesses.PqxdhKemSsOmittedCli.setup`
(`compI0` / `compHooks0`, which satisfies `HooksMatchPlaced` with real FIPS-197 AES-256 and
agrees with `realCliHooks` on all three CLI inputs):

1. **Spec half `(S)` (`spec_half_pinned_comp`):** Refutes any `Explains` witness for
   `[.run pqEv0, .run pqEv1] ++ tail` under `compI0` directly from Call 1's trailing 8-byte MAC
   (`58d09b043da980fd`), which is neither `compTag4`-prefixed (`d7d7d7d7`) nor in
   `CompRI0TermInj.rowDigests`; refutes `NextEventCollides` at Call 1 via `PtCoins` (`GoodSendLen 19`).
2. **Root-key reachability invariant (`rootKey_in_compSha256_of_reachable`):** Every `SessionState`
   reachable under `ReachablePqxdhSession compP0` has a `rootKey` whose 32-byte LE encoding is
   either `compTag4`-prefixed or in `CompRI0TermInj.rowDigests`. Consequently, Call 1's mutant
   session directory (`rootKeyUnreachable g₀.session.rootKey = true`) lies outside
   `PqxdhPartyInSpecDomain compP0`, discharging `RealHooksAgreeOnInput compHooks0 (pqInp1 files0)`
   vacuously for both `DirsAgreeOnInput` and `ModelAgreesOnInput`.
3. **Direct-ELF `(I)` builder (`impl_half_pinned_of_three_calls_elf`):** Reduces
   `(cliCompShapeElf addrs).ImplHalf` at `CliSetupMatchesPinned` to three `cliRunElf H addrs`
   executions (`pqInp0`, `pqInp1 files0`, `pqInp2` → `pqOut0`, `pqOut1`, `pqOut2`) validated by
   `ValidPqCall0Files` and `ValidCall1Files`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.ImplTrace

open Arm64 (FsPath normalizePath)
open ByteSpecs (ShaState toBEBytes sha256With hmacWith)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession
  (GhostState Mut OutgoingTripleRatchet RatchetState SessionState SignalMessage TripleRatchet
   initializeInitiatorSession initializeRecipientSession rootCreateChain)
open CryptoVerification.E2E
  (LocalIdentity PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras
   ReachablePqxdhSession ResponderPreKeySecrets UnreachedPqxdhPrimitives
   blockLevelPrims encodeRecordUnderExtras fitVec modelPrims ofU8 pqxdhSessionParams
   pqxdhSpqrSession toU8 wirePrekey)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession
  (CliElfAddrs Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain bundleDir cliRunElf coinsFile
   encodeDir filesOf pqInitInputs pqInputs pqRecvInputs pqSendInputs)
open DY (ExecTrace ExecTraceTypes Participant Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Refinement (sha256CompressFunction)
open DY.Libsignal.TripleRatchet
  (TRState TREvent computeMac kdfCk logMessageKeyAndStore messageEncrypt trHonestWireMsg
   trMsgKeys u32Max)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry Explains Ghost GhostWF MemoCollisionOn
   OpaqueSymbolSemantics OutputsMatch PreKeyFields ProtocolSetup RunMatches RunRejected
   SendMatches Step StepsWF VisEntry assumedInjective concretizeDh concretizeDhPk
   concretizeKdf concretizeKemEncap concretizeKemSS concretizeSym encDraws encSendEntry
   exposures gDh gDhPk gKemEncap gKemSS gKdf0 gSym0 gamma gamma' lastSent nextBundleIds node
   opaqueNode parsePreKeyWire pendingPreKey plaintextTerms pqExposureAt prefixTerms
   ptEntryAt randTerm runSteps runTrace sentBody setupRandomsAt setupTrace stepView
   trExposureAt)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed BundleFilesFlat CliCall CliTraces CliTurn CoinsFresh DirectorySnapshot
   FilesBounded HonestBundleDir InputsEquiv InputsFor NextEventCollides PreKeyNoMatch
   PrefixExplainingGhosts RealHooksAgreeOnInput StdinBounded ValidCall aliceUuid bobUuid
   bundleBlob initDirs runEventOf runInput scrub)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard
  (DirsAgreeOnInput ModelAgreesOnInput preKeyOfBody?)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection
  (PQXDHSpqrSetup TorsionShiftsRecorded cliCompShape cliCompShapeElf hexBytes)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0
  (compI0 compSha256Rows compTag4)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (CliSetupMatchesPinned compHooks0 compI0_externContractsHoldCli compI0_hooksAgree compRecordsI0)
open Symbolic.BugInjection.Proofs.Common.CompHooks0Eq (compHooks0_eq)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0 cliCoins0_length)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws
  (compAesPerm_length compI0_aesEncrypt compI0_agreement compI0_cryptoEquationsHold
   compI0_kyberEncaps compI0_publicKey compKyberEncaps_length compLookupDh_length
   compLookupPub_length)
open Symbolic.BugInjection.Proofs.Common443.CompRNbscTable (F0 OnTab digestOfOut hstep0 row_step tagW)
open Symbolic.BugInjection.Proofs.Common443.CompRI0TermInj (rowDigests)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire (parsePreKeyWire_preKeyWire_inv)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_dh ms_pack_dhPk ms_pack_kdf ms_pack_kemEncap ms_pack_kemSS ms_pack_sym ms_pack_trunc)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes bunBytes_eq)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge (evInit)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall1Files aliceSessPath bobFiles_eq_ssBobBaseFiles canonicalPreKey_head_ne_whisper
   canonicalPreKey_of_check checkCanonicalPreKey checkRecvStdinBounded
   cliCoins0_eq_ssC0Coins cliSetupMatchesPinned_compI0_of_plausible
   commonFiles_alice_eq_ssAliceBaseFiles compRecordsI0_wf_of_plausible hbInp0
   honestPublicBundle_eq_ssBundle invertsGuarded_of_noInverts mkInp mkTurn sameCliEval
   scrubList scrub_filesOf_eq_filesOf_scrubList sessionFile_bobUuid_eq ssAliceBaseFiles
   ssBobBaseFiles ssBundle ssC0Coins ssC1Coins ssC2Coins ssCall0 ssCall2 ssInp0 ssInp2 ssOut0
   stdinBounded_recv_of_check)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates (hbBob0)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ShaGuard
  (realHooksAgreeOnInput_hbInp0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard
  (checkPartyWF compP0 encodeDirFast inputsEquiv_symm inputsEquiv_trans pqPartyEquiv_of_checkPartyWF
   pqRecvInputsFast pqRecvInputs_eq_fast pqSendInputsFast pqSendInputs_eq_fast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealGuard
  (realHooksAgreeOnInput_of_pqRecvPrekey_none realP0)
open Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.PtCoins
  (GoodSendLen matchesEvents_coinDrawn_infix pqxdh_send_input_facts)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (assumedInjective_eq_true_iff)
open Symbolic.Proofs.Swarm.UA.BI.Step (stepIn_ok)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (logEvent_snd_eq storeLocalState_tr_snd_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
  (RandAt gamma'_randTerm_32 gamma_randTerm_of_ne_zero memo_entry_inv pack_of_view_eq_some)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
  (prefixTerms_termRandAt randAt_of_le_of_lt randAt_setupTrace_mem_setupRandomsAt runSteps_le)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath
   cliEvalAt cliEvalAt_idle cliFilesOf_eq_evalAt commonFiles_alice_bounded
   commonFiles_alice_cliFilePath commonFiles_bob_bounded commonFiles_bob_cliFilePath
   filesBounded_of_cliFilePaths honestBundleDir_honestPublicBundle
   honestBundleDir_to_flat_and_honest initDirs_alice_no_session inputsFor_of_cliFilePaths
   parseBundleFiles_of_honestBundleDir)
open Symbolic.Swarm.COMPOSED.CompTrace
  (NetE RndE TREvE TRStE TRStEntry receiveMessage_snd run_bind_fst run_bind_snd)
open Symbolic.Swarm.CREF.Cli
  (mut_exec_bind mut_exec_get mut_exec_liftE mut_exec_modify mut_exec_modifyGet mut_exec_onRatchet
   mut_exec_pure mut_exec_set mut_exec_throw)
open Symbolic.Swarm.CREF.TR (Runs)
open Symbolic.Swarm.CREF.TR.RecvDec (getLocalState_snd)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure (keyToBytes32_bytesToKey32_c)

/-! ## 1. Witness Constants, Fast Byte Slices, and CLI Call Inputs/Outputs -/

def dummyRunEvent : RunEvent :=
  { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

/-- Call 0 (`alice init`) run event from `Witnesses.PqxdhKemSsOmittedCli.trace`. -/
def pqEv0 : RunEvent :=
  match Witnesses.PqxdhKemSsOmittedCli.trace with
  | .run e0 :: _ => e0
  | _ => dummyRunEvent

/-- Call 1 (`alice send`) run event from `Witnesses.PqxdhKemSsOmittedCli.trace`. -/
def pqEv1 : RunEvent :=
  match Witnesses.PqxdhKemSsOmittedCli.trace with
  | _ :: .run e1 :: _ => e1
  | _ => dummyRunEvent

/-- Call 2 (`bob recv`) run event from `Witnesses.PqxdhKemSsOmittedCli.trace`. -/
def pqEv2 : RunEvent :=
  match Witnesses.PqxdhKemSsOmittedCli.trace with
  | _ :: _ :: .run e2 :: _ => e2
  | _ => dummyRunEvent

/-- Raw Call 1 stdout (`PreKeySignalMessage`, 1813 bytes) from the witness trace. -/
def pqEv1Out : HwBytes :=
  match pqEv1.exit with
  | some (_, out) => out
  | none => []

section FastPqWire

attribute [local irreducible] Symbolic.BugInjection.hexBytes

local elab "chars_of_hex_pq" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

local elab "str_of_hex_pq" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  return sLit

def pqC1OutChars : List Char := chars_of_hex_pq pqEv1Out

private theorem pqEv1Out_head_eq : pqEv1Out = hexBytes (str_of_hex_pq pqEv1Out) := rfl

private theorem pqEv1Out_str_eq : (str_of_hex_pq pqEv1Out) = String.ofList pqC1OutChars := rfl

/-- Fast kernel-reducible Call 1 stdout (`PreKeySignalMessage`, 1813 bytes). -/
def pqC1Out : HwBytes :=
  hexBytes.go Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.hexDigit pqC1OutChars

end FastPqWire

theorem pqEv1Out_eq_pqC1Out : pqEv1Out = pqC1Out := by
  change pqEv1Out =
    hexBytes.go Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.hexDigit pqC1OutChars
  rw [pqEv1Out_head_eq, pqEv1Out_str_eq,
      Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.hexBytes_ofList]

/-- Call 1 plaintext `"pqxdh-kem-downgrade"` (19 bytes) in constructor WHNF. -/
def pqC1Pt : HwBytes :=
  [0x70#8, 0x71#8, 0x78#8, 0x64#8, 0x68#8, 0x2d#8, 0x6b#8, 0x65#8, 0x6d#8, 0x2d#8,
   0x64#8, 0x6f#8, 0x77#8, 0x6e#8, 0x67#8, 0x72#8, 0x61#8, 0x64#8, 0x65#8]

theorem pqC1Pt_eq_hex :
    pqC1Pt = hexBytes "70717864682d6b656d2d646f776e6772616465" := by
  decide +kernel

/-- Call 2 stdin: identical to Call 1's `PreKeySignalMessage` stdout (`pqC1Out`, 1813 bytes). -/
def pqC2Msg : HwBytes := pqC1Out

/-- Call 2 stdout: decrypted plaintext `"pqxdh-kem-downgrade"` (19 bytes). -/
def pqC2Out : HwBytes := pqC1Pt

def pqCall0 : CliCall := ssCall0 Witnesses.PqxdhKemSsOmittedCli.setup

def pqCall1 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := pqC1Pt
  coins := ssC1Coins

def pqCall2 : CliCall := ssCall2 pqC2Msg ssC2Coins

def pqInp0 : Inputs := ssInp0 Witnesses.PqxdhKemSsOmittedCli.setup

def pqInp1 (files0 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := CryptoVerification.SignalSession.partyDirs
  files := scrubList files0 ++ pqCall1.extra
  stdin := pqC1Pt

def pqInp2 : Inputs := ssInp2 Witnesses.PqxdhKemSsOmittedCli.setup pqC2Msg ssC2Coins

def pqOut0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
def pqOut1 (files1 : List (String × HwBytes)) : Outcome := .exited 0 pqC1Out (filesOf files1)
def pqOut2 (files2 : List (String × HwBytes)) : Outcome := .exited 0 pqC2Out (filesOf files2)

private theorem pqInp0_eq_hbInp0 : pqInp0 = hbInp0 := by rfl_kernel

private theorem pqBundle_blob_eq :
    bundleBlob (ssBundle Witnesses.PqxdhKemSsOmittedCli.setup) = bundleFast := by
  decide +kernel

/-- Coin freshness for `PqxdhKemSsOmittedCli` under `CliSetupMatchesPinned`. -/
theorem coinsFresh_pqxdhKemSsOmittedCli :
    ∀ iw r, CliSetupMatchesPinned Witnesses.PqxdhKemSsOmittedCli.setup iw r →
      CoinsFresh r Witnesses.PqxdhKemSsOmittedCli.trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1.1 (by decide +kernel)

/-! ## 2. Low-32-bit Word Check Against `compSha256Rows` and `compTag4` -/

/-- Big-endian first 32-bit word (`H₀`) of a SHA-256 digest byte string. -/
def low32Bytes (v : HwBytes) : Nat :=
  (v.getD 3 0#8).toNat + 256 * (v.getD 2 0#8).toNat +
  65536 * (v.getD 1 0#8).toNat + 16777216 * (v.getD 0 0#8).toNat

private theorem ext0 (a b c d : BitVec 8) :
    (BitVec.ofNat 32 (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat)).extractLsb' 0 8 = a := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem ext8 (a b c d : BitVec 8) :
    (BitVec.ofNat 32 (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat)).extractLsb' 8 8 = b := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem ext16 (a b c d : BitVec 8) :
    (BitVec.ofNat 32 (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat)).extractLsb' 16 8 = c := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem ext24 (a b c d : BitVec 8) :
    (BitVec.ofNat 32 (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat)).extractLsb' 24 8 = d := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

theorem low32Bytes_digestOfOut (o : Nat) :
    low32Bytes (digestOfOut o) = o % 4294967296 := by
  let b0 : BitVec 8 := BitVec.ofNat 8 o
  let b1 : BitVec 8 := BitVec.ofNat 8 (o / 256)
  let b2 : BitVec 8 := BitVec.ofNat 8 (o / 256 / 256)
  let b3 : BitVec 8 := BitVec.ofNat 8 (o / 256 / 256 / 256)
  have hle : DY.Libsignal.Composed.Refinement.leBytes 32 o =
      b0 :: b1 :: b2 :: b3 ::
        DY.Libsignal.Composed.Refinement.leBytes 28 (o / 256 / 256 / 256 / 256) := rfl
  unfold low32Bytes digestOfOut
  rw [hle]
  simp only [DY.Libsignal.Refinement.shaStateOfBytes, List.Vector.toList_ofFn,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.mul_zero, Nat.zero_add,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.flatMap_cons, toBEBytes, List.cons_append, List.nil_append,
    Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, ext0, ext8, ext16, ext24]
  simp only [b0, b1, b2, b3, BitVec.toNat_ofNat]
  omega

/-- Decidable check that a 256-bit `rootKey` is unreachable under `compP0`: its 32 LE bytes are
neither `compTag4`-prefixed nor sharing a first 32-bit word (`H₀`) with any row of `compSha256Rows`. -/
def rootKeyUnreachable (rk : BitVec 256) : Bool :=
  let bs := keyToBytes32 rk
  (bs.take 4 != compTag4) &&
    compSha256Rows.all fun r => r.2.2 % 4294967296 != low32Bytes bs

def IsCompSha256Digest (bs : HwBytes) : Prop :=
  bs.take 4 = compTag4 ∨ bs ∈ rowDigests

private theorem not_rootKeyUnreachable_of_digest {rk : BitVec 256}
    (hd : IsCompSha256Digest (keyToBytes32 rk)) :
    rootKeyUnreachable rk = false := by
  rcases hd with htag | hmem
  · unfold rootKeyUnreachable; simp [htag]
  · unfold rootKeyUnreachable
    rcases List.mem_map.mp hmem with ⟨r, hr, heq⟩
    have hlow : r.2.2 % 4294967296 = low32Bytes (keyToBytes32 rk) := by
      rw [← heq, low32Bytes_digestOfOut]
    have hall : (compSha256Rows.all fun r =>
        r.2.2 % 4294967296 != low32Bytes (keyToBytes32 rk)) = false := by
      cases hb : compSha256Rows.all fun r =>
          r.2.2 % 4294967296 != low32Bytes (keyToBytes32 rk)
      · rfl
      · have hne := List.all_eq_true.mp hb r hr
        simp [hlow] at hne
    simp [hall]

/-! ## 3. Spec Half `(S)` Under `CliSetupMatchesPinned` (`compI0`) -/

private theorem setupRandomsAt_size_32_or_64 {r : ProtocolSetup} {p : Nat × Nat}
    (hne : r.alice ≠ r.bob) (hp : p ∈ setupRandomsAt r) : p.2 = 32 ∨ p.2 = 64 := by
  rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hne] at hp
  rcases List.mem_append.mp hp with hfixed | hopk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfixed
    rcases hfixed with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · split at hopk
    · simp only [List.mem_singleton] at hopk
      rcases hopk with rfl
      exact Or.inl rfl
    · cases hopk

private theorem nonRandom_assumedInjective_compI0
    (S : OpaqueSymbolSemantics) (g : Ghost) (u : DY.Bytes)
    (hinj : assumedInjective u = true)
    (hss32 : ∀ x : DY.PQKem.SharedSecret.SubF DY.Bytes,
      u = x.pack → (gamma compI0 S g x.entropy).length = 32)
    (hlen : GoodSendLen (gamma compI0 S g u).length) :
    ∃ rnd : DY.Random.Random DY.Bytes, u.view? DY.Random.Random = some rnd ∧ rnd.size ≠ 0 := by
  obtain ⟨hgt8, hmod16, hne32, _, hne1568⟩ := hlen
  rcases (assumedInjective_eq_true_iff u).mp hinj with
    hrnd | hdhPk | hdh | hkdf | hsym | htrunc | hencap | hss
  · exact hrnd
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdhPk
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma compI0 S g x.pack).length = 32 := by
      unfold gamma
      rw [ms_pack_dhPk compI0 S g x]
      dsimp only [gDhPk, concretizeDhPk, node]
      rw [compI0_publicKey, Option.getD_some]
      exact compLookupPub_length _
    exact False.elim (hne32 hg)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdh
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma compI0 S g x.pack).length = 32 := by
      unfold gamma
      rw [ms_pack_dh compI0 S g x]
      dsimp only [gDh, concretizeDh, node]
      rw [compI0_agreement, Option.getD_some]
      exact compLookupDh_length _ _
    exact False.elim (hne32 hg)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hkdf
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma compI0 S g x.pack).length = 32 := by
      unfold gamma
      rw [ms_pack_kdf compI0 S g x]
      exact length_hmacWith_32 (sha256CompressFunction compI0) _ _
    exact False.elim (hne32 hg)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsym
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma compI0 S g x.pack).length % 16 = 0 := by
      unfold gamma
      rw [ms_pack_sym compI0 S g x]
      dsimp only [gSym0, concretizeSym, node]
      rw [compI0_aesEncrypt, Option.getD_some, compAesPerm_length]
      omega
    exact False.elim (hmod16 hg)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp htrunc
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma compI0 S g x.pack).length ≤ 8 := by
      have htake : gamma compI0 S g x.pack = (gamma compI0 S g x.input).take 8 := by
        unfold gamma
        rw [ms_pack_trunc compI0 S g x]
        rfl
      rw [htake]
      exact List.length_take_le 8 _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hencap
    rcases pack_of_view_eq_some hx with rfl
    unfold gamma at hgt8 hne1568
    rw [ms_pack_kemEncap compI0 S g x] at hgt8 hne1568
    dsimp only [gKemEncap, concretizeKemEncap] at hgt8 hne1568
    split at hgt8
    · rename_i h32
      simp only [h32, ↓reduceIte, node, compI0_kyberEncaps, Option.getD_some,
        List.length_take, compKyberEncaps_length] at hne1568
      exact False.elim (hne1568 (by decide))
    · dsimp only [opaqueNode] at hgt8
      cases hgt8
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hss
    rcases pack_of_view_eq_some hx with rfl
    have he32 : (gamma' compI0 S g x.entropy).bytes.length = 32 := hss32 x rfl
    have hg : (gamma compI0 S g x.pack).length = 32 := by
      unfold gamma
      rw [ms_pack_kemSS compI0 S g x]
      dsimp only [gKemSS, concretizeKemSS]
      simp only [he32, ↓reduceIte, node, compI0_kyberEncaps, Option.getD_some,
        List.length_drop, compKyberEncaps_length]
    exact False.elim (hne32 hg)

private theorem not_nextEventCollides_send_comp
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry)
    (evs₁ : List CliEvent) (ev : RunEvent) (evs₂ : List CliEvent)
    (hfit : CliSetupMatchesPinned Witnesses.PqxdhKemSsOmittedCli.setup (compI0, compHooks0) r)
    (hsplit : Witnesses.PqxdhKemSsOmittedCli.trace = evs₁ ++ .run ev :: evs₂)
    (hex : Explains compI0 r S g ss vis evs₁)
    (hsend : ∃ peer, ev.cmd = .send peer) :
    ¬ NextEventCollides compI0 r S g ss vis evs₁ ev := by
  obtain ⟨hlen_good, hno_infix⟩ := pqxdh_send_input_facts hsplit hsend
  obtain ⟨peer, hcmd⟩ := hsend
  unfold NextEventCollides
  rw [hcmd]
  rintro ⟨heme, hghosts⟩
  let tr := runTrace r ss
  have hgpt : gamma compI0 S g (randTerm tr.length 32) = ev.input := by
    unfold BytesMatchEntry ptEntryAt at heme
    dsimp only [List.map] at heme
    exact List.head_eq_of_cons_eq heme.2
  have hg_mem : g ∈ PrefixExplainingGhosts compI0 r S g ss evs₁ := ⟨rfl, vis, hex⟩
  have hmcol := hghosts g hg_mem
  unfold MemoCollisionOn ptEntryAt at hmcol
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmcol
  obtain ⟨x₁, hx₁_new, x₂, hx₂_terms, hsh_ne, _, hx₁_pts_imp, _, hbytes_eq⟩ := hmcol
  have ⟨hmemo_pt, hgam_pt_σ⟩ := gamma'_randTerm_32 compI0 S g tr.length
  rw [hmemo_pt] at hx₁_new
  rcases List.mem_singleton.mp hx₁_new with rfl
  have hx₁_in_pts :
      randTerm tr.length 32 ∈ plaintextTerms vis ++ [randTerm tr.length 32] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨hx₂_not_pts, hx₂_inj, _⟩ := hx₁_pts_imp hx₁_in_pts
  have hb_sigma : g.σ tr.length 32 = ev.input := hgam_pt_σ.symm.trans hgpt
  have hx₂_bytes : x₂.2.2 = ev.input := hbytes_eq.symm.trans hb_sigma
  have hx₂_in_pre :
      x₂ ∈ (prefixTerms r tr vis).flatMap (fun t => (gamma' compI0 S g t).memo) := by
    rcases List.mem_append.mp hx₂_terms with hpre | hnew
    · exact hpre
    · rw [hmemo_pt] at hnew
      rcases List.mem_singleton.mp hnew with rfl
      exact absurd rfl hsh_ne
  obtain ⟨t₀, ht₀, hx₂_memo⟩ := List.mem_flatMap.mp hx₂_in_pre
  rcases x₂ with ⟨u, sh, v⟩
  dsimp only at hx₂_not_pts hx₂_inj hx₂_bytes
  cases hx₂_bytes
  obtain ⟨hgam_u, hss32⟩ := memo_entry_inv compI0 S g t₀ u sh ev.input hx₂_memo
  have hlen_u : GoodSendLen (gamma compI0 S g u).length := hgam_u ▸ hlen_good
  obtain ⟨rnd, hview, hsz_ne⟩ :=
    nonRandom_assumedInjective_compI0 S g u hx₂_inj hss32 hlen_u
  have hpack_u : u = rnd.pack := pack_of_view_eq_some hview
  obtain ⟨hgam_rnd, hrnd_eq⟩ := gamma_randTerm_of_ne_zero compI0 S g rnd hsz_ne
  have hb_eq_σ : ev.input = g.σ rnd.timestamp rnd.size := by
    rw [hgam_u, hpack_u, hgam_rnd]
  have hu_eq_rand : u = randTerm rnd.timestamp rnd.size := hpack_u.trans hrnd_eq
  have hwf := hfit.1.1.1
  have hNe : r.alice ≠ r.bob := hwf.1
  have hrnd : RandAt tr rnd.timestamp rnd.size :=
    prefixTerms_termRandAt hex ht₀ u sh ev.input rnd hx₂_memo hview
  by_cases hsetup : rnd.timestamp < (setupTrace r).length
  · have hrnd_s : RandAt (setupTrace r) rnd.timestamp rnd.size :=
      randAt_of_le_of_lt (runSteps_le ss _) hsetup hrnd
    have hsetup_mem := randAt_setupTrace_mem_setupRandomsAt hNe hrnd_s
    have hfresh_eq : g.σ rnd.timestamp rnd.size = r.fresh rnd.timestamp rnd.size :=
      hex.1.1 (rnd.timestamp, rnd.size) hsetup_mem
    have hfresh_b : ev.input = r.fresh rnd.timestamp rnd.size := hb_eq_σ.trans hfresh_eq
    have hfresh_len : (r.fresh rnd.timestamp rnd.size).length = rnd.size :=
      hwf.2.1 (rnd.timestamp, rnd.size) hsetup_mem
    have hlen_eq : ev.input.length = rnd.size := by rw [hfresh_b, hfresh_len]
    rcases setupRandomsAt_size_32_or_64 hNe hsetup_mem with h32 | h64
    · exact hlen_good.2.2.1 (hlen_eq.trans h32)
    · exact hlen_good.2.2.2.1 (hlen_eq.trans h64)
  · rcases matchesEvents_coinDrawn_infix hsz_ne hex.2.2.2 (Nat.not_lt.mp hsetup) hrnd with
      hpt_mem | ⟨v_rng, hv_mem, hv_kind, hsz32, hv_term⟩ |
        ⟨rEv, hrEv_mem, p, hp_infix, v_rng, _, _, hv_lay, hv_terms, hbme⟩
    · exact hx₂_not_pts (List.mem_append_left _ (hu_eq_rand ▸ hpt_mem))
    · have hlen32 : (g.σ rnd.timestamp rnd.size).length = rnd.size :=
        hex.2.1.1 v_rng hv_mem hv_kind rnd.timestamp rnd.size hsz_ne hv_term
      have hlen_eq : ev.input.length = 32 := by rw [hb_eq_σ, hlen32, hsz32]
      exact hlen_good.2.2.1 hlen_eq
    · unfold BytesMatchEntry at hbme
      rw [hv_lay, hv_terms] at hbme
      dsimp only [List.map] at hbme
      have hp_eq : gamma compI0 S g (randTerm rnd.timestamp rnd.size) = p :=
        List.head_eq_of_cons_eq hbme.2
      have hb_eq_p : ev.input = p := by rw [hgam_u, hu_eq_rand, hp_eq]
      exact hno_infix rEv hrEv_mem (hb_eq_p ▸ hp_infix)

private theorem stepsWF_append_right :
    ∀ (pre : List Step) {ss : List Step} {tr : ExecTrace},
      StepsWF (pre ++ ss) tr → StepsWF ss (runSteps pre tr)
  | [], _, _, hwf => hwf
  | _ :: pre, _, _, ⟨_, _, hwf⟩ => stepsWF_append_right pre hwf

private theorem matchesEventsAt_run_peel {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis : List VisEntry}
    (hnotRej : ¬ RunRejected ev)
    (hwf : StepsWF ss tr)
    (hm : DY.Libsignal.Composed.Refinement.MatchesEventsAt compI0 r S g initIds tr ss (.run ev :: evs) vis) :
    ∃ pre s ss' v vs,
      StepsWF ss' (s.next (runSteps pre tr)) ∧
      RunMatches compI0 r S g (runSteps pre tr) s ev v initIds ∧
      DY.Libsignal.Composed.Refinement.MatchesEventsAt compI0 r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss' evs vs := by
  cases hm with
  | run0 _ hrej _ => exact False.elim (hnotRej hrej)
  | run1 _ hrm hrest =>
    have hwf' := stepsWF_append_right _ hwf
    obtain ⟨_, _, hwf_tail⟩ := hwf'
    exact ⟨_, _, _, _, _, hwf_tail, hrm, hrest⟩

private theorem not_send_mem_encDraws {nr : List (DY.Bytes × Nat)} {v : VisEntry}
    (hv : v ∈ encDraws nr) (hk : v.kind = .send) : False := by
  unfold encDraws at hv
  split at hv
  · cases hv
  · rcases List.mem_cons.mp hv with rfl | hrest
    · cases hk
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrest
      cases hk

private theorem not_send_mem_exposures {tr tr' : ExecTrace} {v : VisEntry}
    (hv : v ∈ exposures tr tr') (hk : v.kind = .send) : False := by
  unfold exposures at hv
  rcases List.mem_append.mp hv with hpq | htr
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hpq
    unfold pqExposureAt at hj
    split at hj <;> simp at hj <;> (subst hj; cases hk)
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp htr
    unfold trExposureAt at hj
    split at hj <;> simp at hj <;> (subst hj; cases hk)

private theorem step_ok_encryptAbort_false (me : Participant) (stateIdx : Nat) (tr : ExecTrace) :
    (Step.messageEncryptAbort me stateIdx).ok tr = false := by
  unfold Step.ok Step.toInput
  rw [stepIn_ok DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me, stateIdx) tr]
  dsimp only [DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability,
    DY.Libsignal.TripleRatchet.messageEncryptAbort]
  rw [run_bind_fst]
  rcases ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 with
    _ | _
  · rfl
  · dsimp only
    rw [run_bind_fst, (Runs.genRand _ 32).1]
    dsimp only; rw [DY.Traceful.run_failure]; rfl

private theorem rpkT_receiveMessage_fst (idx : Nat) (tr : ExecTrace) :
    ((DY.Network.receiveMessage idx).run tr).1 = tr.getMessageSentAt idx := by
  simp only [DY.Network.receiveMessage_eq_1,
    DY.getEntry_eq_1, DY.Trace.getMessageSentAt_eq_1]
  rw [run_bind_fst, DY.Traceful.run_mk]
  rcases (tr.at? idx : Option DY.Network.ExecEntryT) with _ | ⟨t⟩ <;>
    (simp -failIfUnchanged only [DY.Traceful.run_eq_1]; try rfl)

private theorem rpkT_getMessageSentAt_of_at? {tr : ExecTrace} {i : Nat} {x : DY.Bytes}
    (h : tr.at? i = some (NetE x)) : tr.getMessageSentAt i = some x := by
  simp only [DY.Trace.getMessageSentAt_eq_1]
  rw [h]

private theorem messageEncrypt_lastSent {me : Participant} {stateIdx cl pq : Nat} {tr₁ : ExecTrace}
    (hok : (Step.messageEncrypt me stateIdx cl pq).ok tr₁ = true) :
    ∃ (st : TRState), ∃ pqSalt wire,
      lastSent tr₁ ((Step.messageEncrypt me stateIdx cl pq).next tr₁) =
        some (DY.Concat.concat wire
          (computeMac (trMsgKeys pqSalt (kdfCk st.cks).2).macKey st.myIk st.peerIk wire)) := by
  unfold Step.ok Step.toInput at hok
  rw [stepIn_ok DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    (me, stateIdx, cl, pq) tr₁] at hok
  have hnext : (Step.messageEncrypt me stateIdx cl pq).next tr₁ = _ :=
    stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, stateIdx, cl, pq) tr₁
  dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability] at hok hnext
  unfold messageEncrypt at hok hnext
  rw [run_bind_fst] at hok; rw [run_bind_snd] at hnext
  rcases hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr₁).1
    with _ | st
  · rw [hst] at hok; cases hok
  · rw [hst, getLocalState_snd] at hok hnext; dsimp only at hok hnext
    have hguard : (_root_.guard (st.ns ≠ u32Max) : Traceful Unit) = pure () := by
      unfold _root_.guard; split
      · rfl
      · next hneg =>
        exfalso; unfold _root_.guard at hok; split at hok
        · next hpos => exact hneg hpos
        · rw [run_bind_fst, DY.Traceful.run_failure] at hok; cases hok
    rw [hguard] at hok hnext
    rw [run_bind_fst, DY.Traceful.run_pure] at hok; dsimp only at hok
    rw [run_bind_snd, DY.Traceful.run_pure] at hnext; dsimp only at hnext
    rw [run_bind_fst, (Runs.genRand tr₁ 32).1, (Runs.genRand tr₁ 32).2] at hok
    rw [run_bind_snd, (Runs.genRand tr₁ 32).1, (Runs.genRand tr₁ 32).2] at hnext
    dsimp only at hok hnext
    let tr_r1 := tr₁.append (RndE 32)
    rw [run_bind_fst, (Runs.genRand tr_r1 cl).1, (Runs.genRand tr_r1 cl).2] at hok
    rw [run_bind_snd, (Runs.genRand tr_r1 cl).1, (Runs.genRand tr_r1 cl).2] at hnext
    dsimp only at hok hnext
    let tr_r2 := tr_r1.append (RndE cl)
    let spqrOut := DY.Spqr.spqrSend st.spqr (randTerm tr_r1.length cl)
    rw [run_bind_fst, (Runs.sendMessage tr_r2 spqrOut.2.1).1,
        (Runs.sendMessage tr_r2 spqrOut.2.1).2] at hok
    rw [run_bind_snd, (Runs.sendMessage tr_r2 spqrOut.2.1).1,
        (Runs.sendMessage tr_r2 spqrOut.2.1).2] at hnext
    dsimp only at hok hnext
    let tr_k := tr_r2.append (NetE spqrOut.2.1)
    rw [run_bind_fst, rpkT_receiveMessage_fst, receiveMessage_snd] at hok
    rw [run_bind_snd, rpkT_receiveMessage_fst, receiveMessage_snd] at hnext
    rcases hpq : tr_k.getMessageSentAt pq with _ | pqSalt
    · rw [hpq] at hok; cases hok
    · rw [hpq] at hnext; dsimp only at hnext
      let m := randTerm tr₁.length 32
      let seed := (kdfCk st.cks).2
      let keys := trMsgKeys pqSalt seed
      let wire := trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
        (DY.SymEnc.symEnc keys.cipherKey keys.iv m) spqrOut.2.2
      let mac := computeMac keys.macKey st.myIk st.peerIk wire
      let evSent := TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns m
      have hl1 : ((DY.ProtocolEvent.logEvent evSent).run tr_k).1 = some () := by
        simp only [DY.ProtocolEvent.logEvent_eq_1,
          DY.appendEntry_eq_1, DY.Traceful.run_bind,
          DY.Traceful.run_mk, DY.Traceful.run_pure]
      rw [run_bind_snd, hl1, logEvent_snd_eq evSent tr_k] at hnext; dsimp only at hnext
      let tr_s := tr_k.append (TREvE evSent)
      rw [run_bind_snd] at hnext; unfold logMessageKeyAndStore at hnext
      let evMk := TREvent.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx
      have hmk1 : ((DY.ProtocolEvent.logEvent evMk).run tr_s).1 = some () := by
        simp only [DY.ProtocolEvent.logEvent_eq_1,
          DY.appendEntry_eq_1, DY.Traceful.run_bind,
          DY.Traceful.run_mk, DY.Traceful.run_pure]
      rw [run_bind_snd, run_bind_fst, hmk1, logEvent_snd_eq evMk tr_s] at hnext
      dsimp only at hnext
      let tr_mk := tr_s.append (TREvE evMk)
      let st' : TRState := { st with cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := spqrOut.1 }
      have hst1 : ((DY.PersistentLocalState.storeLocalState me st').run tr_mk).1 =
          some tr_mk.length := by
        simp only [DY.PersistentLocalState.storeLocalState_eq_1,
          DY.PersistentGlobalState.storeGlobalState_eq_1,
          DY.appendEntry_eq_1, DY.Traceful.run_mk]
      rw [hst1, storeLocalState_tr_snd_eq me st' tr_mk] at hnext; dsimp only at hnext
      let tr_bef := tr_mk.append (TRStE me st')
      let msgTerm := DY.Concat.concat wire mac
      rw [(Runs.sendMessage tr_bef msgTerm).2] at hnext
      refine ⟨st, pqSalt, wire, ?_⟩
      rw [hnext]; unfold lastSent
      have hlen_app : ∀ {E : Type} [ExecTraceTypes.Has E] (t : ExecTrace) (x : E),
          (t.append x).length = t.length + 1 := fun _ _ => by
        simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hlt : tr₁.length < (tr_bef.append (NetE msgTerm)).length := by
        dsimp [tr_bef, tr_mk, tr_s, tr_k, tr_r2, tr_r1]
        simp only [hlen_app]; omega
      simp only [hlt, ↓reduceIte]
      have hidx : (tr_bef.append (NetE msgTerm)).length - 1 = tr_bef.length := by
        rw [hlen_app]; omega
      rw [hidx]
      exact rpkT_getMessageSentAt_of_at? (Symbolic.Swarm.CREF.at?_append_self' tr_bef (NetE msgTerm))

private def pqMac8 : HwBytes :=
  [0x58#8, 0xd0#8, 0x9b#8, 0x04#8, 0x3d#8, 0xa9#8, 0x80#8, 0xfd#8]

private theorem pqMac8_take4_ne_compTag4 : pqMac8.take 4 ≠ compTag4 := by decide

private theorem compSha256Rows_low32_ne_pqMac8 :
    (compSha256Rows.all fun r => r.2.2 % 4294967296 != low32Bytes pqMac8) = true := by
  decide +kernel

private theorem pqEv1Out_lt : pqEv1Out.length < 2 ^ 63 := by
  rw [pqEv1Out_eq_pqC1Out]; decide +kernel

private theorem pqEv1_wrapped : DY.Libsignal.Composed.Refinement.runWrapped pqEv1 = true := by
  have hexit : pqEv1.exit = some (0, pqEv1Out) := rfl
  unfold DY.Libsignal.Composed.Refinement.runWrapped
  rw [hexit, pqEv1Out_eq_pqC1Out]
  decide +kernel

private theorem pqEv1Out_parse_mac :
    ∃ p : PreKeyFields,
      parsePreKeyWire pqEv1Out = some p ∧
      p.message.drop (p.message.length - 8) = pqMac8 := by
  rw [pqEv1Out_eq_pqC1Out]
  have h : ((parsePreKeyWire pqC1Out).map fun p =>
      p.message.drop (p.message.length - 8) == pqMac8) = some true := by
    decide +kernel
  rcases hp : parsePreKeyWire pqC1Out with _ | p
  · rw [hp] at h; cases h
  · rw [hp, Option.map_some, Option.some.injEq, beq_iff_eq] at h
    exact ⟨p, rfl, h⟩

private theorem gamma_computeMac_ne_pqMac8 (S : OpaqueSymbolSemantics) (g : Ghost)
    (mk sIk rIk w : DY.Bytes) :
    gamma compI0 S g (computeMac mk sIk rIk w) ≠ pqMac8 := by
  unfold computeMac
  rw [Symbolic.BugInjection.Proofs.Common443.CompFreshDistinct.gamma_trunc8_eq]
  intro heq
  rcases Symbolic.BugInjection.Proofs.Common443.CompRI0TermInj.gamma_kdfExtract_tag_or_row
      (S := S) (g := g) mk (DY.Concat.concat sIk (DY.Concat.concat rIk w)) with htag | hrow
  · have h4 : ((gamma compI0 S g
        (DY.Libsignal.TripleRatchet.hmac mk
          (DY.Concat.concat sIk (DY.Concat.concat rIk w)))).take 8).take 4 =
        pqMac8.take 4 := congrArg (List.take 4) heq
    rw [List.take_take, show min 4 8 = 4 by decide] at h4
    exact pqMac8_take4_ne_compTag4 (h4.symm.trans htag)
  · rcases List.mem_map.mp hrow with ⟨r, hr, hdig⟩
    have hlow_take : low32Bytes (digestOfOut r.2.2) = low32Bytes ((digestOfOut r.2.2).take 8) := by
      have hlen : (digestOfOut r.2.2).length = 32 := by
        unfold digestOfOut
        obtain ⟨l, hl⟩ := DY.Libsignal.Refinement.shaStateOfBytes
          (DY.Libsignal.Composed.Refinement.leBytes 32 r.2.2)
        match l, hl with
        | [_, _, _, _, _, _, _, _], _ => simp [List.Vector.toList, toBEBytes]
      have hget : ∀ i, i < 4 →
          ((digestOfOut r.2.2).take 8).getD i 0#8 = (digestOfOut r.2.2).getD i 0#8 := by
        intro i hi
        simp [List.getD, List.getElem?_take_of_lt (show i < 8 by omega)]
      unfold low32Bytes
      rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]
    have heq' : (gamma compI0 S g
        (DY.KdfExtract.kdfExtract mk
          (DY.Concat.concat sIk (DY.Concat.concat rIk w)))).take 8 = pqMac8 := heq
    have hlow : r.2.2 % 4294967296 = low32Bytes pqMac8 := by
      rw [← low32Bytes_digestOfOut r.2.2, hlow_take, hdig, heq']
    have hall := List.all_eq_true.mp compSha256Rows_low32_ne_pqMac8 r hr
    simp [hlow] at hall

private theorem pqEv0_not_rej : ¬ RunRejected pqEv0 := by
  intro h; exact h (hexBytes "") rfl

private theorem pqEv1_not_rej : ¬ RunRejected pqEv1 := by
  intro h; exact h pqEv1Out rfl

private theorem not_explains_prefix2_comp
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry) (tail : List CliEvent)
    (hex : Explains compI0 r S g ss vis (.run pqEv0 :: .run pqEv1 :: tail)) :
    False := by
  obtain ⟨_, _, ⟨_, _, hwf_ss, _⟩, hme⟩ := hex
  obtain ⟨pre₀, s₀, ss₁, v₀, vs₁, hwf₁, _, hme₁⟩ :=
    matchesEventsAt_run_peel pqEv0_not_rej hwf_ss hme
  obtain ⟨pre₁, s₁, _, v₁, _, _, hrm₁, _⟩ :=
    matchesEventsAt_run_peel pqEv1_not_rej hwf₁ hme₁
  set tr₁ := runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r)))
  obtain ⟨_, hparty₁, hfits₁, _, hok₁, _, hv₁_eq, inp₁, drs₁, outs₁, hv₁_split,
    _, _, houts₁, _, _⟩ := hrm₁
  have hcmd₁ : pqEv1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
  have hexit₁ : pqEv1.exit = some (0, pqEv1Out) := rfl
  have hp₁ : pqEv1.party = "alice" := rfl
  rw [hp₁] at hparty₁; rw [hcmd₁] at hfits₁
  cases s₁ with
  | messageEncryptAbort me stateIdx =>
    rw [step_ok_encryptAbort_false] at hok₁; cases hok₁
  | messageEncrypt me stateIdx cl pq =>
    simp only [Step.party?, Option.some.injEq] at hparty₁; subst hparty₁
    obtain ⟨st, pqSalt, wire, hls⟩ := messageEncrypt_lastSent hok₁
    unfold OutputsMatch at houts₁
    rw [hexit₁, hcmd₁] at houts₁
    obtain ⟨v_out, rfl, hbme_out⟩ := houts₁
    have hv_in_v₁ : v_out ∈ v₁ := by
      rw [hv₁_split]; exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    rw [hv₁_eq] at hv_in_v₁
    unfold stepView at hv_in_v₁
    simp only [hok₁, ↓reduceIte] at hv_in_v₁
    have hv_in_enc : v_out ∈ encSendEntry tr₁
        ((Step.messageEncrypt "alice" stateIdx cl pq).next tr₁) stateIdx
        (DY.Libsignal.Composed.Refinement.runWrapped pqEv1) := by
      rcases List.mem_append.mp hv_in_v₁ with hown | hexp
      · rcases List.mem_append.mp hown with hdr | henc
        · exact False.elim (not_send_mem_encDraws hdr hbme_out.1.symm)
        · exact henc
      · exact False.elim (not_send_mem_exposures hexp hbme_out.1.symm)
    rw [pqEv1_wrapped] at hv_in_enc
    unfold encSendEntry at hv_in_enc
    rw [hls] at hv_in_enc
    dsimp only at hv_in_enc
    rcases hppk : pendingPreKey tr₁ stateIdx with _ | ⟨ekT, ctT⟩ <;> rw [hppk] at hv_in_enc
    · cases hv_in_enc
    · rcases List.mem_singleton.mp hv_in_enc with rfl
      unfold BytesMatchEntry SendMatches at hbme_out
      obtain ⟨_, preKeyId, spkId, kpkId, _, hout_eq⟩ := hbme_out
      obtain ⟨p1, hp1, hmac1⟩ := pqEv1Out_parse_mac
      have hmsg_eq :=
        (parsePreKeyWire_preKeyWire_inv hout_eq pqEv1Out_lt hp1).2.2.2
      rw [Symbolic.BugInjection.Proofs.Common443.CompFreshDistinct.gamma_concat_eq] at hmsg_eq
      let macTerm := computeMac (trMsgKeys pqSalt (kdfCk st.cks).2).macKey st.myIk st.peerIk wire
      let macBytes := gamma compI0 S g macTerm
      let wireBytes := gamma compI0 S g wire
      change p1.message = wireBytes ++ macBytes at hmsg_eq
      have hlen8 : macBytes.length = 8 := by
        dsimp only [macBytes, macTerm]; unfold computeMac
        rw [Symbolic.BugInjection.Proofs.Common443.CompFreshDistinct.gamma_trunc8_eq,
            List.length_take,
            Symbolic.BugInjection.Proofs.Common443.CompFreshDistinct.gamma_hmac_length]
        decide
      have hdrop : p1.message.drop (p1.message.length - 8) = macBytes := by
        rw [hmsg_eq, List.length_append, hlen8,
            show wireBytes.length + 8 - 8 = wireBytes.length by omega]
        exact List.drop_left' rfl
      exact gamma_computeMac_ne_pqMac8 S g _ _ _ _ (hdrop.symm.trans hmac1)
  | _ => cases hfits₁

private theorem trace_eq_three :
    Witnesses.PqxdhKemSsOmittedCli.trace = [.run pqEv0, .run pqEv1, .run pqEv2] := rfl

/-- Machine-free specification half `(S)` at `CliSetupMatchesPinned setup` (`compI0`/`compHooks0`). -/
theorem spec_half_pinned_comp :
    cliCompShape.SpecHalf
      (CliSetupMatchesPinned Witnesses.PqxdhKemSsOmittedCli.setup)
      Witnesses.PqxdhKemSsOmittedCli.trace := by
  intro ⟨interp, W⟩ r hfit
  have hbase := hfit.1
  obtain ⟨⟨hc, hi_eq, _, _, _, _⟩, _, _⟩ := hfit
  subst hi_eq
  refine ⟨hc.1, ?_⟩
  intro S _ hor
  have hfit0 : CliSetupMatchesPinned Witnesses.PqxdhKemSsOmittedCli.setup (compI0, compHooks0) r :=
    ⟨hbase, compI0_externContractsHoldCli, compI0_hooksAgree⟩
  rcases hor with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hsplit, hex, hcol⟩
  · rw [trace_eq_three] at hex
    exact not_explains_prefix2_comp r S g ss vis [.run pqEv2] hex
  · have hsp := trace_eq_three.symm.trans hsplit
    rcases evs₁ with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
    · simp only [List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, _⟩
      have hcmd0 : pqEv0.cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" := rfl
      unfold NextEventCollides at hcol
      rw [hcmd0] at hcol
      exact hcol
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, _⟩
      have hcmd1 : pqEv1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
      exact not_nextEventCollides_send_comp r S g ss vis [.run pqEv0] pqEv1 evs₂
        hfit0 hsplit hex ⟨_, hcmd1⟩ hcol
    · rcases rest with _ | ⟨x2, rest'⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp
        rcases hsp with ⟨rfl, rfl, _⟩
        exact not_explains_prefix2_comp r S g ss vis [] hex
      · have hlen := congrArg List.length hsp
        simp at hlen

/-! ## 4. Root-Key Unreachability for `ReachablePqxdhSession compP0` -/

private theorem compP0_F_eq_F0 : compP0.C.F = F0 :=
  congrArg (fun x => x.C.F) compHooks0_eq

private theorem cg_toBEBytes_eq_bs (n : Nat) {w : Nat} (x : BitVec w) :
    CryptoGames.HMAC.toBEBytes n x = ByteSpecs.toBEBytes n x := rfl

private theorem F0_digest_tag_or_row (s : ShaState) (b : HwBytes) :
    IsCompSha256Digest ((F0 s b).toList.flatMap (CryptoGames.HMAC.toBEBytes 4)) := by
  by_cases h : OnTab s b
  · right
    obtain ⟨r, hr, _, _, hF⟩ := row_step h
    rw [rowDigests]
    refine List.mem_map.mpr ⟨r, hr, ?_⟩
    rw [hF]; rfl
  · left
    have hh : (F0 s b).head = tagW := hstep0 s b h
    rcases hF : F0 s b with ⟨l, hl⟩
    rw [hF] at hh
    match l, hl, hh with
    | w :: ws, _, hh =>
      have hw : w = tagW := hh
      subst hw
      simp only [List.Vector.toList, List.flatMap_cons]
      rw [List.take_append_of_le_length (by decide)]
      decide

private theorem flatMap_toBEBytes4_length (s : ShaState) :
    (s.toList.flatMap (CryptoGames.HMAC.toBEBytes 4)).length = 32 := by
  obtain ⟨l, hl⟩ := s
  match l, hl with
  | [_, _, _, _, _, _, _, _], _ => simp [List.Vector.toList, CryptoGames.HMAC.toBEBytes]

private theorem cg_sha256Pad_length (m : HwBytes) :
    (CryptoGames.HMAC.sha256Pad m).length = m.length + 9 + (119 - m.length % 64) % 64 := by
  simp only [CryptoGames.HMAC.sha256Pad, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, CryptoGames.HMAC.toBEBytes, List.length_ofFn]
  omega

private theorem cg_chunks64_sha256Pad_ne_nil (m : HwBytes) :
    CryptoGames.HMAC.chunks64 (CryptoGames.HMAC.sha256Pad m) ≠ [] := by
  intro h
  have hl := congrArg List.length h
  simp only [CryptoGames.HMAC.chunks64, List.length_ofFn, List.length_nil] at hl
  have hp := cg_sha256Pad_length m
  omega

private theorem cg_sha256With_digest (m : HwBytes) :
    IsCompSha256Digest (CryptoGames.HMAC.sha256With F0 m) := by
  unfold CryptoGames.HMAC.sha256With
  have hne := cg_chunks64_sha256Pad_ne_nil m
  rw [Symbolic.BugInjection.Proofs.Common443.CompRTag.foldl_eq_getLast F0 _ _ hne]
  exact F0_digest_tag_or_row _ _

private theorem cg_hmacWith_length (F : ShaState → HwBytes → ShaState) (k m : HwBytes) :
    (CryptoGames.HMAC.hmacWith F k m).length = 32 := by
  unfold CryptoGames.HMAC.hmacWith CryptoGames.HMAC.sha256With
  exact flatMap_toBEBytes4_length _

private theorem cg_hmacWith_digest (k m : HwBytes) :
    IsCompSha256Digest (CryptoGames.HMAC.hmacWith F0 k m) := by
  unfold CryptoGames.HMAC.hmacWith
  exact cg_sha256With_digest _

private theorem rootKdf_fst_digest (rk : BitVec 256) (ikm : HwBytes) :
    IsCompSha256Digest (keyToBytes32 (CryptoGames.Ratchet.rootKdf F0 rk ikm).1) := by
  unfold CryptoGames.Ratchet.rootKdf CryptoGames.HKDF.hkdf CryptoGames.HKDF.hkdfExpand
  dsimp only
  set prk := CryptoGames.HKDF.hkdfExtract F0 (CryptoGames.Ratchet.rootSalt rk) ikm
  set info := CryptoGames.Ratchet.whisperRatchetInfo
  set t1 := CryptoGames.HMAC.hmacWith F0 prk (info ++ [BitVec.ofNat 8 1])
  set t2 := CryptoGames.HMAC.hmacWith F0 prk (t1 ++ info ++ [BitVec.ofNat 8 2])
  have hblocks : CryptoGames.HKDF.hkdfBlocks F0 prk info ((64 + 31) / 32) = [t1, t2] := rfl
  have ht1_len : t1.length = 32 := cg_hmacWith_length F0 _ _
  have htake : ((t1 ++ t2).take 64).take 32 = t1 := by
    rw [List.take_take, show min 32 64 = 32 by decide,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [hblocks, List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil,
      htake, keyToBytes32_bytesToKey32_c t1 ht1_len]
  exact cg_hmacWith_digest _ _

private theorem rootCreateChain_digest {rk rk' : BitVec 256} {their : CryptoGames.LibsignalSession.PublicKey}
    {our : CryptoGames.LibsignalSession.PrivateKey} {ck : CryptoGames.LibsignalSession.ChainKey}
    (h : rootCreateChain compP0.C rk their our = .ok (rk', ck)) :
    IsCompSha256Digest (keyToBytes32 rk') := by
  unfold rootCreateChain CryptoGames.Ratchet.createChain at h
  dsimp only at h
  split at h
  · nomatch h
  · rename_i rk1 ck1 heq
    injection h with hpair
    injection hpair with hrk _
    subst hrk
    split at heq
    · nomatch heq
    · injection heq with hp
      have hrk1 : (CryptoGames.Ratchet.rootKdf compP0.C.F rk
          (compP0.C.X (CryptoGames.Ratchet.clampScalar our.bytes) their.bytes).toList).1 = rk1 :=
        congrArg Prod.fst hp
      rw [← hrk1, compP0_F_eq_F0]
      exact rootKdf_fst_digest _ _

private theorem ofU8_toU8 : ∀ (bs : HwBytes), ofU8 (toU8 bs) = bs
  | [] => rfl
  | b :: bs => by
    simp only [toU8, ofU8, List.map_cons]
    exact congrArg (b :: ·) (ofU8_toU8 bs)

private theorem signalPqxdh_fitBytesRef_eq_self {n : Nat} {bs : SignalPqxdh.Bytes}
    (h : bs.length = n) : SignalPqxdh.fitBytesRef n bs = bs := by
  subst h
  unfold SignalPqxdh.fitBytesRef
  rw [Nat.sub_self, List.replicate_zero, List.append_nil, List.take_of_length_le (Nat.le_refl _)]

private theorem signalPqxdh_sha256Pad_ge_64 (msg : SignalPqxdh.Bytes) :
    64 ≤ (SignalPqxdh.sha256Pad msg).length := by
  unfold SignalPqxdh.sha256Pad SignalPqxdh.encodeBitLen64BE
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    beq_iff_eq]
  split <;> omega

private theorem signalPqxdh_chunkBlocks_ne_nil (msg : SignalPqxdh.Bytes) :
    SignalPqxdh.chunkBlocks 64 (SignalPqxdh.sha256Pad msg) ≠ [] := by
  intro h
  have hl := congrArg List.length h
  unfold SignalPqxdh.chunkBlocks at hl
  simp only [List.length_map, List.length_range, List.length_nil] at hl
  have hge := signalPqxdh_sha256Pad_ge_64 msg
  omega

private theorem sha256Ref_digest (X : UnreachedPqxdhPrimitives) (msg : SignalPqxdh.Bytes) :
    IsCompSha256Digest (ofU8 (SignalPqxdh.sha256Ref (blockLevelPrims X compP0) msg)) ∧
      (ofU8 (SignalPqxdh.sha256Ref (blockLevelPrims X compP0) msg)).length = 32 := by
  unfold SignalPqxdh.sha256Ref
  dsimp only
  have hne := signalPqxdh_chunkBlocks_ne_nil msg
  rw [Symbolic.BugInjection.Proofs.Common443.CompRTag.foldl_eq_getLast _ _ _ hne]
  unfold SignalPqxdh.sha256Step
  dsimp only [blockLevelPrims]
  unfold CryptoVerification.E2E.sha256StateBytes
  have hlen_u8 : ∀ s b,
      (toU8 ((compP0.C.F s b).toList.flatMap (CryptoGames.HMAC.toBEBytes 4))).length = 32 :=
    fun s b => by simp only [toU8, List.length_map]; exact flatMap_toBEBytes4_length _
  rw [signalPqxdh_fitBytesRef_eq_self (hlen_u8 _ _), signalPqxdh_fitBytesRef_eq_self (hlen_u8 _ _),
      ofU8_toU8, compP0_F_eq_F0]
  exact ⟨F0_digest_tag_or_row _ _, flatMap_toBEBytes4_length _⟩

private theorem option_bind_peel {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : Option.bind o f = some y) : ∃ a, f a = some y := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, h⟩

private theorem acceptKeys_rootKey_digest (X : UnreachedPqxdhPrimitives)
    (inp : SignalPqxdh.AcceptKeysInput) (dk : SignalPqxdh.DRKey)
    (h : SignalPqxdh.Model.acceptKeys (modelPrims X compP0) inp = some dk) :
    IsCompSha256Digest (keyToBytes32 (bytesToKey32 (ofU8 dk.rootKey))) := by
  have hkey : ∀ m,
      IsCompSha256Digest (keyToBytes32 (bytesToKey32 (ofU8 (SignalPqxdh.sha256Ref (blockLevelPrims X compP0) m)))) := by
    intro m
    have ⟨hd1, hlen1⟩ := sha256Ref_digest X m
    rw [keyToBytes32_bytesToKey32_c _ hlen1]
    exact hd1
  have finish : ∀ secrets,
      some ((modelPrims X compP0).hkdfDerive96 secrets) = some dk →
      IsCompSha256Digest (keyToBytes32 (bytesToKey32 (ofU8 dk.rootKey))) := by
    intro secrets hs
    injection hs with hdk
    rw [← hdk]
    dsimp only [modelPrims, SignalPqxdh.hkdfDerive96Ref, SignalPqxdh.hkdfExpand96Ref,
      SignalPqxdh.hmacSha256Ref]
    have hsr : ∀ m, SignalPqxdh.sha256Ref
        { blockLevelPrims X compP0 with sha512 := SignalPqxdh.sha512Ref (blockLevelPrims X compP0) } m =
        SignalPqxdh.sha256Ref (blockLevelPrims X compP0) m := fun _ => rfl
    rw [hsr]
    exact hkey _
  unfold SignalPqxdh.Model.acceptKeys at h
  simp only [Bind.bind] at h
  obtain ⟨_, h⟩ := option_bind_peel h
  obtain ⟨_, h⟩ := option_bind_peel h
  obtain ⟨_, h⟩ := option_bind_peel h
  obtain ⟨_, h⟩ := option_bind_peel h
  obtain ⟨_, h⟩ := option_bind_peel h
  obtain ⟨_, h⟩ := option_bind_peel h
  obtain ⟨_, h⟩ := option_bind_peel h
  obtain ⟨_, h⟩ := option_bind_peel h
  split at h
  · obtain ⟨_, h⟩ := option_bind_peel h
    obtain ⟨_, h⟩ := option_bind_peel h
    obtain ⟨_, h⟩ := option_bind_peel h
    obtain ⟨_, h⟩ := option_bind_peel h
    exact finish _ h
  · obtain ⟨_, h⟩ := option_bind_peel h
    obtain ⟨_, h⟩ := option_bind_peel h
    obtain ⟨_, h⟩ := option_bind_peel h
    obtain ⟨_, h⟩ := option_bind_peel h
    exact finish _ h
  · exact absurd h (by simp)

private theorem takeSkippedKey_rootKey (their : CryptoGames.LibsignalSession.PublicKey)
    (c : BitVec 32) (r : RatchetState) :
    (Mut.exec (RatchetState.takeSkippedKey their c) r).2.rootKey = r.rootKey := by
  unfold RatchetState.takeSkippedKey
  simp only [mut_exec_bind, mut_exec_get]
  split
  · split
    · split
      · split
        · rfl
        · rfl
      · rfl
    · rfl
  · rfl

private theorem storeSkippedKey_rootKey (their : CryptoGames.LibsignalSession.PublicKey)
    (key : CryptoGames.LibsignalSession.MessageKeyGenerator) (r : RatchetState) :
    (Mut.exec (RatchetState.storeSkippedKey their key) r).2.rootKey = r.rootKey := by
  unfold RatchetState.storeSkippedKey
  simp only [mut_exec_bind, mut_exec_get]
  split
  · split
    · rfl
    · rfl
  · rfl

private theorem setReceiverChainKey_rootKey (their : CryptoGames.LibsignalSession.PublicKey)
    (ck : CryptoGames.LibsignalSession.ChainKey) (r : RatchetState) :
    (Mut.exec (RatchetState.setReceiverChainKey their ck) r).2.rootKey = r.rootKey := by
  unfold RatchetState.setReceiverChainKey
  simp only [mut_exec_bind, mut_exec_get]
  split
  · split
    · rfl
    · rfl
  · rfl

private theorem advanceChain_rootKey (F : ShaState → HwBytes → ShaState)
    (their : CryptoGames.LibsignalSession.PublicKey) (counter : BitVec 32) :
    ∀ (fuel : Nat) (ck : CryptoGames.LibsignalSession.ChainKey) (r : RatchetState),
      (Mut.exec (RatchetState.advanceChain F their counter fuel ck) r).2.rootKey = r.rootKey
  | 0, _, _ => rfl
  | fuel + 1, ck, r => by
    unfold RatchetState.advanceChain
    split
    · simp only [mut_exec_bind]
      have hs := storeSkippedKey_rootKey their (ck.messageKeys F) r
      cases h1 : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r with
      | mk res r1 =>
        rw [h1] at hs; dsimp only at hs
        cases res with
        | error e => exact hs
        | ok _ =>
          simp only [mut_exec_liftE]
          cases ck.nextChainKey F with
          | error e => exact hs
          | ok ck' => exact (advanceChain_rootKey F their counter fuel ck' r1).trans hs
    · rfl

private theorem consumeMessageKey_rootKey (F : ShaState → HwBytes → ShaState)
    (their : CryptoGames.LibsignalSession.PublicKey) (ck : CryptoGames.LibsignalSession.ChainKey)
    (counter : BitVec 32) (mt : CryptoGames.LibsignalSession.MessageType) (r : RatchetState) :
    (Mut.exec (RatchetState.consumeMessageKey F their ck counter mt) r).2.rootKey = r.rootKey := by
  unfold RatchetState.consumeMessageKey
  dsimp only
  split
  · simp only [mut_exec_bind]
    have hts := takeSkippedKey_rootKey their counter r
    cases h1 : Mut.exec (RatchetState.takeSkippedKey their counter) r with
    | mk res r1 =>
      rw [h1] at hts; dsimp only at hts
      cases res with
      | error _ => exact hts
      | ok opt => cases opt <;> simp [hts]
  · simp only [mut_exec_bind, mut_exec_get]
    split
    · rfl
    · simp only [mut_exec_bind]
      have hadv := advanceChain_rootKey F their counter (counter - ck.index).toNat ck r
      cases h1 : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) r with
      | mk res r1 =>
        rw [h1] at hadv; dsimp only at hadv
        cases res with
        | error _ => exact hadv
        | ok ck1 =>
          simp only [mut_exec_liftE]
          cases ck1.nextChainKey F with
          | error _ => exact hadv
          | ok ck2 =>
            dsimp only
            have hset := setReceiverChainKey_rootKey their ck2 r1
            cases h2 : Mut.exec (RatchetState.setReceiverChainKey their ck2) r1 with
            | mk res2 r2 =>
              rw [h2] at hset; dsimp only at hset
              cases res2 <;> exact hset.trans hadv

private theorem dhRatchetStep_rootKey (their : CryptoGames.LibsignalSession.PublicKey)
    (coins : BitVec 256) (r : RatchetState) (ck : CryptoGames.LibsignalSession.ChainKey)
    (r' : RatchetState)
    (h : Mut.exec (RatchetState.dhRatchetStep compP0.C their coins) r = (.ok ck, r')) :
    IsCompSha256Digest (keyToBytes32 r'.rootKey) := by
  unfold RatchetState.dhRatchetStep at h
  simp only [mut_exec_bind, mut_exec_get] at h
  cases hsc : r.senderChain with
  | none => rw [hsc] at h; simp at h
  | some sc =>
    rw [hsc] at h
    unfold RatchetState.takeRootKey at h
    simp only [mut_exec_bind, mut_exec_modifyGet, mut_exec_liftE] at h
    cases hrc1 : rootCreateChain compP0.C r.rootKey their sc.ratchetKey.privateKey with
    | error _ => rw [hrc1] at h; simp at h
    | ok p1 =>
      rcases p1 with ⟨nrk, rck⟩
      rw [hrc1] at h; dsimp only at h
      cases hrc2 : rootCreateChain compP0.C nrk their
          (CryptoGames.LibsignalSession.KeyPair.generate compP0.C coins).privateKey with
      | error _ => rw [hrc2] at h; simp at h
      | ok p2 =>
        rcases p2 with ⟨frk, sck⟩
        rw [hrc2] at h
        simp only [mut_exec_modify, mut_exec_pure, Prod.mk.injEq,
          Except.ok.injEq] at h
        rw [← h.2]
        exact rootCreateChain_digest hrc2

private theorem ensureReceiverChain_rootKey (their : CryptoGames.LibsignalSession.PublicKey)
    (coins : BitVec 256) (r : RatchetState) (ck : CryptoGames.LibsignalSession.ChainKey)
    (r' : RatchetState) (hr : IsCompSha256Digest (keyToBytes32 r.rootKey))
    (h : Mut.exec (RatchetState.ensureReceiverChain compP0.C their coins) r = (.ok ck, r')) :
    IsCompSha256Digest (keyToBytes32 r'.rootKey) := by
  unfold RatchetState.ensureReceiverChain at h
  simp only [mut_exec_bind, mut_exec_get, mut_exec_liftE] at h
  cases hf : r.findReceiverChainKey their with
  | error _ => rw [hf] at h; simp at h
  | ok opt =>
    rw [hf] at h
    cases opt with
    | some ck0 =>
      simp only [mut_exec_pure, Prod.mk.injEq] at h
      rw [← h.2]; exact hr
    | none => exact dhRatchetStep_rootKey their coins r ck r' h

private theorem tryDecryptFromRecord_rootKey
    {PQ PQC : Type} [Inhabited PQ] (spqr : CryptoGames.LibsignalSession.Spqr PQ PQC)
    (exp : Option HwBytes) (ct : SignalMessage) (mt : CryptoGames.LibsignalSession.MessageType)
    (rc : BitVec 256) (rec s' : SessionState PQ) (pt : HwBytes)
    (hr : IsCompSha256Digest (keyToBytes32 rec.rootKey))
    (h : SessionState.tryDecryptFromRecord compP0.C spqr exp ct mt rc rec = (.ok pt, s')) :
    IsCompSha256Digest (keyToBytes32 s'.rootKey) := by
  unfold SessionState.tryDecryptFromRecord at h
  split at h
  · nomatch h
  · cases hm : Mut.exec (SessionState.tryDecryptWithState compP0.C spqr exp ct mt rc) rec with
    | mk res updated =>
      rw [hm] at h
      cases res with
      | error _ => nomatch h
      | ok pt' =>
        injection h with _ hs'
        subst hs'
        unfold SessionState.tryDecryptWithState at hm
        simp only [mut_exec_bind] at hm
        unfold TripleRatchet.fromSessionState SessionState.takeRatchetState
          SessionState.takePqRatchetState at hm
        simp only [mut_exec_bind, mut_exec_modifyGet, mut_exec_get] at hm
        cases hrem : rec.remoteIdentity with
        | none => rw [hrem] at hm; simp at hm
        | some rem =>
          rw [hrem] at hm; simp only [mut_exec_pure] at hm
          set t0 : TripleRatchet PQ :=
            ⟨⟨rec.rootKey, rec.senderChain, rec.receiverChains, rec.previousCounter,
              CryptoGames.LibsignalSession.maxForwardJumps⟩, rec.pqRatchetState,
              rec.localIdentity, rem⟩
          cases hdec : Mut.exec (TripleRatchet.decrypt compP0.C spqr exp ct mt rc) t0 with
          | mk dres t1 =>
            rw [hdec] at hm
            simp only [mut_exec_liftE] at hm
            cases dres with
            | error _ => simp at hm
            | ok pt1 =>
              simp only [mut_exec_modify, Prod.mk.injEq] at hm
              rw [← hm.2]
              dsimp only [SessionState.clearUnacknowledgedPreKeyMessage,
                TripleRatchet.applyToSessionState]
              -- Now prove `IsCompSha256Digest (keyToBytes32 t1.ratchet.rootKey)`.
              unfold TripleRatchet.decrypt at hdec
              simp only [mut_exec_bind, mut_exec_onRatchet] at hdec
              cases henc : Mut.exec (RatchetState.ensureReceiverChain compP0.C ct.senderRatchetKey rc)
                  t0.ratchet with
              | mk eres r1 =>
                rw [henc] at hdec
                cases eres with
                | error _ => simp at hdec
                | ok ck =>
                  have hr1 := ensureReceiverChain_rootKey ct.senderRatchetKey rc t0.ratchet ck r1 hr henc
                  dsimp only at hdec
                  have hcm := consumeMessageKey_rootKey compP0.C.F ct.senderRatchetKey ck
                    ct.counter mt r1
                  cases hcon : Mut.exec (RatchetState.consumeMessageKey compP0.C.F ct.senderRatchetKey
                      ck ct.counter mt) r1 with
                  | mk cres r2 =>
                    rw [hcon] at hdec hcm; dsimp only at hcm
                    cases cres with
                    | error _ => simp at hdec
                    | ok mkg =>
                      simp only [mut_exec_get] at hdec
                      split at hdec
                      · simp at hdec
                      · split at hdec
                        · simp only [mut_exec_bind, mut_exec_pure] at hdec
                          split at hdec
                          · cases hdec
                          · split at hdec
                            · injection hdec with _ ht1
                              rw [← ht1]
                              dsimp only
                              rw [hcm]
                              exact hr1
                            · cases hdec
                        · cases hdec
                        · cases hdec

private theorem messageEncrypt_rootKey {PQ PQC : Type} [Inhabited PQ]
    (C : CryptoGames.LibsignalSession.Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (spqr : CryptoGames.LibsignalSession.Spqr PQ PQC)
    (addrs : Option HwBytes) (pt : HwBytes) (coins : PQC) (rec : SessionState PQ) :
    (SessionState.messageEncrypt C codec spqr addrs pt coins rec).2.rootKey = rec.rootKey := by
  unfold SessionState.messageEncrypt
  have hfrom : (Mut.exec OutgoingTripleRatchet.fromSessionState rec).2.rootKey = rec.rootKey := by
    unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState
    simp only [mut_exec_bind, mut_exec_get]
    cases rec.senderChain with
    | none => rfl
    | some sc =>
      simp only [mut_exec_bind, mut_exec_modifyGet, mut_exec_get]
      split
      · rfl
      · cases rec.remoteIdentity with
        | none => rfl
        | some rem => rfl
  cases hf : Mut.exec OutgoingTripleRatchet.fromSessionState rec with
  | mk r1 taken =>
    rw [hf] at hfrom; dsimp only at hfrom
    cases r1 with
    | error _ => rfl
    | ok sess =>
      dsimp only
      split
      · rfl
      · exact hfrom

/-- Every session reachable under `ReachablePqxdhSession compP0` has a `rootKey` whose 32 LE bytes
either start with `compTag4` or lie in `CompRI0TermInj.rowDigests`. -/
theorem rootKey_in_compSha256_of_reachable {me : LocalIdentity} {x : RecordExtras}
    {g : GhostState HwBytes} (h : ReachablePqxdhSession compP0 me x g) :
    IsCompSha256Digest (keyToBytes32 g.session.rootKey) := by
  induction h with
  | initiate X P me b t x g hi =>
    unfold CryptoVerification.E2E.initiateState at hi
    cases hacc : SignalPqxdh.Model.initiateKeys (modelPrims X compP0) _ with
    | none => rw [hacc] at hi; nomatch hi
    | some p =>
      rcases p with ⟨dk, hdr⟩
      rw [hacc] at hi; dsimp only at hi
      unfold initializeInitiatorSession at hi
      simp only [Bind.bind, Except.bind] at hi
      cases hrc : rootCreateChain compP0.C _ _ _ with
      | error _ => rw [hrc] at hi; nomatch hi
      | ok p2 =>
        rcases p2 with ⟨srk, sck⟩
        rw [hrc] at hi
        simp only [Pure.pure, Except.pure, Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.2]
        exact rootCreateChain_digest hrc
  | recvPrekey X P me k m rc x g pt hr =>
    unfold CryptoVerification.E2E.recvPrekeyState at hr
    cases htf : SignalMessage.tryFrom protoSignalCodec m.inner with
    | error _ => rw [htf] at hr; nomatch hr
    | ok inner =>
      rw [htf] at hr; dsimp only at hr
      split at hr
      · nomatch hr
      · cases hacc : SignalPqxdh.Model.acceptKeys (modelPrims X compP0) _ with
        | none => rw [hacc] at hr; nomatch hr
        | some dk =>
          rw [hacc] at hr; dsimp only at hr
          have hrk0 := acceptKeys_rootKey_digest X _ dk hacc
          cases hdec : SessionState.tryDecryptFromRecord compP0.C (pqxdhSpqrSession compP0)
              ((pqxdhSessionParams compP0).expectedAddrs P) inner .preKey rc _ with
          | mk res st =>
            rw [hdec] at hr
            cases res with
            | error e => cases e <;> nomatch hr
            | ok pt' =>
              injection hr with h1
              injection h1 with h2
              injection h2 with _ h3
              injection h3 with hg _
              rw [← hg]
              exact tryDecryptFromRecord_rootKey (pqxdhSpqrSession compP0) _ inner .preKey rc _ st pt'
                hrk0 hdec
  | @send _ _ g₀ m r _ _ ih =>
    unfold CryptoGames.LibsignalSession.Params.send
    have hme := messageEncrypt_rootKey (pqxdhSessionParams compP0).C
      (pqxdhSessionParams compP0).codec (pqxdhSessionParams compP0).spqr
      ((pqxdhSessionParams compP0).sendAddrs g₀.party) m r g₀.session
    split
    · rename_i msg s hm
      rw [hm] at hme; dsimp only at hme ⊢; rw [hme]; exact ih
    · exact ih
  | @recv _ _ g₀ g' c rc _ _ _ hrec ih =>
    unfold CryptoGames.LibsignalSession.Params.receive at hrec
    cases htf : SignalMessage.tryFrom (pqxdhSessionParams compP0).codec c with
    | error _ => rw [htf] at hrec; nomatch hrec
    | ok msg =>
      rw [htf] at hrec; dsimp only at hrec
      cases hdec : SessionState.tryDecryptFromRecord (pqxdhSessionParams compP0).C
          (pqxdhSessionParams compP0).spqr ((pqxdhSessionParams compP0).expectedAddrs g₀.party)
          msg .whisper rc g₀.session with
      | mk res s =>
        rw [hdec] at hrec
        cases res with
        | error _ => nomatch hrec
        | ok pt =>
          injection hrec with hpair
          injection hpair with hg' _
          rw [← hg']
          exact tryDecryptFromRecord_rootKey (pqxdhSpqrSession compP0) _ msg .whisper rc _ s pt
            ih hdec

private theorem not_inputsEquiv_send_of_unreachable_rootKey
    {i : Inputs} {st₀ : PqParty} {x₀ : RecordExtras} {g₀ : GhostState HwBytes}
    {m₀ : HwBytes} {r₀ : List.Vector (BitVec 8) 64}
    (hwf₀ : checkPartyWF compP0 st₀ = true)
    (hsess₀ : st₀.session = some (x₀, g₀))
    (hunreach₀ : rootKeyUnreachable g₀.session.rootKey = true)
    (heq₀ : InputsEquiv i (pqSendInputs compP0 st₀ m₀ r₀))
    {st : PqParty} {cmd : Cmd} {extra : List (String × HwBytes)} {coins stdin : HwBytes}
    (hwf : PqxdhPartyInSpecDomain compP0 st)
    (hcmd : match cmd with | .init _ d => d = bundleDir ∧ BundleFilesFlat extra | _ => extra = [])
    (heq : InputsEquiv i (pqInputs compP0 st cmd extra coins stdin)) : False := by
  have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
  cases cmd with
  | init _ _ =>
    have h0 : (some "send" : Option String) = some "init" := congrArg List.head? h.1; nomatch h0
  | recv _ =>
    have h0 : (some "send" : Option String) = some "recv" := congrArg List.head? h.1; nomatch h0
  | keygen _ _ =>
    have h0 : (some "send" : Option String) = some "keygen" := congrArg List.head? h.1; nomatch h0
  | send peer =>
    subst hcmd
    have hdir := (InputsInjAux.strip_coins_filesOf compP0 st₀ st r₀.toList coins h.2.2.2).2
    have hst := pqPartyEquiv_of_checkPartyWF hwf hwf₀ (fun p => (hdir p).symm)
    cases hs : st.session with
    | none =>
      have hrel := hst.session_rel; rw [hs, hsess₀] at hrel; cases hrel
    | some xg =>
      rcases xg with ⟨x, g⟩
      have hrel := hst.session_rel; rw [hs, hsess₀] at hrel
      cases hrel with
      | some hse =>
        dsimp only at hse
        obtain ⟨⟨g₁, hReach₁, _, hg₁s⟩, _, _⟩ := hwf.1 x g hs
        have hdig := rootKey_in_compSha256_of_reachable hReach₁
        rw [hg₁s, hse.session_eq] at hdig
        have hfalse := not_rootKeyUnreachable_of_digest hdig
        rw [hunreach₀] at hfalse
        cases hfalse

private theorem realHooksAgreeOnInput_of_unreachable_send
    {i : Inputs} {st₀ : PqParty} {x₀ : RecordExtras} {g₀ : GhostState HwBytes}
    {m₀ : HwBytes} {r₀ : List.Vector (BitVec 8) 64}
    (hwf₀ : checkPartyWF compP0 st₀ = true)
    (hsess₀ : st₀.session = some (x₀, g₀))
    (hunreach₀ : rootKeyUnreachable g₀.session.rootKey = true)
    (heq₀ : InputsEquiv i (pqSendInputs compP0 st₀ m₀ r₀)) :
    RealHooksAgreeOnInput compHooks0 i := by
  rw [← compHooks0_eq]
  refine ⟨fun st cmd extra coins stdin hwf hcmd heq =>
      False.elim (not_inputsEquiv_send_of_unreachable_rootKey hwf₀ hsess₀ hunreach₀ heq₀ hwf hcmd heq),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro _ st files b t _ _ _ heq
    have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
    have h0 : (some "send" : Option String) = some "init" := congrArg List.head? h.1; nomatch h0
  · intro st m coins hwf _ heq
    exact False.elim (not_inputsEquiv_send_of_unreachable_rootKey hwf₀ hsess₀ hunreach₀ heq₀
      (cmd := .send (CryptoVerification.SignalSession.partyAddress st.party.other))
      (extra := []) (coins := coins.toList) (stdin := m) hwf rfl heq)
  · intro st body rc _ _ heq
    have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
    have h0 : (some "send" : Option String) = some "recv" := congrArg List.head? h.1; nomatch h0
  · intro _ st body m rc _ _ _ heq
    have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
    have h0 : (some "send" : Option String) = some "recv" := congrArg List.head? h.1; nomatch h0
  · intro st x g body q rc _ _ _ _ _ heq
    have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
    have h0 : (some "send" : Option String) = some "recv" := congrArg List.head? h.1; nomatch h0

/-! ## 5. Call 0 Output File Validity and `RealHooksAgreeOnInput` for All 3 Calls -/

/-- Decidable check validating Call 0's output files `files0` against a concrete party state `st₀`
whose `rootKey` is unreachable under `compP0`. -/
def ValidPqCall0Files (st₀ : PqParty) (files0 : List (String × HwBytes)) : Bool :=
  files0.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files0).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  (match cliEvalAt (normalizePath aliceSessPath) none (scrubList files0) with
   | some rec_ => !rec_.isEmpty
   | none => false) &&
  (encodeDirFast compP0 st₀).all (fun f => decide (CliFilePath f.1)) &&
  sameCliEval (scrubList files0) (encodeDirFast compP0 st₀) &&
  checkPartyWF compP0 st₀ &&
  (st₀.party == .A) &&
  (match st₀.session with
   | none => false
   | some (_, g₀) => rootKeyUnreachable g₀.session.rootKey)

private theorem validPqCall0Files_unpack {st₀ : PqParty} {files0 : List (String × HwBytes)}
    (h : ValidPqCall0Files st₀ files0 = true) :
    (∀ x ∈ files0, CliFilePath x.1) ∧
    (∀ x ∈ scrubList files0, x.2.length < 2 ^ 31) ∧
    (match cliEvalAt (normalizePath aliceSessPath) none (scrubList files0) with
     | some rec_ => !rec_.isEmpty
     | none => false) = true ∧
    (∀ x ∈ encodeDirFast compP0 st₀, CliFilePath x.1) ∧
    sameCliEval (scrubList files0) (encodeDirFast compP0 st₀) = true ∧
    checkPartyWF compP0 st₀ = true ∧
    st₀.party = .A ∧
    ∃ x₀ g₀, st₀.session = some (x₀, g₀) ∧ rootKeyUnreachable g₀.session.rootKey = true := by
  unfold ValidPqCall0Files at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  refine ⟨fun x hx => of_decide_eq_true (List.all_eq_true.mp h1 x hx),
    fun x hx => of_decide_eq_true (List.all_eq_true.mp h2 x hx),
    h3,
    fun x hx => of_decide_eq_true (List.all_eq_true.mp h4 x hx),
    h5, h6, beq_iff_eq.mp h7, ?_⟩
  cases hs : st₀.session with
  | none => rw [hs] at h8; cases h8
  | some xg =>
    rcases xg with ⟨x₀, g₀⟩
    rw [hs] at h8
    exact ⟨x₀, g₀, rfl, h8⟩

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
      exact congrArg (fun v => extra.foldl _ v) (cliEvalAt_eq_of_sameCliEval hsame (normalizePath p))

private theorem coinsFile_cliFilePath (c : HwBytes) :
    ∀ x ∈ ([(coinsFile, c)] : List (String × HwBytes)), CliFilePath x.1 := by
  have h : decide (CliFilePath coinsFile) = true := by decide +kernel
  intro x hx
  rcases List.mem_singleton.mp hx with rfl
  exact of_decide_eq_true h

private theorem inputsEquiv_of_eq {i j j' : Inputs}
    (hj : j = j') (h : InputsEquiv i j') : InputsEquiv i j :=
  ⟨h.1.trans (congrArg Inputs.argv hj.symm),
   h.2.1.trans (congrArg Inputs.dirs hj.symm),
   h.2.2.1.trans (congrArg Inputs.stdin hj.symm),
   fun p => (h.2.2.2 p).trans
     (congrArg (fun x => filesOf x.files p) hj.symm)⟩

private def pqCoins1Vec : List.Vector (BitVec 8) 64 := fitVec 64 ssC1Coins

theorem realHooksAgreeOnInput_pqInp0 : RealHooksAgreeOnInput compHooks0 pqInp0 :=
  pqInp0_eq_hbInp0.symm ▸ realHooksAgreeOnInput_hbInp0

theorem realHooksAgreeOnInput_pqInp1 {st₀ : PqParty} {files0 : List (String × HwBytes)}
    (hValid0 : ValidPqCall0Files st₀ files0 = true) :
    RealHooksAgreeOnInput compHooks0 (pqInp1 files0) := by
  obtain ⟨hfp0, _, _, hfpEnc, hsame, hwf₀, hpartyA, x₀, g₀, hsess₀, hunreach₀⟩ :=
    validPqCall0Files_unpack hValid0
  have hfpScrub : ∀ x ∈ scrubList files0, CliFilePath x.1 :=
    fun x hx => hfp0 x (List.mem_of_mem_filter hx)
  have hargv : (pqInp1 files0).argv = (pqSendInputsFast compP0 st₀ pqC1Pt pqCoins1Vec).argv := by
    unfold pqInp1 pqSendInputsFast
    rw [hpartyA]
    rfl_kernel
  have hf_inp : (pqInp1 files0).files = scrubList files0 ++ [(coinsFile, ssC1Coins)] :=
    congrArg (scrubList files0 ++ ·) (by rfl_kernel : pqCall1.extra = [(coinsFile, ssC1Coins)])
  have hf_eq : (pqSendInputsFast compP0 st₀ pqC1Pt pqCoins1Vec).files =
      encodeDirFast compP0 st₀ ++ [(coinsFile, ssC1Coins)] :=
    congrArg (encodeDirFast compP0 st₀ ++ ·)
      (congrArg (fun c => [(coinsFile, c)]) (by rfl_kernel : pqCoins1Vec.toList = ssC1Coins))
  have heq : InputsEquiv (pqInp1 files0) (pqSendInputs compP0 st₀ pqC1Pt pqCoins1Vec) :=
    inputsEquiv_of_eq (pqSendInputs_eq_fast compP0 st₀ pqC1Pt pqCoins1Vec)
      ⟨hargv, rfl, rfl, fun p =>
        (congrArg (fun fs => filesOf fs p) hf_inp).trans
          ((filesOf_append_eq_of_sameCliEval hfpScrub hfpEnc (coinsFile_cliFilePath ssC1Coins) hsame p).trans
            (congrArg (fun fs => filesOf fs p) hf_eq.symm))⟩
  exact realHooksAgreeOnInput_of_unreachable_send hwf₀ hsess₀ hunreach₀ heq

private def pqBody2 : HwBytes := pqC2Msg.drop 1

private def pqDummyMsg : PreKeyMessageFields where
  regId := 0
  opkId := none
  spkId := 0
  kpkId := 0
  kyberCt := List.Vector.replicate 1568 0#8
  baseKey := List.Vector.replicate 32 0#8
  idPub := List.Vector.replicate 32 0#8
  inner := []

private def pqMsg2 : PreKeyMessageFields := (preKeyOfBody? pqBody2).getD pqDummyMsg

private def pqRc2 : BitVec 256 := bytesToKey32 ssC2Coins

theorem realHooksAgreeOnInput_pqInp2 : RealHooksAgreeOnInput compHooks0 pqInp2 := by
  rw [← compHooks0_eq]
  have heq : InputsEquiv pqInp2 (pqRecvInputs compP0 hbBob0 (wirePrekey :: pqBody2) pqRc2) :=
    inputsEquiv_of_eq (pqRecvInputs_eq_fast compP0 hbBob0 (wirePrekey :: pqBody2) pqRc2)
      ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel,
       fun p => congrArg (fun fs => filesOf fs p)
         (by rfl_kernel : pqInp2.files =
           (pqRecvInputsFast compP0 hbBob0 (wirePrekey :: pqBody2) pqRc2).files)⟩
  exact realHooksAgreeOnInput_of_pqRecvPrekey_none
    (st₀ := hbBob0) (body₀ := pqBody2) (m₀ := pqMsg2) (rc₀ := pqRc2)
    (by rfl_kernel) rfl (by rfl_kernel) heq (by rfl_kernel) (by rfl_kernel)

/-! ## 6. Direct-ELF Implementation Trace Assembly (`impl_half_pinned_of_three_calls_elf`) -/

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem pqInp0_eq_mkInp :
    pqInp0 = mkInp pqCall0 (ssAliceBaseFiles Witnesses.PqxdhKemSsOmittedCli.setup) := by
  simp [pqInp0, ssInp0, mkInp, pqCall0, ssCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem pqInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    pqInp1 files0 = mkInp pqCall1 (scrubList files0) := by
  simp [pqInp1, mkInp, pqCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem pqInp2_eq_mkInp :
    pqInp2 = mkInp pqCall2 (ssBobBaseFiles Witnesses.PqxdhKemSsOmittedCli.setup) := by
  simp [pqInp2, ssInp2, mkInp, pqCall2, ssCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

private theorem initTurn_eq_mkTurn :
    CliTurn.init (initDirs compI0 (compRecordsI0 Witnesses.PqxdhKemSsOmittedCli.setup)) =
      mkTurn (filesOf (ssAliceBaseFiles Witnesses.PqxdhKemSsOmittedCli.setup))
             (filesOf (ssBobBaseFiles Witnesses.PqxdhKemSsOmittedCli.setup)) [] false := by
  unfold CliTurn.init mkTurn
  refine cliTurn_mk_eq (funext fun p => ?_) rfl rfl
  simp only [initDirs,
    show (compRecordsI0 Witnesses.PqxdhKemSsOmittedCli.setup).alice = "alice" from rfl,
    show (compRecordsI0 Witnesses.PqxdhKemSsOmittedCli.setup).bob = "bob" from rfl]
  by_cases hpa : p = "alice"
  · subst hpa
    simp [commonFiles_alice_eq_ssAliceBaseFiles Witnesses.PqxdhKemSsOmittedCli.setup]
  · by_cases hpb : p = "bob"
    · subst hpb
      simp [hpa, bobFiles_eq_ssBobBaseFiles Witnesses.PqxdhKemSsOmittedCli.setup rfl rfl]
    · simp [hpa, hpb]

open Classical in
private theorem after_alice_mkTurn {aDir bDir outDir : DirectorySnapshot}
    {sent : List HwBytes} {c : CliCall} {out : HwBytes} (hp : c.party = "alice") :
    (mkTurn aDir bDir sent false).after (compRecordsI0 Witnesses.PqxdhKemSsOmittedCli.setup) c 0 out outDir =
      mkTurn (scrub outDir) bDir
        (sent ++ (match c.cmd with | .send _ => (sentBody out).toList | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch (compRecordsI0 Witnesses.PqxdhKemSsOmittedCli.setup)
      (mkTurn aDir bDir sent false) c) := by
    rintro ⟨_, hbob, _⟩
    have hab : ("alice" : String) = "bob" := hp.symm.trans hbob
    exact absurd hab (by decide)
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch (compRecordsI0 Witnesses.PqxdhKemSsOmittedCli.setup)
        (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]; simp only [hp]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqa : q = "alice" <;> simp [hqa]

private theorem pqPqRatchet_ok :
    (match sentBody pqC1Out, parsePreKeyWire pqC2Msg with
     | some b0, some q =>
       match SignalMessage.tryFrom protoSignalCodec b0,
             SignalMessage.tryFrom protoSignalCodec q.message with
       | .ok m0, .ok m1 => decide (m0.pqRatchet = m1.pqRatchet)
       | _, _ => false
     | _, _ => false) = true := by
  decide +kernel

private theorem pq_pqFromHonest :
    ∀ q, parsePreKeyWire pqC2Msg = some q →
      DY.Libsignal.Composed.Refinement.PqFromHonest (sentBody pqC1Out).toList q.message := by
  intro q hq
  have hok := pqPqRatchet_ok
  rw [hq] at hok
  cases hsb : sentBody pqC1Out with
  | none => rw [hsb] at hok; nomatch hok
  | some b0 =>
    rw [hsb] at hok; dsimp only at hok
    cases hm0 : SignalMessage.tryFrom protoSignalCodec b0 with
    | error _ => rw [hm0] at hok; nomatch hok
    | ok m0 =>
      rw [hm0] at hok
      cases hm1 : SignalMessage.tryFrom protoSignalCodec q.message with
      | error _ => rw [hm1] at hok; nomatch hok
      | ok m1 =>
        rw [hm1] at hok
        have hpq : m0.pqRatchet = m1.pqRatchet := of_decide_eq_true hok
        intro m hm
        rw [hm1] at hm; injection hm with hm_eq; subst hm_eq
        refine ⟨b0, ?_, m0, hm0, hpq⟩
        exact List.mem_singleton_self b0

section Ev0Eq
attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem pq_ev0_eq :
    runEventOf pqCall0 (some (0, [])) = pqEv0 := by
  have hHonBun : HonestBundleDir compI0 (compRecordsI0 Witnesses.PqxdhKemSsOmittedCli.setup)
      (ssBundle Witnesses.PqxdhKemSsOmittedCli.setup) := by
    rw [← honestPublicBundle_eq_ssBundle Witnesses.PqxdhKemSsOmittedCli.setup]
    exact honestBundleDir_honestPublicBundle compI0_cryptoEquationsHold
      (compRecordsI0_wf_of_plausible _ (by decide +kernel))
  have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
  have hbunEq : bunBytes = bundleFast := by rw [bunBytes_eq]; rfl
  unfold runEventOf runInput pqCall0 ssCall0
  dsimp only
  rw [hpbf, Option.map_some, Option.getD_some, pqBundle_blob_eq, ← hbunEq,
      Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunBytes_eq_hex,
      ← cliCoins0_eq_ssC0Coins,
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.nil_eq_hexBytes]
  rfl

end Ev0Eq

private theorem pq_ev1_eq :
    runEventOf pqCall1 (some (0, pqC1Out)) = pqEv1 := by
  unfold runEventOf runInput pqCall1
  dsimp only
  rw [pqC1Pt_eq_hex, ← pqEv1Out_eq_pqC1Out]
  rfl

private theorem pq_ev2_eq :
    runEventOf pqCall2 (some (0, pqC2Out)) = pqEv2 := by
  unfold runEventOf runInput pqCall2 ssCall2 pqC2Msg pqC2Out
  dsimp only
  rw [pqC1Pt_eq_hex, ← pqEv1Out_eq_pqC1Out]
  rfl

private theorem validPqCall0Files_alice_records_ne_none
    {st₀ : PqParty} {files0 : List (String × HwBytes)}
    (h : ValidPqCall0Files st₀ files0 = true)
    (bDir : DirectorySnapshot) (sent : List HwBytes) (bobOff : Bool) :
    ({ dirs := fun q => if q = "alice" then filesOf (scrubList files0)
                        else if q = "bob" then bDir else fun _ => none
       sent, bobOff } : CliTurn).records
      (compRecordsI0 Witnesses.PqxdhKemSsOmittedCli.setup) "alice" ≠ none := by
  obtain ⟨hfp0, _, hrec, _, _, _, _, _⟩ := validPqCall0Files_unpack h
  have hfpScrub : ∀ x ∈ scrubList files0, CliFilePath x.1 :=
    fun x hx => hfp0 x (List.mem_of_mem_filter hx)
  have hsp : DY.Libsignal.Composed.Refinement.Cli.sessionPathOf
      (compRecordsI0 Witnesses.PqxdhKemSsOmittedCli.setup) "alice" = aliceSessPath := by
    simp [DY.Libsignal.Composed.Refinement.Cli.sessionPathOf,
      DY.Libsignal.Composed.Refinement.Cli.peerOf,
      DY.Libsignal.Composed.Refinement.Cli.peerNameOf,
      show (compRecordsI0 Witnesses.PqxdhKemSsOmittedCli.setup).alice = "alice" from rfl,
      sessionFile_bobUuid_eq]
  have hnot_stdio : normalizePath aliceSessPath ∉
      CryptoVerification.SignalSession.stdioPaths.map normalizePath := by decide +kernel
  have hnot_empty : (normalizePath aliceSessPath).isEmpty = false := by decide +kernel
  have hf : filesOf (scrubList files0) aliceSessPath =
      cliEvalAt (normalizePath aliceSessPath) none (scrubList files0) := by
    rw [cliFilesOf_eq_evalAt hfpScrub]
    simp [hnot_stdio, hnot_empty]
  unfold CliTurn.records
  simp only [↓reduceIte, hsp, hf]
  cases hev : cliEvalAt (normalizePath aliceSessPath) none (scrubList files0) with
  | none => simp [hev] at hrec
  | some rec_ =>
    simp only [hev, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrec
    simp [hrec]

/-- Direct-ELF pinned `ImplHalf` for `PqxdhKemSsOmittedCli` from three concrete CLI runs. -/
theorem impl_half_pinned_of_three_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (st₀ : PqParty)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidPqCall0Files st₀ files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs pqInp0 = some (pqOut0 files0))
    (hRun1 : cliRunElf H addrs (pqInp1 files0) = some (pqOut1 files1))
    (hRun2 : cliRunElf H addrs pqInp2 = some (pqOut2 files2)) :
    (cliCompShapeElf addrs).ImplHalf
      (CliSetupMatchesPinned Witnesses.PqxdhKemSsOmittedCli.setup)
      H Witnesses.PqxdhKemSsOmittedCli.trace := by
  let w := Witnesses.PqxdhKemSsOmittedCli.setup
  have hPlaus : w.Plausible := by decide +kernel
  have hTor : TorsionShiftsRecorded compI0 w.torsionShifts := fun _ h => nomatch h
  have hFits := cliSetupMatchesPinned_compI0_of_plausible w hPlaus hTor
  have hwf := compRecordsI0_wf_of_plausible w hPlaus
  refine ⟨(compI0, compHooks0), compRecordsI0 w, hFits, ⟨hFits.2.1, hFits.2.2, rfl, rfl⟩, ?_, ?_⟩
  · have hHonBun : HonestBundleDir compI0 (compRecordsI0 w) (ssBundle w) := by
      rw [← honestPublicBundle_eq_ssBundle w]
      exact honestBundleDir_honestPublicBundle compI0_cryptoEquationsHold hwf
    have hAliceFp : ∀ x ∈ ssAliceBaseFiles w, CliFilePath x.1 := by
      rw [← commonFiles_alice_eq_ssAliceBaseFiles w]
      exact commonFiles_alice_cliFilePath compI0 (compRecordsI0 w)
    have hBobFp : ∀ x ∈ ssBobBaseFiles w, CliFilePath x.1 := by
      rw [← bobFiles_eq_ssBobBaseFiles w rfl rfl]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact commonFiles_bob_cliFilePath hwf.1 x h1
      · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
    have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles w)) := by
      rw [← commonFiles_alice_eq_ssAliceBaseFiles w]
      exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath compI0 (compRecordsI0 w))
        (commonFiles_alice_bounded compI0_cryptoEquationsHold hwf)
    have hBobBd : FilesBounded (filesOf (ssBobBaseFiles w)) := by
      rw [← bobFiles_eq_ssBobBaseFiles w rfl rfl]
      apply filesBounded_of_cliFilePaths
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_cliFilePath hwf.1 x h1
        · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_bounded compI0_cryptoEquationsHold hwf x h1
        · exact bobPreKeyFiles_bounded compI0_cryptoEquationsHold hwf rfl x h2
    obtain ⟨hfp0, hbd0, _, _, _, _, _, _⟩ := validPqCall0Files_unpack hValid0
    have hfpScrub : ∀ x ∈ scrubList files0, CliFilePath x.1 :=
      fun x hx => hfp0 x (List.mem_of_mem_filter hx)
    have hScrubBd : FilesBounded (filesOf (scrubList files0)) :=
      filesBounded_of_cliFilePaths hfpScrub hbd0
    let t0 := mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false
    rw [trace_eq_three, initTurn_eq_mkTurn]
    have hVal0 : ValidCall compI0 (compRecordsI0 w) t0 pqCall0 := by
      have hNoSess0 : t0.records (compRecordsI0 w) "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_eq_mkTurn]
        exact initDirs_alice_no_session compI0 (compRecordsI0 w)
      have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, pqCall0, ssCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor pqCall0 (t0.dirs "alice") pqInp0 := by
      rw [pqInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths pqCall0 (ssAliceBaseFiles w) hAliceFp
        (bundleFiles_cliFilePath (ssBundle w))
        (by rw [← commonFiles_alice_eq_ssAliceBaseFiles w]
            exact commonFiles_alice_bounded compI0_cryptoEquationsHold hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [pqCall0, ssCall0]; omega)
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles w)) [] false
    have hAfter0 : t0.after (compRecordsI0 w) pqCall0 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn rfl, scrub_filesOf_eq_filesOf_scrubList hfp0]
      rfl
    have hVal1 : ValidCall compI0 (compRecordsI0 w) t1 pqCall1 := by
      have hc1Len : ssC1Coins.length = 64 := by decide +kernel
      have hptLen : pqC1Pt.length < 2 ^ 32 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, pqCall1, t1, mkTurn]
      exact ⟨hc1Len, hptLen, hScrubBd, (fun h => nomatch h), Or.inl rfl, rfl, rfl, by decide,
        validPqCall0Files_alice_records_ne_none hValid0 (filesOf (ssBobBaseFiles w)) [] false⟩
    have hInp1 : InputsFor pqCall1 (t1.dirs "alice") (pqInp1 files0) := by
      rw [pqInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths pqCall1 (scrubList files0) hfpScrub
        (fun _ h => nomatch h) hbd0 (fun _ h => nomatch h)
        (by change ssC1Coins.length < 2 ^ 31; decide +kernel)
    let t2 := mkTurn (scrub (filesOf files1)) (filesOf (ssBobBaseFiles w))
      (sentBody pqC1Out).toList false
    have hAfter1 : t1.after (compRecordsI0 w) pqCall1 0 pqC1Out (filesOf files1) = t2 :=
      after_alice_mkTurn rfl
    have hCanon : checkCanonicalPreKey pqC2Msg = true := by decide +kernel
    have hStdin2 : checkRecvStdinBounded pqC2Msg = true := by decide +kernel
    have hVal2 : ValidCall compI0 (compRecordsI0 w) t2 pqCall2 := by
      have hba : ("bob" : String) ≠ "alice" := by decide
      have hc2Len : ssC2Coins.length = 32 := by decide +kernel
      have hHeadNe := canonicalPreKey_head_ne_whisper (canonicalPreKey_of_check hCanon)
      dsimp only [ValidCall, BobCallAllowed, pqCall2, ssCall2, t2]
      refine ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
        by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl, Or.inr ⟨rfl, Or.inl hHeadNe, pq_pqFromHonest⟩⟩
    have hba : ("bob" : String) ≠ "alice" := by decide
    have hInp2 : InputsFor pqCall2 (t2.dirs "bob") pqInp2 := by
      dsimp only [t2, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [pqInp2_eq_mkInp]
      exact inputsFor_of_cliFilePaths pqCall2 (ssBobBaseFiles w) hBobFp
        (fun _ h => nomatch h)
        (by rw [← bobFiles_eq_ssBobBaseFiles w rfl rfl]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded compI0_cryptoEquationsHold hwf x)
              (bobPreKeyFiles_bounded compI0_cryptoEquationsHold hwf rfl x))
        (fun _ h => nomatch h)
        (by change ssC2Coins.length < 2 ^ 31; decide +kernel)
    rw [← pq_ev0_eq, ← pq_ev1_eq, ← pq_ev2_eq]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0
      ⟨hRun0, realHooksAgreeOnInput_pqInp0⟩ ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1
      ⟨hRun1, realHooksAgreeOnInput_pqInp1 hValid0⟩ ?_
    rw [hAfter1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2
      ⟨hRun2, realHooksAgreeOnInput_pqInp2⟩ ?_
    exact CliTraces.done _
  · rw [trace_eq_three]
    exact invertsGuarded_of_noInverts rfl

end Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.ImplTrace
