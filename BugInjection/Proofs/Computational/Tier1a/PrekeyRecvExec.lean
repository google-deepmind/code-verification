/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.SessionEncode1
public import LibsignalBinary.Proofs.Protocol.SessionRecord1
public import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
public import LibsignalBinary.Proofs.Cli.Stores1
public import LibsignalBinary.Proofs.Cli.MainRunDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecStartup1
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.MainDeps
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Spqr.Gf16Accel
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.Tier1a.SingleCallExec
public import BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps
public import BugInjection.Proofs.Computational.Tier1a.RecvMutPure
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey
import LibsignalBinary.Proofs.Cli.MainRun
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import BugInjection.Proofs.Computational.Tier1a.FastPEParams
import BugInjection.Proofs.Computational.Tier1a.KyberFacts
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem

/-!
# Zero-Excuse Live-ELF PreKey Receive Driver (`PrekeyRecvExec`)

Image-free (`0` `GeneratedLean.BugInjectionMutant*`, `0` `Symbolic.*`, `0`
`SampleNttExcuseCtx`) whole-process `.gib2` `recv` PreKey execution driver
serving all 8 Tier 1a PreKey receive bugs:
`Bug03`, `SmallSubgroup`, `Bug31`, `Bug02`, `Bug19`, `Bug22`, `Bug33`, and
`WeakState`.

Key design points:
1. `spqrRecvNoHdrDomBool` + `spqrRecvNoHdrDom_of_bool_true`: `decide +kernel`
   discharger for `SpqrRecvNoDecaps.SpqrRecvNoHdrDom` using `sha256CompressFast`
   and `mlkem768Hybrid`.
2. `recvMutStoresSpqrOps`: sets `otrPqrValid := fun _ => False` so
   `otr_encrypt_coins_{ok,stuck,panic}` are 1-line vacuous (zero `SpqrSend`
   wiring needed on `recv`).
3. `cli_mutant_recv_prekey_runsTo`: generic `.gib2` driver parameterized over
   `pops`, `decDom`/`decEval`, `hproto_cb`, and `hdec_prekey_ok` (supporting
   clean `HandshakeDecryptPrekey`, `Bug33DecryptPrekey`, and
   `WeakStateDecryptPrekey` uniformly).
4. `cli_mutant_recv_prekey_cleanHrm_runsTo`: convenience wrapper discharging
   `hdec_prekey_ok` via `HandshakeDecryptPrekey.handshake_decrypt_prekey_ok`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec

open Arm64
open Arm64.Process (
  ElfImage ProcessOutcome STACK_BASE_MIN bytesOfString initFsState
)
open AtomSep (
  AbiCallOk Dfrac Entails GName MachineRegs Reaches SepPersistent SepProp
  StackBelow emp fsEntries memPool ptsTo ptsToU8 ptsToUninit
  pure_sepConj_elim_left regsOwn
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair MessageKeyGenerator MessageType
  OutgoingTripleRatchet PrivateKey PublicKey RatchetState ShaCompress
  SignalMessage SignalProtocolError TripleRatchet
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.E2E (
  PreKeyMessageFields ResponderPreKeySecrets keyPairOf pqxdhSpqrSession
  responderRecordExtras wirePrekey
)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem States decodeState msgPreamble recv spqrAuthApi spqrDeps spqrHkdfWith
  spqrPolyApi stateVersion
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome OutcomeMatchesProcess PqParty PqxdhPartyInSpecDomain
  cliProcessInputs cliRun filesOf fsView partyAddress pqRecvInputs realCrypto
  realPEParams realPqxdhPrims stdinCapBytes
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx CliStoresTraitSymPlacement LibsignalCliFullPlacement
  LibsignalCliStaticWritable cliAllLoadedCtx_to_mainCore
  cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OutgoingTripleRatchetOwn ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_init topStateTight_length_le
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliMainCoreLoadedCtx handshakeDecryptPrekeySym
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliHwStorageInv StoresState addressTextBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliExtProtocol CliProtocolModelOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliExtStoresSpqr CliStoresSpqrOps OtrValidAddrs coinsTapePad
  otrEncryptCoinsAtom otrEncryptCoinsSpec
)
open LibsignalBinary.Proofs.Cli.Stores1 (
  CliStoresTraitSymPlacement cliMainRunLeafDeps_mk
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmContracts CliHrmModelOps DirChanges HrmEval handshakeDecryptPrekeySpec
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  handshakeInitPhys handshakeInitSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeDecPrekeyDom handshakeDecPrekeyEval
  handshakeDecPrekeyPhys handshakeDecPrekeySlots handshakeDecPrekeyStack
  handshakeProcessPrekeyEval
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (
  HandshakeSmallPool handshakeSmallPool_of_mkMallocngIface
  handshakeSmallPool_withFrame
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded evalIsSelfSend
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ratchetPhys ratchetSlots)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  cliRunDom cliRunEval cliRunPhys cliRunSlots
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  CommitStoresValid commitStoresEntries mainValidPhys mainValidSlots
)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (CliStartupPlacement)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortRunEnv CliAbortTidEnv CliMainStartupCtx
  cliAbortRunEnv_with_fsEntries
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliMkMallocngGib2 cliShaHwStorageInv
)
open LibsignalBinary.Proofs.Cli.MainDeps (
  hrmStackMax hrmStack_bounds storesPollStack_le
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  isSameAccountBool_validPair serviceIdParse_validCliName
  validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  RcsSeedInv SessionDataBounded SessionDataParts chainsOk_of_hsEvalDhRatchetStep
  chainsOk_of_rcsSeedInv dirValidRead_pqInputsFor sessionDataBounded_of_parts
  sessionDataParts_bobInit
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  evalLoadSession_pqInputsFor storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  bundleFlat_nil cliExecEval cliExecPre defaultHrmModelOps
  mainValidPhys_default_le mainValidSlots_default_le nil_dirs_bundle
  pqCmd_argv_valid_for pqInputsFor_coins_entry pqInputsFor_files_loadable
  pqInputs_dirs_loadable sessDeserBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty
  pqInputsFor pqRecvInputsFor pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliKeyCodecPhys cliKeyCodecSlots cliOtrMaxPhys cliOtrMaxSlots cliProtocolOps
  cliSessCodecPhys cliSessCodecSlots cliStoresSpqrOps cli_otr_phys_le
  cli_otr_slots_le cli_phys_gib2_le cli_slots_gib2_le cli_stack_main_le
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ProtocolCoreSubCtxs cli_decode_varint_slow_of_nonProtocol
  cli_identity_key_decode_of_nonProtocol
  cli_identity_key_pair_try_from_of_nonProtocol
  cli_kem_pub_key_len_of_nonProtocol
  cli_pre_key_record_deserialize_of_nonProtocol
  cli_protocolExtWire_of_nonProtocol cli_protocol_addr_fmt_of_nonProtocol
  cli_public_key_eq_of_nonProtocol cli_public_key_serialize_of_nonProtocol
  cli_service_id_parse_of_nonProtocol
  cli_session_record_deserialize_of_nonProtocol
  cli_session_record_serialize_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full nonProtocol_to_core
  nonProtocol_to_runtime nonProtocol_to_wire
)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  cliAllLoadedCtx_to_mutantStartupCli
)
open BugInjection.Proofs.Computational.Tier1a.FastPEParams (
  sha256CompressFast sha256CompressFast_eq
)
open BugInjection.Proofs.Computational.Tier1a.SingleCallExec (
  cli_mutant_single_call_runsTo_gib2 mutantStartupPlacement_of_startup
  vacuous_decrypt_signal_ok vacuous_encrypt_ok vacuous_initiate_ok
)
open BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps (
  SpqrRecvNoHdrDom spqr_recv_noHdr_not_panic
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem (
  mlkem768Hybrid mlkem768Hybrid_eq
)

/-! ## 1. Fast Certified `SpqrRecvNoHdrDom` Checker -/

/-- Parameterized boolean decision procedure for `SpqrRecvNoHdrDom`. -/
noncomputable def spqrRecvNoHdrDomBoolAux (F : ShaCompress) (K : MlKem)
    (stBs msgBs : List (BitVec 8)) : Bool :=
  !(recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic &&
  match msgPreamble msgBs, decodeState (spqrDeps F K) stBs with
  | .ok mp, .ok pre =>
    let curVer : BitVec 8 := (stateVersion pre).toU8
    (mp.version == curVer) && (curVer != 0#8) &&
    (match pre.versionNegotiation with
     | some vn => !(mp.version < vn.minVersion.truncate 8)
     | none => true) &&
    (match pre.inner with
     | none => true
     | some pb =>
       match States.from_pb spqrPolyApi (spqrAuthApi F) pb with
       | .ok (.noHeaderReceived _) => true
       | .error _ => true
       | _ => false)
  | _, _ => true

/-- Fast boolean decision procedure for `SpqrRecvNoHdrDom` using
`sha256CompressFast` and `mlkem768Hybrid`. -/
noncomputable def spqrRecvNoHdrDomBool (stBs msgBs : List (BitVec 8)) : Bool :=
  spqrRecvNoHdrDomBoolAux sha256CompressFast mlkem768Hybrid stBs msgBs

theorem spqrRecvNoHdrDom_of_bool_true {stBs msgBs : List (BitVec 8)}
    (h : spqrRecvNoHdrDomBool stBs msgBs = true) :
    SpqrRecvNoHdrDom stBs msgBs := by
  unfold spqrRecvNoHdrDomBool at h
  rw [sha256CompressFast_eq, mlkem768Hybrid_eq] at h
  change spqrRecvNoHdrDomBoolAux realCrypto.F realPqxdhPrims.K stBs msgBs = true at h
  unfold spqrRecvNoHdrDomBoolAux at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  cases hmp : msgPreamble msgBs with
  | error _ => trivial
  | ok mp =>
    cases hdec : decodeState (spqrDeps realCrypto.F realPqxdhPrims.K) stBs with
    | error _ => trivial
    | ok pre =>
      rw [hmp, hdec] at h2
      dsimp only at h2 ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
      rcases h2 with ⟨⟨⟨hver, hnz⟩, hmin⟩, hinner⟩
      refine ⟨hver, hnz, ?_, ?_⟩
      · cases hvn : pre.versionNegotiation with
        | none => trivial
        | some vn =>
          rw [hvn] at hmin
          simpa using hmin
      · cases hin : pre.inner with
        | none => trivial
        | some pb =>
          rw [hin] at hinner
          dsimp only at hinner ⊢
          cases hfp : States.from_pb spqrPolyApi (spqrAuthApi realCrypto.F) pb with
          | error _ => trivial
          | ok st0 =>
            rw [hfp] at hinner
            cases st0 with
            | noHeaderReceived _ => trivial
            | _ => cases hinner

/-! ## 2. Vacuous `otr_encrypt_coins` & Receive-Only `CliStoresSpqrOps` / `CliHrmModelOps` -/

/-- `CliStoresSpqrOps` for receive-only drivers (`otrPqrValid := False`,
preserving identical numeric `.gib2` budgets to `cliStoresSpqrOps`). -/
noncomputable def recvMutStoresSpqrOps : CliStoresSpqrOps :=
  { cliStoresSpqrOps with
    otrPqrValid := fun _ => False
    spqrSendTerminates := fun _ _ => False }

/-- `CliHrmModelOps` with only `decPrekeyDom`/`decPrekeyEval` active (all other
arms vacuously `False`), preserving identical numeric `.gib2` budgets to
`defaultHrmModelOps`. -/
noncomputable def recvPrekeyOnlyHrmOps (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps)
    (decDom : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) → Prop)
    (decEval : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) →
      HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges ×
        DirChanges × DirChanges × DirChanges))
    (hrmStack : Nat) : CliHrmModelOps where
  initDom := fun _ _ _ _ _ _ _ _ _ _ => False
  initEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decPrekeyDom := decDom
  decPrekeyEval := decEval
  encDom := fun _ _ _ _ _ _ _ _ _ _ => False
  encEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decSignalDom := fun _ _ _ _ _ _ _ _ _ _ => False
  decSignalEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  initPhys := handshakeInitPhys pops sops
  initSlots := handshakeInitSlots pops sops
  hrmPhys := fun n => Nat.max (handshakeDecPrekeyPhys pops sops n)
    (ratchetPhys pops sops n)
  hrmSlots := fun n => Nat.max (handshakeDecPrekeySlots pops sops n)
    (ratchetSlots pops sops n)
  hrmStack := hrmStack

/-- Vacuous `otr_encrypt_coins_ok` when `sops.otrPqrValid := fun _ => False`. -/
theorem vacuous_otr_encrypt_coins_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sops : CliStoresSpqrOps)
    (hv : ∀ pqr, ¬ sops.otrPqrValid pqr)
    (sr sfp ptp lap rap np : BitVec 64) (dqp dqt : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (pt : List (BitVec 8))
    (ao : SepProp) (sa_opt : Option (List (BitVec 8))) (tape : List (BitVec 8))
    (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr otrEncryptCoinsAtom.id) ctx
      (otrEncryptCoinsSpec pl realCrypto.F realPqxdhPrims.K sops.otrPqrValid
        sops.spqrSendTerminates m.Heap m.Block sr sfp ptp lap rap np dqp dqt
        otr pt ao sa_opt tape pa sa (sops.otrPhys pt.length)
        (sops.otrSlots pt.length) sops.otrStack sops.otrEncryptEval
        sops.otrSendPre) := fun rb cap _ _ => by
  dsimp only [otrEncryptCoinsSpec]
  refine Reaches.mono_pre
    (P' := ⌜sops.otrPqrValid otr.pqrState⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sr 120 ∗
        OutgoingTripleRatchetOwn m.Block sfp .full otr ∗
        ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗
        CliHwStorageInv pl ∗ m.Heap pa sa))
    ?_ (Reaches.pure_left fun h => False.elim (hv otr.pqrState h))
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜rb.x0 = sr ∧ rb.x1 = sfp ∧ rb.x2 = ptp ∧
      rb.x3 = BitVec.ofNat 64 pt.length ∧ rb.x4 = lap ∧ rb.x5 = rap ∧
      sr.toNat % 8 = 0 ∧ sr.toNat + 120 ≤ 2 ^ 64 ∧
      sfp.toNat % 8 = 0 ∧ sfp.toNat + 200 ≤ 2 ^ 64 ∧
      ptp.toNat + pt.length < 2 ^ 64 ∧ pt.length < 2 ^ 30 ∧
      otr.pqrState.length ≤ 300000 ∧ sops.otrPqrValid otr.pqrState ∧
      otr.senderChainKey.index ≠ BitVec.allOnes 32 ∧
      sops.spqrSendTerminates otr.pqrState (coinsTapePad tape) ∧
      CryptoVerification.LibsignalSpqrV1.sendPanicsB
        (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        otr.pqrState (coinsTapePad tape) = false ∧
      sops.otrSendPre otr pt sa_opt (coinsTapePad tape) ∧
      sops.otrPhys pt.length ≤ pa ∧ sops.otrSlots pt.length ≤ sa⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sr 120 ∗
      OutgoingTripleRatchetOwn m.Block sfp .full otr ∗
      ptsTo ptp dqp pt ∗ ao ∗ CoinsState pl dqt np tape ∗
      CliHwStorageInv pl ∗ m.Heap pa sa)) ?_
  exact pure_sepConj_elim_left fun h =>
    AtomSep.pure_sepConj_intro_left h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 Entails.rfl

/-- Builds `CliExtStoresSpqr` for receive-only drivers with zero `SpqrSend` and
zero `SampleNttExcuseCtx` (`pops.spqrRecvTerminates = SpqrRecvNoHdrDom`). -/
theorem cli_recv_stores_spqr_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl) (hsyms : CliStoresTraitSymPlacement pl)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (inp : Inputs) (Q : Outcome → Prop) (sp0 tp : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) (featWord : BitVec 64)
    (hloaded_np : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_dirPut : LoadedCtx ⊢
      LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hloaded_ser : LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolSessionSerializeCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hexc_f : ¬ pops.allowSampleNttExcuse)
    (hspqr_term : pops.spqrRecvTerminates = SpqrRecvNoHdrDom)
    (hp_phys : pops.callPhys = cliProtocolOps.callPhys := by rfl)
    (hp_slots : pops.callSlots = cliProtocolOps.callSlots := by rfl)
    (hp_stk : pops.callStack = cliProtocolOps.callStack := by rfl) :
    let hplStart := cliStartupPlacement_of_full hfull
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 hplStart sp0 inp Q phdrAddr phnum γ
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) sp0 inp phdrAddr
      entryAddr tp phnum lseFlag featWord
    CliExtStoresSpqr onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
      recvMutStoresSpqrOps abortPre ∧
    LibsignalBinary.Proofs.Cli.MainRunDefs.CliMainRunLeafDeps onExit pl mainCtx m := by
  intro hplStart onExit m mainCtx
  have hload_proj : mainCtx ⊢ LoadedCtx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hnp_ctx : mainCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
    Entails.trans hload_proj hloaded_np
  have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl :=
    Entails.trans hnp_ctx (by unfold CliNonProtocolLoaded; sep_cancel)
  have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl := nonProtocol_to_runtime hnp_ctx
  have hw_ctx : mainCtx ⊢ WireLoadedCtx pl := nonProtocol_to_wire hnp_ctx
  have hm_ctx : mainCtx ⊢ m.Ctx := by
    dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
  have hioCtx : mainCtx ⊢ LibsignalBinary.Proofs.Cli.IoBase.IoLoadedCtx pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hcli_ctx)
      (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hpExt : LibsignalBinary.Proofs.Cli.ParseDefs.CliParseExtDeps onExit
      pl mainCtx m :=
    { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
      wire := cli_protocolExtWire_of_nonProtocol hplStart hrt hwire
        hloaded_np hloaded_prot.core
      decode_varint_slow_ok := cli_decode_varint_slow_of_nonProtocol
        hplStart hrt hwire hloaded_np hloaded_prot.core
      kem_pub_key_len_ok := cli_kem_pub_key_len_of_nonProtocol hplStart hrt
        hwire hloaded_np hloaded_prot.core
      service_id_parse_ok := cli_service_id_parse_of_nonProtocol hplStart
        hrt hwire hloaded_np hloaded_prot.core
      read_file_missing_ok := fun sr pp df dp ent pb =>
        LibsignalBinary.Proofs.Cli.Io.read_file_missing_sym_ok sr pp df dp
          ent pb hplStart.cliAll.io hioCtx
      read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
        LibsignalBinary.Proofs.Cli.Io.read_file_existing_sym_ok m sr pp df
          dp ent pb ct pa sa hplStart.cliAll.io hioCtx hm_ctx }
  have hsExt : LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresExtDeps
      onExit pl mainCtx m recvMutStoresSpqrOps.sessDec
      recvMutStoresSpqrOps.sessEnc recvMutStoresSpqrOps.sessDeserBounded
      recvMutStoresSpqrOps.sessSerBounded cliSessCodecPhys cliSessCodecSlots
      cliKeyCodecPhys cliKeyCodecSlots :=
    { runtime := hrt, runtimeCtx := hrt_ctx, mallocCtx := hm_ctx
      read_file_missing_ok := hpExt.read_file_missing_ok
      read_file_existing_ok := hpExt.read_file_existing_ok
      identity_key_decode_ok := cli_identity_key_decode_of_nonProtocol
        hplStart hloaded_prot.core
      public_key_eq_ok := cli_public_key_eq_of_nonProtocol hplStart hwire
        hloaded_np hloaded_prot.core
      public_key_serialize_ok := cli_public_key_serialize_of_nonProtocol
        hplStart hrt hloaded_np hloaded_prot.core
      identity_key_pair_try_from_ok :=
        cli_identity_key_pair_try_from_of_nonProtocol hplStart hrt hwire
          hloaded_np hloaded_prot
      session_record_deserialize_ok :=
        cli_session_record_deserialize_of_nonProtocol hplStart hrt hwire
          hloaded_np hloaded_prot
      session_record_serialize_ok :=
        cli_session_record_serialize_of_nonProtocol hplStart hrt hwire
          hloaded_np hloaded_prot hloaded_ser
      pre_key_record_deserialize_ok :=
        cli_pre_key_record_deserialize_of_nonProtocol hplStart hrt hwire
          hloaded_np hloaded_prot }
  have hintra := LibsignalBinary.Proofs.Cli.Stores1.cliStoresIntraDeps_mk
    hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
    (Entails.trans hload_proj hloaded_dirPut) hsExt
    (fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n
        pa sa hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
        hrt_ctx hm_ctx)
    (fun s sP dq bs pa sa hne =>
      LibsignalBinary.Proofs.Cli.Stores1.decode_kyber_pre_key_ok m
        hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
        s sP dq bs pa sa hne)
  have hstores := LibsignalBinary.Proofs.Cli.Stores.cliStoresContracts_of_intra
    hplStart.cliAll.stores hsyms (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
    hintra (storesPollStack_le m)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _)
  have hleaf := cliMainRunLeafDeps_mk
    hplStart.cliAll.parse (cliAllLoadedCtx_to_parse hcli_ctx) hpExt
    hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx) hsExt
    fun s dP nP dqD dqN d n pa sa =>
      LibsignalBinary.Proofs.Cli.Parse.path_stores_ok m s dP nP dqD dqN d n
        pa sa hplStart.cliAll.stores (cliAllLoadedCtx_to_stores hcli_ctx)
        hrt_ctx hm_ctx
  refine ⟨?_, hleaf⟩
  exact
    { runtime := hrt, runtimeCtx := hrt_ctx, wire := hwire, wireCtx := hw_ctx
      decode_varint_slow_ok := hpExt.decode_varint_slow_ok
      protocol_addr_fmt_ok := by
        rw [hp_phys, hp_slots, hp_stk]
        exact cli_protocol_addr_fmt_of_nonProtocol hplStart
          hplFmt hrt hloaded_np hloaded_fmt hloaded_prot.fmtPrimary
      fut_drop_noop_ok := hstores.fut_drop_noop_ok
      vt_load_session := hstores.vt_load_session
      vt_store_session := hstores.vt_store_session
      vt_get_id_kp := hstores.vt_get_id_kp
      vt_get_local_reg := hstores.vt_get_local_reg
      vt_save_identity := hstores.vt_save_identity
      vt_is_trusted_id := hstores.vt_is_trusted_id
      vt_get_identity := hstores.vt_get_identity
      vt_get_spk := hstores.vt_get_spk
      vt_get_opk := hstores.vt_get_opk
      vt_remove_opk := hstores.vt_remove_opk
      vt_get_kpk := hstores.vt_get_kpk
      vt_mark_kpk := hstores.vt_mark_kpk
      load_session_ok := hstores.load_session_ok
      store_session_ok := hstores.store_session_ok
      get_id_kp_ok := hstores.get_id_kp_ok
      get_local_reg_ok := hstores.get_local_reg_ok
      save_identity_ok := hstores.save_identity_ok
      is_trusted_id_ok := hstores.is_trusted_id_ok
      get_identity_ok := hstores.get_identity_ok
      get_spk_ok := hstores.get_spk_ok
      get_opk_ok := hstores.get_opk_ok
      remove_opk_ok := hstores.remove_opk_ok
      get_kpk_ok := hstores.get_kpk_ok
      mark_kpk_ok := hstores.mark_kpk_ok
      poll_load_session_ok := hstores.poll_load_session_ok
      poll_store_session_ok := hstores.poll_store_session_ok trivial
      poll_get_id_kp_ok := hstores.poll_get_id_kp_ok
      poll_get_local_reg_ok := hstores.poll_get_local_reg_ok
      poll_save_identity_ok := hstores.poll_save_identity_ok trivial
      poll_is_trusted_id_ok := hstores.poll_is_trusted_id_ok
      poll_get_identity_ok := hstores.poll_get_identity_ok
      poll_get_spk_ok := hstores.poll_get_spk_ok
      poll_get_opk_ok := hstores.poll_get_opk_ok
      poll_remove_opk_ok := hstores.poll_remove_opk_ok trivial
      poll_get_kpk_ok := hstores.poll_get_kpk_ok
      poll_mark_kpk_ok := hstores.poll_mark_kpk_ok trivial
      otr_encrypt_coins_ok := fun sr sfp ptp lap rap np dqp dqt otr pt ao
          sa_opt tape pa sa _ =>
        vacuous_otr_encrypt_coins_ok m recvMutStoresSpqrOps (fun _ h => h)
          sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa
      otr_encrypt_coins_stuck := fun hf => False.elim (hexc_f hf)
      otr_encrypt_coins_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ _ _ _ hval => False.elim hval
      spqr_recv_panic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ hpan hterm =>
        False.elim (spqr_recv_noHdr_not_panic (hspqr_term ▸ hterm) hpan) }

/-! ## 3. Generic Zero-Excuse Live-ELF PreKey Receive Drivers (`0-sorry`) -/

/-- General zero-excuse live-ELF PreKey `recv` execution driver over
`SingleCallExec.cli_mutant_single_call_runsTo_gib2`. Parameterized over `pops`,
`decDom`/`decEval`, `hproto_cb`, and `hdec_prekey_ok` so clean
`HandshakeDecryptPrekey`, `Bug33DecryptPrekey`, and `WeakStateDecryptPrekey`
all plug in directly with zero `SampleNttExcuseCtx`. -/
theorem cli_mutant_recv_prekey_runsTo {elf : ElfImage} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl) (hsyms : CliStoresTraitSymPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by decide)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (st : PqParty) (hparty : st.party = .B)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (body : List (BitVec 8)) (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (pops : CliProtocolModelOps)
    (hexc_f : ¬ pops.allowSampleNttExcuse)
    (hspqr_term : pops.spqrRecvTerminates = SpqrRecvNoHdrDom)
    (hp_phys : pops.callPhys = cliProtocolOps.callPhys := by rfl)
    (hp_slots : pops.callSlots = cliProtocolOps.callSlots := by rfl)
    (hp_stk : pops.callStack = cliProtocolOps.callStack := by rfl)
    (hp_cmP : pops.consumeMkPhys = cliProtocolOps.consumeMkPhys := by rfl)
    (hp_cmS : pops.consumeMkSlots = cliProtocolOps.consumeMkSlots := by rfl)
    (hp_srP : pops.spqrRecvPhys = cliProtocolOps.spqrRecvPhys := by rfl)
    (hp_srS : pops.spqrRecvSlots = cliProtocolOps.spqrRecvSlots := by rfl)
    (hp_tfP : pops.tryFromPhys = cliProtocolOps.tryFromPhys := by rfl)
    (hp_tfS : pops.tryFromSlots = cliProtocolOps.tryFromSlots := by rfl)
    (decDom : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) → Prop)
    (decEval : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      DirChanges → DirChanges → List (BitVec 8) →
      HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges ×
        DirChanges × DirChanges × DirChanges))
    (hpre :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps decDom decEval
        (hrmStackMax pops recvMutStoresSpqrOps)
      cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
        fs0.entries (keyToBytes32 rc) (wirePrekey :: body))
    (hcarve : ∀ s0 : State,
      elf.loadState (cliProcessInputs
        (pqRecvInputs realPEParams st (wirePrekey :: body) rc)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_np : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_dirPut : LoadedCtx ⊢
      LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hloaded_ser : LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolSessionSerializeCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hproto_cb :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps decDom decEval
        (hrmStackMax pops recvMutStoresSpqrOps)
      let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
        fs0 (keyToBytes32 rc) (wirePrekey :: body)
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs inp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
          s0.sp inp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
          entryAddr tp phnum lseFlag featWord
        let abortPre := CliAbortPre (CliAbortTidEnv pl (· = o) tp tdataBytes)
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          abortPre)
    (hdec_prekey_ok :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps decDom decEval
        (hrmStackMax pops recvMutStoresSpqrOps)
      let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
        fs0 (keyToBytes32 rc) (wirePrekey :: body)
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs inp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
          s0.sp inp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
          entryAddr tp phnum lseFlag featWord
        let abortTidEnv := CliAbortTidEnv pl (· = o) tp tdataBytes
        let abortPre := CliAbortPre abortTidEnv
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          abortPre →
        CliExtStoresSpqr onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          recvMutStoresSpqrOps abortPre →
        ∀ sr ct r l s id opk spk kpk nx dqC dqR dqL dqSk dqF dqT dqSp ent pm
          iA rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp_ pa sa,
          AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) mainCtx
            (handshakeDecryptPrekeySpec m hops (CliAbortRunEnv abortTidEnv)
              sr ct r l s id opk spk kpk nx dqC dqR dqL dqSk dqF dqT dqSp ent
              pm iA rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp_ pa sa))
    (hp_tfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (hp_tfEval : pops.signalMsgTryFromEval =
      CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec := by rfl)
    (hp_pksm : pops.allowPksmTryFrom := by trivial) :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps decDom decEval
      (hrmStackMax pops recvMutStoresSpqrOps)
    let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
      fs0 (keyToBytes32 rc) (wirePrekey :: body)
    CryptoVerification.SignalSession.CliRunsTo elf inp o ∧
    cliRun elf inp = some o := by
  intro inp fs0 hops o
  have _ := hndef_mc; have _ := hcap
  let sops := recvMutStoresSpqrOps
  let hrmStk := hrmStackMax pops sops
  let cmd := Cmd.recv (partyAddress .A)
  have hpair := validAddressPair_partyAddress
  have hdom' : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A)
      (partyAddress .B) st :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hother : st.party.other = .A := by rw [hparty]; rfl
  have hinp_raw : inp = pqInputsFor realPEParams (partyAddress .A)
      (partyAddress .B) st cmd [] (keyToBytes32 rc) (wirePrekey :: body) := by
    have h1 := LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor_partyAddress
      realPEParams st (wirePrekey :: body) rc
    have hA : addrOfParty (partyAddress .A) (partyAddress .B) st.party.other =
        partyAddress .A := by rw [hother]; rfl
    change pqRecvInputs realPEParams st (wirePrekey :: body) rc = _
    rw [← h1]; unfold pqRecvInputsFor; rw [hA]
  have hargv_ok := pqCmd_argv_valid_for (validCliAddress_of_pair hpair .A) cmd
    (Or.inr (Or.inr rfl))
  have hdirs_ok := pqInputs_dirs_loadable realPEParams st cmd []
    (keyToBytes32 rc) (wirePrekey :: body) nil_dirs_bundle
  have hfiles_ok := by
    have hrc_len : (keyToBytes32 rc).length = 32 := by simp [keyToBytes32]
    have hf := pqInputsFor_files_loadable hpair hdom' (cmd := cmd) (extra := [])
      (coins := keyToBytes32 rc) (stdin := wirePrekey :: body)
      (by intro _ h; cases h)
      (by rw [hrc_len]; decide)
    rwa [← hinp_raw] at hf
  have hcoins_ok :
      (initFsState (cliProcessInputs inp)).entries
        (normalizePath (AtomSep.cStringOfBytes
          LibsignalBinary.Proofs.Cli.MainExecDefs.coinsPathBytes)) =
        some (.file (keyToBytes32 rc)) := by
    rw [hinp_raw]
    exact pqInputsFor_coins_entry realPEParams hpair st cmd bundleFlat_nil
      (keyToBytes32 rc) (wirePrekey :: body)
  have hstdin : inp.stdin = wirePrekey :: body := by
    rw [hinp_raw]; rfl
  have hargv : inp.argv = cmd.argv := by
    rw [hinp_raw]; rfl
  have hphys_eq : cliRunPhys pops hops =
      cliRunPhys cliProtocolOps
        (defaultHrmModelOps cliProtocolOps cliStoresSpqrOps
          (hrmStackMax cliProtocolOps cliStoresSpqrOps)) := by
    funext n
    unfold cliRunPhys LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunInitPhys
      LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunSendPhys
      LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunRecvPhys
      hops recvPrekeyOnlyHrmOps defaultHrmModelOps
      LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps
      handshakeInitPhys handshakeDecPrekeyPhys ratchetPhys
    dsimp only [sops, recvMutStoresSpqrOps]
    rw [hp_phys, hp_cmP, hp_srP, hp_tfP]
  have hslots_eq : cliRunSlots pops hops =
      cliRunSlots cliProtocolOps
        (defaultHrmModelOps cliProtocolOps cliStoresSpqrOps
          (hrmStackMax cliProtocolOps cliStoresSpqrOps)) := by
    funext n
    unfold cliRunSlots LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunInitSlots
      LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunMsgSlots
      hops recvPrekeyOnlyHrmOps defaultHrmModelOps
      LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps
      handshakeInitSlots handshakeDecPrekeySlots ratchetSlots
    dsimp only [sops, recvMutStoresSpqrOps]
    rw [hp_slots, hp_cmS, hp_srS, hp_tfS]
  have hpa_ok : mainValidPhys (cliRunPhys pops hops) inp.stdin.length ≤ 2 ^ 30 := by
    rw [hphys_eq, hstdin]
    exact mainValidPhys_default_le cliProtocolOps cliStoresSpqrOps
      (hrmStackMax cliProtocolOps cliStoresSpqrOps) cliOtrMaxPhys
      cli_otr_phys_le cli_phys_gib2_le (wirePrekey :: body).length
  have hsa_ok : mainValidSlots (cliRunSlots pops hops) inp.stdin.length ≤ 130800 := by
    rw [hslots_eq, hstdin]
    exact mainValidSlots_default_le cliProtocolOps cliStoresSpqrOps
      (hrmStackMax cliProtocolOps cliStoresSpqrOps) cliOtrMaxSlots
      cli_otr_slots_le cli_slots_gib2_le (wirePrekey :: body).length
  have hstack_main : 143152 + pops.callStack + hops.hrmStack ≤ 6283264 := by
    dsimp only [hops, recvPrekeyOnlyHrmOps, hrmStackMax, sops,
      recvMutStoresSpqrOps]
    rw [hp_stk]
    exact cli_stack_main_le
  have hpre_inp : cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
      (keyToBytes32 rc) inp.stdin := by
    rw [hstdin]; exact hpre
  have hplStart := cliStartupPlacement_of_full hfull
  have hplMut := mutantStartupPlacement_of_startup hplStart
  have hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl :=
    Entails.trans hloaded_np (by unfold CliNonProtocolLoaded; sep_cancel)
  have hruns := cli_mutant_single_call_runsTo_gib2 (i := inp) hplMut htls
    hwf hentry hphdr hphent hphnum hbrk cmd
    (fun _ _ h => by dsimp only [cmd] at h; cases h)
    hargv (hargv ▸ hargv_ok.1) (hargv ▸ hargv_ok.2.1) hdirs_ok hfiles_ok hcoins_ok
    pops hops hpa_ok hsa_ok hstack_main hpre_inp hcarve
    (nonProtocol_to_core hloaded_np)
    (Entails.trans hloaded_cli cliAllLoadedCtx_to_mutantStartupCli)
    hwritable fun s0 hload γ lseFlag featWord hnz => by
      dsimp only
      rw [hstdin]
      let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hplStart s0.sp inp (· = o) phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
        entryAddr tp phnum lseFlag featWord
      let abortTidEnv := CliAbortTidEnv pl (· = o) tp tdataBytes
      let abortPre := CliAbortPre abortTidEnv
      have hload_proj : mainCtx ⊢ LoadedCtx := by
        dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
      have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl :=
        Entails.trans hload_proj hloaded_cli
      have hnp_ctx : mainCtx ⊢
          CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes :=
        Entails.trans hload_proj hloaded_np
      have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
        nonProtocol_to_runtime hnp_ctx
      have hm_ctx : mainCtx ⊢ m.Ctx := by
        dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
      have hproto := hproto_cb s0 hload γ lseFlag featWord hnz
      obtain ⟨hs, hleaf⟩ := cli_recv_stores_spqr_of_nonProtocol hfull hplFmt
        hsyms hrt hwire inp (· = o) s0.sp tp γ lseFlag featWord hloaded_np
        hloaded_dirPut hloaded_prot hloaded_ser hloaded_fmt pops abortPre hexc_f hspqr_term
        hp_phys hp_slots hp_stk
      have hrm : CliHrmContracts onExit pl mainCtx m hops
          (CliAbortRunEnv abortTidEnv) :=
        { initiate_ok := vacuous_initiate_ok m hops
            (fun _ _ _ _ _ _ _ _ _ _ h => h)
          decrypt_prekey_ok :=
            hdec_prekey_ok s0 hload γ lseFlag featWord hnz hproto hs
          encrypt_ok := vacuous_encrypt_ok m hops
            (fun _ _ _ _ _ _ _ _ _ _ h => h)
          decrypt_signal_ok := vacuous_decrypt_signal_ok m hops
            (fun _ _ _ _ _ _ _ _ _ _ h => h) }
      exact
        { placement := hplStart.cliAll
          loadedCtx := hcli_ctx
          mainCode := Entails.trans (nonProtocol_to_core hnp_ctx)
            (by unfold LibsignalBinary.Proofs.LinkBase.LibsignalCliCoreLoaded
                  LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx; sep_cancel)
          runtime := hrt
          runtimeCtx := hrt_ctx
          mallocCtx := hm_ctx
          address_ok := hleaf.cli_address_ok
          run_ok := fun sr cp sp ip np di df dt ent c st_ inp_ tp_ pa sa =>
            LibsignalBinary.Proofs.Cli.MainRun.cli_run_ok m pops hops hproto
              hleaf hrm hplStart.cliAll hcli_ctx hrt_ctx hm_ctx
              sr cp sp ip np di df dt ent c st_ inp_ tp_ pa sa
              hp_tfDom hp_tfEval hp_pksm }
  rw [hstdin] at hruns
  exact hruns

/-- Convenience wrapper around `cli_mutant_recv_prekey_runsTo` for mutants with
unmodified `libsignal_cli_handshake::decrypt_prekey` (`Bug03`, `SmallSubgroup`,
`Bug31`, `Bug02`, `Bug19`, `Bug22`). -/
theorem cli_mutant_recv_prekey_cleanHrm_runsTo {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl) (hsyms : CliStoresTraitSymPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by decide)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (st : PqParty) (hparty : st.party = .B)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (body : List (BitVec 8)) (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (pops : CliProtocolModelOps)
    (hexc_f : ¬ pops.allowSampleNttExcuse)
    (hspqr_term : pops.spqrRecvTerminates = SpqrRecvNoHdrDom)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hp_phys : pops.callPhys = cliProtocolOps.callPhys := by rfl)
    (hp_slots : pops.callSlots = cliProtocolOps.callSlots := by rfl)
    (hp_stk : pops.callStack = cliProtocolOps.callStack := by rfl)
    (hp_cmP : pops.consumeMkPhys = cliProtocolOps.consumeMkPhys := by rfl)
    (hp_cmS : pops.consumeMkSlots = cliProtocolOps.consumeMkSlots := by rfl)
    (hp_srP : pops.spqrRecvPhys = cliProtocolOps.spqrRecvPhys := by rfl)
    (hp_srS : pops.spqrRecvSlots = cliProtocolOps.spqrRecvSlots := by rfl)
    (hp_tfP : pops.tryFromPhys = cliProtocolOps.tryFromPhys := by rfl)
    (hp_tfS : pops.tryFromSlots = cliProtocolOps.tryFromSlots := by rfl)
    (hpre :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps
        (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
        (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
        (hrmStackMax pops recvMutStoresSpqrOps)
      cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
        fs0.entries (keyToBytes32 rc) (wirePrekey :: body))
    (hcarve : ∀ s0 : State,
      elf.loadState (cliProcessInputs
        (pqRecvInputs realPEParams st (wirePrekey :: body) rc)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_np : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_dirPut : LoadedCtx ⊢
      LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx pl)
    (hloaded_hrm : LoadedCtx ⊢ CliHrmLoadedCtx pl)
    (hloaded_try : LoadedCtx ⊢
      LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliTryDecryptCodeCtx pl)
    (hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hloaded_ser : LoadedCtx ⊢
      LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolSessionSerializeCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hproto_cb :
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps
        (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
        (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
        (hrmStackMax pops recvMutStoresSpqrOps)
      let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
        fs0 (keyToBytes32 rc) (wirePrekey :: body)
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs inp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
          s0.sp inp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
          entryAddr tp phnum lseFlag featWord
        let abortPre := CliAbortPre (CliAbortTidEnv pl (· = o) tp tdataBytes)
        CliExtProtocol onExit pl mainCtx m realCrypto.F realPqxdhPrims.K pops
          abortPre)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hp_tfDom : ∀ bs, pops.signalMsgTryFromDom bs := by intro _; trivial)
    (hp_tfEval : pops.signalMsgTryFromEval =
      CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec := by rfl)
    (hp_pksm : pops.allowPksmTryFrom := by trivial)
    (hmlkem : pops.allowMlKem := by trivial) :
    let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
      (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps)
      (hrmStackMax pops recvMutStoresSpqrOps)
    let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
      fs0 (keyToBytes32 rc) (wirePrekey :: body)
    CryptoVerification.SignalSession.CliRunsTo elf inp o ∧
    cliRun elf inp = some o :=
  cli_mutant_recv_prekey_runsTo hfull hplFmt hsyms hndef_mc htls hrt hwire hwf hentry
    hphdr hphent hphnum hbrk st hparty hdom body rc hcap pops hexc_f
    hspqr_term hp_phys hp_slots hp_stk hp_cmP hp_cmS hp_srP hp_srS hp_tfP hp_tfS
    _ _ hpre
    hcarve hloaded_np hloaded_dirPut hloaded_prot hloaded_ser hloaded_fmt hwritable hproto_cb
    (fun s0 _ γ lseFlag featWord _ hproto hs sr ct r l s id opk spk kpk nx
        dqC dqR dqL dqSk dqF dqT dqSp ent pm iA rn rd ln ld c1 c2 c3 c4 c5 c6
        c7 tp_ pa sa => by
      let inp := pqRecvInputs realPEParams st (wirePrekey :: body) rc
      let fs0 := initFsState (cliProcessInputs inp)
      let hops := recvPrekeyOnlyHrmOps pops recvMutStoresSpqrOps
        (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops
          recvMutStoresSpqrOps)
        (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops
          recvMutStoresSpqrOps)
        (hrmStackMax pops recvMutStoresSpqrOps)
      let o := cliExecEval (cliRunEval hops) (.recv (partyAddress .A))
        fs0 (keyToBytes32 rc) (wirePrekey :: body)
      let hplStart := cliStartupPlacement_of_full hfull
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hplStart s0.sp inp (· = o) phdrAddr phnum γ
      let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp inp phdrAddr
        entryAddr tp phnum lseFlag featWord
      have hload_proj : mainCtx ⊢ LoadedCtx := by
        dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
      have hhrm_ctx : mainCtx ⊢ CliHrmLoadedCtx pl :=
        Entails.trans hload_proj hloaded_hrm
      have htry_ctx : mainCtx ⊢
          LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliTryDecryptCodeCtx pl :=
        Entails.trans hload_proj hloaded_try
      have hnp_ctx := Entails.trans hload_proj hloaded_np
      have hw_ctx := nonProtocol_to_wire hnp_ctx
      have hrt_ctx := nonProtocol_to_runtime hnp_ctx
      have hm_ctx : mainCtx ⊢ m.Ctx := by
        dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
      have hpool_hs : HandshakeSmallPool _ pl mainCtx m :=
        handshakeSmallPool_withFrame
          (handshakeSmallPool_of_mkMallocngIface hplStart.full.mallocng
            _ _ _ _ _ 0#8 γ hplStart.cliAll.hrm hwire hhrm_ctx hw_ctx hrt_ctx
            hm_ctx)
          (cliShaHwStorageInv pl) hplStart.cliAll.hrm hwire hw_ctx hrt_ctx
      obtain ⟨_, hstk_dec, _⟩ := hrmStack_bounds m pops recvMutStoresSpqrOps
      exact LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey.handshake_decrypt_prekey_ok
        m hpool_hs realCrypto.F realPqxdhPrims.K pops recvMutStoresSpqrOps
        hops (CliAbortRunEnv (CliAbortTidEnv pl (· = o) tp tdataBytes))
        sr ct r l s id opk spk kpk nx dqC dqR dqL dqSk dqF dqT dqSp ent pm iA
        rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp_ pa sa
        hplStart.cliAll.hrm hndef_mc hhrm_ctx htry_ctx hm_ctx hproto hs rfl rfl
        (Nat.le_max_left _ _) (Nat.le_max_left _ _) hstk_dec
        ⟨emp, by
          rw [AtomSep.sepConj_emp]
          exact cliAbortRunEnv_with_fsEntries _ ent⟩
        hevict hcommit hmlkem)
    hp_tfDom hp_tfEval hp_pksm

end BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
