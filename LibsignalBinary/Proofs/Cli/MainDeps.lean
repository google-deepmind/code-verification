/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Stores1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSend -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.Parse
import LibsignalBinary.Proofs.Cli.Stores
import LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1
import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1
import LibsignalBinary.Proofs.Cli.SpqrSendChainPure
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0

/-!
# Whole-Crate `libsignal-cli` External Dependency Bundle & `Stores`/`SpqrSend` Wiring (`Cli.MainDeps`)

Defines the closed stack upper bounds (`spqrSendStackMax`, `otrEncryptStackMax`, `hrmStackMax`),
`concreteStoresSpqrOps`, `CliExternalSubsystemDeps`, and the intra-crate wiring constructors
`mkCliParseExtDeps`, `mkCliStoresExtDeps`, and `mkCliExtStoresSpqr` consumed by `Cli.Main` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainDeps

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk Reaches StackBelow regsOwn ptsToUninit false_elim
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress SignalMessage OutgoingTripleRatchet)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrDeps spqrHkdfWith recv)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (mlkem768Incremental_encaps1Total)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProstDecodeErrorInnerOwn ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (decodeVarintSlowCallSpec ProtocolExtWire)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  identityKeyDecodeSym publicKeyEqSym publicKeySerializeSym identityKeyPairTryFromSym
  sessionRecordDeserializeSym sessionRecordSerializeSym preKeyRecordDeserializeSym
  identityKeyDecodeSpec publicKeyEqSpec publicKeySerializeSpec identityKeyPairTryFromSpec
  sessionRecordDeserializeSpec sessionRecordSerializeSpec preKeyRecordDeserializeSpec
  CliStoresDirPutCtx CliStoresExtDeps CliStoresIntraDeps
)
open LibsignalBinary.Proofs.Cli.Stores1 (
  CliStoresTraitSymPlacement STORES_POLL_FIXED_PHYS STORES_POLL_FIXED_SLOTS
  STORES_SPK_POLL_PHYS STORES_SPK_POLL_SLOTS STORES_KPK_POLL_PHYS STORES_KPK_POLL_SLOTS
  storesSessPollPhys storesSessPollSlots storesKeyPollPhys storesKeyPollSlots storesPollStack
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  kemPublicKeyLengthSym serviceIdParseSym kemPublicKeyLengthSpec serviceIdParseSpec
  CliParseExtDeps
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  SpqrSendMlKemOk CliSpqrSendBudgets CliSpqrSendExtDeps SignalMessageBuilder MkgGenerator otrEncryptPureWith
)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (keysUnsampledArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (headerReceivedArmStack)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (sendChainCalleeStack)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (
  otrEncryptPhysNeed otrEncryptSlotsNeed otrEncryptStackNeed
)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (CliSpqrSendPanicExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSend (
  spqrSendPhysNeed spqrSendSlotsNeed spqrSendCalleeStack spqrSendStackNeed cliSpqrSendContracts_mk
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (spqrRecvSym)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  protocolAddressFmtSym protocolAddressFmtSpec CliStoresSpqrOps CliExtStoresSpqr
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_mainCore cliAllLoadedCtx_to_parse
  cliAllLoadedCtx_to_stores
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (handshakeInitStack)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (handshakeDecPrekeyStack)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ratchetStack)

/-! ## 1. Pure Allocator-Uniform Stack Bounds & `concreteStoresSpqrOps` -/

/-- Closed upper bound on `spqrSendStackNeed m B callocStack hookStack` across all `m`. -/
@[expose] def spqrSendStackMax (B : CliSpqrSendBudgets) (callocStack hookStack : Nat) : Nat :=
  let kuMax := Nat.max 32864 (Nat.max B.mlkemFromSeedStack
    (Nat.max B.authMacHdrStack (Nat.max B.encodeBytesStack B.nextChunkStack)))
  let hrMax := Nat.max 16384 (Nat.max callocStack (Nat.max B.mlkemEncaps1Stack
    (Nat.max B.hkdfToVecStack (Nat.max B.authUpdateStack (Nat.max B.encodeBytesStack B.nextChunkStack)))))
  let chMax := Nat.max 33120 (Nat.max B.chainFromVnStack (Nat.max B.chainAddEpochStack
    (Nat.max B.chainSendKeyStack (Nat.max B.msgSerializeStack B.statesIntoPbStack))))
  0x1f80 + Nat.max B.decodeStateStack (Nat.max B.statesFromPbStack (Nat.max (64 + B.nextChunkStack)
    (Nat.max kuMax (Nat.max hrMax (Nat.max (272 + hookStack) (Nat.max chMax 16384))))))

/-- Closed upper bound on `otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack)`. -/
@[expose] def otrEncryptStackMax (B : CliSpqrSendBudgets) (callocStack hookStack : Nat) : Nat :=
  640 + Nat.max (spqrSendStackMax B callocStack hookStack)
    (Nat.max B.fmtInnerStack
      (Nat.max B.ckMessageKeysStack
        (Nat.max B.mkgGenerateKeysStack
          (Nat.max (4336 + Nat.max 16384 B.aesInitStack)
            (Nat.max B.signalMsgNewStack (Nat.max B.ckNextChainKeyStack 16384))))))

/-- Closed upper bound covering `handshakeInitStack`, `handshakeDecPrekeyStack`, and `ratchetStack`. -/
@[expose] def hrmStackMax (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  Nat.max (105008 + 2 * pops.callStack + sops.pollStack)
    (49152 + pops.callStack + sops.pollStack + sops.otrStack)

/-- Concrete `CliStoresSpqrOps` wiring `Stores1` poll budgets and `SpqrSend` `otr` budgets. -/
@[expose] noncomputable def concreteStoresSpqrOps
    (sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (sessDeserBounded : List (BitVec 8) → Prop)
    (sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (B : CliSpqrSendBudgets)
    (sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat)
    (decodeMaxPhys decodeMaxSlots addEpochMaxPhys addEpochMaxSlots callocStack hookStack : Nat)
    (smBuild : ShaCompress → SignalMessageBuilder :=
      fun F => SignalMessage.new F protoSignalCodec)
    (mkgGen : ShaCompress → MkgGenerator :=
      fun F g s => g.generateKeys F s)
    (otrSendPre : OutgoingTripleRatchet (List (BitVec 8)) → List (BitVec 8) →
      Option (List (BitVec 8)) → List (BitVec 8) → Prop := fun _ _ _ _ => True) :
    CliStoresSpqrOps where
  sessDec := sessDec
  sessEnc := sessEnc
  sessDeserBounded := sessDeserBounded
  sessSerBounded := sessSerBounded
  otrPqrValid := TopStateTight realCrypto.F realPqxdhPrims.K
  spqrSendTerminates := SpqrSendSampleNttTerminates realCrypto.F
  otrSendPre := otrSendPre
  otrEncryptEval := fun F K otr ptext addrs tape =>
    otrEncryptPureWith F K (smBuild F) otr ptext addrs tape (mkgGen F)
  sessPollPhys := storesSessPollPhys sessCodecPhys
  sessPollSlots := storesSessPollSlots sessCodecSlots
  spkPollPhys := STORES_SPK_POLL_PHYS
  spkPollSlots := STORES_SPK_POLL_SLOTS
  kpkPollPhys := STORES_KPK_POLL_PHYS
  kpkPollSlots := STORES_KPK_POLL_SLOTS
  keyPollPhys := storesKeyPollPhys keyCodecPhys
  keyPollSlots := storesKeyPollSlots keyCodecSlots
  pollPhys := STORES_POLL_FIXED_PHYS
  pollSlots := STORES_POLL_FIXED_SLOTS
  pollStack := 50000
  otrPhys := otrEncryptPhysNeed B (spqrSendPhysNeed B decodeMaxPhys addEpochMaxPhys)
  otrSlots := otrEncryptSlotsNeed B (spqrSendSlotsNeed B decodeMaxSlots addEpochMaxSlots)
  otrStack := otrEncryptStackMax B callocStack hookStack

theorem storesPollStack_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : storesPollStack m ≤ 50000 := by
  unfold storesPollStack
  have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le
  simp only [Nat.max_def]; split_ifs <;> omega

private theorem nmax_le {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : Nat.max a b ≤ c := by
  change max a b ≤ c; omega
private theorem nmax_mono {a1 a2 b1 b2 : Nat} (h1 : a1 ≤ a2) (h2 : b1 ≤ b2) :
    Nat.max a1 b1 ≤ Nat.max a2 b2 := by
  change max a1 b1 ≤ max a2 b2; omega
private theorem le_nmax_l (a b : Nat) : a ≤ Nat.max a b := by change a ≤ max a b; omega
private theorem le_nmax_r (a b : Nat) : b ≤ Nat.max a b := by change b ≤ max a b; omega

theorem otrEncryptStackNeed_le_max {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) (callocStack hookStack : Nat) :
    otrEncryptStackNeed B m (spqrSendStackNeed m B callocStack hookStack) ≤
      otrEncryptStackMax B callocStack hookStack := by
  have hm := m.mallocStackNeed_le; have hr := m.reallocStackNeed_le; have hf := m.freeStackNeed_le
  have hm16 : m.mallocStackNeed ≤ 16384 := by omega
  have hr16 : m.reallocStackNeed ≤ 16384 := by omega
  have hf16 : m.freeStackNeed ≤ 16384 := by omega
  have hku : keysUnsampledArmStack m B ≤ Nat.max 32864 (Nat.max B.mlkemFromSeedStack
      (Nat.max B.authMacHdrStack (Nat.max B.encodeBytesStack B.nextChunkStack))) := by
    have hr64 : Nat.max 64 m.reallocStackNeed ≤ 16384 := nmax_le (by decide) hr16
    unfold keysUnsampledArmStack
    exact nmax_le (Nat.le_trans (by decide) (le_nmax_l _ _))
      (nmax_le (Nat.le_trans (le_nmax_l _ _) (le_nmax_r _ _))
        (nmax_le (Nat.le_trans (by omega) (le_nmax_l _ _))
          (nmax_le (Nat.le_trans (le_nmax_l _ _) (Nat.le_trans (le_nmax_r _ _) (le_nmax_r _ _)))
            (nmax_le (Nat.le_trans (by omega) (le_nmax_l _ _))
              (nmax_le (Nat.le_trans (le_nmax_l _ _) (Nat.le_trans (le_nmax_r _ _) (Nat.le_trans (le_nmax_r _ _) (le_nmax_r _ _))))
                (nmax_le (Nat.le_trans (le_nmax_r _ _) (Nat.le_trans (le_nmax_r _ _) (Nat.le_trans (le_nmax_r _ _) (le_nmax_r _ _))))
                  (Nat.le_trans (by omega) (le_nmax_l _ _))))))))
  have hhr : headerReceivedArmStack m B callocStack ≤ Nat.max 16384 (Nat.max callocStack
      (Nat.max B.mlkemEncaps1Stack (Nat.max B.hkdfToVecStack
        (Nat.max B.authUpdateStack (Nat.max B.encodeBytesStack B.nextChunkStack))))) := by
    unfold headerReceivedArmStack
    exact nmax_le (Nat.le_trans (by decide) (le_nmax_l _ _))
      (nmax_le (nmax_le (Nat.le_trans (by decide) (le_nmax_l _ _)) (Nat.le_trans (le_nmax_l _ _) (le_nmax_r _ _)))
        (nmax_le (Nat.le_trans (le_nmax_l _ _) (Nat.le_trans (le_nmax_r _ _) (le_nmax_r _ _)))
          (nmax_le (Nat.le_trans hm16 (le_nmax_l _ _))
            (nmax_le (Nat.le_trans (le_nmax_l _ _) (Nat.le_trans (le_nmax_r _ _) (Nat.le_trans (le_nmax_r _ _) (le_nmax_r _ _))))
              (nmax_le (Nat.le_trans (le_nmax_l _ _) (Nat.le_trans (le_nmax_r _ _) (Nat.le_trans (le_nmax_r _ _) (Nat.le_trans (le_nmax_r _ _) (le_nmax_r _ _)))))
                (nmax_le (Nat.le_trans (le_nmax_l _ _) (Nat.le_trans (le_nmax_r _ _) (Nat.le_trans (le_nmax_r _ _) (Nat.le_trans (le_nmax_r _ _) (Nat.le_trans (le_nmax_r _ _) (le_nmax_r _ _))))))
                  (nmax_le (Nat.le_trans (le_nmax_r _ _) (Nat.le_trans (le_nmax_r _ _) (Nat.le_trans (le_nmax_r _ _) (Nat.le_trans (le_nmax_r _ _) (Nat.le_trans (le_nmax_r _ _) (le_nmax_r _ _))))))
                    (Nat.le_trans hf16 (le_nmax_l _ _)))))))))
  have hch : sendChainCalleeStack m B ≤ Nat.max 33120 (Nat.max B.chainFromVnStack
      (Nat.max B.chainAddEpochStack (Nat.max B.chainSendKeyStack
        (Nat.max B.msgSerializeStack B.statesIntoPbStack)))) := by
    unfold sendChainCalleeStack
    exact nmax_le (Nat.le_trans (by omega) (le_nmax_l _ _))
      (nmax_le (Nat.le_trans (by omega) (le_nmax_l _ _)) (le_nmax_r _ _))
  have hsp : spqrSendStackNeed m B callocStack hookStack ≤ spqrSendStackMax B callocStack hookStack := by
    unfold spqrSendStackNeed spqrSendCalleeStack spqrSendStackMax; dsimp only
    exact Nat.add_le_add_left (nmax_mono (Nat.le_refl _) (nmax_mono (Nat.le_refl _)
      (nmax_mono (Nat.le_refl _) (nmax_mono hku (nmax_mono hhr (nmax_mono (Nat.le_refl _)
        (nmax_mono hch (nmax_le hm16 (by decide))))))))) 0x1f80
  have haes : 4336 + Nat.max 256 (Nat.max m.mallocStackNeed B.aesInitStack) ≤
      4336 + Nat.max 16384 B.aesInitStack :=
    Nat.add_le_add_left (nmax_le (Nat.le_trans (by decide) (le_nmax_l _ _)) (nmax_mono hm16 (Nat.le_refl _))) 4336
  unfold otrEncryptStackNeed otrEncryptStackMax
  exact Nat.add_le_add_left (nmax_mono hsp (nmax_mono (Nat.le_refl _) (nmax_mono (Nat.le_refl _)
    (nmax_mono (Nat.le_refl _) (nmax_mono haes
      (nmax_mono (Nat.le_refl _) (nmax_mono (Nat.le_refl _) hf16))))))) 640

theorem hrmStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) :
    handshakeInitStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hrmStackMax pops sops ∧
    handshakeDecPrekeyStack m pops sops ≤ hrmStackMax pops sops ∧
    ratchetStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hrmStackMax pops sops := by
  have hm := m.mallocStackNeed_le; have hr := m.reallocStackNeed_le; have hf := m.freeStackNeed_le
  unfold hrmStackMax handshakeInitStack handshakeDecPrekeyStack
    HandshakeTryDecrypt0.tryDecryptStackNeed ratchetStack
  exact ⟨Nat.le_trans (by omega) (le_nmax_l _ _),
    Nat.le_trans (by omega) (le_nmax_l _ _),
    Nat.le_trans (by omega) (le_nmax_r _ _)⟩

/-! ## 2. Unified External Dependency Bundle (`CliExternalSubsystemDeps`) & Subsystem Wiring -/

/-- Genuine cross-subsystem (`Runtime`, `Wire`, `Crypto`, `Spqr`, `Protocol`) contracts consumed by
`Cli` at a concrete `m : MallocngIface onExit pl`. -/
structure CliExternalSubsystemDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (B : CliSpqrSendBudgets) (sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat)
    (callocStack hookStack : Nat) (abortPre : SepProp)
    (smBuild : SignalMessageBuilder := SignalMessage.new F protoSignalCodec)
    (mkgGen : MkgGenerator := fun g s => g.generateKeys F s)
    (allowMlKem : Prop := True) : Prop where
  runtime : RuntimeSatisfiesModule pl
  runtimeCtx : ctx ⊢ RuntimeLoadedCtx pl
  wire : WireSatisfiesModule pl
  wireCtx : ctx ⊢ WireLoadedCtx pl
  protocolWire : ProtocolExtWire onExit pl ctx m
  protocol : CliExtProtocol onExit pl ctx m F K pops abortPre
  spqrSend : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild True mkgGen allowMlKem
  spqrSendPanic : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre True allowMlKem
  decode_varint_slow_ok : ∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr
        dqOuter dqData bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
          m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))
  kem_pub_key_len_ok :
    AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec
  service_id_parse_ok : ∀ sretPtr strPtr dqStr str,
    AbiCallOk onExit (pl.symAddr serviceIdParseSym) ctx (serviceIdParseSpec sretPtr strPtr dqStr str)
  protocol_addr_fmt_ok : ∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
    AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) ctx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack)
  identity_key_decode_ok : ∀ sretPtr slicePtr dq bs,
    AbiCallOk onExit (pl.symAddr identityKeyDecodeSym) ctx (identityKeyDecodeSpec m.Block sretPtr slicePtr dq bs)
  public_key_eq_ok : ∀ ptrA ptrB dqA dqB pkA pkB,
    AbiCallOk onExit (pl.symAddr publicKeyEqSym) ctx (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB)
  public_key_serialize_ok : ∀ pkPtr dqPk pk pa sa,
    AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx (publicKeySerializeSpec m pkPtr dqPk pk pa sa)
  identity_key_pair_try_from_ok : ∀ sretPtr slicePtr dq bs pa sa,
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dq bs pa sa keyCodecPhys keyCodecSlots)
  session_record_deserialize_ok : ∀ sretPtr slicePtr dq bs pa sa,
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) ctx
      (sessionRecordDeserializeSpec m sops.sessDec sops.sessDeserBounded sretPtr slicePtr dq bs pa sa
        sessCodecPhys sessCodecSlots)
  session_record_serialize_ok : ∀ sretPtr recPtr dq prev curr pa sa,
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializeSpec m sops.sessEnc sops.sessSerBounded sretPtr recPtr dq prev curr pa sa
        sessCodecPhys sessCodecSlots)
  pre_key_record_deserialize_ok : ∀ sretPtr slicePtr dq bs pa sa,
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dq bs pa sa keyCodecPhys keyCodecSlots)
  spqr_recv_panic :
    ∀ rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap,
      rb.sp.toNat % 16 = 0 → pops.callStack ≤ cap →
      rb.x0 = stPtr → rb.x1 = msgPtr → rb.x8 = sretPtr →
      stPtr ≠ 0#64 → stPtr.toNat % 8 = 0 → stPtr.toNat + 24 ≤ 2 ^ 64 →
      msgPtr ≠ 0#64 → msgPtr.toNat % 8 = 0 → msgPtr.toNat + 24 ≤ 2 ^ 64 →
      sretPtr ≠ 0#64 → sretPtr.toNat % 8 = 0 → sretPtr.toNat + 0x30 ≤ 2 ^ 64 →
      stBs.length ≤ 300000 → pops.trPqrValid stBs → msgBs.length ≤ 2097152 →
      (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = true →
      pops.spqrRecvTerminates stBs msgBs →
      pops.spqrRecvPhys ≤ pa → pops.spqrRecvSlots ≤ sa →
      Reaches onExit (pl.symAddr spqrRecvSym)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToUninit sretPtr 0x30 ∗ RustVecU8Own m.Block stPtr dqSt stBs ∗
          RustVecU8Own m.Block msgPtr dqMsg msgBs ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ abortPre)
        (fun _ => ⌜False⌝)

theorem mkCliParseExtDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {B : CliSpqrSendBudgets} {scp scs kcp kcs cs hs : Nat} {abortPre : SepProp}
    {smBuild : SignalMessageBuilder} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ext : CliExternalSubsystemDeps onExit pl ctx m F K pops sops B scp scs kcp kcs cs hs abortPre smBuild mkgGen allowMlKem) :
    CliParseExtDeps onExit pl ctx m :=
  have hioCtx : ctx ⊢ IoBase.IoLoadedCtx pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hctx)
      (by unfold ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
  { runtime := ext.runtime, runtimeCtx := ext.runtimeCtx, mallocCtx := hm
    wire := ext.protocolWire, decode_varint_slow_ok := ext.decode_varint_slow_ok
    kem_pub_key_len_ok := ext.kem_pub_key_len_ok, service_id_parse_ok := ext.service_id_parse_ok
    read_file_missing_ok := fun sr pp df dp ent pb => Io.read_file_missing_sym_ok sr pp df dp ent pb hpl.io hioCtx
    read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
      Io.read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa hpl.io hioCtx hm }

theorem mkCliStoresExtDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {B : CliSpqrSendBudgets} {scp scs kcp kcs cs hs : Nat} {abortPre : SepProp}
    {smBuild : SignalMessageBuilder} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ext : CliExternalSubsystemDeps onExit pl ctx m F K pops sops B scp scs kcp kcs cs hs abortPre smBuild mkgGen allowMlKem) :
    CliStoresExtDeps onExit pl ctx m sops.sessDec sops.sessEnc sops.sessDeserBounded
      sops.sessSerBounded scp scs kcp kcs :=
  have hioCtx : ctx ⊢ IoBase.IoLoadedCtx pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hctx)
      (by unfold ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
  { runtime := ext.runtime, runtimeCtx := ext.runtimeCtx, mallocCtx := hm
    read_file_missing_ok := fun sr pp df dp ent pb => Io.read_file_missing_sym_ok sr pp df dp ent pb hpl.io hioCtx
    read_file_existing_ok := fun sr pp df dp ent pb ct pa sa =>
      Io.read_file_existing_sym_ok m sr pp df dp ent pb ct pa sa hpl.io hioCtx hm
    identity_key_decode_ok := ext.identity_key_decode_ok
    public_key_eq_ok := ext.public_key_eq_ok
    public_key_serialize_ok := ext.public_key_serialize_ok
    identity_key_pair_try_from_ok := ext.identity_key_pair_try_from_ok
    session_record_deserialize_ok := ext.session_record_deserialize_ok
    session_record_serialize_ok := ext.session_record_serialize_ok
    pre_key_record_deserialize_ok := ext.pre_key_record_deserialize_ok }

/-- Generalized `CliExtStoresSpqr` assembly accepting any `CliStoresIntraDeps` (so mutants that
patch `Dir::put` can supply custom `dir_put_string_ok` / `dir_put_str_ok` without duplicating
`Stores` / `SpqrSend` wiring). -/
theorem mkCliExtStoresSpqr_of_intra {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {B : CliSpqrSendBudgets}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop}
    {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {scp scs kcp kcs dmp dms amp ams cs hs : Nat} {abortPre : SepProp}
    {smBuild : ShaCompress → SignalMessageBuilder}
    {mkgGen : ShaCompress → MkgGenerator}
    {otrSendPre : OutgoingTripleRatchet (List (BitVec 8)) → List (BitVec 8) →
      Option (List (BitVec 8)) → List (BitVec 8) → Prop}
    {allowMlKem : Prop}
    (hpl : CliAllPlacement pl) (hsyms : CliStoresTraitSymPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog_al : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ dmp)
    (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ dms)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ amp)
    (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ ams)
    (ext : CliExternalSubsystemDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K pops
      (concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams cs hs smBuild mkgGen otrSendPre)
      B scp scs kcp kcs cs hs abortPre (smBuild realCrypto.F) (mkgGen realCrypto.F) allowMlKem)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (hmlkem_exc : pops.allowSampleNttExcuse → allowMlKem := by intro _; trivial)
    (hmlkem_send : ∀ otr pt sa tape, otrSendPre otr pt sa tape →
      SpqrSendMlKemOk realCrypto.F allowMlKem otr.pqrState := by intro _ _ _ _ _; exact Or.inl trivial) :
    CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K pops
      (concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams cs hs smBuild mkgGen otrSendPre)
      abortPre := by
  let sops := concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams cs hs smBuild mkgGen otrSendPre
  have hsExt := mkCliStoresExtDeps hpl hctx hm ext
  have hstores := Stores.cliStoresContracts_of_intra hpl.stores hsyms (cliAllLoadedCtx_to_stores hctx)
    hsExt hintra (storesPollStack_le m) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _)
  have hspqr := cliSpqrSendContracts_mk m realCrypto.F realPqxdhPrims.K mlkem768Incremental_encaps1Total
    B dmp dms amp ams cs hs abortPre
    hpl.spqrSend (HrmSpecs.cliAllLoadedCtx_to_spqrSend hctx) ext.runtimeCtx hm
    ext.spqrSend ext.spqrSendPanic hdec_p hdec_s hadd_p hadd_s hlog_al
    (smBuild := smBuild realCrypto.F) (mkgGen := mkgGen realCrypto.F) (allowMlKem := allowMlKem)
  have hotr_stk := otrEncryptStackNeed_le_max m B cs hs
  exact
    { runtime := ext.runtime, runtimeCtx := ext.runtimeCtx, wire := ext.wire, wireCtx := ext.wireCtx
      decode_varint_slow_ok := ext.decode_varint_slow_ok
      protocol_addr_fmt_ok := ext.protocol_addr_fmt_ok
      fut_drop_noop_ok := hstores.fut_drop_noop_ok
      vt_load_session := hstores.vt_load_session, vt_store_session := hstores.vt_store_session
      vt_get_id_kp := hstores.vt_get_id_kp, vt_get_local_reg := hstores.vt_get_local_reg
      vt_save_identity := hstores.vt_save_identity, vt_is_trusted_id := hstores.vt_is_trusted_id
      vt_get_identity := hstores.vt_get_identity, vt_get_spk := hstores.vt_get_spk
      vt_get_opk := hstores.vt_get_opk, vt_remove_opk := hstores.vt_remove_opk
      vt_get_kpk := hstores.vt_get_kpk, vt_mark_kpk := hstores.vt_mark_kpk
      load_session_ok := hstores.load_session_ok, store_session_ok := hstores.store_session_ok
      get_id_kp_ok := hstores.get_id_kp_ok, get_local_reg_ok := hstores.get_local_reg_ok
      save_identity_ok := hstores.save_identity_ok, is_trusted_id_ok := hstores.is_trusted_id_ok
      get_identity_ok := hstores.get_identity_ok, get_spk_ok := hstores.get_spk_ok
      get_opk_ok := hstores.get_opk_ok, remove_opk_ok := hstores.remove_opk_ok
      get_kpk_ok := hstores.get_kpk_ok, mark_kpk_ok := hstores.mark_kpk_ok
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
      otr_encrypt_coins_ok := fun sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa haddr =>
        AbiCallOk.conseq
          (spec := SpqrSendExtDeps.otrEncryptCoinsSpec pl realCrypto.F realPqxdhPrims.K m.Heap m.Block
            sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa
            (sops.otrPhys pt.length) (sops.otrSlots pt.length)
            (otrEncryptStackNeed B m (spqrSendStackNeed m B cs hs)) (smBuild realCrypto.F) (mkgGen realCrypto.F) allowMlKem)
          hotr_stk
          (fun _ => by
            dsimp only [ExtDepsStoresSpqr.otrEncryptCoinsSpec, SpqrSendExtDeps.otrEncryptCoinsSpec, sops, concreteStoresSpqrOps]
            exact AtomSep.sepConj_mono_left _ (AtomSep.pure_elim fun
              ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ =>
              AtomSep.pure_intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
                hmlkem_send otr pt sa_opt (SpqrSendExtSpqrSpecs.coinsTapePad tape) h18, h19, h20⟩))
          (fun _ _ => Entails.rfl)
          (hspqr.otr_encrypt_coins_ok sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa haddr)
      otr_encrypt_coins_stuck := fun hexc rb sr sfp ptp lap rap np dqp dqt otr pt ao tape pa sa cap
          hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hsr1 hsr2 hsf1 hsf2 hpt1 hpt2 hotr_len hvalid hnt hp_in hs_in =>
        hspqr.otr_encrypt_coins_stuck (hmlkem_exc hexc) rb sr sfp ptp lap rap np dqp dqt otr pt ao tape pa sa cap
          hsp (Nat.le_trans hotr_stk hcap) hx0 hx1 hx2 hx3 hx4 hx5 hsr1 hsr2 hsf1 hsf2 hpt1 hpt2 hotr_len hvalid hnt hp_in hs_in
      otr_encrypt_coins_panic := fun rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa cap
          haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hsr1 hsr2 hsf1 hsf2 hpt1 hpt2 hotr_len hvalid ht hpan hpre hp_in hs_in =>
        hspqr.otr_encrypt_coins_panic rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa cap
          haddr hsp (Nat.le_trans hotr_stk hcap) hx0 hx1 hx2 hx3 hx4 hx5 hsr1 hsr2 hsf1 hsf2 hpt1 hpt2 hotr_len hvalid ht hpan hp_in hs_in
          (hmlkem_send otr pt sa_opt (SpqrSendExtSpqrSpecs.coinsTapePad tape) hpre)
      spqr_recv_panic := ext.spqr_recv_panic }

theorem mkCliExtStoresSpqr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {B : CliSpqrSendBudgets}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop}
    {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {scp scs kcp kcs dmp dms amp ams cs hs : Nat} {abortPre : SepProp}
    {smBuild : ShaCompress → SignalMessageBuilder}
    {mkgGen : ShaCompress → MkgGenerator}
    {otrSendPre : OutgoingTripleRatchet (List (BitVec 8)) → List (BitVec 8) →
      Option (List (BitVec 8)) → List (BitVec 8) → Prop}
    {allowMlKem : Prop}
    (hpl : CliAllPlacement pl) (hsyms : CliStoresTraitSymPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hdirPut : ctx ⊢ CliStoresDirPutCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog_al : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hdec_p : ∀ n, n ≤ 300000 → B.decodeStatePhys n ≤ dmp)
    (hdec_s : ∀ n, n ≤ 300000 → B.decodeStateSlots n ≤ dms)
    (hadd_p : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ amp)
    (hadd_s : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ ams)
    (ext : CliExternalSubsystemDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K pops
      (concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams cs hs smBuild mkgGen otrSendPre)
      B scp scs kcp kcs cs hs abortPre (smBuild realCrypto.F) (mkgGen realCrypto.F) allowMlKem)
    (hmlkem_exc : pops.allowSampleNttExcuse → allowMlKem := by intro _; trivial)
    (hmlkem_send : ∀ otr pt sa tape, otrSendPre otr pt sa tape →
      SpqrSendMlKemOk realCrypto.F allowMlKem otr.pqrState := by intro _ _ _ _ _; exact Or.inl trivial) :
    CliExtStoresSpqr onExit pl ctx m realCrypto.F realPqxdhPrims.K pops
      (concreteStoresSpqrOps sessDec sessEnc sessDeserBounded sessSerBounded B scp scs kcp kcs dmp dms amp ams cs hs smBuild mkgGen otrSendPre)
      abortPre :=
  have hpExt := mkCliParseExtDeps hpl hctx hm ext
  have hsExt := mkCliStoresExtDeps hpl hctx hm ext
  have hintra := Stores1.cliStoresIntraDeps_mk hpl.stores (cliAllLoadedCtx_to_stores hctx) hdirPut hsExt
    (fun s dP nP dqD dqN d n pa sa =>
      Parse.path_stores_ok m s dP nP dqD dqN d n pa sa hpl.stores (cliAllLoadedCtx_to_stores hctx) ext.runtimeCtx hm)
    (fun s sP dq bs pa sa hne =>
      Stores1.decode_kyber_pre_key_ok m hpl.parse (cliAllLoadedCtx_to_parse hctx) hpExt s sP dq bs pa sa hne)
  mkCliExtStoresSpqr_of_intra hpl hsyms hctx hm hlog_al hdec_p hdec_s hadd_p hadd_s ext hintra hmlkem_exc hmlkem_send

end LibsignalBinary.Proofs.Cli.MainDeps
