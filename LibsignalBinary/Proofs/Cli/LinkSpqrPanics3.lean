/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanics1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.MsgCodecDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.TopApiPreambleBase
import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
import LibsignalBinary.Proofs.Spqr.ChainFromVn
import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers
import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5SpqrTopRecvDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR `spqr::recv` Top-Level Panic Contract (`Cli.LinkSpqrPanics3`)

ProofLib V5 (`CliV5SpqrTopRecvDecomp`) verification of `spqrRecvSym` (`spqr::recv`) on all reachable
`TopStateTight` panic branches (`.greater`, `.v1States`, `.v1Chain`) given `SpqrTopApiDeps` and
callee panic contracts in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanics3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails MachineRegs SepPersistent SepProp
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_va_bound
)
open AtomSep.ABI.V2 (
  AbiVal CallSig CallSpec FnSpecAt RegLoc abiCallOk_of_fnSpecAt fnSpecAt_of_abiCallOk
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded TargetRef)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chain ChainPB Direction Epoch EpochSecret Message MlKem MsgPreamble
  PqRatchetState PqRatchetStatePB States V1Recv V1State VersionNegotiationPB
  chainFrom decodeState decodeVarintLoop decode_varint msgPreamble recv
  spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi
)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk)
open CryptoVerification.SpqrV1Sync.SendTotal (BOk RecvSmallTight)
open CryptoVerification.SpqrV1Sync.TopSync (topPb vnOf)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopWitness TopStateTightW TopStateTight
)
open LibsignalBinary.Proofs.Spqr.Defs (
  spqrRecvSym spqrDecodeStateSym spqrStatesFromPbSym spqrChainFromPbSym spqrChainAddEpochSym
  extMemcpySym vecNoneNicheWord
  SpqrByteVecOwn ChainOwn ChainPBOwn OptChainPBOwn VersionNegotiationPBOwn
  OptVersionNegotiationPBOwn ChainResultOwn MessageOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  chainNewAtom chainFromAtom chainRecvKeyAtom EpochSecretOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word V1StatePBOwn OptPqRatchetInnerPBOwn
  PqRatchetStatePBOwn PqRatchetStateResultOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn StatesResultOwn statesFromPbSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvAtom statesRecvAtom StatesRecvResultOwn)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (
  messageDeserializeCt1AckByteSpec MessageOwnCt1AckByte MessageDeserializeOutOwnCt1AckByte
)
open LibsignalBinary.Proofs.Spqr.StatesRecv (statesRecvCt1AckByteSpec)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  SpqrTopApiPlacement SpqrTopApiCodeCtx msgDeserializeAtom
  chainFromPbSpec chainNewSpec chainFromSpec chainAddEpochSpec OptVnRefOwn
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (SpqrTopApiDeps)
open LibsignalBinary.Proofs.Spqr.TopApiPreambleBase (
  varint_acc_step_eq bv64_ofNat_sub bv64_ofNat_add bv64_ofNat_eq_iff
  lsr32_eq_zero_iff mvn_add_rem decodeVarint_done_of_bit7_false
  decodeVarint_err_of_bit7_true_at_max decodeVarintLoop_step_of_bit7_true_lt
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable relocatable_emp relocatable_ptsTo relocatable_ptsToU8
  relocatable_ptsToU16 relocatable_ptsToU32 relocatable_ptsToU64 relocatable_pad
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn
  relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  ptsToUninit_split2
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (
  relocatable_optVersionNegotiationPBOwn relocatable_optChainPBOwn
  relocatable_v1StatePBOwn relocatable_pqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ChainFromVn (vnOwn_split_some detach_chainOwn_88)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  relocatable_unchunkedKeysUnsampledOwn relocatable_unchunkedHeaderSentOwn
  relocatable_unchunkedHeaderReceivedOwn relocatable_epochSecretOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  relocatable_polyEncoderTag64Own relocatable_unchunkedNoHdrOwn
  relocatable_unchunkedEkSentOwn relocatable_unchunkedEkSentCt1Own
  relocatable_unchunkedCt1SentOwn relocatable_unchunkedCt2SentOwn
  relocatable_chunkedHeaderSentOwn relocatable_chunkedCt1RecvOwn
  relocatable_chunkedEkSentCt1Own relocatable_chunkedCt2SampledOwn
)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2 (
  statesRecvCt1AckBytePanicSpec statesWf_of_bok
)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanics1 (
  TopRecvPanicCase topStateTight_recv_panic_cases
  chainRecvKeyPanicBudgetSpec spqrRecvPanicBranchCost
  spqrRecvPanicStackNeed spqrRecvPanicSpec
)
open ProofLib.V4 (AllocaId BlockId CallConv CallConvId SymId Val V4CallSpec W envGetList wpBlockTerm wpOps)
open ProofLib.Core.V5 (MidFn MidProg progArch wpProgCall)
open ProofLib.Arm64.V4 (
  Arm64AtomCalleeDesc Arm64EnvCtx Arm64Loc FrameChunksAbLayout AtomLiveVeneersLoaded
  arm64V4Arch atomLiveVeneersLoaded_of_relocs callConvToCallSig? isLiveAtomOffset
  readCallConvArgs readCallConvRets
)
open ProofLib.Arm64.V4.V4CallSpec (toCallSpec toAbiSpec toCallSpec_toAbiSpec_eq)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  arm64ExtSound_empty arm64ExtSound_withCallFam
  arm64ProgLinked_add arm64ProgLinked_empty
  arm64WpProgOps_call_ext arm64WpProgOps_call_ext_bupd
  fnSpecAt_of_wpProgCall_ctx
)
open GeneratedLean.VDec.CliV5SpqrTopRecvDecomp (
  cliSpqrTopRecv_cc cliSpqrTopRecv_ccTable cliSpqrTopRecv_hints
  cliSpqrTopRecv_l2 cliSpqrTopRecv_lowerSoundWith_liveVeneers
)
open scoped LibsignalBinary.Proofs.Common.FastSep

/-! ## 1. V5 `CallSpec` Bridges, Live Veneers, & External Callee Family (`PanicEnv`) -/

private theorem fnSpecAt_of_v4Spec_dep {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc} {sn : Nat}
    {sig : CallSig} {v4s : V4CallSpec SepProp} (abi : MachineRegs → AbiSpec)
    (hSig : callConvToCallSig? cc sn .sysv = some sig) (hFlav : sig.flavor = .sysv)
    (hStack : ∀ rb, (abi rb).stackNeed ≤ sn)
    (hPre : ∀ rb : MachineRegs, v4s.pre (readCallConvArgs cc rb) ⊢ (abi rb).pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      (abi rb).post rb rb' ⊢ v4s.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : ∀ rb, AbiCallOk onExit entry ctx (abi rb)) :
    ctx ⊢ FnSpecAt onExit entry (toCallSpec sig v4s) := by
  apply fnSpecAt_of_abiCallOk
  rw [toCallSpec_toAbiSpec_eq hSig]
  change AbiCallOk onExit entry ctx (toAbiSpec cc sn v4s) sig.flavor
  rw [hFlav]
  intro rb cap hsp hcap
  exact AtomSep.Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb))))
    (AtomSep.Reaches.mono_post
      (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb')))))
      (hOk rb rb cap hsp (Nat.le_trans (hStack rb) hcap)))

private theorem arm64ExtSound_withCallFam_dep
    {α : Type _} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId}
    (cc : CallConv Arm64Loc) {sig : CallSig}
    {specFam : α → V4CallSpec SepProp}
    (abi : α → MachineRegs → AbiSpec)
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) .sysv = some sig)
    (hFlav : sig.flavor = .sysv)
    (hStack : ∀ x rb, (abi x rb).stackNeed ≤ stackOf sym)
    (hPre : ∀ x (rb : MachineRegs), (specFam x).pre (readCallConvArgs cc rb) ⊢ (abi x rb).pre rb)
    (hPost : ∀ x (rb rb' : MachineRegs),
      (abi x rb).post rb rb' ⊢ (specFam x).post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : ∀ x rb, AbiCallOk onExit (ext.symAddr sym) ctx (abi x rb)) :
    Arm64ExtSound onExit ctx (ext.withCallFam sym ccId specFam) stackOf .sysv :=
  arm64ExtSound_withCallFam hPrev hCc hSig fun x =>
    fnSpecAt_of_v4Spec_dep (abi x) hSig hFlav (hStack x) (hPre x) (hPost x) (hOk x)

private abbrev recvCc (id : CallConvId) : CallConv Arm64Loc :=
  (cliSpqrTopRecv_ccTable.lookup id).get!

private def v4ValGpr (v : Val) : Option (BitVec 64) :=
  match v with
  | .int .w64 x => some x
  | _ => none

private def mkV4DecodeStateSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa pn sln : Nat) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 vecPtr, .int .w64 sretPtr] =>
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
        bs.length < 2 ^ 62 ∧ pn ≤ pa ∧ sln ≤ sa⌝ ∗
      ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecPtr dq bs ∗ heap pa sa
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 vecPtr, .int .w64 sretPtr], [] =>
      ∃ₛ pa' sa' : Nat,
        ⌜pa - pn ≤ pa' ∧ sa - sln ≤ sa'⌝ ∗
        PqRatchetStateResultOwn block sretPtr .full
          (CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState bs) ∗
        SpqrByteVecOwn block vecPtr dq bs ∗ heap pa' sa'
    | _, _ => ⌜False⌝

private def mkV4MemcpySpec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 len] =>
      ⌜len = BitVec.ofNat 64 srcBs.length ∧ srcBs.length < 2 ^ 63 ∧
        dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst srcBs.length ∗ ptsTo src dq srcBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, .int .w64 _], [_] =>
      ptsTo dst .full srcBs ∗ ptsTo src dq srcBs
    | _, _ => ⌜False⌝

private def mkV4ChainFromPbSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pb : ChainPB) (pa sa pn sln : Nat) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 pbPtr, .int .w64 sretPtr] =>
      ⌜pbPtr.toNat + 0x50 ≤ 2 ^ 64 ∧ pbPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
        pn ≤ pa ∧ sln ≤ sa⌝ ∗
      ChainPBOwn block pbPtr .full pb ∗ ptsToUninit sretPtr 0x58 ∗ heap pa sa
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 pbPtr, .int .w64 sretPtr], [] =>
      ∃ₛ pa' sa' : Nat,
        ⌜pa - pn ≤ pa' ∧ sa - sln ≤ sa'⌝ ∗
        ChainResultOwn block sretPtr .full (Chain.fromPb pb) ∗
        ptsToUninit pbPtr 0x50 ∗ heap pa' sa'
    | _, _ => ⌜False⌝

private def mkV4ChainNewSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (dqAk : Dfrac) (ak : List (BitVec 8))
    (dir : Direction) (cp : CryptoVerification.LibsignalSpqrV1.ChainParamsPB)
    (pa sa pn sln : Nat) : V4CallSpec SepProp where
  cc := 11
  pre := fun args =>
    match args with
    | [.int .w64 sretPtr, .int .w64 akPtr, .int .w64 akLen,
       .int .w64 dirW, .int .w64 mjW, .int .w64 moW] =>
      ⌜akLen = BitVec.ofNat 64 ak.length ∧
        dirW.truncate 32 = dir.toI32 ∧
        mjW.truncate 32 = cp.maxJump ∧
        moW.truncate 32 = cp.maxOooKeys ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        akPtr ≠ 0#64 ∧ ak.length < 2 ^ 63 ∧ akPtr.toNat + ak.length ≤ 2 ^ 64 ∧
        pn ≤ pa ∧ sln ≤ sa⌝ ∗
      ptsToUninit sretPtr 0x58 ∗ ptsTo akPtr dqAk ak ∗ heap pa sa
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 sretPtr, .int .w64 akPtr, _, _, _, _], [_] =>
      ∃ₛ pa' sa' : Nat,
        ⌜pa - pn ≤ pa' ∧ sa - sln ≤ sa'⌝ ∗
        ChainResultOwn block sretPtr .full (Chain.new (spqrHkdfWith F) ak dir cp) ∗
        ptsTo akPtr dqAk ak ∗ heap pa' sa'
    | _, _ => ⌜False⌝

private def mkV4ChainFromSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (dqVn : Dfrac) (optChain : Option ChainPB)
    (optVn : Option VersionNegotiationPB) (pa sa pn sln : Nat) : V4CallSpec SepProp where
  cc := 5
  pre := fun args =>
    match args with
    | [.int .w64 sretPtr, .int .w64 optChainPtr, .int .w64 optVnPtr] =>
      ⌜sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        optChainPtr ≠ 0#64 ∧ optChainPtr.toNat % 8 = 0 ∧ optChainPtr.toNat + 0x50 ≤ 2 ^ 64 ∧
        pn ≤ pa ∧ sln ≤ sa⌝ ∗
      ptsToUninit sretPtr 0x58 ∗ OptChainPBOwn block optChainPtr .full optChain ∗
      OptVnRefOwn block optVnPtr dqVn optVn ∗ heap pa sa
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 sretPtr, .int .w64 optChainPtr, .int .w64 optVnPtr], [] =>
      ∃ₛ pa' sa' : Nat,
        ⌜pa - pn ≤ pa' ∧ sa - sln ≤ sa'⌝ ∗
        ChainResultOwn block sretPtr .full (chainFrom (spqrHkdfWith F) optChain optVn) ∗
        ptsToUninit optChainPtr 0x50 ∗ OptVnRefOwn block optVnPtr dqVn optVn ∗ heap pa' sa'
    | _, _ => ⌜False⌝

private def mkV4ChainAddEpochSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ch ch' : Chain) (es : EpochSecret)
    (pa sa pn sln : Nat) : V4CallSpec SepProp where
  cc := 10
  pre := fun args =>
    match args with
    | [.int .w64 selfPtr, .int .w64 esPtr] =>
      ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        esPtr ≠ 0#64 ∧ esPtr.toNat % 8 = 0 ∧ esPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
        ch.addEpoch (spqrHkdfWith F) es = .ok ch' ∧ pn ≤ pa ∧ sln ≤ sa⌝ ∗
      ChainOwn block selfPtr .full ch ∗ EpochSecretOwn block esPtr .full es ∗ heap pa sa
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 selfPtr, .int .w64 esPtr], [_] =>
      ∃ₛ pa' sa' : Nat,
        ⌜pa - pn ≤ pa' ∧ sa - sln ≤ sa'⌝ ∗
        ChainOwn block selfPtr .full ch' ∗ ptsToUninit esPtr 0x20 ∗ heap pa' sa'
    | _, _ => ⌜False⌝

private def mkV4ChainRecvKeyPanicSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ch : Chain) (ep : Epoch) (idx : BitVec 32)
    (abortPre : SepProp) (pa sa pn sln : Nat) : V4CallSpec SepProp where
  cc := 3
  pre := fun args =>
    match args with
    | [.int .w64 sretPtr, .int .w64 selfPtr, .int .w64 epochW, .int .w64 idxW] =>
      ⌜epochW = ep ∧ idxW.truncate 32 = idx ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
        selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        (ch.recvKey (spqrHkdfWith F) ep idx).isPanic = true ∧
        pn ≤ pa ∧ sln ≤ sa⌝ ∗
      ChainOwn block selfPtr .full ch ∗ ptsToUninit sretPtr 0x20 ∗ heap pa sa ∗ abortPre
    | _ => ⌜False⌝
  post := fun _ _ => ⌜False⌝

private def mkV4MsgDeserSpec (heap : Nat → Nat → SepProp) (dqRem : Dfrac)
    (ep : Epoch) (rem : List (BitVec 8)) (pa sa pn sln : Nat) : V4CallSpec SepProp where
  cc := 8
  pre := fun args =>
    match args with
    | [.int .w64 outPtr, .int .w64 epW, .int .w64 remPtr, .int .w64 remLen] =>
      ⌜epW = ep ∧ remLen = BitVec.ofNat 64 rem.length ∧
        outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        rem.length < 2 ^ 63 ∧
        (rem ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + rem.length ≤ 2 ^ 64) ∧
        pn ≤ pa ∧ sln ≤ sa⌝ ∗
      ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem rem ∗ heap pa sa
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 outPtr, .int .w64 _, .int .w64 remPtr, _], [_, _] =>
      ∃ₛ pa' sa' : Nat,
        ⌜pa - pn ≤ pa' ∧ sa - sln ≤ sa'⌝ ∗
        MessageDeserializeOutOwnCt1AckByte outPtr .full
          (Message.deserialize spqrPolyApi ep rem) ∗
        ptsTo remPtr dqRem rem ∗ heap pa' sa'
    | _, _ => ⌜False⌝

private def mkV4StatesFromPbSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pb : V1State) (pa sa pn sln : Nat) :
    V4CallSpec SepProp where
  cc := 9
  pre := fun args =>
    match args with
    | [.int .w64 pbPtr, _, _, _, _, _, _, .int .w64 sretPtr, _, _, _, _, _] =>
      ⌜pbPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ pbPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
        pn ≤ pa ∧ sln ≤ sa⌝ ∗
      ptsToUninit sretPtr 0x3a0 ∗ V1StatePBOwn block pbPtr .full pb ∗ heap pa sa
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 pbPtr, _, _, _, _, _, _, .int .w64 sretPtr, _, _, _, _, _], [] =>
      ∃ₛ pa' sa' : Nat,
        ⌜pa - pn ≤ pa' ∧ sa - sln ≤ sa'⌝ ∗
        StatesResultOwn (F := F) block sretPtr .full
          (States.from_pb spqrPolyApi (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0xe0 ∗ heap pa' sa'
    | _, _ => ⌜False⌝

private def mkV4StatesRecvOkSpec (F : ShaCompress) (K : MlKem) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (dqM : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (pa sa pn sln : Nat) : V4CallSpec SepProp where
  cc := 12
  pre := fun args =>
    match args with
    | [.int .w64 outPtr, .int .w64 selfPtr, .int .w64 msgPtr, _, _, _, _] =>
      ⌜outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
        selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
        msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        !(st.recv K msg).isPanic ∧ pn ≤ pa ∧ sln ≤ sa⌝ ∗
      ptsToUninit outPtr 0x3c0 ∗ StatesOwn block selfPtr .full st ∗
      MessageOwnCt1AckByte msgPtr dqM msg ∗ heap pa sa ∗ emp
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 outPtr, .int .w64 selfPtr, .int .w64 msgPtr, _, _, _, _], [] =>
      ∃ₛ pa' sa' : Nat,
        ⌜pa - pn ≤ pa' ∧ sa - sln ≤ sa'⌝ ∗
        StatesRecvResultOwn (F := F) block outPtr .full (st.recv K msg) ∗
        ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqM msg ∗ heap pa' sa' ∗ emp
    | _, _ => ⌜False⌝

private def mkV4StatesRecvPanicSpec (F : ShaCompress) (K : MlKem) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (dqM : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi) (abortPre : SepProp)
    (pa sa pn sln : Nat) : V4CallSpec SepProp where
  cc := 12
  pre := fun args =>
    match args with
    | [.int .w64 outPtr, .int .w64 selfPtr, .int .w64 msgPtr, _, _, _, _] =>
      ⌜outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
        selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
        msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        BOk st ∧ (st.recv K msg).isPanic = true ∧ pn ≤ pa ∧ sln ≤ sa⌝ ∗
      ptsToUninit outPtr 0x3c0 ∗ StatesOwn block selfPtr .full st ∗
      MessageOwnCt1AckByte msgPtr dqM msg ∗ heap pa sa ∗ abortPre
    | _ => ⌜False⌝
  post := fun _ _ => ⌜False⌝

private def spqrRecvSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  if s == 100 then pl.atomAddr spqrRecvAtom.id
  else match cliSpqrTopRecv_hints.callees.find? (fun d => d.sym == s) with
  | some d =>
    match d.target with
    | .sym name _ => pl.symAddr name
    | .atom id off => if off == 0 then pl.atomAddr id else pl.atomAddr id + BitVec.ofNat 64 off
  | none =>
    match cliSpqrTopRecv_hints.dataRefs.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => 0#64

private def spqrRecvPanicStackOf {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    (statesPanicSN rkPanicSN : Nat) : SymId → Nat
  | 100 => spqrRecvPanicStackNeed d statesPanicSN rkPanicSN
  | 1 => d.decodeSN
  | 2 => 16
  | 3 => d.chainFromPbSN
  | 4 => rkPanicSN
  | 13 => d.chainFromSN
  | 15 => d.msgDeserSN
  | 16 => d.statesFromPbSN
  | 17 => d.chainAddEpochSN
  | 22 => d.chainNewSN
  | 23 => Nat.max d.statesRecvSN statesPanicSN
  | _ => 0

private theorem spqrRecvPanicStackOf_le_maxCS {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (d : SpqrTopApiDeps F K onExit pl ctx m)
    (statesPanicSN rkPanicSN : Nat) (s : SymId) (hs : s ≠ 100) :
    spqrRecvPanicStackOf d statesPanicSN rkPanicSN s ≤
      spqrRecvPanicStackNeed d statesPanicSN rkPanicSN - 0x1380 := by
  have hsub : spqrRecvPanicStackNeed d statesPanicSN rkPanicSN - 0x1380 =
      Nat.max 16 (Nat.max d.decodeSN (Nat.max d.msgDeserSN (Nat.max d.statesFromPbSN
        (Nat.max d.statesRecvSN (Nat.max d.chainFromPbSN (Nat.max d.chainNewSN
          (Nat.max d.chainFromSN (Nat.max d.chainAddEpochSN (Nat.max statesPanicSN rkPanicSN))))))))) :=
    Nat.add_sub_cancel_left 0x1380 _
  rw [hsub]
  have le1 : ∀ {a b c : Nat}, a ≤ b → a ≤ Nat.max c b := fun h => Nat.le_trans h (Nat.le_max_right _ _)
  have le0 : ∀ {a b : Nat}, a ≤ Nat.max a b := fun {_ _} => Nat.le_max_left _ _
  unfold spqrRecvPanicStackOf
  split
  · exact absurd rfl hs
  · exact le1 le0
  · exact le0
  · exact le1 (le1 (le1 (le1 (le1 le0))))
  · exact le1 (le1 (le1 (le1 (le1 (le1 (le1 (le1 (le1 (Nat.le_max_right _ _)))))))))
  · exact le1 (le1 (le1 (le1 (le1 (le1 (le1 le0))))))
  · exact le1 (le1 le0)
  · exact le1 (le1 (le1 le0))
  · exact le1 (le1 (le1 (le1 (le1 (le1 (le1 (le1 le0)))))))
  · exact le1 (le1 (le1 (le1 (le1 (le1 le0)))))
  · exact Nat.max_le.mpr
      ⟨le1 (le1 (le1 (le1 le0))),
       le1 (le1 (le1 (le1 (le1 (le1 (le1 (le1 (le1 le0))))))))⟩
  · exact Nat.zero_le _

private def spqrRecvProg : MidProg :=
  MidProg.add MidProg.empty 100
    { fn := cliSpqrTopRecv_l2, cc := 0
      abPred := FrameChunksAbLayout cliSpqrTopRecv_hints.frameSize cliSpqrTopRecv_hints.chunks }

private def spqrRecvAllowedVeneerOffs : List Nat := [
  0x144, 0x194, 0x208, 0x2a4, 0x2e0, 0x324, 0x360, 0x36c, 0x3bc, 0x3d4, 0x3ec, 0x400, 0x414,
  0x518, 0x52c, 0x594, 0x618, 0x66c, 0x6a8, 0x6d0, 0x700, 0x748, 0x7bc, 0x7d4, 0x804, 0x80c,
  0x83c, 0x8a8, 0x924, 0x950, 0x9a8, 0x9e0, 0x9ec, 0xa08, 0xa2c, 0xa4c, 0xa64, 0xa78, 0xa84,
  0xb08, 0xb48, 0xb50, 0xb68, 0xb7c
]

private theorem spqrRecv_liveRelocs_in_allowed :
    spqrRecvAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if cliSpqrTopRecv_hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          spqrRecvAllowedVeneerOffs.contains r.offset
        else true
      else true) = true := by
  decide +kernel

private theorem spqrRecv_liveVeneers_of_placement {pl : LinkPlacement}
    (hpl : SpqrTopApiPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded spqrRecvAtom cliSpqrTopRecv_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hmem hkind hlive => ?_
  have h1 := (List.all_eq_true.mp spqrRecv_liveRelocs_in_allowed) r hmem
  have hkd : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hlv : cliSpqrTopRecv_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hkd, hlv, ↓reduceIte] at h1
  have hmemOff : r.offset ∈ spqrRecvAllowedVeneerOffs := List.contains_iff_mem.mp h1
  simp only [spqrRecvAllowedVeneerOffs, List.mem_cons, List.not_mem_nil, or_false] at hmemOff
  rcases hmemOff with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h <;> rw [h]
  · exact hpl.ven_0x144
  · exact hpl.ven_0x194
  · exact hpl.ven_0x208
  · exact hpl.ven_0x2a4
  · exact hpl.ven_0x2e0
  · exact hpl.ven_0x324
  · exact hpl.ven_0x360
  · exact hpl.ven_0x36c
  · exact hpl.ven_0x3bc
  · exact hpl.ven_0x3d4
  · exact hpl.ven_0x3ec
  · exact hpl.ven_0x400
  · exact hpl.ven_0x414
  · exact hpl.ven_0x518
  · exact hpl.ven_0x52c
  · exact hpl.ven_0x594
  · exact hpl.ven_0x618
  · exact hpl.ven_0x66c
  · exact hpl.ven_0x6a8
  · exact hpl.ven_0x6d0
  · exact hpl.ven_0x700
  · exact hpl.ven_0x748
  · exact hpl.ven_0x7bc
  · exact hpl.ven_0x7d4
  · exact hpl.ven_0x804
  · exact hpl.ven_0x80c
  · exact hpl.ven_0x83c
  · exact hpl.ven_0x8a8
  · exact hpl.ven_0x924
  · exact hpl.ven_0x950
  · exact hpl.ven_0x9a8
  · exact hpl.ven_0x9e0
  · exact hpl.ven_0x9ec
  · exact hpl.ven_0xa08
  · exact hpl.ven_0xa2c
  · exact hpl.ven_0xa4c
  · exact hpl.ven_0xa64
  · exact hpl.ven_0xa78
  · exact hpl.ven_0xa84
  · exact hpl.ven_0xb08
  · exact hpl.ven_0xb48
  · exact hpl.ven_0xb50
  · exact hpl.ven_0xb68
  · exact hpl.ven_0xb7c

/-- Bundled external-call availability for the 10 reachable callees of `spqr::recv` on panic paths. -/
private structure PanicEnv (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m) where
  ext : Arm64EnvCtx
  ab : AllocaId → BitVec 64
  statesPanicPhys : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat
  statesPanicSlots : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat
  rkPanicPhys : Chain → Epoch → BitVec 32 → Nat
  rkPanicSlots : Chain → Epoch → BitVec 32 → Nat
  abortPre : SepProp
  stateVecPtr : BitVec 64
  msgVecPtr : BitVec 64
  sretPtr : BitVec 64
  dqSt : Dfrac
  dqMsg : Dfrac
  stateBs : List (BitVec 8)
  msgBs : List (BitVec 8)
  hab_al16 : (ab 0).toNat % 16 = 0
  hab_bnd : (ab 0).toNat + 4896 ≤ 2 ^ 64
  call_decode : ∀ dq bs pa sa,
    ext.calls 1 1 (mkV4DecodeStateSpec m.Heap m.Block dq bs pa sa (d.decodePhys bs) (d.decodeSlots bs))
  call_memcpy : ∀ dq srcBs,
    ext.calls 2 2 (mkV4MemcpySpec dq srcBs)
  call_chainFromPb : ∀ pb pa sa,
    ext.calls 3 1 (mkV4ChainFromPbSpec m.Heap m.Block pb pa sa (d.chainFromPbPhys pb) (d.chainFromPbSlots pb))
  call_chainNew : ∀ dqAk ak dir cp pa sa,
    ext.calls 22 11 (mkV4ChainNewSpec F m.Heap m.Block dqAk ak dir cp pa sa (d.chainNewPhys ak dir cp) (d.chainNewSlots ak dir cp))
  call_chainFrom : ∀ dqVn optChain optVn pa sa,
    ext.calls 13 5 (mkV4ChainFromSpec F m.Heap m.Block dqVn optChain optVn pa sa (d.chainFromPhys optChain optVn) (d.chainFromSlots optChain optVn))
  call_chainAddEpoch : ∀ ch ch' es pa sa,
    ext.calls 17 10 (mkV4ChainAddEpochSpec F m.Heap m.Block ch ch' es pa sa (d.chainAddEpochPhys ch es) (d.chainAddEpochSlots ch es))
  call_chainRecvKeyPanic : ∀ {ak dir sec sCtr rSet} (ch : Chain) (ep : Epoch) (idx : BitVec 32) (pa sa : Nat),
    ChainOk F ak dir sec sCtr rSet ch → RecvSmallTight ch →
    ext.calls 4 3 (mkV4ChainRecvKeyPanicSpec F m.Heap m.Block ch ep idx abortPre pa sa (rkPanicPhys ch ep idx) (rkPanicSlots ch ep idx))
  call_msgDeser : ∀ dqRem ep rem pa sa,
    ext.calls 15 8 (mkV4MsgDeserSpec m.Heap dqRem ep rem pa sa (d.msgDeserPhys ep rem) (d.msgDeserSlots ep rem))
  call_statesFromPb : ∀ pb pa sa,
    ext.calls 16 9 (mkV4StatesFromPbSpec F m.Heap m.Block pb pa sa (d.statesFromPbPhys pb) (d.statesFromPbSlots pb))
  call_statesRecvOk : ∀ dqM st msg pa sa,
    BOk st →
    ext.calls 23 12 (mkV4StatesRecvOkSpec F K m.Heap m.Block dqM st msg pa sa (d.statesRecvPhys st msg) (d.statesRecvSlots st msg))
  call_statesRecvPanic : ∀ dqM st msg pa sa,
    BOk st → (st.recv K msg).isPanic = true →
    ext.calls 23 12 (mkV4StatesRecvPanicSpec F K m.Heap m.Block dqM st msg abortPre pa sa (statesPanicPhys st msg) (statesPanicSlots st msg))

private abbrev panicPost {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : PanicEnv F K m d) : List Val → SepProp :=
  fun _ => |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliSpqrTopRecv_l2.allocas e.ab ∗ ⌜False⌝)

private abbrev PanicReaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : PanicEnv F K m d) (bid : BlockId) (args : List Val) (P : SepProp) : Prop :=
  P ⊢ wpBlockTerm (progArch arm64V4Arch .erased spqrRecvProg e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased e.ext { tlsBase := 0#64 } cliSpqrTopRecv_l2 e.ab
    (panicPost e) (panicPost e) (fun o _ => onExit o) bid args

private theorem PanicReaches.frame_r {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    {e : PanicEnv F K m d} {bid : BlockId} {args : List Val} {P : SepProp}
    (R : SepProp) (h : PanicReaches e bid args P) :
    PanicReaches e bid args (P ∗ R) := by
  dsimp only [PanicReaches] at h ⊢
  refine Entails.trans (sepConj_mono_left R h) ?_
  refine Entails.trans (ProofLib.Arm64.V5.wpBlockTerm_frame_r R
    (hSys := ProofLib.Core.V5.HasSyscallFrame.frame_l (A := arm64V4Arch) (lm := .erased) _ _)) ?_
  have hpost : ∀ vs : List Val, (panicPost e vs ∗ R) ⊢ panicPost e vs := fun _ => by
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    rw [sepConj_assoc]
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
    rw [sepConj_assoc]
    exact pure_sepConj_elim_left False.elim
  exact ProofLib.Arm64.V5.wpBlockTerm_mono_sep hpost hpost

private theorem wpOps_bupd_left {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    {e : PanicEnv F K m d} {P Q : SepProp}
    {sym : SymId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (hBupd : P ⊢ |==> Q)
    (hQ : Q ⊢ wpOps (progArch arm64V4Arch .erased spqrRecvProg e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased e.ext { tlsBase := 0#64 } e.ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased spqrRecvProg e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased e.ext { tlsBase := 0#64 } e.ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  Entails.trans hBupd (Entails.trans (AtomSep.bupd_mono hQ)
    (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _).elim_bupd)

private theorem wpOps_bupd_store {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    {e : PanicEnv F K m d} {P Q : SepProp}
    {w : ProofLib.V4.MemW} {a v : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (hBupd : P ⊢ |==> Q)
    (hQ : Q ⊢ wpOps (progArch arm64V4Arch .erased spqrRecvProg e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased e.ext { tlsBase := 0#64 } e.ab (fun o _ => onExit o) (.store w a v :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased spqrRecvProg e.ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased e.ext { tlsBase := 0#64 } e.ab (fun o _ => onExit o) (.store w a v :: rest) env k :=
  Entails.trans hBupd (Entails.trans (AtomSep.bupd_mono hQ)
    (ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore _ _ _ _ _ _ _ _ _ _ _).elim_bupd)

/-! ## 2. Phase 1: Preamble & Varint Loops (`b0..b14 -> b17`) -/

private theorem ite_bool_true {α : Sort _} {c : Bool} {a b : α} (h : c = true) :
    (if c = true then a else b) = a := by
  rw [h]; rfl

private theorem ite_bool_false {α : Sort _} {c : Bool} {a b : α} (h : c = false) :
    (if c = true then a else b) = b := by
  rw [h]; rfl

private theorem bv8_sign_bit7_and_ne (b : BitVec 8) :
    ((BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 b <<< 24).sshiftRight 24) &&&
      0x80000000#64) != 0#64) = b.getLsbD 7 := by
  revert b; decide

private theorem ptsTo_cons_eq (ptr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (tl : List (BitVec 8))
    (hlen : 1 + tl.length ≤ 2 ^ 64) :
    ptsTo ptr dq (b :: tl) = (ptsToU8 ptr dq b ∗ ptsTo (ptr + 1#64) dq tl) := by
  have h1 : b :: tl = [b] ++ tl := rfl
  rw [h1, AtomSep.ptsTo_append (by simpa using hlen)]
  rfl

private theorem varint_loop1_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : PanicEnv F K m d)
    (msgDataPtr : BitVec 64) (ver64 : BitVec 64)
    (rest1 rest2 : List (BitVec 8)) (epoch : Epoch) (msgLen : Nat)
    (hmsgLen : msgLen = 1 + rest1.length) (hmsgLen_lt : msgLen < 2 ^ 61)
    (hd1 : decode_varint rest1 = .ok (epoch, rest2))
    (R : SepProp)
    (hcont : ∀ (k1 : Nat) (bLast : BitVec 8),
      1 ≤ k1 → k1 ≤ min 10 rest1.length →
      rest1.length = k1 + rest2.length →
      bLast.getLsbD 7 = false →
      PanicReaches e 5
        [.int .w64 (msgDataPtr + 1#64), .int .w64 e.stateVecPtr, .int .w64 e.sretPtr,
          .int .w64 (e.ab 0 + 4896#64), .int .w64 (BitVec.ofNat 64 msgLen),
          .int .w64 epoch, .int .w64 ver64,
          .int .w64 (BitVec.ofNat 64 (k1 + 1)),
          .int .w64 (BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 bLast <<< 24).sshiftRight 24))]
        (ptsTo (msgDataPtr + BitVec.ofNat 64 (1 + k1)) e.dqMsg rest2 ∗ R)) :
    ∀ (cur pref : List (BitVec 8)) (acc : BitVec 64),
      rest1 = pref ++ cur →
      pref.length < min 10 rest1.length →
      decodeVarintLoop 0 0#64 rest1 = decodeVarintLoop pref.length acc cur →
      PanicReaches e 3
        [.int .w64 (msgDataPtr + 1#64), .int .w64 e.stateVecPtr, .int .w64 e.sretPtr,
          .int .w64 (e.ab 0 + 4896#64), .int .w64 (BitVec.ofNat 64 msgLen),
          .int .w64 acc, .int .w64 ver64,
          .int .w64 (BitVec.ofNat 64 (7 * pref.length)),
          .int .w64 msgDataPtr,
          .int .w64 (BitVec.ofNat 64 (min 10 rest1.length)),
          .int .w64 (BitVec.ofNat 64 (pref.length + 1))]
        (ptsTo (msgDataPtr + BitVec.ofNat 64 (pref.length + 1)) e.dqMsg cur ∗ R) := by
  intro cur
  induction cur with
  | nil =>
    intro pref acc hsplit hlt _
    have : rest1.length = pref.length := by rw [hsplit]; simp
    omega
  | cons b tl ih =>
    intro pref acc hsplit hlt hinv
    have hsplit_len : rest1.length = pref.length + 1 + tl.length := by
      rw [hsplit, List.length_append, List.length_cons]; omega
    rw [ptsTo_cons_eq _ _ _ _ (by omega)]
    have hadd1 : msgDataPtr + BitVec.ofNat 64 (pref.length + 1) + 1#64 =
        msgDataPtr + BitVec.ofNat 64 (pref.length + 2) := by
      rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    rw [hadd1]
    dsimp only [PanicReaches]
    prog_steps_block
    have hacc_eq :
        ((BitVec.zeroExtend 64 b &&& 0x7f#64) <<< ((BitVec.ofNat 64 (7 * pref.length)).toNat % 64)) ||| acc =
          acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * pref.length)) :=
      varint_acc_step_eq acc b (i := pref.length) (by omega)
    have hstep_add : BitVec.ofNat 64 (pref.length + 1) + 1#64 = BitVec.ofNat 64 (pref.length + 2) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    cases hb7 : b.getLsbD 7 with
    | false =>
      have hdone := decodeVarint_done_of_bit7_false hinv hb7
      rw [hd1] at hdone
      injection hdone with hpair
      have hep_eq : epoch = acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * pref.length)) :=
        (Prod.mk.inj hpair).1
      have hrest2_eq : rest2 = tl := (Prod.mk.inj hpair).2
      by_cases hge : min 10 rest1.length ≤ pref.length + 1
      · have hcond : (BitVec.ofNat 64 (min 10 rest1.length)).ule (BitVec.ofNat 64 (pref.length + 1)) = true := by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show pref.length + 1 < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show min 10 rest1.length < 2 ^ 64 by omega)]
          exact decide_eq_true hge
        rw [ite_bool_true hcond, hacc_eq, ← hep_eq, hstep_add]
        have hdrop : ((ptsToU8 (msgDataPtr + BitVec.ofNat 64 (pref.length + 1)) e.dqMsg b ∗
            ptsTo (msgDataPtr + BitVec.ofNat 64 (pref.length + 2)) e.dqMsg tl) ∗ R) ⊢
            ptsTo (msgDataPtr + BitVec.ofNat 64 (1 + (pref.length + 1))) e.dqMsg rest2 ∗ R := by
          rw [hrest2_eq, show 1 + (pref.length + 1) = pref.length + 2 by omega]
          sep_cancel
        exact Entails.trans hdrop (hcont (pref.length + 1) b (by omega) (by omega)
          (by rw [hrest2_eq]; omega) hb7)
      · have hcond : (BitVec.ofNat 64 (min 10 rest1.length)).ule (BitVec.ofNat 64 (pref.length + 1)) = false := by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show pref.length + 1 < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show min 10 rest1.length < 2 ^ 64 by omega)]
          exact decide_eq_false hge
        rw [ite_bool_false hcond]
        prog_steps_block
        have hbne : ((BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 b <<< 24).sshiftRight 24) &&&
            0x80000000#64) != 0#64) = false := by rw [bv8_sign_bit7_and_ne, hb7]
        rw [ite_bool_false hbne, hacc_eq, ← hep_eq, hstep_add]
        have hdrop : ((ptsToU8 (msgDataPtr + BitVec.ofNat 64 (pref.length + 1)) e.dqMsg b ∗
            ptsTo (msgDataPtr + BitVec.ofNat 64 (pref.length + 2)) e.dqMsg tl) ∗ R) ⊢
            ptsTo (msgDataPtr + BitVec.ofNat 64 (1 + (pref.length + 1))) e.dqMsg rest2 ∗ R := by
          rw [hrest2_eq, show 1 + (pref.length + 1) = pref.length + 2 by omega]
          sep_cancel
        exact Entails.trans hdrop (hcont (pref.length + 1) b (by omega) (by omega)
          (by rw [hrest2_eq]; omega) hb7)
    | true =>
      have hlt_next : pref.length + 1 < min 10 rest1.length := by
        by_contra hnot
        have hmax : pref.length + 1 = min 10 rest1.length := by omega
        have herr := decodeVarint_err_of_bit7_true_at_max hsplit rfl hinv hb7 hmax
        rw [hd1] at herr; cases herr
      have hcond : (BitVec.ofNat 64 (min 10 rest1.length)).ule (BitVec.ofNat 64 (pref.length + 1)) = false := by
        simp only [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show pref.length + 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show min 10 rest1.length < 2 ^ 64 by omega)]
        exact decide_eq_false (by omega)
      rw [ite_bool_false hcond]
      prog_steps_block
      have hbne : ((BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 b <<< 24).sshiftRight 24) &&&
          0x80000000#64) != 0#64) = true := by rw [bv8_sign_bit7_and_ne, hb7]
      rw [ite_bool_true hbne]
      have hinv' := decodeVarintLoop_step_of_bit7_true_lt hinv hb7 (by omega)
      have hsplit' : rest1 = (pref ++ [b]) ++ tl := by rw [hsplit, List.append_assoc]; rfl
      have hplen : (pref ++ [b]).length = pref.length + 1 := by simp
      have hsh : BitVec.ofNat 64 (7 * pref.length) + 7#64 = BitVec.ofNat 64 (7 * (pref ++ [b]).length) := by
        rw [hplen, show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ← BitVec.ofNat_add,
          show 7 * pref.length + 7 = 7 * (pref.length + 1) by omega]
      have hdrop : ((ptsToU8 (msgDataPtr + BitVec.ofNat 64 (pref.length + 1)) e.dqMsg b ∗
          ptsTo (msgDataPtr + BitVec.ofNat 64 (pref.length + 2)) e.dqMsg tl) ∗ R) ⊢
          ptsTo (msgDataPtr + BitVec.ofNat 64 (pref.length + 2)) e.dqMsg tl ∗ R := by
        sep_cancel
      refine Entails.trans hdrop ?_
      rw [hacc_eq, hstep_add, hsh]
      have hrec := ih (pref ++ [b]) (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * pref.length)))
        hsplit' (by rw [hplen]; exact hlt_next) (by rw [hplen]; exact hinv')
      rw [show BitVec.ofNat 64 ((pref ++ [b]).length + 1) = BitVec.ofNat 64 (pref.length + 2) by
        rw [hplen]] at hrec
      exact hrec

private theorem varint_loop2_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : PanicEnv F K m d)
    (msgDataPtr ver64 : BitVec 64) (epoch : Epoch)
    (rest1 rest2 rem : List (BitVec 8)) (idx64 : BitVec 64) (msgLen k1 : Nat)
    (hmsgLen : msgLen = 1 + rest1.length) (hmsgLen_lt : msgLen < 2 ^ 61)
    (hk1_lo : 1 ≤ k1) (hlen1 : rest1.length = k1 + rest2.length)
    (hd2 : decode_varint rest2 = .ok (idx64, rem))
    (R : SepProp)
    (hcont : ∀ (k2 : Nat) (bLast : BitVec 8),
      1 ≤ k2 → k2 ≤ min 10 rest2.length →
      rest2.length = k2 + rem.length →
      bLast.getLsbD 7 = false →
      PanicReaches e 12
        [.int .w64 (msgDataPtr + 1#64), .int .w64 e.stateVecPtr, .int .w64 e.sretPtr,
          .int .w64 (e.ab 0 + 4896#64), .int .w64 (BitVec.ofNat 64 msgLen),
          .int .w64 idx64, .int .w64 epoch, .int .w64 ver64,
          .int .w64 (BitVec.ofNat 64 (k1 + k2)),
          .int .w64 (BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 bLast <<< 24).sshiftRight 24))]
        (ptsTo (msgDataPtr + BitVec.ofNat 64 (1 + k1 + k2)) e.dqMsg rem ∗ R)) :
    ∀ (cur pref : List (BitVec 8)) (acc : BitVec 64),
      rest2 = pref ++ cur →
      pref.length < min 10 rest2.length →
      decodeVarintLoop 0 0#64 rest2 = decodeVarintLoop pref.length acc cur →
      PanicReaches e 9
        [.int .w64 (msgDataPtr + 1#64), .int .w64 e.stateVecPtr, .int .w64 e.sretPtr,
          .int .w64 (e.ab 0 + 4896#64), .int .w64 (BitVec.ofNat 64 msgLen),
          .int .w64 acc, .int .w64 epoch, .int .w64 ver64,
          .int .w64 (BitVec.ofNat 64 (k1 + pref.length)),
          .int .w64 (BitVec.ofNat 64 (7 * pref.length)),
          .int .w64 (BitVec.ofNat 64 (k1 - 1 + pref.length)),
          .int .w64 (BitVec.ofNat 64 (msgLen - 2)),
          .int .w64 (BitVec.ofNat 64 (min 10 rest2.length)),
          .int .w64 (BitVec.ofNat 64 (pref.length + 1))]
        (ptsTo (msgDataPtr + BitVec.ofNat 64 (1 + k1 + pref.length)) e.dqMsg cur ∗ R) := by
  intro cur
  induction cur with
  | nil =>
    intro pref acc hsplit hlt _
    have : rest2.length = pref.length := by rw [hsplit]; simp
    omega
  | cons b tl ih =>
    intro pref acc hsplit hlt hinv
    have hsplit_len : rest2.length = pref.length + 1 + tl.length := by
      rw [hsplit, List.length_append, List.length_cons]; omega
    rw [ptsTo_cons_eq _ _ _ _ (by omega)]
    have haddr_cur : msgDataPtr + 1#64 + BitVec.ofNat 64 (k1 + pref.length) =
        msgDataPtr + BitVec.ofNat 64 (1 + k1 + pref.length) := by
      rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      congr 2; omega
    have hadd1 : msgDataPtr + BitVec.ofNat 64 (1 + k1 + pref.length) + 1#64 =
        msgDataPtr + BitVec.ofNat 64 (1 + k1 + (pref.length + 1)) := by
      rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
        Nat.add_assoc]
    rw [hadd1]
    dsimp only [PanicReaches]
    prog_steps_block
    have hne_oob : (BitVec.ofNat 64 (msgLen - 2) == BitVec.ofNat 64 (k1 - 1 + pref.length)) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have := (bv64_ofNat_eq_iff (by omega) (by omega)).mp h; omega
    rw [ite_bool_false hne_oob]
    have hpts_rw : ptsToU8 (msgDataPtr + BitVec.ofNat 64 (1 + k1 + pref.length)) e.dqMsg b =
        ptsToU8 (msgDataPtr + 1#64 + BitVec.ofNat 64 (k1 + pref.length)) e.dqMsg b := by
      rw [haddr_cur]
    rw [hpts_rw]
    prog_steps_block
    have hacc_eq :
        ((BitVec.zeroExtend 64 b &&& 0x7f#64) <<< ((BitVec.ofNat 64 (7 * pref.length)).toNat % 64)) ||| acc =
          acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * pref.length)) :=
      varint_acc_step_eq acc b (i := pref.length) (by omega)
    have hoff_add : BitVec.ofNat 64 (k1 + pref.length) + 1#64 = BitVec.ofNat 64 (k1 + (pref.length + 1)) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]
    cases hb7 : b.getLsbD 7 with
    | false =>
      have hdone := decodeVarint_done_of_bit7_false hinv hb7
      rw [hd2] at hdone
      injection hdone with hpair
      have hidx_eq : idx64 = acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * pref.length)) :=
        (Prod.mk.inj hpair).1
      have hrem_eq : rem = tl := (Prod.mk.inj hpair).2
      by_cases hge : min 10 rest2.length ≤ pref.length + 1
      · have hcond : (BitVec.ofNat 64 (min 10 rest2.length)).ule (BitVec.ofNat 64 (pref.length + 1)) = true := by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show pref.length + 1 < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show min 10 rest2.length < 2 ^ 64 by omega)]
          exact decide_eq_true hge
        rw [ite_bool_true hcond, hacc_eq, ← hidx_eq, hoff_add]
        have hdrop : ((ptsToU8 (msgDataPtr + 1#64 + BitVec.ofNat 64 (k1 + pref.length)) e.dqMsg b ∗
            ptsTo (msgDataPtr + BitVec.ofNat 64 (1 + k1 + (pref.length + 1))) e.dqMsg tl) ∗ R) ⊢
            ptsTo (msgDataPtr + BitVec.ofNat 64 (1 + k1 + (pref.length + 1))) e.dqMsg rem ∗ R := by
          rw [hrem_eq]; sep_cancel
        exact Entails.trans hdrop (hcont (pref.length + 1) b (by omega) (by omega)
          (by rw [hrem_eq]; omega) hb7)
      · have hcond : (BitVec.ofNat 64 (min 10 rest2.length)).ule (BitVec.ofNat 64 (pref.length + 1)) = false := by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show pref.length + 1 < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show min 10 rest2.length < 2 ^ 64 by omega)]
          exact decide_eq_false hge
        rw [ite_bool_false hcond]
        prog_steps_block
        have hbne : ((BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 b <<< 24).sshiftRight 24) &&&
            0x80000000#64) != 0#64) = false := by rw [bv8_sign_bit7_and_ne, hb7]
        rw [ite_bool_false hbne, hacc_eq, ← hidx_eq, hoff_add]
        have hdrop : ((ptsToU8 (msgDataPtr + 1#64 + BitVec.ofNat 64 (k1 + pref.length)) e.dqMsg b ∗
            ptsTo (msgDataPtr + BitVec.ofNat 64 (1 + k1 + (pref.length + 1))) e.dqMsg tl) ∗ R) ⊢
            ptsTo (msgDataPtr + BitVec.ofNat 64 (1 + k1 + (pref.length + 1))) e.dqMsg rem ∗ R := by
          rw [hrem_eq]; sep_cancel
        exact Entails.trans hdrop (hcont (pref.length + 1) b (by omega) (by omega)
          (by rw [hrem_eq]; omega) hb7)
    | true =>
      have hlt_next : pref.length + 1 < min 10 rest2.length := by
        by_contra hnot
        have hmax : pref.length + 1 = min 10 rest2.length := by omega
        have herr := decodeVarint_err_of_bit7_true_at_max hsplit rfl hinv hb7 hmax
        rw [hd2] at herr; cases herr
      have hcond : (BitVec.ofNat 64 (min 10 rest2.length)).ule (BitVec.ofNat 64 (pref.length + 1)) = false := by
        simp only [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show pref.length + 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show min 10 rest2.length < 2 ^ 64 by omega)]
        exact decide_eq_false (by omega)
      rw [ite_bool_false hcond]
      prog_steps_block
      have hbne : ((BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 b <<< 24).sshiftRight 24) &&&
          0x80000000#64) != 0#64) = true := by rw [bv8_sign_bit7_and_ne, hb7]
      rw [ite_bool_true hbne]
      have hinv' := decodeVarintLoop_step_of_bit7_true_lt hinv hb7 (by omega)
      have hsplit' : rest2 = (pref ++ [b]) ++ tl := by rw [hsplit, List.append_assoc]; rfl
      have hplen : (pref ++ [b]).length = pref.length + 1 := by simp
      have hsh : BitVec.ofNat 64 (7 * pref.length) + 7#64 = BitVec.ofNat 64 (7 * (pref ++ [b]).length) := by
        rw [hplen, show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ← BitVec.ofNat_add,
          show 7 * pref.length + 7 = 7 * (pref.length + 1) by omega]
      have hstep_add : BitVec.ofNat 64 (pref.length + 1) + 1#64 =
          BitVec.ofNat 64 ((pref ++ [b]).length + 1) := by
        rw [hplen, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have hidx_add : BitVec.ofNat 64 (k1 - 1 + pref.length) + 1#64 =
          BitVec.ofNat 64 (k1 - 1 + (pref ++ [b]).length) := by
        rw [hplen, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
          Nat.add_assoc]
      have hdrop : ((ptsToU8 (msgDataPtr + 1#64 + BitVec.ofNat 64 (k1 + pref.length)) e.dqMsg b ∗
          ptsTo (msgDataPtr + BitVec.ofNat 64 (1 + k1 + (pref.length + 1))) e.dqMsg tl) ∗ R) ⊢
          ptsTo (msgDataPtr + BitVec.ofNat 64 (1 + k1 + (pref ++ [b]).length)) e.dqMsg tl ∗ R := by
        rw [hplen]; sep_cancel
      refine Entails.trans hdrop ?_
      rw [hacc_eq, hoff_add, hsh, hstep_add, hidx_add]
      have hrec := ih (pref ++ [b]) (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (7 * pref.length)))
        hsplit' (by rw [hplen]; exact hlt_next) (by rw [hplen]; exact hinv')
      rw [hplen] at hrec ⊢
      exact hrec

/-! ## 2b. Branch-Cost, Address, & Ownership-Split Helpers -/

private theorem ab_off_props {ab0 : BitVec 64} (hal : ab0.toNat % 16 = 0)
    (hbnd : ab0.toNat + 4896 ≤ 2 ^ 64) (off sz : Nat) (hoff_pos : 0 < off)
    (hsz_pos : 0 < sz) (hoff8 : off % 8 = 0) (hhi : off + sz ≤ 4896) :
    ab0 + BitVec.ofNat 64 off ≠ 0#64 ∧
    (ab0 + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
    (ab0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hto : (ab0 + BitVec.ofNat 64 off).toNat = ab0.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun h => ?_, by rw [hto]; omega, by rw [hto]; omega⟩
  have := congrArg BitVec.toNat h
  rw [hto] at this; simp at this; omega

private theorem ab_off_bnd {ab0 : BitVec 64} (hbnd : ab0.toNat + 4896 ≤ 2 ^ 64)
    (off sz : Nat) (hhi : off + sz ≤ 4896) :
    (ab0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  by_cases hsz : sz = 0
  · subst hsz; exact Nat.le_of_lt (ab0 + BitVec.ofNat 64 off).isLt
  · have hto : (ab0 + BitVec.ofNat 64 off).toNat = ab0.toNat + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem decodeState_ok_spqrDecodeState {F : ShaCompress} {K : MlKem}
    {bs : List (BitVec 8)} {w : TopWitness F}
    (h : decodeState (spqrDeps F K) bs = .ok (topPb w.st w.vn? w.ch?)) :
    CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState bs =
      .ok { versionNegotiation := w.vn?, chain := w.ch?.map Chain.intoPb,
            inner := some (.v1 w.st.into_pb) } := by
  unfold decodeState spqrDeps at h
  dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError] at h
  unfold CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState
  cases bs with
  | nil => simp [topPb] at h
  | cons b tl =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hdec : CryptoVerification.LibsignalSpqrV1.Proto.decodeState (b :: tl) with
    | error _ => rw [hdec] at h; cases h
    | ok st =>
      rw [hdec] at h; injection h with hpb
      unfold CryptoVerification.LibsignalSpqrV1.Proto.decodeState at hdec
      rw [hdec]
      rcases st with ⟨vn, ch, inn⟩
      unfold CryptoVerification.LibsignalSpqrV1.pqRatchetStateToPb topPb at hpb
      cases inn with
      | none => simp at hpb
      | some x => cases x with
        | v1 v =>
          simp only [CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB.mk.injEq, Option.map_some, Option.some.injEq] at hpb
          rcases hpb with ⟨rfl, rfl, rfl⟩; rfl

private theorem spqrRecvPanicBranchCost_greater_some {F : ShaCompress} {K : MlKem}
    {decodeCost msgDeserCost statesFromPbCost statesRecvOkCost statesRecvPanicCost
     chainFromPbCost chainNewCost chainFromCost chainAddEpochCost rkPanicCost}
    {stateBs msgBs : List (BitVec 8)} {w : TopWitness F} {mp : MsgPreamble} {ch0 : Chain}
    (hmp : msgPreamble msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) stateBs = .ok (topPb w.st w.vn? (some ch0)))
    (hgt : 1#8 < mp.version)
    (hcf : chainFrom (spqrHkdfWith F) (some ch0.intoPb) w.vn? = .ok w.chE) :
    spqrRecvPanicBranchCost F K decodeCost msgDeserCost statesFromPbCost statesRecvOkCost
      statesRecvPanicCost chainFromPbCost chainNewCost chainFromCost chainAddEpochCost rkPanicCost
      stateBs msgBs =
      decodeCost stateBs + (chainFromPbCost ch0.intoPb + rkPanicCost w.chE 0#64 mp.index) := by
  have hne1 : mp.version ≠ 1#8 := by
    intro h; rw [h] at hgt; revert hgt; decide
  unfold spqrRecvPanicBranchCost
  rw [hmp, hdec]
  dsimp only [topPb, Option.map]
  simp only [hne1, ↓reduceIte, hcf]

private theorem spqrRecvPanicBranchCost_greater_none {F : ShaCompress} {K : MlKem}
    {decodeCost msgDeserCost statesFromPbCost statesRecvOkCost statesRecvPanicCost
     chainFromPbCost chainNewCost chainFromCost chainAddEpochCost rkPanicCost}
    {stateBs msgBs : List (BitVec 8)} {w : TopWitness F} {mp : MsgPreamble}
    (hmp : msgPreamble msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) stateBs = .ok (topPb w.st (some (vnOf w.dir w.authKey)) none))
    (hgt : 1#8 < mp.version)
    (hcf : chainFrom (spqrHkdfWith F) none (some (vnOf w.dir w.authKey)) = .ok w.chE) :
    spqrRecvPanicBranchCost F K decodeCost msgDeserCost statesFromPbCost statesRecvOkCost
      statesRecvPanicCost chainFromPbCost chainNewCost chainFromCost chainAddEpochCost rkPanicCost
      stateBs msgBs =
      decodeCost stateBs + (chainNewCost w.authKey w.dir CryptoVerification.SpqrV1Sync.ChainSync.dparams +
        rkPanicCost w.chE 0#64 mp.index) := by
  have hne1 : mp.version ≠ 1#8 := by
    intro h; rw [h] at hgt; revert hgt; decide
  have hdir : Direction.fromI32? (vnOf w.dir w.authKey).direction = some w.dir := by
    cases w.dir <;> rfl
  unfold spqrRecvPanicBranchCost
  rw [hmp, hdec]
  dsimp only [topPb, Option.map]
  simp only [hne1, ↓reduceIte, hcf, hdir]
  rfl

private theorem spqrRecvPanicBranchCost_v1States {F : ShaCompress} {K : MlKem}
    {decodeCost msgDeserCost statesFromPbCost statesRecvOkCost statesRecvPanicCost
     chainFromPbCost chainNewCost chainFromCost chainAddEpochCost rkPanicCost}
    {stateBs msgBs : List (BitVec 8)} {w : TopWitness F} {mp : MsgPreamble}
    {sckaMsg : Message spqrPolyApi}
    (hmp : msgPreamble msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) stateBs = .ok (topPb w.st w.vn? w.ch?))
    (hv1 : mp.version = 1#8)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) w.st.into_pb = .ok w.st)
    (hpan : (w.st.recv K sckaMsg).isPanic = true) :
    spqrRecvPanicBranchCost F K decodeCost msgDeserCost statesFromPbCost statesRecvOkCost
      statesRecvPanicCost chainFromPbCost chainNewCost chainFromCost chainAddEpochCost rkPanicCost
      stateBs msgBs =
      decodeCost stateBs + (msgDeserCost mp.epoch mp.remaining + statesFromPbCost w.st.into_pb +
        statesRecvPanicCost w.st sckaMsg) := by
  unfold spqrRecvPanicBranchCost
  rw [hmp, hdec]
  dsimp only [topPb]
  simp only [hv1, ↓reduceIte, hdes, hfp]
  cases hr : w.st.recv K sckaMsg with
  | ok _ => rw [hr] at hpan; cases hpan
  | error e =>
    cases e with
    | err _ => rw [hr] at hpan; cases hpan
    | panic _ => rfl

private theorem spqrRecvPanicBranchCost_v1Chain {F : ShaCompress} {K : MlKem}
    {decodeCost msgDeserCost statesFromPbCost statesRecvOkCost statesRecvPanicCost
     chainFromPbCost chainNewCost chainFromCost chainAddEpochCost rkPanicCost}
    {stateBs msgBs : List (BitVec 8)} {w : TopWitness F} {mp : MsgPreamble}
    {sckaMsg : Message spqrPolyApi} {rOut : V1Recv spqrPolyApi (spqrAuthApi F)} {ch1 : Chain}
    (hmp : msgPreamble msgBs = .ok mp)
    (hdec : decodeState (spqrDeps F K) stateBs = .ok (topPb w.st w.vn? w.ch?))
    (hv1 : mp.version = 1#8)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) w.st.into_pb = .ok w.st)
    (hsr : w.st.recv K sckaMsg = .ok rOut)
    (hcf : chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok w.chE)
    (hadd : (match rOut.key with | some es => w.chE.addEpoch (spqrHkdfWith F) es | none => .ok w.chE) = .ok ch1) :
    spqrRecvPanicBranchCost F K decodeCost msgDeserCost statesFromPbCost statesRecvOkCost
      statesRecvPanicCost chainFromPbCost chainNewCost chainFromCost chainAddEpochCost rkPanicCost
      stateBs msgBs =
      decodeCost stateBs + (msgDeserCost mp.epoch mp.remaining + statesFromPbCost w.st.into_pb +
        (statesRecvOkCost w.st sckaMsg + chainFromCost (w.ch?.map Chain.intoPb) w.vn? +
          ((match rOut.key with | some es => chainAddEpochCost w.chE es | none => 0) +
            rkPanicCost ch1 (mp.epoch - 1#64) mp.index))) := by
  unfold spqrRecvPanicBranchCost
  rw [hmp, hdec]
  dsimp only [topPb]
  simp only [hv1, ↓reduceIte, hdes, hfp, hsr, hcf]
  cases hk : rOut.key with
  | none => simp only [hk] at hadd ⊢; injection hadd with hch; subst hch; rfl
  | some es => simp only [hk] at hadd ⊢; rw [hadd]

private theorem bs_split_prefix {bs : List (BitVec 8)} {n1 n2 : Nat} (h : bs.length = n1 + n2) :
    bs = bs.take n1 ++ bs.drop n1 ∧ (bs.take n1).length = n1 ∧ (bs.drop n1).length = n2 :=
  ⟨(List.take_append_drop n1 bs).symm, by simp [h], by simp [h]⟩

private theorem ptsTo_split_prefix (addr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    {n1 n2 : Nat} (h : bs.length = n1 + n2) (h64 : n1 + n2 ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (bs.take n1) ∗ ptsTo (addr + BitVec.ofNat 64 n1) dq (bs.drop n1)) := by
  have ⟨heq, h1, _⟩ := bs_split_prefix h
  conv_lhs => rw [heq]
  rw [ptsTo_append (by simp [h1]; omega), h1]

private theorem ptsTo_split_u64_head (addr : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = 8 + n) (h64 : 8 + n ≤ 2 ^ 64) :
    ptsTo addr .full bs =
      (ptsToU64 addr .full (word64OfBytesLE bs 0) ∗
        ptsTo (addr + 8#64) .full (bs.drop 8)) := by
  rw [ptsTo_split_prefix addr .full h h64]
  have h8 : (bs.take 8).length = 8 := by simp [h]
  have hle : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    have h0 : word64OfBytesLE (bs.take 8) 0 = word64OfBytesLE bs 0 := by
      simp [word64OfBytesLE, word32OfBytesLE, List.getD]
    rw [← h0]
    exact LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes64_word64_exact h8
  dsimp only [ptsToU64]; rw [hle]

private theorem ptsTo_split_w128_w64_tail (addr : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = 32 + n) (h64 : 32 + n ≤ 2 ^ 64) :
    ptsTo addr .full bs =
      (ptsToU64 addr .full (word64OfBytesLE bs 0) ∗
       ptsTo (addr + 8#64) .full (leBytes128 (word128OfBytesLE bs 8)) ∗
       ptsToU64 (addr + 24#64) .full (word64OfBytesLE bs 24) ∗
       ptsTo (addr + 32#64) .full (bs.drop 32)) := by
  have h0 : bs.length = 8 + (24 + n) := by omega
  rw [ptsTo_split_u64_head addr h0 (by omega)]
  have h1 : (bs.drop 8).length = 16 + (8 + n) := by simp [h]; omega
  rw [ptsTo_split_prefix (addr + 8#64) .full h1 (by omega)]
  have h16 : ((bs.drop 8).take 16).length = 16 := by simp [h1]
  have hq : leBytes128 (word128OfBytesLE bs 8) = (bs.drop 8).take 16 := by
    have heq : word128OfBytesLE ((bs.drop 8).take 16) 0 = word128OfBytesLE bs 8 := by
      simp [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_drop]
    rw [← heq]
    exact LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes128_word128_exact h16
  rw [← hq, show addr + 8#64 + BitVec.ofNat 64 16 = addr + 24#64 by rw [BitVec.add_assoc]; rfl]
  rw [List.drop_drop]
  have h2 : (bs.drop (16 + 8)).length = 8 + n := by simp [h]; omega
  rw [ptsTo_split_u64_head (addr + 24#64) h2 (by omega)]
  have hw24 : word64OfBytesLE (bs.drop (16 + 8)) 0 = word64OfBytesLE bs 24 := by
    simp [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_drop]
  rw [hw24, show addr + 24#64 + 8#64 = addr + 32#64 by rw [BitVec.add_assoc]; rfl,
    List.drop_drop, show 8 + (16 + 8) = 32 by rfl]

private theorem cap_ne_niche_minus2 {cap : Nat} (hc : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 2#64 != 0#64) = true ∧ (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := by
  have h1 : (BitVec.ofNat 64 cap + 2#64).toNat = cap + 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cap < 2 ^ 64 by omega),
      show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (show cap + 2 < 2 ^ 64 by omega)]
  have h2 : (BitVec.ofNat 64 cap + 1#64).toNat = cap + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cap < 2 ^ 64 by omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (show cap + 1 < 2 ^ 64 by omega)]
  constructor
  · rw [bne_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; rw [h1] at this; simp at this
  · rw [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq; rw [h2] at this; simp at this

private theorem sep_pull_exists_r {α : Type} {A : SepProp} {P : α → SepProp} {Q : SepProp}
    (h : ∀ x, A ∗ P x ⊢ Q) : A ∗ (∃ₛ x, P x) ⊢ Q := by
  rw [sepExists_sepConj_right]; exact sepExists_elim h

private theorem sep_pull_exists_l {α : Type} {P : α → SepProp} {A Q : SepProp}
    (h : ∀ x, P x ∗ A ⊢ Q) : (∃ₛ x, P x) ∗ A ⊢ Q := by
  rw [sepExists_sepConj_left]; exact sepExists_elim h

private theorem sep_pull_pure_r {φ : Prop} {A B Q : SepProp}
    (h : φ → A ∗ B ⊢ Q) : A ∗ (⌜φ⌝ ∗ B) ⊢ Q :=
  Entails.trans (by sep_perm : A ∗ (⌜φ⌝ ∗ B) ⊢ ⌜φ⌝ ∗ (A ∗ B)) (pure_sepConj_elim_left h)

private theorem sep_pull_pure_l {φ : Prop} {A B Q : SepProp}
    (h : φ → A ∗ B ⊢ Q) : (⌜φ⌝ ∗ A) ∗ B ⊢ Q := by
  rw [sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem pad_intro {n : Nat} {addr : BitVec 64} {tail : List (BitVec 8)} (ht : tail.length = n) :
    ptsTo addr .full tail ⊢ ∃ₛ pad : List (BitVec 8), ⌜pad.length = n⌝ ∗ ptsTo addr .full pad :=
  Entails.trans (pure_sepConj_intro_left ht Entails.rfl)
    (sepExists_intro (fun pad : List (BitVec 8) => ⌜pad.length = n⌝ ∗ ptsTo addr .full pad) tail)

private theorem optVn_split_48 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (opt : Option VersionNegotiationPB) (hbnd : ptr.toNat + 0x30 ≤ 2 ^ 64) :
    OptVersionNegotiationPBOwn block ptr .full opt ⊢
      ∃ₛ (bs48 : List (BitVec 8)) (Hvn : SepProp),
        ⌜bs48.length = 48 ∧
          (word64OfBytesLE bs48 0 + 2#64 != 0#64) = true ∧
          (word64OfBytesLE bs48 0 + 1#64 == 0#64) = opt.isNone ∧
          (∀ vn, opt = some vn → bs48.getD 40 0#8 = vn.minVersion.truncate 8) ∧
          (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
            (ptsTo dst .full bs48 ∗ Hvn) ⊢ OptVersionNegotiationPBOwn block dst .full opt)⌝ ∗
        ptsTo ptr .full bs48 ∗ Hvn := by
  cases opt with
  | none =>
    unfold OptVersionNegotiationPBOwn
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, htail⟩ => ?_
    let bs48 := leBytes64 vecNoneNicheWord ++ tail
    have hbs48 : bs48.length = 48 := by simp [bs48, leBytes64, htail]
    have hw0 : word64OfBytesLE bs48 0 = vecNoneNicheWord := by
      have htake : bs48.take 8 = leBytes64 vecNoneNicheWord := by
        simp [bs48, leBytes64]
      have h0 : word64OfBytesLE bs48 0 = word64OfBytesLE (bs48.take 8) 0 := by
        simp [word64OfBytesLE, word32OfBytesLE, List.getD]
      rw [h0, htake, AtomSep.Pure.word64OfBytesLE_leBytes64]
    have happ : ∀ p : BitVec 64, ptsTo p .full bs48 = (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) := by
      intro p; dsimp only [bs48, ptsToU64]
      rw [ptsTo_append (by simp [leBytes64, htail])]; simp [leBytes64]
    refine Entails.trans ?_ (sepExists_intro _ bs48)
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ⟨hbs48, by rw [hw0]; decide, by rw [hw0]; decide,
      (fun _ h => by cases h), fun dst hdst => ?_⟩ ?_
    · rw [happ dst]
      refine Entails.trans (by sep_cancel : (ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full tail) ∗ emp ⊢
        ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full tail) ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hdst, htail⟩ Entails.rfl
    · rw [happ ptr]; sep_cancel
  | some vn =>
    unfold OptVersionNegotiationPBOwn VersionNegotiationPBOwn
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    unfold LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecOwn
    refine sep_pull_exists_l fun cap => sep_pull_exists_l fun bufPtr => sep_pull_pure_l fun hvec => ?_
    have h18_bnd : (ptr + 0x18#64).toNat + 12 ≤ 2 ^ 64 := by
      have := LibsignalBinary.Proofs.Spqr.RelocOwn.add_ofNat_bound (ptr := ptr) (n1 := 24) (n2 := 24) (by omega)
      have h24 : (24#64 : BitVec 64) = 0x18#64 := rfl
      rw [h24] at this; omega
    have hopt_rel : Relocatable 12 (fun p => LibsignalBinary.Proofs.Spqr.Defs.OptChainParamsPBOwn p .full vn.chainParams) :=
      LibsignalBinary.Proofs.Spqr.ProtoMergeReloc.relocatable_optChainParamsPBOwn vn.chainParams
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (hopt_rel (ptr + 0x18#64) h18_bnd))) ?_
    rw [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun bCp => ?_
    rw [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun hCp => ?_
    conv_lhs => rhs; rw [sepConj_assoc]
    refine sep_pull_pure_r fun ⟨hbCp_len, hbCp_re⟩ => ?_
    let bAk := leBytes64 (BitVec.ofNat 64 cap) ++
      leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 vn.authKey.length)
    let bs48 := bAk ++ bCp ++ leBytes32 vn.direction ++ leBytes32 vn.minVersion ++ pad
    have hbs48 : bs48.length = 48 := by
      simp [bs48, bAk, leBytes64, leBytes32, hbCp_len, hpad]
    have hw0 : word64OfBytesLE bs48 0 = BitVec.ofNat 64 cap := by
      have htake : bs48.take 8 = leBytes64 (BitVec.ofNat 64 cap) := by
        simp [bs48, bAk, leBytes64]
      have h0 : word64OfBytesLE bs48 0 = word64OfBytesLE (bs48.take 8) 0 := by
        simp [word64OfBytesLE, word32OfBytesLE, List.getD]
      rw [h0, htake, AtomSep.Pure.word64OfBytesLE_leBytes64]
    have hb40 : bs48.getD 40 0#8 = vn.minVersion.truncate 8 := by
      have hlen_pre : (bAk ++ bCp ++ leBytes32 vn.direction).length = 40 := by
        simp [bAk, leBytes64, leBytes32, hbCp_len]
      have hdrop : bs48.drop 40 = leBytes32 vn.minVersion ++ pad := by
        dsimp only [bs48]
        rw [List.append_assoc _ (leBytes32 vn.minVersion), List.drop_left' hlen_pre]
      have hget : bs48.getD 40 0#8 = (bs48.drop 40).getD 0 0#8 := by
        simp [List.getD, List.getElem?_drop]
      rw [hget, hdrop]
      simp only [leBytes32, List.getD, List.cons_append, List.getElem?_cons_zero, Option.getD_some]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb', BitVec.truncate]
    have ⟨hne2, hne1⟩ := cap_ne_niche_minus2 hvec.2.2.1
    let Hheap :=
      (if cap = 0 then emp
       else ptsTo bufPtr .full vn.authKey ∗
         (if Dfrac.full = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
            block bufPtr cap
          else emp)) ∗ hCp
    have hpts_eq : ∀ p : BitVec 64,
        p.toNat + 48 ≤ 2 ^ 64 →
        ptsTo p .full bs48 =
          (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
           ptsToU64 (p + 8#64) .full bufPtr ∗
           ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
           ptsTo (p + 0x18#64) .full bCp ∗
           ptsToU32 (p + 0x24#64) .full vn.direction ∗
           ptsToU32 (p + 0x28#64) .full vn.minVersion ∗
           ptsTo (p + 0x2c#64) .full pad) := by
      intro p hp
      dsimp only [bs48, bAk, ptsToU64, ptsToU32]
      simp only [List.append_assoc]
      have h1 : (leBytes64 (BitVec.ofNat 64 cap)).length = 8 := by simp [leBytes64]
      have h2 : (leBytes64 bufPtr).length = 8 := by simp [leBytes64]
      have h3 : (leBytes64 (BitVec.ofNat 64 vn.authKey.length)).length = 8 := by simp [leBytes64]
      have h4 : (leBytes32 vn.direction).length = 4 := by simp [leBytes32]
      have h5 : (leBytes32 vn.minVersion).length = 4 := by simp [leBytes32]
      rw [ptsTo_append (by simp [h1, h2, h3, hbCp_len, h4, h5, hpad]), h1]
      rw [ptsTo_append (by simp [h2, h3, hbCp_len, h4, h5, hpad]), h2]
      rw [ptsTo_append (by simp [h3, hbCp_len, h4, h5, hpad]), h3]
      rw [ptsTo_append (by simp [hbCp_len, h4, h5, hpad]), hbCp_len]
      rw [ptsTo_append (by simp [h4, h5, hpad]), h4]
      rw [ptsTo_append (by simp [h5, hpad]), h5]
      have ha16 : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
      have ha24 : p + 8#64 + 8#64 + 8#64 = p + 0x18#64 := by bv_omega
      have ha36 : p + 8#64 + 8#64 + 8#64 + 12#64 = p + 0x24#64 := by bv_omega
      have ha40 : p + 8#64 + 8#64 + 8#64 + 12#64 + 4#64 = p + 0x28#64 := by bv_omega
      have ha44 : p + 8#64 + 8#64 + 8#64 + 12#64 + 4#64 + 4#64 = p + 0x2c#64 := by bv_omega
      rw [ha44, ha40, ha36, ha24, ha16]
    refine Entails.trans ?_ (sepExists_intro _ bs48)
    refine Entails.trans ?_ (sepExists_intro _ Hheap)
    refine pure_sepConj_intro_left ⟨hbs48, by rw [hw0]; exact hne2, by rw [hw0]; exact hne1,
      fun vn' h => by injection h with h'; subst h'; exact hb40, fun dst hdst => ?_⟩ ?_
    · refine Entails.trans ?_ (sepExists_intro _ pad)
      refine pure_sepConj_intro_left ⟨hdst, hpad⟩ ?_
      rw [hpts_eq dst hdst]
      have hdst18 : (dst + 0x18#64).toNat + 12 ≤ 2 ^ 64 := by
        have := LibsignalBinary.Proofs.Spqr.RelocOwn.add_ofNat_bound (ptr := dst) (n1 := 24) (n2 := 24) (by omega)
        have h24 : (24#64 : BitVec 64) = 0x18#64 := rfl
        rw [h24] at this; omega
      have hvec_dst : (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (dst + 8#64) .full bufPtr ∗
          ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
          (if cap = 0 then emp else ptsTo bufPtr .full vn.authKey ∗
            (if Dfrac.full = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
              block bufPtr cap else emp))) ⊢
          SpqrByteVecOwn block dst .full vn.authKey := by
        unfold LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecOwn
        refine Entails.trans ?_ (sepExists_intro _ cap)
        refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        exact pure_sepConj_intro_left ⟨by omega, hvec.2.1, hvec.2.2.1, hvec.2.2.2.1, hvec.2.2.2.2⟩ Entails.rfl
      have hcp_dst := hbCp_re (dst + 0x18#64) hdst18
      dsimp only [Hheap]
      refine Entails.trans (by sep_perm) (sepConj_mono hvec_dst (sepConj_mono hcp_dst Entails.rfl))
    · rw [hpts_eq ptr hbnd]; dsimp only [Hheap]; sep_cancel

private theorem optChainPB_peek_head (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (opt : Option ChainPB) (hbnd : ptr.toNat + 0x50 ≤ 2 ^ 64) :
    OptChainPBOwn block ptr .full opt ⊢
      ∃ₛ (w0 : BitVec 64) (R : SepProp),
        ⌜(w0 + 1#64 == 0#64) = opt.isNone ∧
          ((ptsToU64 ptr .full w0 ∗ R) ⊢ OptChainPBOwn block ptr .full opt)⌝ ∗
        ptsToU64 ptr .full w0 ∗ R := by
  cases opt with
  | none =>
    unfold OptChainPBOwn
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, htail⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (ptr + 8#64) .full tail))
    refine pure_sepConj_intro_left ⟨by decide, ?_⟩ Entails.rfl
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left ⟨hbnd, htail⟩ Entails.rfl
  | some pb =>
    unfold OptChainPBOwn ChainPBOwn
    refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun h => ?_
    have ⟨_, hne1⟩ := cap_ne_niche_minus2 (show cap < 2 ^ 63 by omega)
    let R : SepProp :=
      ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 pb.links.length) ∗
      (if cap = 0 then emp
       else LibsignalBinary.Proofs.Spqr.Defs.ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
         (if Dfrac.full = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
            block bufPtr (cap * 112)
          else emp)) ∗
      SpqrByteVecOwn block (ptr + 0x18#64) .full pb.nextRoot ∗
      ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗
      ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
      LibsignalBinary.Proofs.Spqr.Defs.OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗
      ptsToU32 (ptr + 0x4c#64) .full pb.direction
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
    refine Entails.trans ?_ (sepExists_intro _ R)
    refine pure_sepConj_intro_left ⟨hne1, ?_⟩ (by dsimp only [R]; sep_perm)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left h (by dsimp only [R]; sep_perm)

private theorem v1StatePBOwn_peek_head (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : V1State) (hbnd : ptr.toNat + 0xe0 ≤ 2 ^ 64) :
    V1StatePBOwn block ptr .full pb ⊢
      ∃ₛ (w0 : BitVec 64) (R : SepProp),
        ⌜(w0 + 3#64 == 0#64) = false ∧ ((ptsToU64 ptr .full w0 ∗ R) ⊢ V1StatePBOwn block ptr .full pb)⌝ ∗
        ptsToU64 ptr .full w0 ∗ R := by
  have hmk : ∀ (w0 : BitVec 64) (R : SepProp),
      (w0 + 3#64 == 0#64) = false →
      ((ptsToU64 ptr .full w0 ∗ R) ⊢ V1StatePBOwn block ptr .full pb) →
      (ptsToU64 ptr .full w0 ∗ R) ⊢
        ∃ₛ (w : BitVec 64) (R' : SepProp),
          ⌜(w + 3#64 == 0#64) = false ∧ ((ptsToU64 ptr .full w ∗ R') ⊢ V1StatePBOwn block ptr .full pb)⌝ ∗
          ptsToU64 ptr .full w ∗ R' := by
    intro w0 R hne hre
    refine Entails.trans ?_ (sepExists_intro _ w0)
    refine Entails.trans ?_ (sepExists_intro _ R)
    exact pure_sepConj_intro_left ⟨hne, hre⟩ Entails.rfl
  cases hst : pb.innerState with
  | none =>
    conv_lhs => unfold V1StatePBOwn; rw [hst]
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
    refine hmk nicheMinus2Word (ptsTo (ptr + 8#64) .full tail) (by decide) ?_
    unfold V1StatePBOwn; rw [hst]; dsimp only
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left ⟨hbnd, ht⟩ Entails.rfl
  | some v =>
    cases v with
    | ct1Sampled s =>
      conv_lhs => unfold V1StatePBOwn; rw [hst]; dsimp only
      conv_lhs => unfold LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1SampledPBOwn LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptUnchunkedCt1SentPBOwn
      cases huc : s.uc with
      | none =>
        dsimp only
        refine pure_sepConj_elim_left fun _ => sep_pull_exists_l fun tail => sep_pull_pure_l fun ⟨_, ht⟩ => ?_
        refine Entails.trans (by sep_perm) (hmk vecNoneNicheWord _ (by decide) ?_)
        unfold V1StatePBOwn; rw [hst]; dsimp only
        unfold LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1SampledPBOwn LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptUnchunkedCt1SentPBOwn
        rw [huc]; dsimp only
        refine pure_sepConj_intro_left hbnd ?_
        rw [← sepConj_assoc]
        refine sepConj_mono_left _ ?_
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left ⟨by omega, ht⟩ Entails.rfl
      | some u =>
        dsimp only
        conv_lhs => unfold LibsignalBinary.Proofs.Spqr.ProtoPBDefs.UnchunkedCt1SentPBOwn LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecOwn
        refine pure_sepConj_elim_left fun _ => sep_pull_pure_l fun _ => ?_
        rw [sepConj_assoc]
        refine sep_pull_exists_l fun cap => sep_pull_exists_l fun bufPtr => sep_pull_pure_l fun hv => ?_
        have hne3 : (BitVec.ofNat 64 cap + 3#64 == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have hto : (BitVec.ofNat 64 cap + 3#64).toNat = cap + 3 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cap < 2 ^ 64 by omega),
              show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (show cap + 3 < 2 ^ 64 by omega)]
          have := congrArg BitVec.toNat heq; rw [hto] at this; simp at this
        rw [sepConj_assoc]
        refine hmk (BitVec.ofNat 64 cap) _ hne3 ?_
        unfold V1StatePBOwn; rw [hst]; dsimp only
        unfold LibsignalBinary.Proofs.Spqr.ProtoPBDefs.ChunkedCt1SampledPBOwn LibsignalBinary.Proofs.Spqr.ProtoPBDefs.OptUnchunkedCt1SentPBOwn
        rw [huc]; dsimp only
        unfold LibsignalBinary.Proofs.Spqr.ProtoPBDefs.UnchunkedCt1SentPBOwn LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecOwn
        refine pure_sepConj_intro_left hbnd ?_
        rw [← sepConj_assoc, ← sepConj_assoc]
        refine sepConj_mono_left _ (pure_sepConj_intro_left (by omega) (sepConj_mono_left _ ?_))
        refine Entails.trans ?_ (sepExists_intro _ cap)
        refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        exact pure_sepConj_intro_left hv Entails.rfl
    | keysUnsampled _ | keysSampled _ | headerSent _ | ct1Received _ | ekSentCt1Received _
    | noHeaderReceived _ | headerReceived _ | ekReceivedCt1Sampled _ | ct1Acknowledged _ | ct2Sampled _ =>
      conv_lhs => unfold V1StatePBOwn; rw [hst]; dsimp only
      refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      refine hmk _ _ ?_ ?_
      · decide
      · unfold V1StatePBOwn; rw [hst]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left ⟨hbnd, ht⟩ Entails.rfl

private theorem relocatable_unchunkedCt1SentEkReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApi F)) :
    Relocatable 0x80 (fun p => LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt1SentEkReceivedOwn block p .full u) := by
  have hseq :=
    Relocatable.seq (relocatable_authenticatorOwn block u.auth)
      (Relocatable.seq (relocatable_spqrByteVecOwn block u.es)
        (Relocatable.seq (relocatable_spqrByteVecOwn block u.ek)
          (Relocatable.seq (relocatable_spqrByteVecOwn block u.ct1) (relocatable_ptsToU64 u.epoch))))
  refine Relocatable.congr (fun p _ => ?_) hseq.bound_left
  unfold LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt1SentEkReceivedOwn
  rw [show p + 48#64 + 24#64 = p + 0x48#64 by rw [BitVec.add_assoc]; rfl,
    show p + 0x48#64 + 24#64 = p + 0x60#64 by rw [BitVec.add_assoc]; rfl,
    show p + 0x60#64 + 24#64 = p + 0x78#64 by rw [BitVec.add_assoc]; rfl]
  exact ⟨Entails.rfl, Entails.rfl⟩

private theorem relocatable_chunkedEkRecvCt1SampledOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x210 (fun p => LibsignalBinary.Proofs.Spqr.StatesDefs.ChunkedEkReceivedCt1SampledOwn block p .full s) := by
  have hseq := Relocatable.seq (relocatable_polyEncoderOwn block s.sending_ct1)
    (relocatable_unchunkedCt1SentEkReceivedOwn block s.uc)
  refine Relocatable.congr (fun p _ => ?_) hseq.bound_left
  unfold LibsignalBinary.Proofs.Spqr.StatesDefs.ChunkedEkReceivedCt1SampledOwn
  exact ⟨Entails.rfl, Entails.rfl⟩

private theorem split_tag_reloc_928 {P : BitVec 64 → SepProp} (tag : BitVec 64)
    (hP : Relocatable 0x398 P) (htag : (tag + 1#64 == 0#64) = false)
    (ptr : BitVec 64) (hbnd : ptr.toNat + 0x3a0 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full tag ∗ P (ptr + 8#64)) ⊢
      ∃ₛ (bs928 : List (BitVec 8)) (H : SepProp),
        ⌜bs928.length = 928 ∧ (word64OfBytesLE bs928 0 + 1#64 == 0#64) = false ∧
          (∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
            (ptsTo dst .full bs928 ∗ H) ⊢ (ptsToU64 dst .full tag ∗ P (dst + 8#64)))⌝ ∗
        ptsTo ptr .full bs928 ∗ H := by
  have h8bnd : (ptr + 8#64).toNat + 0x398 ≤ 2 ^ 64 := by
    have := LibsignalBinary.Proofs.Spqr.RelocOwn.add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 0x398) (by omega)
    simpa using this
  refine Entails.trans (sepConj_mono_right _ (hP (ptr + 8#64) h8bnd)) ?_
  refine sep_pull_exists_r fun bs920 => sep_pull_exists_r fun H => sep_pull_pure_r fun ⟨hbs920, hre⟩ => ?_
  let bs928 := leBytes64 tag ++ bs920
  have hbs928 : bs928.length = 928 := by simp [bs928, leBytes64, hbs920]
  have hw0 : word64OfBytesLE bs928 0 = tag := by
    have htake : bs928.take 8 = leBytes64 tag := by simp [bs928, leBytes64]
    have h0 : word64OfBytesLE bs928 0 = word64OfBytesLE (bs928.take 8) 0 := by
      simp [word64OfBytesLE, word32OfBytesLE, List.getD]
    rw [h0, htake, AtomSep.Pure.word64OfBytesLE_leBytes64]
  have happ : ∀ p : BitVec 64, ptsTo p .full bs928 = (ptsToU64 p .full tag ∗ ptsTo (p + 8#64) .full bs920) := by
    intro p; dsimp only [bs928, ptsToU64]
    rw [ptsTo_append (by simp [leBytes64, hbs920])]; simp [leBytes64]
  refine Entails.trans ?_ (sepExists_intro _ bs928)
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left ⟨hbs928, by rw [hw0]; exact htag, fun dst hdst => ?_⟩ ?_
  · rw [happ dst]
    have hdst8 : (dst + 8#64).toNat + 0x398 ≤ 2 ^ 64 := by
      have := LibsignalBinary.Proofs.Spqr.RelocOwn.add_ofNat_bound (ptr := dst) (n1 := 8) (n2 := 0x398) (by omega)
      simpa using this
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (hre (dst + 8#64) hdst8))
  · rw [happ ptr]; sep_cancel

private theorem relocatable_polyEncoderTag64Body (block : BitVec 64 → Nat → SepProp)
    (enc : CryptoVerification.LibsignalSpqrV1.PolyEncoder) :
    Relocatable 0x188 (fun p =>
      ∃ₛ pad1 : List (BitVec 8),
        ⌜pad1.length = 4⌝ ∗ ptsToU32 (p + 0x180#64) .full enc.idx ∗ ptsTo (p + 0x184#64) .full pad1 ∗
        match enc.s with
        | .points pts => ⌜pts.length = 16⌝ ∗ LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn block p .full pts
        | .polys polys => ⌜polys.length = 16⌝ ∗ LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn block p .full polys) := by
  cases hs : enc.s with
  | points pts =>
    have hbase := Relocatable.pure_left (pts.length = 16) fun hlen =>
      Relocatable.seq (n1 := 0x180)
        (by rw [show (0x180 : Nat) = 24 * pts.length by omega]
            exact LibsignalBinary.Proofs.Spqr.RelocOwn.relocatable_pointSliceOwn block pts)
        (Relocatable.seq (relocatable_ptsToU32 enc.idx) (relocatable_pad 4))
    refine Relocatable.congr (fun p _ => ?_) hbase
    rw [show p + BitVec.ofNat 64 0x180 = p + 0x180#64 from rfl,
      show p + 0x180#64 + BitVec.ofNat 64 4 = p + 0x184#64 by rw [BitVec.add_assoc]; rfl]
    constructor
    · refine pure_sepConj_elim_left fun hlen => ?_
      rw [← sepConj_assoc]
      refine sep_pull_exists_r fun pad1 => sep_pull_pure_r fun hp1 => ?_
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine pure_sepConj_intro_left hp1 ?_
      refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl)))
    · refine sepExists_elim fun pad1 => pure_sepConj_elim_left fun hp1 => ?_
      rw [← sepConj_assoc]
      refine sep_pull_pure_r fun hlen => ?_
      refine pure_sepConj_intro_left hlen (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (pad_intro hp1))))
  | polys polys =>
    have hbase := Relocatable.pure_left (polys.length = 16) fun hlen =>
      Relocatable.seq (n1 := 0x180)
        (by rw [show (0x180 : Nat) = 24 * polys.length by omega]
            exact LibsignalBinary.Proofs.Spqr.RelocOwn.relocatable_polySliceOwn block polys)
        (Relocatable.seq (relocatable_ptsToU32 enc.idx) (relocatable_pad 4))
    refine Relocatable.congr (fun p _ => ?_) hbase
    rw [show p + BitVec.ofNat 64 0x180 = p + 0x180#64 from rfl,
      show p + 0x180#64 + BitVec.ofNat 64 4 = p + 0x184#64 by rw [BitVec.add_assoc]; rfl]
    constructor
    · refine pure_sepConj_elim_left fun hlen => ?_
      rw [← sepConj_assoc]
      refine sep_pull_exists_r fun pad1 => sep_pull_pure_r fun hp1 => ?_
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine pure_sepConj_intro_left hp1 ?_
      refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hlen Entails.rfl)))
    · refine sepExists_elim fun pad1 => pure_sepConj_elim_left fun hp1 => ?_
      rw [← sepConj_assoc]
      refine sep_pull_pure_r fun hlen => ?_
      refine pure_sepConj_intro_left hlen (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (pad_intro hp1))))

private theorem statesOwn_split_head_ne_neg1 {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F)) (hbnd : ptr.toNat + 0x3a0 ≤ 2 ^ 64) :
    StatesOwn block ptr .full st ⊢
      ∃ₛ (bs928 : List (BitVec 8)) (Hst : SepProp),
        ⌜bs928.length = 928 ∧
          (word64OfBytesLE bs928 0 + 1#64 == 0#64) = false ∧
          (∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
            (ptsTo dst .full bs928 ∗ Hst) ⊢ StatesOwn block dst .full st)⌝ ∗
        ptsTo ptr .full bs928 ∗ Hst := by
  have hwrap : ∀ (tag : BitVec 64) {P : BitVec 64 → SepProp} (hP : Relocatable 0x398 P)
      (htag : (tag + 1#64 == 0#64) = false)
      (hfwd : StatesOwn block ptr .full st ⊢ ptsToU64 ptr .full tag ∗ P (ptr + 8#64))
      (hbwd : ∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
        (ptsToU64 dst .full tag ∗ P (dst + 8#64)) ⊢ StatesOwn block dst .full st),
      StatesOwn block ptr .full st ⊢
        ∃ₛ (bs928 : List (BitVec 8)) (Hst : SepProp),
          ⌜bs928.length = 928 ∧ (word64OfBytesLE bs928 0 + 1#64 == 0#64) = false ∧
            (∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
              (ptsTo dst .full bs928 ∗ Hst) ⊢ StatesOwn block dst .full st)⌝ ∗
          ptsTo ptr .full bs928 ∗ Hst := by
    intro tag P hP htag hfwd hbwd
    refine Entails.trans hfwd (Entails.trans (split_tag_reloc_928 tag hP htag ptr hbnd) ?_)
    refine sepExists_elim fun bs928 => sepExists_elim fun H => pure_sepConj_elim_left fun ⟨hl, hn, hr⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ bs928)
    refine Entails.trans ?_ (sepExists_intro _ H)
    exact pure_sepConj_intro_left ⟨hl, hn, fun dst hdst => Entails.trans (hr dst hdst) (hbwd dst hdst)⟩ Entails.rfl
  cases st with
  | keysUnsampled s =>
    refine hwrap 2#64 (Relocatable.seq (relocatable_unchunkedKeysUnsampledOwn block s.uc) (relocatable_pad 864))
      (by decide) ?_ ?_
    · unfold StatesOwn; dsimp only; refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      rw [show ptr + 8#64 + 0x38#64 = ptr + 0x40#64 by rw [BitVec.add_assoc]; rfl]
      exact sepConj_mono_right _ (sepConj_mono_right _ (pad_intro ht))
    · intro dst hdst; unfold StatesOwn; dsimp only
      rw [show dst + 8#64 + 0x38#64 = dst + 0x40#64 by rw [BitVec.add_assoc]; rfl, ← sepConj_assoc]
      refine sep_pull_exists_r fun tail => sep_pull_pure_r fun ht => ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hdst, ht⟩ (by sep_perm)
  | keysSampled s =>
    refine hwrap 3#64 (Relocatable.seq (relocatable_polyEncoderOwn block s.sending_hdr)
      (Relocatable.seq (relocatable_unchunkedHeaderSentOwn block s.uc) (relocatable_pad 416)))
      (by decide) ?_ ?_
    · unfold StatesOwn; dsimp only; refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      rw [show ptr + 8#64 + 0x190#64 = ptr + 0x198#64 by rw [BitVec.add_assoc]; rfl,
        show ptr + 0x198#64 + 0x68#64 = ptr + 0x200#64 by rw [BitVec.add_assoc]; rfl]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pad_intro ht)))
    · intro dst hdst; unfold StatesOwn; dsimp only
      rw [show dst + 8#64 + 0x190#64 = dst + 0x198#64 by rw [BitVec.add_assoc]; rfl,
        show dst + 0x198#64 + 0x68#64 = dst + 0x200#64 by rw [BitVec.add_assoc]; rfl,
        ← sepConj_assoc, ← sepConj_assoc]
      refine sep_pull_exists_r fun tail => sep_pull_pure_r fun ht => ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hdst, ht⟩ (by sep_perm)
  | headerSent s =>
    refine hwrap 4#64 (Relocatable.seq (relocatable_chunkedHeaderSentOwn block s) (relocatable_pad 40))
      (by decide) ?_ ?_
    · unfold StatesOwn; dsimp only; refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      rw [show ptr + 8#64 + 0x370#64 = ptr + 0x378#64 by rw [BitVec.add_assoc]; rfl]
      exact sepConj_mono_right _ (sepConj_mono_right _ (pad_intro ht))
    · intro dst hdst; unfold StatesOwn; dsimp only
      rw [show dst + 8#64 + 0x370#64 = dst + 0x378#64 by rw [BitVec.add_assoc]; rfl, ← sepConj_assoc]
      refine sep_pull_exists_r fun tail => sep_pull_pure_r fun ht => ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hdst, ht⟩ (by sep_perm)
  | ct1Received s =>
    refine hwrap 5#64 (Relocatable.seq (relocatable_chunkedCt1RecvOwn block s) (relocatable_pad 416))
      (by decide) ?_ ?_
    · unfold StatesOwn; dsimp only; refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      rw [show ptr + 8#64 + 0x1f8#64 = ptr + 0x200#64 by rw [BitVec.add_assoc]; rfl]
      exact sepConj_mono_right _ (sepConj_mono_right _ (pad_intro ht))
    · intro dst hdst; unfold StatesOwn; dsimp only
      rw [show dst + 8#64 + 0x1f8#64 = dst + 0x200#64 by rw [BitVec.add_assoc]; rfl, ← sepConj_assoc]
      refine sep_pull_exists_r fun tail => sep_pull_pure_r fun ht => ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hdst, ht⟩ (by sep_perm)
  | ekSentCt1Received s =>
    refine hwrap 6#64 (Relocatable.seq (relocatable_chunkedEkSentCt1Own block s) (relocatable_pad 416))
      (by decide) ?_ ?_
    · unfold StatesOwn; dsimp only; refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      rw [show ptr + 8#64 + 0x1f8#64 = ptr + 0x200#64 by rw [BitVec.add_assoc]; rfl]
      exact sepConj_mono_right _ (sepConj_mono_right _ (pad_intro ht))
    · intro dst hdst; unfold StatesOwn; dsimp only
      rw [show dst + 8#64 + 0x1f8#64 = dst + 0x200#64 by rw [BitVec.add_assoc]; rfl, ← sepConj_assoc]
      refine sep_pull_exists_r fun tail => sep_pull_pure_r fun ht => ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hdst, ht⟩ (by sep_perm)
  | noHeaderReceived s =>
    refine hwrap 7#64 (Relocatable.seq (relocatable_unchunkedNoHdrOwn block s.uc)
      (Relocatable.seq (relocatable_polyDecoderOwn block s.receiving_hdr) (relocatable_pad 464)))
      (by decide) ?_ ?_
    · unfold StatesOwn; dsimp only; refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      rw [show ptr + 8#64 + 0x38#64 = ptr + 0x40#64 by rw [BitVec.add_assoc]; rfl,
        show ptr + 0x40#64 + 0x190#64 = ptr + 0x1d0#64 by rw [BitVec.add_assoc]; rfl]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pad_intro ht)))
    · intro dst hdst; unfold StatesOwn; dsimp only
      rw [show dst + 8#64 + 0x38#64 = dst + 0x40#64 by rw [BitVec.add_assoc]; rfl,
        show dst + 0x40#64 + 0x190#64 = dst + 0x1d0#64 by rw [BitVec.add_assoc]; rfl,
        ← sepConj_assoc, ← sepConj_assoc]
      refine sep_pull_exists_r fun tail => sep_pull_pure_r fun ht => ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hdst, ht⟩ (by sep_perm)
  | headerReceived s =>
    refine hwrap 8#64 (Relocatable.seq (relocatable_unchunkedHeaderReceivedOwn block s.uc)
      (Relocatable.seq (relocatable_polyDecoderOwn block s.receiving_ek) (relocatable_pad 440)))
      (by decide) ?_ ?_
    · unfold StatesOwn; dsimp only; refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      rw [show ptr + 8#64 + 0x50#64 = ptr + 0x58#64 by rw [BitVec.add_assoc]; rfl,
        show ptr + 0x58#64 + 0x190#64 = ptr + 0x1e8#64 by rw [BitVec.add_assoc]; rfl]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pad_intro ht)))
    · intro dst hdst; unfold StatesOwn; dsimp only
      rw [show dst + 8#64 + 0x50#64 = dst + 0x58#64 by rw [BitVec.add_assoc]; rfl,
        show dst + 0x58#64 + 0x190#64 = dst + 0x1e8#64 by rw [BitVec.add_assoc]; rfl,
        ← sepConj_assoc, ← sepConj_assoc]
      refine sep_pull_exists_r fun tail => sep_pull_pure_r fun ht => ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hdst, ht⟩ (by sep_perm)
  | ct1Sampled s =>
    have hbody := Relocatable.seq (relocatable_polyEncoderTag64Body block s.sending_ct1)
      (Relocatable.seq (relocatable_unchunkedCt1SentOwn block s.uc) (relocatable_polyDecoderOwn block s.receiving_ek))
    cases hs : s.sending_ct1.s with
    | points pts =>
      refine hwrap 0#64 hbody (by decide) ?_ ?_
      · unfold StatesOwn LibsignalBinary.Proofs.Spqr.StatesDefs.PolyEncoderTag64Own
        simp only [hs]
        refine pure_sepConj_elim_left fun _ => sep_pull_exists_l fun pad1 => sep_pull_pure_l fun ⟨_, hp1⟩ => ?_
        rw [show ptr + 8#64 + 0x188#64 = ptr + 0x190#64 by rw [BitVec.add_assoc]; rfl,
          show ptr + 0x190#64 + 0x80#64 = ptr + 0x210#64 by rw [BitVec.add_assoc]; rfl,
          show ptr + 8#64 + 0x180#64 = ptr + 0x188#64 by rw [BitVec.add_assoc]; rfl,
          show ptr + 8#64 + 0x184#64 = ptr + 0x18c#64 by rw [BitVec.add_assoc]; rfl]
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU32 (ptr + 0x188#64) .full s.sending_ct1.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
               LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt1SentOwn block (ptr + 0x190#64) .full s.uc ∗
               LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn block (ptr + 0x210#64) .full s.receiving_ek) ∗
              (⌜pts.length = 16⌝ ∗ ptsToU64 ptr .full 0#64 ∗
               LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn block (ptr + 8#64) .full pts))
          (sep_pull_pure_r fun hpts => ?_)
        refine Entails.trans (by sep_perm :
          _ ⊢ ptsToU64 ptr .full 0#64 ∗
              (ptsToU32 (ptr + 0x188#64) .full s.sending_ct1.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
               LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn block (ptr + 8#64) .full pts) ∗
              LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt1SentOwn block (ptr + 0x190#64) .full s.uc ∗
              LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn block (ptr + 0x210#64) .full s.receiving_ek)
          (sepConj_mono_right _ (sepConj_mono_left _ ?_))
        refine Entails.trans ?_ (sepExists_intro _ pad1)
        refine pure_sepConj_intro_left hp1 (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact pure_sepConj_intro_left hpts Entails.rfl
      · intro dst hdst; unfold StatesOwn LibsignalBinary.Proofs.Spqr.StatesDefs.PolyEncoderTag64Own
        simp only [hs]
        rw [show dst + 8#64 + 0x188#64 = dst + 0x190#64 by rw [BitVec.add_assoc]; rfl,
          show dst + 0x190#64 + 0x80#64 = dst + 0x210#64 by rw [BitVec.add_assoc]; rfl,
          show dst + 8#64 + 0x180#64 = dst + 0x188#64 by rw [BitVec.add_assoc]; rfl,
          show dst + 8#64 + 0x184#64 = dst + 0x18c#64 by rw [BitVec.add_assoc]; rfl]
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 dst .full 0#64 ∗
               LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt1SentOwn block (dst + 0x190#64) .full s.uc ∗
               LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn block (dst + 0x210#64) .full s.receiving_ek) ∗
              (∃ₛ pad1 : List (BitVec 8),
                ⌜pad1.length = 4⌝ ∗ ptsToU32 (dst + 0x188#64) .full s.sending_ct1.idx ∗
                ptsTo (dst + 0x18c#64) .full pad1 ∗ ⌜pts.length = 16⌝ ∗
                LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn block (dst + 8#64) .full pts)) ?_
        refine sep_pull_exists_r fun pad1 => sep_pull_pure_r fun hp1 => ?_
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 dst .full 0#64 ∗
               LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt1SentOwn block (dst + 0x190#64) .full s.uc ∗
               LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn block (dst + 0x210#64) .full s.receiving_ek ∗
               ptsToU32 (dst + 0x188#64) .full s.sending_ct1.idx ∗ ptsTo (dst + 0x18c#64) .full pad1) ∗
              (⌜pts.length = 16⌝ ∗ LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn block (dst + 8#64) .full pts))
          (sep_pull_pure_r fun hpts => ?_)
        refine pure_sepConj_intro_left hdst (Entails.trans (by sep_perm :
          _ ⊢ (ptsToU32 (dst + 0x188#64) .full s.sending_ct1.idx ∗ ptsTo (dst + 0x18c#64) .full pad1 ∗
               ptsToU64 dst .full 0#64 ∗ LibsignalBinary.Proofs.Spqr.Defs.PointSliceOwn block (dst + 8#64) .full pts) ∗
              LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt1SentOwn block (dst + 0x190#64) .full s.uc ∗
              LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn block (dst + 0x210#64) .full s.receiving_ek)
          (sepConj_mono_left _ ?_))
        refine Entails.trans ?_ (sepExists_intro _ pad1)
        refine pure_sepConj_intro_left ⟨by omega, hp1⟩ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact pure_sepConj_intro_left hpts Entails.rfl
    | polys polys =>
      refine hwrap 1#64 hbody (by decide) ?_ ?_
      · unfold StatesOwn LibsignalBinary.Proofs.Spqr.StatesDefs.PolyEncoderTag64Own
        simp only [hs]
        refine pure_sepConj_elim_left fun _ => sep_pull_exists_l fun pad1 => sep_pull_pure_l fun ⟨_, hp1⟩ => ?_
        rw [show ptr + 8#64 + 0x188#64 = ptr + 0x190#64 by rw [BitVec.add_assoc]; rfl,
          show ptr + 0x190#64 + 0x80#64 = ptr + 0x210#64 by rw [BitVec.add_assoc]; rfl,
          show ptr + 8#64 + 0x180#64 = ptr + 0x188#64 by rw [BitVec.add_assoc]; rfl,
          show ptr + 8#64 + 0x184#64 = ptr + 0x18c#64 by rw [BitVec.add_assoc]; rfl]
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU32 (ptr + 0x188#64) .full s.sending_ct1.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
               LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt1SentOwn block (ptr + 0x190#64) .full s.uc ∗
               LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn block (ptr + 0x210#64) .full s.receiving_ek) ∗
              (⌜polys.length = 16⌝ ∗ ptsToU64 ptr .full 1#64 ∗
               LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn block (ptr + 8#64) .full polys))
          (sep_pull_pure_r fun hpts => ?_)
        refine Entails.trans (by sep_perm :
          _ ⊢ ptsToU64 ptr .full 1#64 ∗
              (ptsToU32 (ptr + 0x188#64) .full s.sending_ct1.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
               LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn block (ptr + 8#64) .full polys) ∗
              LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt1SentOwn block (ptr + 0x190#64) .full s.uc ∗
              LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn block (ptr + 0x210#64) .full s.receiving_ek)
          (sepConj_mono_right _ (sepConj_mono_left _ ?_))
        refine Entails.trans ?_ (sepExists_intro _ pad1)
        refine pure_sepConj_intro_left hp1 (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact pure_sepConj_intro_left hpts Entails.rfl
      · intro dst hdst; unfold StatesOwn LibsignalBinary.Proofs.Spqr.StatesDefs.PolyEncoderTag64Own
        simp only [hs]
        rw [show dst + 8#64 + 0x188#64 = dst + 0x190#64 by rw [BitVec.add_assoc]; rfl,
          show dst + 0x190#64 + 0x80#64 = dst + 0x210#64 by rw [BitVec.add_assoc]; rfl,
          show dst + 8#64 + 0x180#64 = dst + 0x188#64 by rw [BitVec.add_assoc]; rfl,
          show dst + 8#64 + 0x184#64 = dst + 0x18c#64 by rw [BitVec.add_assoc]; rfl]
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 dst .full 1#64 ∗
               LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt1SentOwn block (dst + 0x190#64) .full s.uc ∗
               LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn block (dst + 0x210#64) .full s.receiving_ek) ∗
              (∃ₛ pad1 : List (BitVec 8),
                ⌜pad1.length = 4⌝ ∗ ptsToU32 (dst + 0x188#64) .full s.sending_ct1.idx ∗
                ptsTo (dst + 0x18c#64) .full pad1 ∗ ⌜polys.length = 16⌝ ∗
                LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn block (dst + 8#64) .full polys)) ?_
        refine sep_pull_exists_r fun pad1 => sep_pull_pure_r fun hp1 => ?_
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 dst .full 1#64 ∗
               LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt1SentOwn block (dst + 0x190#64) .full s.uc ∗
               LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn block (dst + 0x210#64) .full s.receiving_ek ∗
               ptsToU32 (dst + 0x188#64) .full s.sending_ct1.idx ∗ ptsTo (dst + 0x18c#64) .full pad1) ∗
              (⌜polys.length = 16⌝ ∗ LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn block (dst + 8#64) .full polys))
          (sep_pull_pure_r fun hpts => ?_)
        refine pure_sepConj_intro_left hdst (Entails.trans (by sep_perm :
          _ ⊢ (ptsToU32 (dst + 0x188#64) .full s.sending_ct1.idx ∗ ptsTo (dst + 0x18c#64) .full pad1 ∗
               ptsToU64 dst .full 1#64 ∗ LibsignalBinary.Proofs.Spqr.Defs.PolySliceOwn block (dst + 8#64) .full polys) ∗
              LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt1SentOwn block (dst + 0x190#64) .full s.uc ∗
              LibsignalBinary.Proofs.Spqr.Defs.PolyDecoderOwn block (dst + 0x210#64) .full s.receiving_ek)
          (sepConj_mono_left _ ?_))
        refine Entails.trans ?_ (sepExists_intro _ pad1)
        refine pure_sepConj_intro_left ⟨by omega, hp1⟩ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact pure_sepConj_intro_left hpts Entails.rfl
  | ekReceivedCt1Sampled s =>
    refine hwrap 10#64 (Relocatable.seq (relocatable_chunkedEkRecvCt1SampledOwn block s) (relocatable_pad 392))
      (by decide) ?_ ?_
    · unfold StatesOwn; dsimp only; refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      rw [show ptr + 8#64 + 0x210#64 = ptr + 0x218#64 by rw [BitVec.add_assoc]; rfl]
      exact sepConj_mono_right _ (sepConj_mono_right _ (pad_intro ht))
    · intro dst hdst; unfold StatesOwn; dsimp only
      rw [show dst + 8#64 + 0x210#64 = dst + 0x218#64 by rw [BitVec.add_assoc]; rfl, ← sepConj_assoc]
      refine sep_pull_exists_r fun tail => sep_pull_pure_r fun ht => ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hdst, ht⟩ (by sep_perm)
  | ct1Acknowledged s =>
    refine hwrap 11#64 (Relocatable.seq (relocatable_unchunkedCt1SentOwn block s.uc)
      (Relocatable.seq (relocatable_polyDecoderOwn block s.receiving_ek) (relocatable_pad 392)))
      (by decide) ?_ ?_
    · unfold StatesOwn; dsimp only; refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      rw [show ptr + 8#64 + 0x80#64 = ptr + 0x88#64 by rw [BitVec.add_assoc]; rfl,
        show ptr + 0x88#64 + 0x190#64 = ptr + 0x218#64 by rw [BitVec.add_assoc]; rfl]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pad_intro ht)))
    · intro dst hdst; unfold StatesOwn; dsimp only
      rw [show dst + 8#64 + 0x80#64 = dst + 0x88#64 by rw [BitVec.add_assoc]; rfl,
        show dst + 0x88#64 + 0x190#64 = dst + 0x218#64 by rw [BitVec.add_assoc]; rfl,
        ← sepConj_assoc, ← sepConj_assoc]
      refine sep_pull_exists_r fun tail => sep_pull_pure_r fun ht => ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hdst, ht⟩ (by sep_perm)
  | ct2Sampled s =>
    refine hwrap 12#64 (Relocatable.seq (relocatable_chunkedCt2SampledOwn block s) (relocatable_pad 464))
      (by decide) ?_ ?_
    · unfold StatesOwn; dsimp only; refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      rw [show ptr + 8#64 + 0x1c8#64 = ptr + 0x1d0#64 by rw [BitVec.add_assoc]; rfl]
      exact sepConj_mono_right _ (sepConj_mono_right _ (pad_intro ht))
    · intro dst hdst; unfold StatesOwn; dsimp only
      rw [show dst + 8#64 + 0x1c8#64 = dst + 0x1d0#64 by rw [BitVec.add_assoc]; rfl, ← sepConj_assoc]
      refine sep_pull_exists_r fun tail => sep_pull_pure_r fun ht => ?_
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hdst, ht⟩ (by sep_perm)

private theorem messageOwnCt1AckByte_split_48 (ptr : BitVec 64) (msg : Message spqrPolyApi)
    (_hbnd : ptr.toNat + 0x30 ≤ 2 ^ 64) :
    MessageOwnCt1AckByte ptr .full msg ⊢
      ∃ₛ bs48 : List (BitVec 8),
        ⌜bs48.length = 48 ∧ bs48.getD 8 0#8 ≠ 0xff#8 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
            ptsTo dst .full bs48 ⊢ MessageOwnCt1AckByte dst .full msg)⌝ ∗
        ptsTo ptr .full bs48 := by
  have hchunk : ∀ (tag : BitVec 8) (c : CryptoVerification.LibsignalSpqrV1.Chunk)
      (p0 p1 : List (BitVec 8)) (hp0 : p0.length = 1) (hp1 : p1.length = 4)
      (htag : tag ≠ 0xff#8) (htag_match : ∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
        (ptsToU64 dst .full msg.epoch ∗ ptsToU8 (dst + 8#64) .full tag ∗
          ptsTo (dst + 9#64) .full p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (dst + 0x0a#64) .full c ∗
          ptsTo (dst + 0x2c#64) .full p1) ⊢ MessageOwnCt1AckByte dst .full msg),
      (ptsToU64 ptr .full msg.epoch ∗ ptsToU8 (ptr + 8#64) .full tag ∗
        ptsTo (ptr + 9#64) .full p0 ∗ LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (ptr + 0x0a#64) .full c ∗
        ptsTo (ptr + 0x2c#64) .full p1) ⊢
      ∃ₛ bs48 : List (BitVec 8),
        ⌜bs48.length = 48 ∧ bs48.getD 8 0#8 ≠ 0xff#8 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
            ptsTo dst .full bs48 ⊢ MessageOwnCt1AckByte dst .full msg)⌝ ∗
        ptsTo ptr .full bs48 := by
    intro tag c p0 p1 hp0 hp1 htag htag_match
    unfold LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ptr + 0x0a#64).toNat + 0x22 ≤ 2 ^ 64⌝ ∗ _) (pure_sepConj_elim_left fun _ => ?_)
    let bs48 := leBytes64 msg.epoch ++ [tag] ++ p0 ++ c.data.toList ++ leBytes16 c.index ++ p1
    have hcdata : c.data.toList.length = 32 := by simp
    have hbs48 : bs48.length = 48 := by
      simp [bs48, leBytes64, leBytes16, hp0, hp1, hcdata]
    have hb8 : bs48.getD 8 0#8 = tag := by
      dsimp only [bs48]; simp [leBytes64, List.getD]
    have hpts : ∀ dst : BitVec 64,
        ptsTo dst .full bs48 =
          (ptsToU64 dst .full msg.epoch ∗ ptsToU8 (dst + 8#64) .full tag ∗
           ptsTo (dst + 9#64) .full p0 ∗ ptsTo (dst + 0x0a#64) .full c.data.toList ∗
           ptsToU16 (dst + 0x2a#64) .full c.index ∗ ptsTo (dst + 0x2c#64) .full p1) := by
      intro dst
      dsimp only [bs48, ptsToU64, ptsToU8, ptsToU16]
      simp only [List.append_assoc]
      rw [ptsTo_append (by simp [leBytes64, hp0, hcdata, leBytes16, hp1]),
        ptsTo_append (by simp [hp0, hcdata, leBytes16, hp1]),
        ptsTo_append (by simp [hp0, hcdata, leBytes16, hp1]),
        ptsTo_append (by simp [hcdata, leBytes16, hp1]),
        ptsTo_append (by simp [leBytes16, hp1])]
      simp only [leBytes64, leBytes16, List.length_cons, List.length_nil, hp0, hcdata]
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 8#64 from rfl,
        show dst + 8#64 + BitVec.ofNat 64 (0 + 1) = dst + 9#64 by rw [BitVec.add_assoc]; rfl,
        show dst + 9#64 + BitVec.ofNat 64 1 = dst + 0x0a#64 by rw [BitVec.add_assoc]; rfl,
        show dst + 0x0a#64 + BitVec.ofNat 64 32 = dst + 0x2a#64 by rw [BitVec.add_assoc]; rfl,
        show dst + 0x2a#64 + BitVec.ofNat 64 (0 + 1 + 1) = dst + 0x2c#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans ?_ (sepExists_intro _ bs48)
    refine pure_sepConj_intro_left ⟨hbs48, by rw [hb8]; exact htag, fun dst hdst => ?_⟩ ?_
    · rw [hpts dst]
      refine Entails.trans ?_ (htag_match dst hdst)
      unfold LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn
      have hdst_c : (dst + 0x0a#64).toNat + 0x22 ≤ 2 ^ 64 := by
        have := LibsignalBinary.Proofs.Spqr.RelocOwn.add_ofNat_bound (ptr := dst) (n1 := 10) (n2 := 38) (by omega)
        have h10 : (10#64 : BitVec 64) = 0x0a#64 := rfl
        rw [h10] at this; omega
      rw [show dst + 0x0a#64 + 0x20#64 = dst + 0x2a#64 by rw [BitVec.add_assoc]; rfl]
      refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_sepConj_intro_left hdst_c Entails.rfl)))))
    · rw [hpts ptr]
      rw [show ptr + 0x0a#64 + 0x20#64 = ptr + 0x2a#64 by rw [BitVec.add_assoc]; rfl]
      sep_cancel
  rcases hpay : msg.payload with _ | c | c | c | b | c | c
  · conv_lhs => unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only; unfold MessageOwn; rw [hpay]; dsimp only
    refine pure_sepConj_elim_left fun _ => sep_pull_exists_r fun tail => sep_pull_pure_r fun htail => ?_
    let bs48 := leBytes64 msg.epoch ++ [0#8] ++ tail
    have hbs48 : bs48.length = 48 := by simp [bs48, leBytes64, htail]
    have hb8 : bs48.getD 8 0#8 = 0#8 := by dsimp only [bs48]; simp [leBytes64, List.getD]
    have hpts : ∀ dst : BitVec 64, ptsTo dst .full bs48 =
        (ptsToU64 dst .full msg.epoch ∗ ptsToU8 (dst + 8#64) .full 0#8 ∗ ptsTo (dst + 9#64) .full tail) := by
      intro dst; dsimp only [bs48, ptsToU64, ptsToU8]; simp only [List.append_assoc]
      rw [ptsTo_append (by simp [leBytes64, htail]), ptsTo_append (by simp [htail])]
      simp only [leBytes64, List.length_cons, List.length_nil]
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 8#64 from rfl,
        show dst + 8#64 + BitVec.ofNat 64 (0 + 1) = dst + 9#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans ?_ (sepExists_intro _ bs48)
    refine pure_sepConj_intro_left ⟨hbs48, by rw [hb8]; decide, fun dst hdst => ?_⟩ (by rw [hpts ptr]; sep_cancel)
    rw [hpts dst]; unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only; unfold MessageOwn; rw [hpay]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left htail Entails.rfl
  · conv_lhs => unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only; unfold MessageOwn; rw [hpay]; dsimp only
    refine pure_sepConj_elim_left fun _ => sep_pull_exists_r fun p0 => sep_pull_exists_r fun p1 =>
      sep_pull_pure_r fun ⟨hp0, hp1⟩ => ?_
    refine Entails.trans (by sep_perm) (hchunk 1#8 c p0 p1 hp0 hp1 (by decide) fun dst hdst => ?_)
    unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only; unfold MessageOwn; rw [hpay]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ p0); refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left ⟨hp0, hp1⟩ (by sep_perm)
  · conv_lhs => unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only; unfold MessageOwn; rw [hpay]; dsimp only
    refine pure_sepConj_elim_left fun _ => sep_pull_exists_r fun p0 => sep_pull_exists_r fun p1 =>
      sep_pull_pure_r fun ⟨hp0, hp1⟩ => ?_
    refine Entails.trans (by sep_perm) (hchunk 2#8 c p0 p1 hp0 hp1 (by decide) fun dst hdst => ?_)
    unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only; unfold MessageOwn; rw [hpay]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ p0); refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left ⟨hp0, hp1⟩ (by sep_perm)
  · conv_lhs => unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only; unfold MessageOwn; rw [hpay]; dsimp only
    refine pure_sepConj_elim_left fun _ => sep_pull_exists_r fun p0 => sep_pull_exists_r fun p1 =>
      sep_pull_pure_r fun ⟨hp0, hp1⟩ => ?_
    refine Entails.trans (by sep_perm) (hchunk 3#8 c p0 p1 hp0 hp1 (by decide) fun dst hdst => ?_)
    unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only; unfold MessageOwn; rw [hpay]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ p0); refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left ⟨hp0, hp1⟩ (by sep_perm)
  · conv_lhs => unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only
    refine pure_sepConj_elim_left fun _ => sep_pull_exists_r fun tail38 => sep_pull_pure_r fun htail => ?_
    let bs48 := leBytes64 msg.epoch ++ [4#8] ++ [if b then 1#8 else 0#8] ++ tail38
    have hbs48 : bs48.length = 48 := by simp [bs48, leBytes64, htail]
    have hb8 : bs48.getD 8 0#8 = 4#8 := by dsimp only [bs48]; simp [leBytes64, List.getD]
    have hpts : ∀ dst : BitVec 64, ptsTo dst .full bs48 =
        (ptsToU64 dst .full msg.epoch ∗ ptsToU8 (dst + 8#64) .full 4#8 ∗
         ptsToU8 (dst + 9#64) .full (if b then 1#8 else 0#8) ∗ ptsTo (dst + 0x0a#64) .full tail38) := by
      intro dst; dsimp only [bs48, ptsToU64, ptsToU8]; simp only [List.append_assoc]
      rw [ptsTo_append (by simp [leBytes64, htail]), ptsTo_append (by simp [htail]), ptsTo_append (by simp [htail])]
      simp only [leBytes64, List.length_cons, List.length_nil]
      rw [show BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 8#64 from rfl,
        show dst + 8#64 + BitVec.ofNat 64 (0 + 1) = dst + 9#64 by rw [BitVec.add_assoc]; rfl,
        show dst + 9#64 + BitVec.ofNat 64 (0 + 1) = dst + 0x0a#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans ?_ (sepExists_intro _ bs48)
    refine pure_sepConj_intro_left ⟨hbs48, by rw [hb8]; decide, fun dst hdst => ?_⟩ (by rw [hpts ptr]; sep_cancel)
    rw [hpts dst]; unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ tail38)
    exact pure_sepConj_intro_left htail Entails.rfl
  · conv_lhs => unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only; unfold MessageOwn; rw [hpay]; dsimp only
    refine pure_sepConj_elim_left fun _ => sep_pull_exists_r fun p0 => sep_pull_exists_r fun p1 =>
      sep_pull_pure_r fun ⟨hp0, hp1⟩ => ?_
    refine Entails.trans (by sep_perm) (hchunk 5#8 c p0 p1 hp0 hp1 (by decide) fun dst hdst => ?_)
    unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only; unfold MessageOwn; rw [hpay]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ p0); refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left ⟨hp0, hp1⟩ (by sep_perm)
  · conv_lhs => unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only; unfold MessageOwn; rw [hpay]; dsimp only
    refine pure_sepConj_elim_left fun _ => sep_pull_exists_r fun p0 => sep_pull_exists_r fun p1 =>
      sep_pull_pure_r fun ⟨hp0, hp1⟩ => ?_
    refine Entails.trans (by sep_perm) (hchunk 6#8 c p0 p1 hp0 hp1 (by decide) fun dst hdst => ?_)
    unfold MessageOwnCt1AckByte; rw [hpay]; dsimp only; unfold MessageOwn; rw [hpay]; dsimp only
    refine pure_sepConj_intro_left hdst (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ p0); refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left ⟨hp0, hp1⟩ (by sep_perm)

private theorem optEpochSecretOwn_split_32 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (optEs : Option EpochSecret) (_hbnd : ptr.toNat + 0x20 ≤ 2 ^ 64) :
    LibsignalBinary.Proofs.Spqr.StatesRecvDefs.OptEpochSecretOwn block ptr .full optEs ⊢
      ∃ₛ (w0 w1 : BitVec 64) (qHi : BitVec 128) (Hes : SepProp),
        ⌜(w0 + 1#64 == 0#64) = optEs.isNone ∧
          (∀ es, optEs = some es → ∀ dst : BitVec 64, dst.toNat + 0x20 ≤ 2 ^ 64 →
            (ptsToU64 dst .full w0 ∗ ptsToU64 (dst + 8#64) .full w1 ∗
              ptsTo (dst + 16#64) .full (leBytes128 qHi) ∗ Hes) ⊢
            EpochSecretOwn block dst .full es)⌝ ∗
        ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
        ptsTo (ptr + 16#64) .full (leBytes128 qHi) ∗ Hes := by
  cases optEs with
  | none =>
    unfold LibsignalBinary.Proofs.Spqr.StatesRecvDefs.OptEpochSecretOwn
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    have h8 : pad.length = 8 + 16 := by omega
    rw [ptsTo_split_u64_head (ptr + 8#64) h8 (by omega)]
    have h16 : (pad.drop 8).length = 16 := by simp [hpad]
    have hq := (LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes128_word128_exact h16).symm
    rw [show ptr + 8#64 + 8#64 = ptr + 16#64 by rw [BitVec.add_assoc]; rfl, hq]
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE pad 0))
    refine Entails.trans ?_ (sepExists_intro _ (word128OfBytesLE (pad.drop 8) 0))
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ⟨by decide, fun _ h => by cases h⟩ ?_
    sep_cancel
  | some es =>
    unfold LibsignalBinary.Proofs.Spqr.StatesRecvDefs.OptEpochSecretOwn
    unfold EpochSecretOwn LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecOwn
    refine pure_sepConj_elim_left fun _ => sep_pull_exists_l fun cap => sep_pull_exists_l fun bufPtr =>
      sep_pull_pure_l fun hvec => ?_
    have ⟨_, hne1⟩ := cap_ne_niche_minus2 hvec.2.2.1
    let qHi : BitVec 128 := es.epoch ++ BitVec.ofNat 64 es.secret.length
    have hqHi : ∀ dst : BitVec 64,
        ptsTo (dst + 16#64) .full (leBytes128 qHi) =
          (ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 es.secret.length) ∗
           ptsToU64 (dst + 24#64) .full es.epoch) := by
      intro dst
      dsimp only [qHi, ptsToU64]
      rw [LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes128_append64_simp,
        ptsTo_append (by simp [leBytes64])]
      simp only [leBytes64, List.length_cons, List.length_nil]
      congr 1; rw [BitVec.add_assoc]; rfl
    let Hes : SepProp :=
      if cap = 0 then emp
      else ptsTo bufPtr .full es.secret ∗
        (if Dfrac.full = .full then
           ptsToUninit (bufPtr + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
           block bufPtr cap
         else emp)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ qHi)
    refine Entails.trans ?_ (sepExists_intro _ Hes)
    refine pure_sepConj_intro_left ⟨hne1, fun es' heq dst hdst => ?_⟩ ?_
    · injection heq with h'; subst h'
      rw [hqHi dst]
      refine pure_sepConj_intro_left hdst ?_
      have hreord : (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (dst + 8#64) .full bufPtr ∗
          (ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 es.secret.length) ∗
           ptsToU64 (dst + 24#64) .full es.epoch) ∗ Hes) ⊢
          ((ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (dst + 8#64) .full bufPtr ∗
            ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 es.secret.length) ∗ Hes) ∗
           ptsToU64 (dst + 24#64) .full es.epoch) := by sep_perm
      refine Entails.trans hreord (sepConj_mono_left _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      exact pure_sepConj_intro_left ⟨by omega, hvec.2.1, hvec.2.2.1, hvec.2.2.2.1, hvec.2.2.2.2⟩ (by dsimp only [Hes]; sep_perm)
    · rw [hqHi ptr]; dsimp only [Hes]; sep_cancel

private theorem ptsTo_split_chain80 (bs80 : List (BitVec 8)) (h80 : bs80.length = 80) :
    ∃ (q0 : BitVec 128) (w1 : BitVec 64) (q2 q3 q4 : BitVec 128) (w5 : BitVec 64),
      ∀ (p : BitVec 64), p.toNat + 80 ≤ 2 ^ 64 →
        ptsTo p .full bs80 =
          (ptsTo p .full (leBytes128 q0) ∗
           ptsToU64 (p + 16#64) .full w1 ∗
           ptsTo (p + 24#64) .full (leBytes128 q2) ∗
           ptsTo (p + 40#64) .full (leBytes128 q3) ∗
           ptsTo (p + 56#64) .full (leBytes128 q4) ∗
           ptsToU64 (p + 72#64) .full w5) := by
  let s0 := bs80.take 16
  let r1 := bs80.drop 16
  let s1 := r1.take 8
  let r2 := r1.drop 8
  let s2 := r2.take 16
  let r3 := r2.drop 16
  let s3 := r3.take 16
  let r4 := r3.drop 16
  let s4 := r4.take 16
  let s5 := r4.drop 16
  have hs0 : s0.length = 16 := by simp [s0, h80]
  have hs1 : s1.length = 8 := by simp [s1, r1, h80]
  have hs2 : s2.length = 16 := by simp [s2, r2, r1, h80]
  have hs3 : s3.length = 16 := by simp [s3, r3, r2, r1, h80]
  have hs4 : s4.length = 16 := by simp [s4, r4, r3, r2, r1, h80]
  have hs5 : s5.length = 8 := by simp [s5, r4, r3, r2, r1, h80]
  refine ⟨word128OfBytesLE s0 0, word64OfBytesLE s1 0, word128OfBytesLE s2 0,
    word128OfBytesLE s3 0, word128OfBytesLE s4 0, word64OfBytesLE s5 0, fun p hp => ?_⟩
  have hq0 := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes128_word128_exact hs0
  have hw1 := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes64_word64_exact hs1
  have hq2 := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes128_word128_exact hs2
  have hq3 := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes128_word128_exact hs3
  have hq4 := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes128_word128_exact hs4
  have hw5 := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes64_word64_exact hs5
  have hcat : bs80 = s0 ++ (s1 ++ (s2 ++ (s3 ++ (s4 ++ s5)))) := by
    dsimp only [s0, s1, s2, s3, s4, s5, r1, r2, r3, r4]
    simp only [List.take_append_drop]
  rw [hcat]
  rw [ptsTo_append (by simp [hs0, hs1, hs2, hs3, hs4, hs5]), hs0]
  rw [ptsTo_append (by simp [hs1, hs2, hs3, hs4, hs5]), hs1]
  rw [ptsTo_append (by simp [hs2, hs3, hs4, hs5]), hs2]
  rw [ptsTo_append (by simp [hs3, hs4, hs5]), hs3]
  rw [ptsTo_append (by simp [hs4, hs5]), hs4]
  rw [hq0, hq2, hq3, hq4]
  dsimp only [ptsToU64]; rw [hw1, hw5]
  have h24 : p + 16#64 + 8#64 = p + 24#64 := by bv_omega
  have h40 : p + 16#64 + 8#64 + 16#64 = p + 40#64 := by bv_omega
  have h56 : p + 16#64 + 8#64 + 16#64 + 16#64 = p + 56#64 := by bv_omega
  have h72 : p + 16#64 + 8#64 + 16#64 + 16#64 + 16#64 = p + 72#64 := by bv_omega
  rw [h72, h56, h40, h24]

private theorem ptsTo_split_chain80_off (base : BitVec 64) (off : Nat)
    (bs80 : List (BitVec 8)) (h80 : bs80.length = 80)
    (hbnd : (base + BitVec.ofNat 64 off).toNat + 80 ≤ 2 ^ 64) :
    ∃ (q0 : BitVec 128) (w1 : BitVec 64) (q2 q3 q4 : BitVec 128) (w5 : BitVec 64),
      ptsTo (base + BitVec.ofNat 64 off) .full bs80 =
        (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 q0) ∗
         ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full w1 ∗
         ptsTo (base + BitVec.ofNat 64 (off + 24)) .full (leBytes128 q2) ∗
         ptsTo (base + BitVec.ofNat 64 (off + 40)) .full (leBytes128 q3) ∗
         ptsTo (base + BitVec.ofNat 64 (off + 56)) .full (leBytes128 q4) ∗
         ptsToU64 (base + BitVec.ofNat 64 (off + 72)) .full w5) ∧
      (∀ (p : BitVec 64), p.toNat + 80 ≤ 2 ^ 64 →
        ptsTo p .full bs80 =
          (ptsTo p .full (leBytes128 q0) ∗
           ptsToU64 (p + 16#64) .full w1 ∗
           ptsTo (p + 24#64) .full (leBytes128 q2) ∗
           ptsTo (p + 40#64) .full (leBytes128 q3) ∗
           ptsTo (p + 56#64) .full (leBytes128 q4) ∗
           ptsToU64 (p + 72#64) .full w5)) := by
  obtain ⟨q0, w1, q2, q3, q4, w5, hsplit⟩ := ptsTo_split_chain80 bs80 h80
  refine ⟨q0, w1, q2, q3, q4, w5, ?_, hsplit⟩
  have h0 := hsplit (base + BitVec.ofNat 64 off) hbnd
  have ha : ∀ k : Nat, base + BitVec.ofNat 64 off + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := by
    intro k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simpa only [ha] using h0

private theorem ptsToUninit_split_chain88_off (base : BitVec 64) (off : Nat) :
    ptsToUninit (base + BitVec.ofNat 64 off) 88 =
      (ptsToUninit (base + BitVec.ofNat 64 off) 8 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 8)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 24)) 8 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 48)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 64)) 16 ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + 80)) 8) := by
  have h1 := ptsToUninit_split2 (base + BitVec.ofNat 64 off) 8 80 (by omega)
  have h2 := ptsToUninit_split2 (base + BitVec.ofNat 64 (off + 8)) 16 64 (by omega)
  have h3 := ptsToUninit_split2 (base + BitVec.ofNat 64 (off + 24)) 8 56 (by omega)
  have h4 := ptsToUninit_split2 (base + BitVec.ofNat 64 (off + 32)) 16 40 (by omega)
  have h5 := ptsToUninit_split2 (base + BitVec.ofNat 64 (off + 48)) 16 24 (by omega)
  have h6 := ptsToUninit_split2 (base + BitVec.ofNat 64 (off + 64)) 16 8 (by omega)
  have ha : ∀ a b : Nat, base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
    intro a b; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [ha] at h1 h2 h3 h4 h5 h6
  simpa only [Nat.add_assoc] using h1.trans (by rw [h2, h3, h4, h5, h6])

section
set_option maxHeartbeats 400000

private theorem panic_greater_b27_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : PanicEnv F K m d) (chE : Chain) (idx64 u0 u3 : BitVec 64)
    (cap : Nat) (bs80 : List (BitVec 8)) (Hch Sret : SepProp) (pa sa : Nat)
    (h80 : bs80.length = 80)
    (hSret : Sret ⊢ |==> ptsToUninit (e.ab 0 + 1936#64) 32)
    (hre : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full bs80 ∗ Hch) ⊢
      ChainOwn m.Block dst .full chE)
    {ak dir sec sCtr rSet}
    (hok : ChainOk F ak dir sec sCtr rSet chE) (hsmall : RecvSmallTight chE)
    (hpan : (chE.recvKey (spqrHkdfWith F) 0#64 (BitVec.setWidth 32 idx64)).isPanic = true)
    (hpa : e.rkPanicPhys chE 0#64 (BitVec.setWidth 32 idx64) ≤ pa)
    (hsa : e.rkPanicSlots chE 0#64 (BitVec.setWidth 32 idx64) ≤ sa) :
    PanicReaches e 27
      [.int .w64 (BitVec.ofNat 64 cap), .int .w64 u0, .int .w64 (e.ab 0 + 4896#64),
       .int .w64 idx64, .int .w64 (e.ab 0 + 2896#64), .int .w64 u3,
       .int .w64 (e.ab 0 + 1936#64), .int .w64 (e.ab 0 + 704#64)]
      (ptsTo (e.ab 0 + 2904#64) .full bs80 ∗ Hch ∗
       ptsToUninit (e.ab 0 + 704#64) 88 ∗
       Sret ∗
       ptsToUninit (e.ab 0 + 4848#64) 16 ∗
       m.Heap pa sa ∗ e.abortPre) := by
  have hb2904 : (e.ab 0 + 2904#64).toNat + 80 ≤ 2 ^ 64 := ab_off_bnd e.hab_bnd 2904 80 (by omega)
  have hb712 : (e.ab 0 + 712#64).toNat + 80 ≤ 2 ^ 64 := ab_off_bnd e.hab_bnd 712 80 (by omega)
  obtain ⟨q0, w1, q2, q3, q4, w5, h2904_eq, hsplit⟩ := ptsTo_split_chain80_off (e.ab 0) 2904 bs80 h80 hb2904
  have h1936 := ab_off_props e.hab_al16 e.hab_bnd 1936 32 (by omega) (by omega) (by omega) (by omega)
  have h704 := ab_off_props e.hab_al16 e.hab_bnd 704 88 (by omega) (by omega) (by omega) (by omega)
  rw [h2904_eq, ptsToUninit_split_chain88_off (e.ab 0) 704]
  dsimp only [PanicReaches]
  simp only [Nat.reduceAdd]
  prog_steps_block
  have hchain : (ptsTo (e.ab 0 + 704#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 cap))) ∗
      ptsTo (e.ab 0 + 712#64) .full (Val.encodeLE .w128 (.v128 q0)) ∗
      ptsTo (e.ab 0 + 728#64) .full (Val.encodeLE .w64 (.int .w64 w1)) ∗
      ptsTo (e.ab 0 + 736#64) .full (Val.encodeLE .w128 (.v128 q2)) ∗
      ptsTo (e.ab 0 + 752#64) .full (Val.encodeLE .w128 (.v128 q3)) ∗
      ptsTo (e.ab 0 + 768#64) .full (Val.encodeLE .w128 (.v128 q4)) ∗
      ptsTo (e.ab 0 + 784#64) .full (Val.encodeLE .w64 (.int .w64 w5)) ∗ Hch) ⊢
      ChainOwn m.Block (e.ab 0 + 704#64) .full chE := by
    refine Entails.trans ?_ (hre (e.ab 0 + 704#64) h704.2.2)
    have h712_704 : e.ab 0 + 704#64 + 8#64 = e.ab 0 + 712#64 := by rw [BitVec.add_assoc]; rfl
    rw [h712_704, hsplit (e.ab 0 + 712#64) hb712]
    have ha2 : e.ab 0 + 712#64 + 16#64 = e.ab 0 + 728#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : e.ab 0 + 712#64 + 24#64 = e.ab 0 + 736#64 := by rw [BitVec.add_assoc]; rfl
    have ha4 : e.ab 0 + 712#64 + 40#64 = e.ab 0 + 752#64 := by rw [BitVec.add_assoc]; rfl
    have ha5 : e.ab 0 + 712#64 + 56#64 = e.ab 0 + 768#64 := by rw [BitVec.add_assoc]; rfl
    have ha6 : e.ab 0 + 712#64 + 72#64 = e.ab 0 + 784#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha2, ha3, ha4, ha5, ha6]
    dsimp only [Val.encodeLE, Val.as64, Val.as128, ptsToU64]
    sep_perm
  sep_rw [hchain]
  refine wpOps_bupd_left
    (Q := ptsToUninit (e.ab 0 + 1936#64) 32 ∗
      ChainOwn m.Block (e.ab 0 + 704#64) .full chE ∗
      ptsTo (e.ab 0 + 4848#64) .full (Val.encodeLE .w128 (.v128 q0)) ∗
      (ptsTo (e.ab 0 + 2904#64) .full (leBytes128 q0) ∗
       ptsToU64 (e.ab 0 + 2920#64) .full w1 ∗
       ptsTo (e.ab 0 + 2928#64) .full (leBytes128 q2) ∗
       ptsTo (e.ab 0 + 2944#64) .full (leBytes128 q3) ∗
       ptsTo (e.ab 0 + 2960#64) .full (leBytes128 q4) ∗
       ptsToU64 (e.ab 0 + 2976#64) .full w5) ∗
      m.Heap pa sa ∗ e.abortPre)
    (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hSret) (AtomSep.bupd_frame_r _ _))) ?_
  prog_ext_call! (e.call_chainRecvKeyPanic chE 0#64 (BitVec.setWidth 32 idx64) pa sa hok hsmall) => _
  · exact ⟨rfl, by apply BitVec.eq_of_toNat_eq; simp, h1936.1, h1936.2.1, h1936.2.2,
      h704.1, h704.2.1, h704.2.2, hpan, hpa, hsa⟩
  · exact pure_sepConj_elim_left False.elim

end

private theorem panic_greater_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : PanicEnv F K m d) (w : TopWitness F) (idx64 u0 u3 : BitVec 64)
    (chE : Chain) (S1936 S2896 : SepProp) (pa sa : Nat)
    (hS1936 : S1936 ⊢ |==> ptsToUninit (e.ab 0 + 1936#64) 88)
    (hS2896 : S2896 ⊢ |==> ptsToUninit (e.ab 0 + 2896#64) 88)
    (hvn : w.vn? = some (vnOf w.dir w.authKey))
    (hcf : chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok chE)
    {ak dir sec sCtr rSet}
    (hok : ChainOk F ak dir sec sCtr rSet chE) (hsmall : RecvSmallTight chE)
    (hpan : (chE.recvKey (spqrHkdfWith F) 0#64 (BitVec.setWidth 32 idx64)).isPanic = true)
    (hpa : (match w.ch? with
        | some ch0 => d.chainFromPbPhys ch0.intoPb
        | none => d.chainNewPhys w.authKey w.dir CryptoVerification.SpqrV1Sync.ChainSync.dparams) +
      e.rkPanicPhys chE 0#64 (BitVec.setWidth 32 idx64) ≤ pa)
    (hsa : (match w.ch? with
        | some ch0 => d.chainFromPbSlots ch0.intoPb
        | none => d.chainNewSlots w.authKey w.dir CryptoVerification.SpqrV1Sync.ChainSync.dparams) +
      e.rkPanicSlots chE 0#64 (BitVec.setWidth 32 idx64) ≤ sa) :
    PanicReaches e 24
      [.int .w64 u0, .int .w64 (e.ab 0 + 4896#64), .int .w64 idx64,
       .int .w64 u3, .int .w64 (e.ab 0 + 1936#64), .int .w64 (e.ab 0 + 704#64)]
      (OptVersionNegotiationPBOwn m.Block (e.ab 0) .full w.vn? ∗
       OptChainPBOwn m.Block (e.ab 0 + 48#64) .full (w.ch?.map Chain.intoPb) ∗
       ptsToUninit (e.ab 0 + 704#64) 88 ∗
       ptsToUninit (e.ab 0 + 880#64) 24 ∗
       S1936 ∗
       S2896 ∗
       ptsToUninit (e.ab 0 + 4848#64) 16 ∗
       m.Heap pa sa ∗ e.abortPre) := by
  have hb48 : (e.ab 0 + 48#64).toNat + 0x50 ≤ 2 ^ 64 := ab_off_bnd e.hab_bnd 48 0x50 (by omega)
  have hS_both : (S1936 ∗ S2896) ⊢
      |==> (ptsToUninit (e.ab 0 + 1936#64) 88 ∗ ptsToUninit (e.ab 0 + 2896#64) 88) :=
    ProofLib.Core.V5.bupd_sep_pair hS1936 hS2896
  cases hch : w.ch? with
  | some ch0 =>
    simp only [hch, Option.map_some] at hcf hpa hsa ⊢
    have hfpb : Chain.fromPb ch0.intoPb = .ok chE := by
      simpa [chainFrom] using hcf
    sep_rw [optChainPB_peek_head m.Block (e.ab 0 + 48#64) (some ch0.intoPb) hb48]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun chW0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun Rch => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hchW0, hchRe⟩ => ?_
    prog_steps_block
    rw [ite_bool_false (by simpa using hchW0)]
    prog_steps_block
    have hp48 := ab_off_props e.hab_al16 e.hab_bnd 48 0x50 (by omega) (by omega) (by omega) (by omega)
    have hp1936 := ab_off_props e.hab_al16 e.hab_bnd 1936 0x58 (by omega) (by omega) (by omega) (by omega)
    have hchPb : (ptsToU64 (e.ab 0 + 48#64) .full chW0 ∗ Rch) ⊢
        ChainPBOwn m.Block (e.ab 0 + 48#64) .full ch0.intoPb := hchRe
    sep_rw [hchPb]
    refine wpOps_bupd_left
      (Q := (ptsToUninit (e.ab 0 + 1936#64) 88 ∗ ptsToUninit (e.ab 0 + 2896#64) 88) ∗
        (ChainPBOwn m.Block (e.ab 0 + 48#64) .full ch0.intoPb ∗
         OptVersionNegotiationPBOwn m.Block (e.ab 0) .full w.vn? ∗
         ptsToUninit (e.ab 0 + 704#64) 88 ∗
         ptsToUninit (e.ab 0 + 880#64) 24 ∗
         ptsToUninit (e.ab 0 + 4848#64) 16 ∗
         m.Heap pa sa ∗ e.abortPre))
      (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hS_both) (AtomSep.bupd_frame_r _ _))) ?_
    prog_ext_call! (e.call_chainFromPb ch0.intoPb pa sa) => _
    rw [hfpb]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pa1 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sa1 => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hpa1, hsa1⟩ => ?_
    unfold ChainResultOwn; dsimp only
    sep_rw [detach_chainOwn_88 m.Block (e.ab 0 + 1936#64) chE hp1936.2.2]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun bs80 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun Hch => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hcap_lt, h80, hre⟩ => ?_
    have hb1944 : (e.ab 0 + 1944#64).toNat + 80 ≤ 2 ^ 64 := ab_off_bnd e.hab_bnd 1944 80 (by omega)
    have hb2904 : (e.ab 0 + 2904#64).toNat + 80 ≤ 2 ^ 64 := ab_off_bnd e.hab_bnd 2904 80 (by omega)
    obtain ⟨q0, w1, q2, q3, q4, w5, h1944_split, hsplit⟩ :=
      ptsTo_split_chain80_off (e.ab 0) 1944 bs80 h80 hb1944
    have h1944_eq : e.ab 0 + 1936#64 + 8#64 = e.ab 0 + 1944#64 := by rw [BitVec.add_assoc]; rfl
    have h880_split : ptsToUninit (e.ab 0 + 880#64) 24 =
        (ptsToUninit (e.ab 0 + 880#64) 16 ∗ ptsToUninit (e.ab 0 + 896#64) 8) := by
      rw [show (24 : Nat) = 16 + 8 from rfl,
        ptsToUninit_split2 (e.ab 0 + 880#64) 16 8 (by omega),
        show e.ab 0 + 880#64 + 16#64 = e.ab 0 + 896#64 by rw [BitVec.add_assoc]; rfl]
    rw [h1944_eq, h1944_split, h880_split, ptsToUninit_split_chain88_off (e.ab 0) 2896]
    simp only [Nat.reduceAdd]
    have ⟨_, hcap_ne1⟩ := cap_ne_niche_minus2 hcap_lt
    prog_steps_block
    rw [ite_bool_false hcap_ne1]
    prog_steps_block
    have h2904_re : (ptsTo (e.ab 0 + 2904#64) .full (leBytes128 q0) ∗
        ptsTo (e.ab 0 + 2920#64) .full (leBytes64 w1) ∗
        ptsTo (e.ab 0 + 2928#64) .full (leBytes128 q2) ∗
        ptsTo (e.ab 0 + 2944#64) .full (leBytes128 q3) ∗
        ptsTo (e.ab 0 + 2960#64) .full (leBytes128 q4) ∗
        ptsTo (e.ab 0 + 2976#64) .full (leBytes64 w5)) ⊢
        ptsTo (e.ab 0 + 2904#64) .full bs80 := by
      rw [hsplit (e.ab 0 + 2904#64) hb2904]
      have ha2 : e.ab 0 + 2904#64 + 16#64 = e.ab 0 + 2920#64 := by rw [BitVec.add_assoc]; rfl
      have ha3 : e.ab 0 + 2904#64 + 24#64 = e.ab 0 + 2928#64 := by rw [BitVec.add_assoc]; rfl
      have ha4 : e.ab 0 + 2904#64 + 40#64 = e.ab 0 + 2944#64 := by rw [BitVec.add_assoc]; rfl
      have ha5 : e.ab 0 + 2904#64 + 56#64 = e.ab 0 + 2960#64 := by rw [BitVec.add_assoc]; rfl
      have ha6 : e.ab 0 + 2904#64 + 72#64 = e.ab 0 + 2976#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha2, ha3, ha4, ha5, ha6]
      dsimp only [ptsToU64]
      exact Entails.rfl
    have h1936_un : (ptsToU64 (e.ab 0 + 1936#64) .full (BitVec.ofNat 64 cap) ∗
        ptsTo (e.ab 0 + 1944#64) .full (leBytes128 q0) ∗
        ptsToU64 (e.ab 0 + 1960#64) .full w1) ⊢
        |==> ptsToUninit (e.ab 0 + 1936#64) 32 := by
      have hu1 : ptsToU64 (e.ab 0 + 1936#64) .full (BitVec.ofNat 64 cap) ⊢
          |==> ptsToUninit (e.ab 0 + 1936#64) 8 :=
        ProofLib.Core.V5.ptsToU64_to_uninit (e.ab 0 + 1936#64) (BitVec.ofNat 64 cap)
      have hu2 : ptsTo (e.ab 0 + 1944#64) .full (leBytes128 q0) ⊢
          |==> ptsToUninit (e.ab 0 + 1944#64) 16 :=
        AtomSep.IPM.ptsTo_to_uninit (e.ab 0 + 1944#64) (leBytes128 q0)
      have hu3 : ptsToU64 (e.ab 0 + 1960#64) .full w1 ⊢
          |==> ptsToUninit (e.ab 0 + 1960#64) 8 :=
        ProofLib.Core.V5.ptsToU64_to_uninit (e.ab 0 + 1960#64) w1
      have hpair : (ptsToU64 (e.ab 0 + 1936#64) .full (BitVec.ofNat 64 cap) ∗
          ptsTo (e.ab 0 + 1944#64) .full (leBytes128 q0) ∗
          ptsToU64 (e.ab 0 + 1960#64) .full w1) ⊢
          |==> (ptsToUninit (e.ab 0 + 1936#64) 8 ∗
                ptsToUninit (e.ab 0 + 1944#64) 16 ∗
                ptsToUninit (e.ab 0 + 1960#64) 8) :=
        ProofLib.Core.V5.bupd_sep_pair hu1 (ProofLib.Core.V5.bupd_sep_pair hu2 hu3)
      refine Entails.trans hpair (AtomSep.bupd_mono ?_)
      have h1 : (ptsToUninit (e.ab 0 + 1936#64) 8 ∗ ptsToUninit (e.ab 0 + 1944#64) 16) =
          ptsToUninit (e.ab 0 + 1936#64) 24 := by
        have h := (ptsToUninit_split2 (e.ab 0 + 1936#64) 8 16 (by omega)).symm
        have ha : e.ab 0 + 1936#64 + 8#64 = e.ab 0 + 1944#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha] at h; exact h
      have h2 : (ptsToUninit (e.ab 0 + 1936#64) 24 ∗ ptsToUninit (e.ab 0 + 1960#64) 8) =
          ptsToUninit (e.ab 0 + 1936#64) 32 := by
        have h := (ptsToUninit_split2 (e.ab 0 + 1936#64) 24 8 (by omega)).symm
        have ha : e.ab 0 + 1936#64 + 24#64 = e.ab 0 + 1960#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha] at h; exact h
      rw [← sepConj_assoc, h1]; exact Entails.of_eq h2
    dsimp only [Val.encodeLE, Val.as64, Val.as128]
    sep_rw [h2904_re]
    refine Entails.trans (by sep_perm)
      (PanicReaches.frame_r (OptVersionNegotiationPBOwn m.Block (e.ab 0) .full w.vn? ∗
        ptsToUninit (e.ab 0 + 48#64) 80 ∗
        ptsTo (e.ab 0 + 880#64) .full (leBytes128 q0) ∗
        ptsTo (e.ab 0 + 896#64) .full (leBytes64 w1) ∗
        ptsTo (e.ab 0 + 1968#64) .full (leBytes128 q2) ∗
        ptsTo (e.ab 0 + 1984#64) .full (leBytes128 q3) ∗
        ptsTo (e.ab 0 + 2000#64) .full (leBytes128 q4) ∗
        ptsToU64 (e.ab 0 + 2016#64) .full w5 ∗
        ptsToUninit (e.ab 0 + 2896#64) 8)
        (panic_greater_b27_reaches e chE idx64 u0 u3 cap bs80 Hch
          (ptsToU64 (e.ab 0 + 1936#64) .full (BitVec.ofNat 64 cap) ∗
           ptsTo (e.ab 0 + 1944#64) .full (leBytes128 q0) ∗
           ptsToU64 (e.ab 0 + 1960#64) .full w1)
          pa1 sa1 h80 h1936_un hre hok hsmall hpan (by omega) (by omega)))
  | none =>
    simp only [hch, Option.map_none] at hcf hpa hsa ⊢
    rw [hvn] at hcf ⊢
    have hcnew : Chain.new (spqrHkdfWith F) w.authKey w.dir
        CryptoVerification.SpqrV1Sync.ChainSync.dparams = .ok chE := by
      have hdir : Direction.fromI32? w.dir.toI32 = some w.dir := by cases w.dir <;> rfl
      simpa [chainFrom, CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation,
        vnOf, hdir, bind, Except.bind] using hcf
    sep_rw [optChainPB_peek_head m.Block (e.ab 0 + 48#64) none hb48]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun chW0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun Rch => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hchW0, _⟩ => ?_
    unfold OptVersionNegotiationPBOwn VersionNegotiationPBOwn vnOf
    dsimp only
    rw [sepExists_sepConj_left, sepExists_sepConj_right]; refine sepExists_elim fun vnPad => ?_
    conv_lhs => rhs; rw [sepConj_assoc]
    refine sep_pull_pure_r fun ⟨_, hvnPad⟩ => ?_
    unfold LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecOwn
    rw [sepExists_sepConj_left, sepExists_sepConj_left, sepExists_sepConj_right]; refine sepExists_elim fun akCap => ?_
    rw [sepExists_sepConj_left, sepExists_sepConj_left, sepExists_sepConj_right]; refine sepExists_elim fun akPtr => ?_
    conv_lhs => rhs; rw [sepConj_assoc, sepConj_assoc]
    refine sep_pull_pure_r fun ⟨_, hak_le, hak_cap, hak_nz, hak_bnd⟩ => ?_
    unfold LibsignalBinary.Proofs.Spqr.Defs.OptChainParamsPBOwn
    dsimp only
    prog_steps_block
    rw [ite_bool_true (by simpa using hchW0)]
    prog_steps_block
    have hdir_ugt : (BitVec.ult 1#32 w.dir.toI32) = false := by cases w.dir <;> decide
    rw [ite_bool_false hdir_ugt]
    prog_steps_block
    prog_steps_block
    have hak_pts : (if akCap = 0 then emp
        else ptsTo akPtr .full w.authKey ∗
          (ptsToUninit (akPtr + BitVec.ofNat 64 w.authKey.length) (akCap - w.authKey.length) ∗
           m.Block akPtr akCap)) ⊢
        ptsTo akPtr .full w.authKey ∗
        (if akCap = 0 then emp
         else ptsToUninit (akPtr + BitVec.ofNat 64 w.authKey.length) (akCap - w.authKey.length) ∗
           m.Block akPtr akCap) := by
      by_cases hc : akCap = 0
      · subst hc
        have hnil : w.authKey = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp only [↓reduceIte, hnil, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]; exact Entails.rfl
      · simp only [hc, ↓reduceIte]; exact Entails.rfl
    sep_rw [hak_pts]
    have hp2896 := ab_off_props e.hab_al16 e.hab_bnd 2896 0x58 (by omega) (by omega) (by omega) (by omega)
    refine wpOps_bupd_left
      (Q := (ptsToUninit (e.ab 0 + 1936#64) 88 ∗ ptsToUninit (e.ab 0 + 2896#64) 88) ∗
        (ptsTo akPtr .full w.authKey ∗
         (if akCap = 0 then emp else ptsToUninit (akPtr + BitVec.ofNat 64 w.authKey.length) (akCap - w.authKey.length) ∗ m.Block akPtr akCap) ∗
         ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 akCap) ∗
         ptsToU64 (e.ab 0 + 8#64) .full akPtr ∗
         ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 w.authKey.length) ∗
         ptsToU32 (e.ab 0 + 24#64) .full 1#32 ∗
         ptsToU32 (e.ab 0 + 28#64) .full CryptoVerification.SpqrV1Sync.ChainSync.dparams.maxJump ∗
         ptsToU32 (e.ab 0 + 32#64) .full CryptoVerification.SpqrV1Sync.ChainSync.dparams.maxOooKeys ∗
         ptsToU32 (e.ab 0 + 36#64) .full w.dir.toI32 ∗
         ptsToU32 (e.ab 0 + 40#64) .full 1#32 ∗
         ptsTo (e.ab 0 + 44#64) .full vnPad ∗
         ptsToU64 (e.ab 0 + 48#64) .full chW0 ∗ Rch ∗
         ptsToUninit (e.ab 0 + 704#64) 88 ∗
         ptsToUninit (e.ab 0 + 880#64) 24 ∗
         ptsToUninit (e.ab 0 + 4848#64) 16 ∗
         m.Heap pa sa ∗ e.abortPre))
      (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hS_both) (AtomSep.bupd_frame_r _ _))) ?_
    prog_ext_call! (e.call_chainNew .full w.authKey w.dir CryptoVerification.SpqrV1Sync.ChainSync.dparams pa sa) => _
    · exact ⟨rfl, by apply BitVec.eq_of_toNat_eq; simp, by apply BitVec.eq_of_toNat_eq; simp,
        by apply BitVec.eq_of_toNat_eq; simp,
        hp2896.1, hp2896.2.1, hp2896.2.2, hak_nz, by omega, by omega, by omega, by omega⟩
    · rintro (_ | ⟨_r0, _ | _⟩)
      · dsimp only [mkV4ChainNewSpec]; exact pure_sepConj_elim_left False.elim
      · dsimp only [mkV4ChainNewSpec, List.reverse_singleton, List.singleton_append]
        rw [hcnew]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa1 => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa1 => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hpa1, hsa1⟩ => ?_
        unfold ChainResultOwn; dsimp only
        sep_rw [detach_chainOwn_88 m.Block (e.ab 0 + 2896#64) chE hp2896.2.2]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun bs80 => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun Hch => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hcap_lt, h80, hre⟩ => ?_
        have ⟨_, hcap_ne1⟩ := cap_ne_niche_minus2 hcap_lt
        have hcap_bne : (BitVec.ofNat 64 cap + 1#64 != 0#64) = true := by
          rw [bne_iff_ne]; intro heq
          exact (beq_eq_false_iff_ne.mp hcap_ne1) heq
        prog_steps_block
        rw [ite_bool_true hcap_bne]
        have h2904_eq : e.ab 0 + 2896#64 + 8#64 = e.ab 0 + 2904#64 := by rw [BitVec.add_assoc]; rfl
        rw [h2904_eq]
        have h1936_32 : ptsToUninit (e.ab 0 + 1936#64) 88 ⊢
            ptsToUninit (e.ab 0 + 1936#64) 32 ∗ ptsToUninit (e.ab 0 + 1936#64 + 32#64) 56 := by
          exact Entails.of_eq (ptsToUninit_split2 (e.ab 0 + 1936#64) 32 56 (by omega))
        sep_rw [h1936_32]
        refine Entails.trans (by sep_perm)
          (PanicReaches.frame_r (ptsToU64 (e.ab 0 + 2896#64) .full (BitVec.ofNat 64 cap) ∗
            ptsTo akPtr .full w.authKey ∗
            (if akCap = 0 then emp else ptsToUninit (akPtr + BitVec.ofNat 64 w.authKey.length) (akCap - w.authKey.length) ∗ m.Block akPtr akCap) ∗
            ptsToU64 (e.ab 0) .full (BitVec.ofNat 64 akCap) ∗
            ptsToU64 (e.ab 0 + 8#64) .full akPtr ∗
            ptsToU64 (e.ab 0 + 16#64) .full (BitVec.ofNat 64 w.authKey.length) ∗
            ptsToU32 (e.ab 0 + 24#64) .full 1#32 ∗
            ptsToU32 (e.ab 0 + 28#64) .full CryptoVerification.SpqrV1Sync.ChainSync.dparams.maxJump ∗
            ptsToU32 (e.ab 0 + 32#64) .full CryptoVerification.SpqrV1Sync.ChainSync.dparams.maxOooKeys ∗
            ptsToU32 (e.ab 0 + 36#64) .full w.dir.toI32 ∗
            ptsToU32 (e.ab 0 + 40#64) .full 1#32 ∗
            ptsTo (e.ab 0 + 44#64) .full vnPad ∗
            ptsToU64 (e.ab 0 + 48#64) .full chW0 ∗ Rch ∗
            ptsToUninit (e.ab 0 + 880#64) 24 ∗
            ptsToUninit (e.ab 0 + 1936#64 + 32#64) 56)
            (panic_greater_b27_reaches e chE idx64 u0 u3 cap bs80 Hch
              (ptsToUninit (e.ab 0 + 1936#64) 32) pa1 sa1 h80 (AtomSep.bupd_intro _) hre
              hok hsmall hpan (by omega) (by omega)))
      · dsimp only [mkV4ChainNewSpec]; exact pure_sepConj_elim_left False.elim

private theorem ptsTo_split_tail16_at8 (base : BitVec 64) (bs16 : List (BitVec 8))
    (h16 : bs16.length = 16) :
    ptsTo base .full bs16 =
      (ptsTo base .full (bs16.take 8) ∗
       ptsToU8 (base + 8#64) .full (bs16.getD 8 0#8) ∗
       ptsTo (base + 9#64) .full (bs16.drop 9)) := by
  have h1 : bs16 = bs16.take 8 ++ bs16.drop 8 := (List.take_append_drop 8 bs16).symm
  have hd8 : (bs16.drop 8).length = 8 := by simp [h16]
  have hd8_cons : bs16.drop 8 = bs16.getD 8 0#8 :: bs16.drop 9 := by
    cases h : bs16.drop 8 with
    | nil => simp [h] at hd8
    | cons b tl =>
      have hb : bs16.getD 8 0#8 = b := by
        have hget : bs16[8]? = (bs16.drop 8)[0]? := by simp
        simp [List.getD, hget, h]
      have htl : bs16.drop 9 = tl := by
        have hdrop : bs16.drop 9 = (bs16.drop 8).drop 1 := by simp [List.drop_drop]
        rw [hdrop, h]; rfl
      rw [hb, htl]
  conv_lhs => rw [h1]
  rw [ptsTo_append (by simp [h16]), show (bs16.take 8).length = 8 by simp [h16]]
  rw [hd8_cons, ptsTo_cons_eq _ _ _ _ (by simp [h16])]
  have ha : base + 8#64 + 1#64 = base + 9#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha]

private theorem ptsToUninit_split_b17_lo (base : BitVec 64) :
    ptsToUninit base 800 =
      (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 16 ∗ ptsToUninit (base + 24#64) 8 ∗
       ptsToUninit (base + 32#64) 320 ∗ ptsToUninit (base + 352#64) 448) := by
  have h1 := ptsToUninit_split2 base 8 792 (by omega)
  have h2 := ptsToUninit_split2 (base + 8#64) 16 776 (by omega)
  have h3 := ptsToUninit_split2 (base + 24#64) 8 768 (by omega)
  have h4 := ptsToUninit_split2 (base + 32#64) 320 448 (by omega)
  have ha : ∀ a b : Nat, base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
    intro a b; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [ha, Nat.reduceAdd] at h1 h2 h3 h4
  exact h1.trans (by rw [h2, h3, h4])

private theorem ptsToUninit_split_b17_hi (base : BitVec 64) :
    ptsToUninit (base + 808#64) 4088 =
      (ptsToUninit (base + 808#64) 1128 ∗
       ptsToUninit (base + 1936#64) 352 ∗
       ptsToUninit (base + 2288#64) 608 ∗
       ptsToUninit (base + 2896#64) 16 ∗
       ptsToUninit (base + 2912#64) 8 ∗
       ptsToUninit (base + 2920#64) 1976) := by
  have h1 := ptsToUninit_split2 (base + 808#64) 1128 2960 (by omega)
  have h2 := ptsToUninit_split2 (base + 1936#64) 352 2608 (by omega)
  have h3 := ptsToUninit_split2 (base + 2288#64) 608 2000 (by omega)
  have h4 := ptsToUninit_split2 (base + 2896#64) 16 1984 (by omega)
  have h5 := ptsToUninit_split2 (base + 2912#64) 8 1976 (by omega)
  have ha : ∀ a b : Nat, base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
    intro a b; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [ha, Nat.reduceAdd] at h1 h2 h3 h4 h5
  exact h1.trans (by rw [h2, h3, h4, h5])

private theorem word32OfBytesLE_take_drop (bs : List (BitVec 8)) (k m : Nat) (h : 4 ≤ m) :
    word32OfBytesLE ((bs.drop k).take m) 0 = word32OfBytesLE bs k := by
  unfold word32OfBytesLE
  have hg : ∀ j < 4, ((bs.drop k).take m).getD j 0#8 = bs.getD (k + j) 0#8 := by
    intro j hj; simp [List.getElem?_drop, show j < m by omega]
  simp only [Nat.zero_add, hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega), Nat.add_zero]

private theorem word64OfBytesLE_take_drop (bs : List (BitVec 8)) (k m : Nat) (h : 8 ≤ m) :
    word64OfBytesLE ((bs.drop k).take m) 0 = word64OfBytesLE bs k := by
  unfold word64OfBytesLE
  have hg : ∀ j < 8, ((bs.drop k).take m).getD j 0#8 = bs.getD (k + j) 0#8 := by
    intro j hj; simp [List.getElem?_drop, show j < m by omega]
  simp only [word32OfBytesLE, Nat.zero_add,
    hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega),
    hg 4 (by omega), hg 5 (by omega), hg 6 (by omega), hg 7 (by omega), Nat.add_zero]

private theorem word128OfBytesLE_take_drop (bs : List (BitVec 8)) (k m : Nat) (h : 16 ≤ m) :
    word128OfBytesLE ((bs.drop k).take m) 0 = word128OfBytesLE bs k := by
  unfold word128OfBytesLE
  have hg : ∀ j < 16, ((bs.drop k).take m).getD j 0#8 = bs.getD (k + j) 0#8 := by
    intro j hj; simp [List.getElem?_drop, show j < m by omega]
  simp only [word64OfBytesLE, word32OfBytesLE, Nat.zero_add,
    hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega),
    hg 4 (by omega), hg 5 (by omega), hg 6 (by omega), hg 7 (by omega),
    hg 8 (by omega), hg 9 (by omega), hg 10 (by omega), hg 11 (by omega),
    hg 12 (by omega), hg 13 (by omega), hg 14 (by omega), hg 15 (by omega), Nat.add_zero]

private theorem bytes48_split_w64_w128_w64 (bs48 : List (BitVec 8)) (h48 : bs48.length = 48) :
    bs48 = leBytes64 (word64OfBytesLE bs48 0) ++
           leBytes128 (word128OfBytesLE bs48 8) ++
           leBytes64 (word64OfBytesLE bs48 24) ++
           bs48.drop 32 := by
  have ht0 : bs48.take 8 = leBytes64 (word64OfBytesLE bs48 0) := by
    have h := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes64_word64_exact
      (bs := bs48.take 8) (by simp [h48])
    have h0 : word64OfBytesLE (bs48.take 8) 0 = word64OfBytesLE bs48 0 :=
      word64OfBytesLE_take_drop bs48 0 8 (by omega)
    rw [← h, h0]
  have ht1 : (bs48.drop 8).take 16 = leBytes128 (word128OfBytesLE bs48 8) := by
    have h := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes128_word128_exact
      (bs := (bs48.drop 8).take 16) (by simp [h48])
    rw [← h, word128OfBytesLE_take_drop bs48 8 16 (by omega)]
  have ht2 : (bs48.drop 24).take 8 = leBytes64 (word64OfBytesLE bs48 24) := by
    have h := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes64_word64_exact
      (bs := (bs48.drop 24).take 8) (by simp [h48])
    rw [← h, word64OfBytesLE_take_drop bs48 24 8 (by omega)]
  have hcat : bs48 = bs48.take 8 ++ (bs48.drop 8).take 16 ++ (bs48.drop 24).take 8 ++ bs48.drop 32 := by
    have a := (List.take_append_drop 8 bs48).symm
    have b := (List.take_append_drop 16 (bs48.drop 8)).symm
    have c := (List.take_append_drop 8 (bs48.drop 24)).symm
    rw [List.drop_drop] at b c
    simp only [List.append_assoc]; rw [← c, ← b, ← a]
  rw [← ht0, ← ht1, ← ht2]; exact hcat

private theorem bytes928_split_w64_w128_w64 (bs : List (BitVec 8)) (h928 : bs.length = 928) :
    bs = leBytes64 (word64OfBytesLE bs 0) ++
         leBytes128 (word128OfBytesLE bs 8) ++
         leBytes64 (word64OfBytesLE bs 24) ++
         bs.drop 32 := by
  have ht0 : bs.take 8 = leBytes64 (word64OfBytesLE bs 0) := by
    have h := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes64_word64_exact
      (bs := bs.take 8) (by simp [h928])
    have h0 : word64OfBytesLE (bs.take 8) 0 = word64OfBytesLE bs 0 :=
      word64OfBytesLE_take_drop bs 0 8 (by omega)
    rw [← h, h0]
  have ht1 : (bs.drop 8).take 16 = leBytes128 (word128OfBytesLE bs 8) := by
    have h := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes128_word128_exact
      (bs := (bs.drop 8).take 16) (by simp [h928])
    rw [← h, word128OfBytesLE_take_drop bs 8 16 (by omega)]
  have ht2 : (bs.drop 24).take 8 = leBytes64 (word64OfBytesLE bs 24) := by
    have h := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes64_word64_exact
      (bs := (bs.drop 24).take 8) (by simp [h928])
    rw [← h, word64OfBytesLE_take_drop bs 24 8 (by omega)]
  have hcat : bs = bs.take 8 ++ (bs.drop 8).take 16 ++ (bs.drop 24).take 8 ++ bs.drop 32 := by
    have a := (List.take_append_drop 8 bs).symm
    have b := (List.take_append_drop 16 (bs.drop 8)).symm
    have c := (List.take_append_drop 8 (bs.drop 24)).symm
    rw [List.drop_drop] at b c
    simp only [List.append_assoc]; rw [← c, ← b, ← a]
  rw [← ht0, ← ht1, ← ht2]; exact hcat

private theorem msg48_split_b63 (bs : List (BitVec 8)) (h48 : bs.length = 48) :
    ∃ (w0 : BitVec 64) (b8 b24 : BitVec 8) (q9 q24 : BitVec 128) (w40 : BitVec 64)
      (h15 t15 : List (BitVec 8)),
      b8 = bs.getD 8 0#8 ∧
      h15.length = 15 ∧ t15.length = 15 ∧
      leBytes128 q9 = h15 ++ [b24] ∧
      leBytes128 q24 = [b24] ++ t15 ∧
      bs = leBytes64 w0 ++ [b8] ++ h15 ++ leBytes128 q24 ++ leBytes64 w40 := by
  let w0 := word64OfBytesLE bs 0
  let b8 := bs.getD 8 0#8
  let b24 := bs.getD 24 0#8
  let q9 := word128OfBytesLE bs 9
  let q24 := word128OfBytesLE bs 24
  let w40 := word64OfBytesLE bs 40
  let h15 := (bs.drop 9).take 15
  let t15 := (bs.drop 25).take 15
  have ht0 : bs.take 8 = leBytes64 w0 := by
    have h := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes64_word64_exact
      (bs := bs.take 8) (by simp [h48])
    have h0 : word64OfBytesLE (bs.take 8) 0 = w0 :=
      word64OfBytesLE_take_drop bs 0 8 (by omega)
    rw [← h, h0]
  have ht8 : (bs.drop 8).take 1 = [b8] := by
    have h1 : 8 < bs.length := by omega
    rw [List.drop_eq_getElem_cons h1, List.take_succ_cons, List.take_zero]
    simp only [b8, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
  have ht9 : (bs.drop 9).take 16 = leBytes128 q9 := by
    have h := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes128_word128_exact
      (bs := (bs.drop 9).take 16) (by simp [h48])
    rw [← h, word128OfBytesLE_take_drop bs 9 16 (by omega)]
  have ht24 : (bs.drop 24).take 16 = leBytes128 q24 := by
    have h := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes128_word128_exact
      (bs := (bs.drop 24).take 16) (by simp [h48])
    rw [← h, word128OfBytesLE_take_drop bs 24 16 (by omega)]
  have ht40 : bs.drop 40 = leBytes64 w40 := by
    have h := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.leBytes64_word64_exact
      (bs := bs.drop 40) (by simp [h48])
    have heq : (bs.drop 40).take 8 = bs.drop 40 := by simp [h48]
    have h0 : word64OfBytesLE (bs.drop 40) 0 = w40 := by
      simpa [heq] using word64OfBytesLE_take_drop bs 40 8 (by omega)
    rw [← h, h0]
  have hq9 : leBytes128 q9 = h15 ++ [b24] := by
    rw [← ht9]
    have h1 : 24 < bs.length := by omega
    have hs : (bs.drop 9).take 16 = (bs.drop 9).take 15 ++ ((bs.drop 9).drop 15).take 1 := by
      have := (List.take_append_drop 15 ((bs.drop 9).take 16)).symm
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at this
      exact this
    rw [hs, List.drop_drop, List.drop_eq_getElem_cons h1, List.take_succ_cons, List.take_zero]
    simp only [h15, b24, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
  have hq24 : leBytes128 q24 = [b24] ++ t15 := by
    rw [← ht24]
    have h1 : 24 < bs.length := by omega
    rw [List.drop_eq_getElem_cons h1, List.take_succ_cons]
    simp only [b24, t15, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
  have hcat : bs = leBytes64 w0 ++ [b8] ++ h15 ++ leBytes128 q24 ++ leBytes64 w40 := by
    rw [← ht0, ← ht8, ← ht24, ← ht40]
    have a := (List.take_append_drop 8 bs).symm
    have b := (List.take_append_drop 1 (bs.drop 8)).symm
    have c := (List.take_append_drop 15 (bs.drop 9)).symm
    have d := (List.take_append_drop 16 (bs.drop 24)).symm
    rw [List.drop_drop] at b c d
    simp only [h15, List.append_assoc]; rw [← d, ← c, ← b, ← a]
  exact ⟨w0, b8, b24, q9, q24, w40, h15, t15, rfl, by simp [h15, h48], by simp [t15, h48],
    hq9, hq24, hcat⟩

private theorem optVn_peek_for_chainFrom (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (optVn : Option VersionNegotiationPB)
    (hptr_ne : ptr ≠ 0#64) (hptr_al : ptr.toNat % 8 = 0) (hbnd : ptr.toNat + 0x30 ≤ 2 ^ 64) :
    OptVersionNegotiationPBOwn block ptr .full optVn ⊢
      ∃ₛ (w0 : BitVec 64) (R F_vn : SepProp),
        ⌜(w0 + 1#64 == 0#64) = optVn.isNone ∧
          ((ptsToU64 ptr .full w0 ∗ R) ⊢
            OptVnRefOwn block (if (w0 + 1#64 == 0#64) = true then 0#64 else ptr) .full optVn ∗ F_vn)⌝ ∗
        ptsToU64 ptr .full w0 ∗ R := by
  refine Entails.trans (optVn_split_48 block ptr optVn hbnd) ?_
  refine sepExists_elim fun bs48 => sepExists_elim fun Hvn =>
    pure_sepConj_elim_left fun ⟨hbs48, _, hne1, _, hre⟩ => ?_
  rw [ptsTo_split_u64_head ptr (bs := bs48) (n := 40) (by omega) (by omega)]
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs48 0))
  refine Entails.trans ?_ (sepExists_intro _ (ptsTo (ptr + 8#64) .full (bs48.drop 8) ∗ Hvn))
  cases optVn with
  | none =>
    refine Entails.trans ?_ (sepExists_intro _ (ptsToU64 ptr .full (word64OfBytesLE bs48 0) ∗
      ptsTo (ptr + 8#64) .full (bs48.drop 8) ∗ Hvn))
    refine pure_sepConj_intro_left ⟨hne1, ?_⟩ (by sep_perm)
    rw [ite_bool_true (by simpa using hne1)]
    unfold OptVnRefOwn; dsimp only
    exact pure_sepConj_intro_left rfl Entails.rfl
  | some vn =>
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ⟨hne1, ?_⟩ (by sep_perm)
    rw [ite_bool_false (by simpa using hne1)]
    unfold OptVnRefOwn; dsimp only
    refine Entails.trans ?_ (Entails.trans (pure_sepConj_intro_left ⟨hptr_ne, hptr_al⟩ Entails.rfl)
      (by sep_perm : (⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0⌝ ∗ VersionNegotiationPBOwn block ptr .full vn) ⊢
        (⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0⌝ ∗ VersionNegotiationPBOwn block ptr .full vn) ∗ emp))
    refine Entails.trans ?_ (hre ptr hbnd)
    rw [ptsTo_split_u64_head ptr (bs := bs48) (n := 40) (by omega) (by omega)]
    sep_perm

section
set_option maxHeartbeats 400000

private theorem panic_v1_chain_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : PanicEnv F K m d) (w : TopWitness F) (mp : MsgPreamble)
    (optKey : Option EpochSecret) (ch1 : Chain)
    (idx64 vnW0 rW0 stW0 rW3 : BitVec 64) (rQ1 stQ1 : BitVec 128) (rTail : List (BitVec 8))
    (pa4 sa4 : Nat)
    (hep_nz : mp.epoch ≠ 0#64)
    (hidx_eq : mp.index = idx64.setWidth 32)
    (hrTail : rTail.length = 896)
    (hcf : chainFrom (spqrHkdfWith F) (w.ch?.map Chain.intoPb) w.vn? = .ok w.chE)
    (hadd : match optKey with | none => ch1 = w.chE | some es => w.chE.addEpoch (spqrHkdfWith F) es = .ok ch1)
    {ak1 dir1 sec1 sCtr1 rSet1}
    (hok1 : ChainOk F ak1 dir1 sec1 sCtr1 rSet1 ch1)
    (hsmall1 : RecvSmallTight ch1)
    (hpan : (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index).isPanic = true)
    (hpa4 : d.chainFromPhys (w.ch?.map Chain.intoPb) w.vn? +
      optKey.elim 0 (d.chainAddEpochPhys w.chE) +
      e.rkPanicPhys ch1 (mp.epoch - 1#64) mp.index ≤ pa4)
    (hsa4 : d.chainFromSlots (w.ch?.map Chain.intoPb) w.vn? +
      optKey.elim 0 (d.chainAddEpochSlots w.chE) +
      e.rkPanicSlots ch1 (mp.epoch - 1#64) mp.index ≤ sa4) :
    PanicReaches e 65
      [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64), .int .w64 idx64, .int .w64 mp.epoch,
       .int .w64 rW0, .int .w64 (e.ab 0 + 1936#64), .int .w64 vnW0, .int .w64 (e.ab 0 + 3832#64),
       .int .w64 (e.ab 0 + 1936#64), .int .w64 0#64]
      (ptsTo (e.ab 0 + 1904#64) .full (Val.encodeLE .w128 (.v128 rQ1)) ∗
       ptsTo (e.ab 0 + 1920#64) .full (Val.encodeLE .w64 (.int .w64 rW3)) ∗
       ptsToU64 (e.ab 0 + 1936#64) .full rW0 ∗
       ptsTo (e.ab 0 + 1944#64) .full (leBytes128 rQ1) ∗
       ptsToU64 (e.ab 0 + 1960#64) .full rW3 ∗
       ptsTo (e.ab 0 + 1968#64) .full rTail ∗
       LibsignalBinary.Proofs.Spqr.StatesRecvDefs.OptEpochSecretOwn m.Block (e.ab 0 + 2864#64) .full optKey ∗
       ptsToUninit (e.ab 0 + 960#64) 944 ∗
       ptsToU64 (e.ab 0 + 2896#64) .full stW0 ∗
       ptsTo (e.ab 0 + 2904#64) .full (leBytes128 stQ1) ∗
       OptVersionNegotiationPBOwn m.Block (e.ab 0 + 352#64) .full w.vn? ∗
       OptChainPBOwn m.Block (e.ab 0 + 400#64) .full (w.ch?.map Chain.intoPb) ∗
       ptsToUninit (e.ab 0 + 4760#64) 88 ∗
       m.Heap pa4 sa4 ∗ e.abortPre) := by
  have h960_s : ptsToUninit (e.ab 0 + 960#64) 944 =
      (ptsToUninit (e.ab 0 + 960#64) 16 ∗ ptsToUninit (e.ab 0 + 976#64) 8 ∗
       ptsToUninit (e.ab 0 + 984#64) 16 ∗ ptsToUninit (e.ab 0 + 1000#64) 8 ∗
       ptsToUninit (e.ab 0 + 1008#64) rTail.length) := by
    rw [hrTail]
    have s1 := ptsToUninit_split2 (e.ab 0 + 960#64) 16 928 (by omega)
    have s2 := ptsToUninit_split2 (e.ab 0 + 976#64) 8 920 (by omega)
    have s3 := ptsToUninit_split2 (e.ab 0 + 984#64) 16 904 (by omega)
    have s4 := ptsToUninit_split2 (e.ab 0 + 1000#64) 8 896 (by omega)
    have ha : ∀ a b : Nat, e.ab 0 + BitVec.ofNat 64 a + BitVec.ofNat 64 b = e.ab 0 + BitVec.ofNat 64 (a + b) := by
      intro a b; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [ha, Nat.reduceAdd] at s1 s2 s3 s4
    exact s1.trans (by rw [s2, s3, s4])
  rw [h960_s]
  dsimp only [PanicReaches]
  prog_steps_block
  prog_ext_call (e.call_memcpy .full rTail) with
    (ptsTo (e.ab 0 + 1904#64) .full (Val.encodeLE .w128 (.v128 rQ1)) ∗
     ptsTo (e.ab 0 + 1920#64) .full (Val.encodeLE .w64 (.int .w64 rW3)) ∗
     ptsToU64 (e.ab 0 + 1936#64) .full rW0 ∗
     ptsTo (e.ab 0 + 1944#64) .full (leBytes128 rQ1) ∗
     ptsToU64 (e.ab 0 + 1960#64) .full rW3 ∗
     LibsignalBinary.Proofs.Spqr.StatesRecvDefs.OptEpochSecretOwn m.Block (e.ab 0 + 2864#64) .full optKey ∗
     ptsToUninit (e.ab 0 + 960#64) 16 ∗ ptsToUninit (e.ab 0 + 976#64) 8 ∗
     ptsToUninit (e.ab 0 + 984#64) 16 ∗ ptsToUninit (e.ab 0 + 1000#64) 8 ∗
     ptsToU64 (e.ab 0 + 2896#64) .full stW0 ∗
     ptsTo (e.ab 0 + 2904#64) .full (leBytes128 stQ1) ∗
     OptVersionNegotiationPBOwn m.Block (e.ab 0 + 352#64) .full w.vn? ∗
     OptChainPBOwn m.Block (e.ab 0 + 400#64) .full (w.ch?.map Chain.intoPb) ∗
     ptsToUninit (e.ab 0 + 4760#64) 88 ∗
     m.Heap pa4 sa4 ∗ e.abortPre)
  · dsimp only [mkV4MemcpySpec]
    refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by rw [hrTail], by omega,
        by rw [hrTail]; exact ab_off_bnd e.hab_bnd 1008 896 (by omega),
        by rw [hrTail]; exact ab_off_bnd e.hab_bnd 1968 896 (by omega)⟩ Entails.rfl))
  · rintro (_ | ⟨_r0, _ | _⟩)
    · dsimp only [mkV4MemcpySpec]; exact pure_sepConj_elim_left False.elim
    · dsimp only [mkV4MemcpySpec, List.reverse_singleton, List.singleton_append]
      sep_rw [optEpochSecretOwn_split_32 m.Block (e.ab 0 + 2864#64) optKey
        (ab_off_bnd e.hab_bnd 2864 0x20 (by omega))]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun esW0 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun esW1 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun esQHi => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun Hes => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hes_none, hes_re⟩ => ?_
      rw [show e.ab 0 + 2864#64 + 8#64 = e.ab 0 + 2872#64 by rw [BitVec.add_assoc]; rfl,
        show e.ab 0 + 2864#64 + 16#64 = e.ab 0 + 2880#64 by rw [BitVec.add_assoc]; rfl]
      prog_steps_block
      rw [ite_bool_false (beq_false_of_ne hep_nz)]
      -- Now at `b66`: peek `352` (`OptVersionNegotiationPBOwn`) for `chainFrom`!
      have hp352 := ab_off_props e.hab_al16 e.hab_bnd 352 0x30 (by omega) (by omega) (by omega) (by omega)
      have hp400 := ab_off_props e.hab_al16 e.hab_bnd 400 0x50 (by omega) (by omega) (by omega) (by omega)
      have hp1936_88 := ab_off_props e.hab_al16 e.hab_bnd 1936 0x58 (by omega) (by omega) (by omega) (by omega)
      sep_rw [optVn_peek_for_chainFrom m.Block (e.ab 0 + 352#64) w.vn? hp352.1 hp352.2.1 hp352.2.2]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun vnW0' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun Rvn' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun Fvn' => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨_, hvn_ref⟩ => ?_
      prog_steps_block
      sep_rw [hvn_ref]
      -- Split `rTail @ 1968` into `take 56` + `drop 56`, reclaim `1936..2024` (88 B) and `2896..2920` (24 B)
      have hrTail_s : ptsTo (e.ab 0 + 1968#64) .full rTail =
          (ptsTo (e.ab 0 + 1968#64) .full (rTail.take 56) ∗
           ptsTo (e.ab 0 + 2024#64) .full (rTail.drop 56)) := by
        conv_lhs => rw [← List.take_append_drop 56 rTail]
        rw [ptsTo_append (by simp [hrTail]),
          show (rTail.take 56).length = 56 by simp [hrTail],
          show e.ab 0 + 1968#64 + 56#64 = e.ab 0 + 2024#64 by rw [BitVec.add_assoc]; rfl]
      rw [hrTail_s]
      have hreclaim_b66 : (ptsToU64 (e.ab 0 + 1936#64) .full rW0 ∗
          ptsTo (e.ab 0 + 1944#64) .full (leBytes128 rQ1) ∗
          ptsToU64 (e.ab 0 + 1960#64) .full rW3 ∗
          ptsTo (e.ab 0 + 1968#64) .full (rTail.take 56) ∗
          ptsToU64 (e.ab 0 + 2896#64) .full stW0 ∗
          ptsTo (e.ab 0 + 2904#64) .full (leBytes128 stQ1)) ⊢
          |==> (ptsToUninit (e.ab 0 + 1936#64) 88 ∗
                ptsToUninit (e.ab 0 + 2896#64) 16 ∗ ptsToUninit (e.ab 0 + 2912#64) 8) := by
        have u1 : ptsToU64 (e.ab 0 + 1936#64) .full rW0 ⊢ |==> ptsToUninit (e.ab 0 + 1936#64) 8 :=
          ProofLib.Core.V5.ptsToU64_to_uninit _ _
        have u2 : ptsTo (e.ab 0 + 1944#64) .full (leBytes128 rQ1) ⊢ |==> ptsToUninit (e.ab 0 + 1944#64) 16 :=
          AtomSep.IPM.ptsTo_to_uninit _ _
        have u3 : ptsToU64 (e.ab 0 + 1960#64) .full rW3 ⊢ |==> ptsToUninit (e.ab 0 + 1960#64) 8 :=
          ProofLib.Core.V5.ptsToU64_to_uninit _ _
        have u4 : ptsTo (e.ab 0 + 1968#64) .full (rTail.take 56) ⊢ |==> ptsToUninit (e.ab 0 + 1968#64) 56 := by
          have hlen56 : (rTail.take 56).length = 56 := by simp [hrTail]
          have h : ptsTo (e.ab 0 + 1968#64) .full (rTail.take 56) ⊢
              |==> ptsToUninit (e.ab 0 + 1968#64) (rTail.take 56).length :=
            AtomSep.IPM.ptsTo_to_uninit _ _
          rwa [hlen56] at h
        have u5 : ptsToU64 (e.ab 0 + 2896#64) .full stW0 ⊢ |==> ptsToUninit (e.ab 0 + 2896#64) 8 :=
          ProofLib.Core.V5.ptsToU64_to_uninit _ _
        have u6 : ptsTo (e.ab 0 + 2904#64) .full (leBytes128 stQ1) ⊢ |==> ptsToUninit (e.ab 0 + 2904#64) 16 :=
          AtomSep.IPM.ptsTo_to_uninit _ _
        have hp : (ptsToU64 (e.ab 0 + 1936#64) .full rW0 ∗
            ptsTo (e.ab 0 + 1944#64) .full (leBytes128 rQ1) ∗
            ptsToU64 (e.ab 0 + 1960#64) .full rW3 ∗
            ptsTo (e.ab 0 + 1968#64) .full (rTail.take 56) ∗
            ptsToU64 (e.ab 0 + 2896#64) .full stW0 ∗
            ptsTo (e.ab 0 + 2904#64) .full (leBytes128 stQ1)) ⊢
            |==> (ptsToUninit (e.ab 0 + 1936#64) 8 ∗ ptsToUninit (e.ab 0 + 1944#64) 16 ∗
                  ptsToUninit (e.ab 0 + 1960#64) 8 ∗ ptsToUninit (e.ab 0 + 1968#64) 56 ∗
                  ptsToUninit (e.ab 0 + 2896#64) 8 ∗ ptsToUninit (e.ab 0 + 2904#64) 16) :=
          ProofLib.Core.V5.bupd_sep_pair u1 (ProofLib.Core.V5.bupd_sep_pair u2
            (ProofLib.Core.V5.bupd_sep_pair u3 (ProofLib.Core.V5.bupd_sep_pair u4
              (ProofLib.Core.V5.bupd_sep_pair u5 u6))))
        refine Entails.trans hp (AtomSep.bupd_mono (Entails.of_eq ?_))
        have m1 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 8 16 (by omega)).symm
        have m2 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 24 8 (by omega)).symm
        have m3 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 32 56 (by omega)).symm
        have m4 := (ptsToUninit_split2 (e.ab 0 + 2896#64) 8 16 (by omega)).symm
        have s4 := ptsToUninit_split2 (e.ab 0 + 2896#64) 16 8 (by omega)
        have ha : ∀ a b : Nat, e.ab 0 + BitVec.ofNat 64 a + BitVec.ofNat 64 b = e.ab 0 + BitVec.ofNat 64 (a + b) := by
          intro a b; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        simp only [ha, Nat.reduceAdd] at m1 m2 m3 m4 s4
        simp only [← sepConj_assoc]
        rw [m1, m2, m3, sepConj_assoc (ptsToUninit (e.ab 0 + 1936#64) 88), m4, s4, ← sepConj_assoc]
      refine wpOps_bupd_left
        (Q := (ptsToUninit (e.ab 0 + 1936#64) 88 ∗
               ptsToUninit (e.ab 0 + 2896#64) 16 ∗ ptsToUninit (e.ab 0 + 2912#64) 8) ∗ _)
        (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hreclaim_b66) (AtomSep.bupd_frame_r _ _))) ?_
      prog_ext_call (e.call_chainFrom .full (w.ch?.map Chain.intoPb) w.vn? pa4 sa4) with
        (ptsToUninit (e.ab 0 + 2896#64) 16 ∗ ptsToUninit (e.ab 0 + 2912#64) 8 ∗
         Fvn' ∗
         ptsTo (e.ab 0 + 2024#64) .full (rTail.drop 56) ∗
         ptsTo (e.ab 0 + 976#64) .full (Val.encodeLE .w64 (.int .w64 rW0)) ∗
         ptsTo (e.ab 0 + 1000#64) .full (Val.encodeLE .w64 (.int .w64 rW3)) ∗
         ptsTo (e.ab 0 + 984#64) .full (Val.encodeLE .w128 (.v128 rQ1)) ∗
         ptsTo (e.ab 0 + 960#64) .full (Val.encodeLE .w128 (.v128 esQHi)) ∗
         ptsToU64 (e.ab 0 + 2864#64) .full esW0 ∗
         ptsToU64 (e.ab 0 + 2872#64) .full esW1 ∗
         ptsTo (e.ab 0 + 2880#64) .full (leBytes128 esQHi) ∗ Hes ∗
         ptsTo (e.ab 0 + 1008#64) .full rTail ∗
         ptsTo (e.ab 0 + 1904#64) .full (leBytes128 rQ1) ∗
         ptsTo (e.ab 0 + 1920#64) .full (leBytes64 rW3) ∗
         ptsToUninit (e.ab 0 + 4760#64) 88 ∗ e.abortPre)
      · dsimp only [mkV4ChainFromSpec]
        refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨hp1936_88.1, hp1936_88.2.1, hp1936_88.2.2, hp400.1, hp400.2.1, hp400.2.2,
            by omega, by omega⟩ Entails.rfl))
      · rintro (_ | _)
        · dsimp only [mkV4ChainFromSpec, List.reverse_nil, List.nil_append]
          rw [hcf]
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa5 => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa5 => ?_
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hpa5, hsa5⟩ => ?_
          unfold ChainResultOwn; dsimp only
          sep_rw [detach_chainOwn_88 m.Block (e.ab 0 + 1936#64) w.chE hp1936_88.2.2]
          rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun bs80 => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun HchE => ?_
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hcap_lt, h80, hchE_re⟩ => ?_
          have hb1944 : (e.ab 0 + 1944#64).toNat + 80 ≤ 2 ^ 64 := ab_off_bnd e.hab_bnd 1944 80 (by omega)
          obtain ⟨q0, w1, q2, q3, q4, w5, h1944_split, hsplit80⟩ :=
            ptsTo_split_chain80_off (e.ab 0) 1944 bs80 h80 hb1944
          rw [show e.ab 0 + 1936#64 + 8#64 = e.ab 0 + 1944#64 by rw [BitVec.add_assoc]; rfl,
            h1944_split, ptsToUninit_split_chain88_off (e.ab 0) 4760]
          simp only [Nat.reduceAdd]
          have ⟨_, hcap_ne1⟩ := cap_ne_niche_minus2 hcap_lt
          prog_steps_block
          rw [ite_bool_false hcap_ne1]
          prog_steps_block
          -- Reassemble `ChainOwn m.Block (e.ab 0 + 4760#64) .full w.chE`!
          have hch4760 : (ptsTo (e.ab 0 + 4760#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 cap))) ∗
              ptsTo (e.ab 0 + 4768#64) .full (Val.encodeLE .w128 (.v128 q0)) ∗
              ptsTo (e.ab 0 + 4784#64) .full (Val.encodeLE .w64 (.int .w64 w1)) ∗
              ptsTo (e.ab 0 + 4792#64) .full (Val.encodeLE .w128 (.v128 q2)) ∗
              ptsTo (e.ab 0 + 4808#64) .full (Val.encodeLE .w128 (.v128 q3)) ∗
              ptsTo (e.ab 0 + 4824#64) .full (Val.encodeLE .w128 (.v128 q4)) ∗
              ptsTo (e.ab 0 + 4840#64) .full (Val.encodeLE .w64 (.int .w64 w5)) ∗ HchE) ⊢
              ChainOwn m.Block (e.ab 0 + 4760#64) .full w.chE := by
            refine Entails.trans ?_ (hchE_re (e.ab 0 + 4760#64) (ab_off_bnd e.hab_bnd 4760 0x58 (by omega)))
            have h4768 : e.ab 0 + 4760#64 + 8#64 = e.ab 0 + 4768#64 := by rw [BitVec.add_assoc]; rfl
            rw [h4768, hsplit80 (e.ab 0 + 4768#64) (ab_off_bnd e.hab_bnd 4768 80 (by omega))]
            have ha2 : e.ab 0 + 4768#64 + 16#64 = e.ab 0 + 4784#64 := by rw [BitVec.add_assoc]; rfl
            have ha3 : e.ab 0 + 4768#64 + 24#64 = e.ab 0 + 4792#64 := by rw [BitVec.add_assoc]; rfl
            have ha4 : e.ab 0 + 4768#64 + 40#64 = e.ab 0 + 4808#64 := by rw [BitVec.add_assoc]; rfl
            have ha5 : e.ab 0 + 4768#64 + 56#64 = e.ab 0 + 4824#64 := by rw [BitVec.add_assoc]; rfl
            have ha6 : e.ab 0 + 4768#64 + 72#64 = e.ab 0 + 4840#64 := by rw [BitVec.add_assoc]; rfl
            rw [ha2, ha3, ha4, ha5, ha6]
            dsimp only [Val.encodeLE, Val.as64, Val.as128, ptsToU64]
            sep_perm
          sep_rw [hch4760]
          have hp1936_32 := ab_off_props e.hab_al16 e.hab_bnd 1936 0x20 (by omega) (by omega) (by omega) (by omega)
          have hp4760_88 := ab_off_props e.hab_al16 e.hab_bnd 4760 0x58 (by omega) (by omega) (by omega) (by omega)
          have h1936_un32 : (ptsToU64 (e.ab 0 + 1936#64) .full (BitVec.ofNat 64 cap) ∗
              ptsTo (e.ab 0 + 1944#64) .full (leBytes128 q0) ∗
              ptsToU64 (e.ab 0 + 1960#64) .full w1) ⊢
              |==> ptsToUninit (e.ab 0 + 1936#64) 32 := by
            have u1 : ptsToU64 (e.ab 0 + 1936#64) .full (BitVec.ofNat 64 cap) ⊢ |==> ptsToUninit (e.ab 0 + 1936#64) 8 :=
              ProofLib.Core.V5.ptsToU64_to_uninit _ _
            have u2 : ptsTo (e.ab 0 + 1944#64) .full (leBytes128 q0) ⊢ |==> ptsToUninit (e.ab 0 + 1944#64) 16 :=
              AtomSep.IPM.ptsTo_to_uninit _ _
            have u3 : ptsToU64 (e.ab 0 + 1960#64) .full w1 ⊢ |==> ptsToUninit (e.ab 0 + 1960#64) 8 :=
              ProofLib.Core.V5.ptsToU64_to_uninit _ _
            have hp : (ptsToU64 (e.ab 0 + 1936#64) .full (BitVec.ofNat 64 cap) ∗
                ptsTo (e.ab 0 + 1944#64) .full (leBytes128 q0) ∗
                ptsToU64 (e.ab 0 + 1960#64) .full w1) ⊢
                |==> (ptsToUninit (e.ab 0 + 1936#64) 8 ∗ ptsToUninit (e.ab 0 + 1944#64) 16 ∗
                      ptsToUninit (e.ab 0 + 1960#64) 8) :=
              ProofLib.Core.V5.bupd_sep_pair u1 (ProofLib.Core.V5.bupd_sep_pair u2 u3)
            refine Entails.trans hp (AtomSep.bupd_mono (Entails.of_eq ?_))
            have m1 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 8 16 (by omega)).symm
            have m2 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 24 8 (by omega)).symm
            rw [show e.ab 0 + 1936#64 + 8#64 = e.ab 0 + 1944#64 by rw [BitVec.add_assoc]; rfl] at m1
            rw [show e.ab 0 + 1936#64 + 24#64 = e.ab 0 + 1960#64 by rw [BitVec.add_assoc]; rfl] at m2
            rw [← sepConj_assoc, m1, m2]
          cases optKey with
          | none =>
            dsimp only [Option.elim] at hes_none hadd hpa4 hsa4
            conv_rhs => rw [ite_bool_true (by simpa using hes_none)]
            subst hadd
            prog_steps_block
            refine wpOps_bupd_left
              (Q := ptsToUninit (e.ab 0 + 1936#64) 32 ∗ _)
              (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ h1936_un32) (AtomSep.bupd_frame_r _ _))) ?_
            prog_ext_call (e.call_chainRecvKeyPanic w.chE (mp.epoch - 1#64) mp.index pa5 sa5 hok1 hsmall1) with
              (ptsTo (e.ab 0 + 1968#64) .full (leBytes128 q2) ∗
               ptsTo (e.ab 0 + 1984#64) .full (leBytes128 q3) ∗
               ptsTo (e.ab 0 + 2000#64) .full (leBytes128 q4) ∗
               ptsToU64 (e.ab 0 + 2016#64) .full w5 ∗
               ptsTo (e.ab 0 + 2896#64) .full (leBytes128 q0) ∗
               ptsTo (e.ab 0 + 2912#64) .full (leBytes64 w1) ∗
               ptsToUninit (e.ab 0 + 400#64) 80 ∗
               OptVnRefOwn m.Block (if (vnW0' + 1#64 == 0#64) = true then 0#64 else e.ab 0 + 352#64) .full w.vn? ∗
               Fvn' ∗
               ptsTo (e.ab 0 + 2024#64) .full (rTail.drop 56) ∗
               ptsTo (e.ab 0 + 976#64) .full (leBytes64 rW0) ∗
               ptsTo (e.ab 0 + 1000#64) .full (leBytes64 rW3) ∗
               ptsTo (e.ab 0 + 984#64) .full (leBytes128 rQ1) ∗
               ptsTo (e.ab 0 + 960#64) .full (leBytes128 esQHi) ∗
               ptsToU64 (e.ab 0 + 2864#64) .full esW0 ∗
               ptsToU64 (e.ab 0 + 2872#64) .full esW1 ∗
               ptsTo (e.ab 0 + 2880#64) .full (leBytes128 esQHi) ∗ Hes ∗
               ptsTo (e.ab 0 + 1008#64) .full rTail ∗
               ptsTo (e.ab 0 + 1904#64) .full (leBytes128 rQ1) ∗
               ptsTo (e.ab 0 + 1920#64) .full (leBytes64 rW3))
            · dsimp only [mkV4ChainRecvKeyPanicSpec]
              refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
                ⟨by simp, by rw [hidx_eq]; apply BitVec.eq_of_toNat_eq; simp,
                  hp1936_32.1, hp1936_32.2.1, hp1936_32.2.2,
                  hp4760_88.1, hp4760_88.2.1, hp4760_88.2.2,
                  hpan, by omega, by omega⟩ Entails.rfl))
            · intro _; dsimp only [mkV4ChainRecvKeyPanicSpec]; exact pure_sepConj_elim_left False.elim
          | some es =>
            dsimp only [Option.elim] at hes_none hadd hpa4 hsa4
            conv_rhs => rw [ite_bool_false (by simpa using hes_none)]
            -- Step `b68`: load `esQHi @ 960`, reclaim `1936..1968` to `8 + 8 + 16` before `store w64 1936`
            prog_enter
            prog_steps 3
            have h1936_un8816 : (ptsToU64 (e.ab 0 + 1936#64) .full (BitVec.ofNat 64 cap) ∗
                ptsTo (e.ab 0 + 1944#64) .full (leBytes128 q0) ∗
                ptsToU64 (e.ab 0 + 1960#64) .full w1) ⊢
                |==> (ptsToUninit (e.ab 0 + 1936#64) 8 ∗ ptsToUninit (e.ab 0 + 1944#64) 8 ∗
                      ptsToUninit (e.ab 0 + 1952#64) 16) := by
              refine Entails.trans h1936_un32 (AtomSep.bupd_mono (Entails.of_eq ?_))
              have s1 := ptsToUninit_split2 (e.ab 0 + 1936#64) 8 24 (by omega)
              have s2 := ptsToUninit_split2 (e.ab 0 + 1944#64) 8 16 (by omega)
              rw [show e.ab 0 + 1936#64 + 8#64 = e.ab 0 + 1944#64 by rw [BitVec.add_assoc]; rfl] at s1
              rw [show e.ab 0 + 1944#64 + 8#64 = e.ab 0 + 1952#64 by rw [BitVec.add_assoc]; rfl] at s2
              exact s1.trans (by rw [s2])
            refine wpOps_bupd_store
              (Q := (ptsToUninit (e.ab 0 + 1936#64) 8 ∗ ptsToUninit (e.ab 0 + 1944#64) 8 ∗
                     ptsToUninit (e.ab 0 + 1952#64) 16) ∗ _)
              (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ h1936_un8816) (AtomSep.bupd_frame_r _ _))) ?_
            prog_steps_block
            have hes1936 : (ptsTo (e.ab 0 + 1936#64) .full (Val.encodeLE .w64 (.int .w64 esW0)) ∗
                ptsTo (e.ab 0 + 1944#64) .full (Val.encodeLE .w64 (.int .w64 esW1)) ∗
                ptsTo (e.ab 0 + 1952#64) .full (Val.encodeLE .w128 (.v128 esQHi)) ∗ Hes) ⊢
                EpochSecretOwn m.Block (e.ab 0 + 1936#64) .full es := by
              refine Entails.trans ?_ (hes_re es rfl (e.ab 0 + 1936#64) hp1936_32.2.2)
              rw [show e.ab 0 + 1936#64 + 8#64 = e.ab 0 + 1944#64 by rw [BitVec.add_assoc]; rfl,
                show e.ab 0 + 1936#64 + 16#64 = e.ab 0 + 1952#64 by rw [BitVec.add_assoc]; rfl]
              dsimp only [Val.encodeLE, Val.as64, Val.as128, ptsToU64]
              sep_perm
            sep_rw [hes1936]
            prog_ext_call (e.call_chainAddEpoch w.chE ch1 es pa5 sa5) with
              (ptsTo (e.ab 0 + 1968#64) .full (leBytes128 q2) ∗
               ptsTo (e.ab 0 + 1984#64) .full (leBytes128 q3) ∗
               ptsTo (e.ab 0 + 2000#64) .full (leBytes128 q4) ∗
               ptsToU64 (e.ab 0 + 2016#64) .full w5 ∗
               ptsTo (e.ab 0 + 2896#64) .full (leBytes128 q0) ∗
               ptsTo (e.ab 0 + 2912#64) .full (leBytes64 w1) ∗
               ptsToUninit (e.ab 0 + 400#64) 80 ∗
               OptVnRefOwn m.Block (if (vnW0' + 1#64 == 0#64) = true then 0#64 else e.ab 0 + 352#64) .full w.vn? ∗
               Fvn' ∗
               ptsTo (e.ab 0 + 2024#64) .full (rTail.drop 56) ∗
               ptsTo (e.ab 0 + 976#64) .full (leBytes64 rW0) ∗
               ptsTo (e.ab 0 + 1000#64) .full (leBytes64 rW3) ∗
               ptsTo (e.ab 0 + 984#64) .full (leBytes128 rQ1) ∗
               ptsTo (e.ab 0 + 960#64) .full (leBytes128 esQHi) ∗
               ptsToU64 (e.ab 0 + 2864#64) .full esW0 ∗
               ptsToU64 (e.ab 0 + 2872#64) .full esW1 ∗
               ptsTo (e.ab 0 + 2880#64) .full (leBytes128 esQHi) ∗
               ptsTo (e.ab 0 + 1008#64) .full rTail ∗
               ptsTo (e.ab 0 + 1904#64) .full (leBytes128 rQ1) ∗
               ptsTo (e.ab 0 + 1920#64) .full (leBytes64 rW3) ∗ e.abortPre)
            · dsimp only [mkV4ChainAddEpochSpec]
              refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
                ⟨hp4760_88.1, hp4760_88.2.1, hp4760_88.2.2,
                  hp1936_32.1, hp1936_32.2.1, hp1936_32.2.2,
                  hadd, by omega, by omega⟩ Entails.rfl))
            · rintro (_ | ⟨_r0, _ | _⟩)
              · dsimp only [mkV4ChainAddEpochSpec]; exact pure_sepConj_elim_left False.elim
              · dsimp only [mkV4ChainAddEpochSpec, List.reverse_singleton, List.singleton_append]
                rw [sepExists_sepConj_left]; refine sepExists_elim fun pa6 => ?_
                rw [sepExists_sepConj_left]; refine sepExists_elim fun sa6 => ?_
                rw [sepConj_assoc]
                refine pure_sepConj_elim_left fun ⟨hpa6, hsa6⟩ => ?_
                prog_steps_block
                prog_ext_call (e.call_chainRecvKeyPanic ch1 (mp.epoch - 1#64) mp.index pa6 sa6 hok1 hsmall1) with
                  (ptsTo (e.ab 0 + 1968#64) .full (leBytes128 q2) ∗
                   ptsTo (e.ab 0 + 1984#64) .full (leBytes128 q3) ∗
                   ptsTo (e.ab 0 + 2000#64) .full (leBytes128 q4) ∗
                   ptsToU64 (e.ab 0 + 2016#64) .full w5 ∗
                   ptsTo (e.ab 0 + 2896#64) .full (leBytes128 q0) ∗
                   ptsTo (e.ab 0 + 2912#64) .full (leBytes64 w1) ∗
                   ptsToUninit (e.ab 0 + 400#64) 80 ∗
                   OptVnRefOwn m.Block (if (vnW0' + 1#64 == 0#64) = true then 0#64 else e.ab 0 + 352#64) .full w.vn? ∗
                   Fvn' ∗
                   ptsTo (e.ab 0 + 2024#64) .full (rTail.drop 56) ∗
                   ptsTo (e.ab 0 + 976#64) .full (leBytes64 rW0) ∗
                   ptsTo (e.ab 0 + 1000#64) .full (leBytes64 rW3) ∗
                   ptsTo (e.ab 0 + 984#64) .full (leBytes128 rQ1) ∗
                   ptsTo (e.ab 0 + 960#64) .full (leBytes128 esQHi) ∗
                   ptsToU64 (e.ab 0 + 2864#64) .full esW0 ∗
                   ptsToU64 (e.ab 0 + 2872#64) .full esW1 ∗
                   ptsTo (e.ab 0 + 2880#64) .full (leBytes128 esQHi) ∗
                   ptsTo (e.ab 0 + 1008#64) .full rTail ∗
                   ptsTo (e.ab 0 + 1904#64) .full (leBytes128 rQ1) ∗
                   ptsTo (e.ab 0 + 1920#64) .full (leBytes64 rW3))
                · dsimp only [mkV4ChainRecvKeyPanicSpec]
                  refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
                    ⟨by simp, by rw [hidx_eq]; apply BitVec.eq_of_toNat_eq; simp,
                      hp1936_32.1, hp1936_32.2.1, hp1936_32.2.2,
                      hp4760_88.1, hp4760_88.2.1, hp4760_88.2.2,
                      hpan, by omega, by omega⟩ Entails.rfl))
                · intro _; dsimp only [mkV4ChainRecvKeyPanicSpec]; exact pure_sepConj_elim_left False.elim
              · dsimp only [mkV4ChainAddEpochSpec]; exact pure_sepConj_elim_left False.elim
        · dsimp only [mkV4ChainFromSpec]; exact pure_sepConj_elim_left False.elim
    · dsimp only [mkV4MemcpySpec]; exact pure_sepConj_elim_left False.elim

end

section
set_option maxHeartbeats 400000

private theorem panic_v1_b63_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : PanicEnv F K m d) (w : TopWitness F) (mp : MsgPreamble)
    (sckaMsg : Message spqrPolyApi) (msg48 : List (BitVec 8))
    (idx64 vnW0 : BitVec 64) (r1 : Val)
    (mw0 : BitVec 64) (mb8 mb24 : BitVec 8) (mq9 mq24 : BitVec 128) (mw40 : BitVec 64)
    (mh15 mt15 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hw : TopStateTightW F K e.stateBs w)
    (hmp : msgPreamble e.msgBs = .ok mp) (hep_nz : mp.epoch ≠ 0#64)
    (_hlt32 : idx64.toNat < 2 ^ 32) (hidx_eq : mp.index = idx64.setWidth 32)
    (hdec_top : decodeState (spqrDeps F K) e.stateBs = .ok (topPb w.st w.vn? w.ch?))
    (hver : mp.version = 1#8)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) w.st.into_pb = .ok w.st)
    (hcase : TopRecvPanicCase F K w mp)
    (hmh15 : mh15.length = 15) (hmt15 : mt15.length = 15)
    (hmq9 : leBytes128 mq9 = mh15 ++ [mb24])
    (hmq24 : leBytes128 mq24 = [mb24] ++ mt15)
    (hmsg48_eq : msg48 = leBytes64 mw0 ++ [mb8] ++ mh15 ++ leBytes128 mq24 ++ leBytes64 mw40)
    (hmsg_re : ∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
      ptsTo dst .full msg48 ⊢ MessageOwnCt1AckByte dst .full sckaMsg)
    (hpa2 : spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
      e.statesPanicPhys d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys
      e.rkPanicPhys e.stateBs e.msgBs - d.decodePhys e.stateBs - d.msgDeserPhys mp.epoch mp.remaining ≤ pa2)
    (hsa2 : spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
      e.statesPanicSlots d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots
      e.rkPanicSlots e.stateBs e.msgBs - d.decodeSlots e.stateBs - d.msgDeserSlots mp.epoch mp.remaining ≤ sa2) :
    PanicReaches e 63
      [.int .w64 (BitVec.zeroExtend 64 mb8), r1, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
       .int .w64 idx64, .int .w64 mp.epoch, .int .w64 (e.ab 0 + 352#64), .int .w64 vnW0,
       .int .w64 0#64, .int .w64 (e.ab 0 + 1936#64)]
      (ptsToU64 (e.ab 0 + 1936#64) .full mw0 ∗
       ptsToU8 (e.ab 0 + 1944#64) .full mb8 ∗
       ptsTo (e.ab 0 + 1945#64) .full mh15 ∗
       ptsTo (e.ab 0 + 1960#64) .full (leBytes128 mq24) ∗
       ptsToU64 (e.ab 0 + 1976#64) .full mw40 ∗
       ptsToUninit (e.ab 0 + 880#64) 80 ∗
       ptsToUninit (e.ab 0 + 960#64) 944 ∗
       ptsToUninit (e.ab 0 + 1904#64) 32 ∗
       ptsToUninit (e.ab 0 + 1984#64) 912 ∗
       ptsToUninit (e.ab 0 + 2896#64) 928 ∗
       ptsToUninit (e.ab 0 + 3832#64) 928 ∗
       ptsToUninit (e.ab 0 + 4760#64) 88 ∗
       ptsToUninit (e.ab 0 + 4848#64) 24 ∗
       V1StatePBOwn m.Block (e.ab 0 + 480#64) .full w.st.into_pb ∗
       OptChainPBOwn m.Block (e.ab 0 + 400#64) .full (w.ch?.map Chain.intoPb) ∗
       OptVersionNegotiationPBOwn m.Block (e.ab 0 + 352#64) .full w.vn? ∗
       m.Heap pa2 sa2 ∗ e.abortPre) := by
  have hmsg_pts : ∀ p : BitVec 64,
      ptsTo p .full msg48 =
        (ptsToU64 p .full mw0 ∗ ptsToU8 (p + 8#64) .full mb8 ∗
         ptsTo (p + 9#64) .full mh15 ∗ ptsTo (p + 24#64) .full (leBytes128 mq24) ∗
         ptsToU64 (p + 40#64) .full mw40) := by
    intro p
    rw [hmsg48_eq]
    dsimp only [ptsToU64, ptsToU8]
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp [leBytes64, hmh15, leBytes128]),
      show (leBytes64 mw0).length = 8 by simp [leBytes64],
      ptsTo_append (by simp [hmh15, leBytes128, leBytes64]),
      show ([mb8] : List (BitVec 8)).length = 1 by rfl,
      ptsTo_append (by simp [hmh15, leBytes128, leBytes64]), hmh15,
      ptsTo_append (by simp [leBytes128, leBytes64]),
      show (leBytes128 mq24).length = 16 by simp [leBytes128],
      show p + 8#64 + 1#64 = p + 9#64 by rw [BitVec.add_assoc]; rfl,
      show p + 9#64 + 15#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 24#64 + 16#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl]
  have hq9_split : ∀ p : BitVec 64,
      ptsTo p .full (leBytes128 mq9) =
        (ptsTo p .full mh15 ∗ ptsTo (p + 15#64) .full [mb24]) := by
    intro p; rw [hmq9, ptsTo_append (by simp [hmh15]), hmh15]
  have hq24_split : ∀ p : BitVec 64,
      ptsTo p .full (leBytes128 mq24) =
        (ptsTo p .full [mb24] ∗ ptsTo (p + 1#64) .full mt15) := by
    intro p; rw [hmq24, ptsTo_append (by simp [hmt15]), show ([mb24] : List (BitVec 8)).length = 1 from rfl]
  have h880_s : ptsToUninit (e.ab 0 + 880#64) 80 =
      (ptsToUninit (e.ab 0 + 880#64) 8 ∗ ptsToUninit (e.ab 0 + 888#64) 1 ∗
       ptsToUninit (e.ab 0 + 889#64) 16 ∗ ptsToUninit (e.ab 0 + 905#64) 15 ∗
       ptsToUninit (e.ab 0 + 920#64) 8 ∗ ptsToUninit (e.ab 0 + 928#64) 15 ∗
       ptsToUninit (e.ab 0 + 943#64) 16 ∗ ptsToUninit (e.ab 0 + 959#64) 1) := by
    have s1 := ptsToUninit_split2 (e.ab 0 + 880#64) 8 72 (by omega)
    have s2 := ptsToUninit_split2 (e.ab 0 + 888#64) 1 71 (by omega)
    have s3 := ptsToUninit_split2 (e.ab 0 + 889#64) 16 55 (by omega)
    have s4 := ptsToUninit_split2 (e.ab 0 + 905#64) 15 40 (by omega)
    have s5 := ptsToUninit_split2 (e.ab 0 + 920#64) 8 32 (by omega)
    have s6 := ptsToUninit_split2 (e.ab 0 + 928#64) 15 17 (by omega)
    have s7 := ptsToUninit_split2 (e.ab 0 + 943#64) 16 1 (by omega)
    have ha : ∀ a b : Nat, e.ab 0 + BitVec.ofNat 64 a + BitVec.ofNat 64 b = e.ab 0 + BitVec.ofNat 64 (a + b) := by
      intro a b; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [ha, Nat.reduceAdd] at s1 s2 s3 s4 s5 s6 s7
    exact s1.trans (by rw [s2, s3, s4, s5, s6, s7])
  have h4848_s : ptsToUninit (e.ab 0 + 4848#64) 24 =
      (ptsToUninit (e.ab 0 + 4848#64) 16 ∗ ptsToUninit (e.ab 0 + 4864#64) 8) := by
    have h := ptsToUninit_split2 (e.ab 0 + 4848#64) 16 8 (by omega)
    rw [show e.ab 0 + 4848#64 + 16#64 = e.ab 0 + 4864#64 by rw [BitVec.add_assoc]; rfl] at h
    exact h
  have h1904_s : ptsToUninit (e.ab 0 + 1904#64) 32 =
      (ptsToUninit (e.ab 0 + 1904#64) 16 ∗ ptsToUninit (e.ab 0 + 1920#64) 8 ∗
       ptsToUninit (e.ab 0 + 1928#64) 8) := by
    have h1 := ptsToUninit_split2 (e.ab 0 + 1904#64) 16 16 (by omega)
    have h2 := ptsToUninit_split2 (e.ab 0 + 1920#64) 8 8 (by omega)
    rw [show e.ab 0 + 1904#64 + 16#64 = e.ab 0 + 1920#64 by rw [BitVec.add_assoc]; rfl] at h1
    rw [show e.ab 0 + 1920#64 + 8#64 = e.ab 0 + 1928#64 by rw [BitVec.add_assoc]; rfl] at h2
    exact h1.trans (by rw [h2])
  rw [h880_s, h4848_s, h1904_s]
  dsimp only [PanicReaches]
  -- Step b63: load w128 @ 1960 (= mq24), flip 1945..1976 for load w128 @ 1945 (= mq9)
  prog_enter
  prog_steps 10
  have h1945_flip : (ptsTo (e.ab 0 + 1945#64) .full mh15 ∗
      ptsTo (e.ab 0 + 1960#64) .full (leBytes128 mq24)) ⊢
      (ptsTo (e.ab 0 + 1945#64) .full (leBytes128 mq9) ∗
       ptsTo (e.ab 0 + 1961#64) .full mt15) := by
    rw [hq24_split (e.ab 0 + 1960#64), hq9_split (e.ab 0 + 1945#64),
      show e.ab 0 + 1945#64 + 15#64 = e.ab 0 + 1960#64 by rw [BitVec.add_assoc]; rfl,
      show e.ab 0 + 1960#64 + 1#64 = e.ab 0 + 1961#64 by rw [BitVec.add_assoc]; rfl]
    sep_perm
  sep_rw [h1945_flip]
  prog_steps 11
  -- Reclaim byte 943 before store w128 @ 928
  have h928_bupd : (ptsToUninit (e.ab 0 + 928#64) 15 ∗
      ptsTo (e.ab 0 + 943#64) .full (Val.encodeLE .w128 (.v128 mq24))) ⊢
      |==> (ptsToUninit (e.ab 0 + 928#64) 16 ∗ ptsTo (e.ab 0 + 944#64) .full mt15) := by
    dsimp only [Val.encodeLE, Val.as128]
    rw [hq24_split (e.ab 0 + 943#64),
      show e.ab 0 + 943#64 + 1#64 = e.ab 0 + 944#64 by rw [BitVec.add_assoc]; rfl]
    have ub : ptsTo (e.ab 0 + 943#64) .full [mb24] ⊢ |==> ptsToUninit (e.ab 0 + 943#64) 1 :=
      AtomSep.IPM.ptsTo_to_uninit (e.ab 0 + 943#64) [mb24]
    have hp : (ptsToUninit (e.ab 0 + 928#64) 15 ∗ ptsTo (e.ab 0 + 943#64) .full [mb24]) ⊢
        |==> (ptsToUninit (e.ab 0 + 928#64) 15 ∗ ptsToUninit (e.ab 0 + 943#64) 1) :=
      ProofLib.Core.V5.bupd_sep_pair (AtomSep.bupd_intro _) ub
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hp) (Entails.trans (AtomSep.bupd_frame_r _ _)
        (AtomSep.bupd_mono (Entails.of_eq ?_))))
    have m1 := (ptsToUninit_split2 (e.ab 0 + 928#64) 15 1 (by omega)).symm
    rw [show e.ab 0 + 928#64 + 15#64 = e.ab 0 + 943#64 by rw [BitVec.add_assoc]; rfl] at m1
    rw [m1]
  refine wpOps_bupd_store
    (Q := (ptsToUninit (e.ab 0 + 928#64) 16 ∗ ptsTo (e.ab 0 + 944#64) .full mt15) ∗ _)
    (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ h928_bupd) (AtomSep.bupd_frame_r _ _))) ?_
  prog_steps 4
  -- Flip 928..959 back so load w128 @ 943 succeeds (= mq24)
  have h943_flip : (ptsTo (e.ab 0 + 928#64) .full (Val.encodeLE .w128 (.v128 mq9)) ∗
      ptsTo (e.ab 0 + 944#64) .full mt15) ⊢
      (ptsTo (e.ab 0 + 928#64) .full mh15 ∗ ptsTo (e.ab 0 + 943#64) .full (leBytes128 mq24)) := by
    dsimp only [Val.encodeLE, Val.as128]
    rw [hq9_split (e.ab 0 + 928#64), hq24_split (e.ab 0 + 943#64),
      show e.ab 0 + 928#64 + 15#64 = e.ab 0 + 943#64 by rw [BitVec.add_assoc]; rfl,
      show e.ab 0 + 943#64 + 1#64 = e.ab 0 + 944#64 by rw [BitVec.add_assoc]; rfl]
    sep_perm
  sep_rw [h943_flip]
  prog_steps 8
  -- Reclaim byte 904 before store w128 @ 904
  have h904_bupd : (ptsTo (e.ab 0 + 889#64) .full (Val.encodeLE .w128 (.v128 mq9)) ∗
      ptsToUninit (e.ab 0 + 905#64) 15) ⊢
      |==> (ptsTo (e.ab 0 + 889#64) .full mh15 ∗ ptsToUninit (e.ab 0 + 904#64) 16) := by
    dsimp only [Val.encodeLE, Val.as128]
    rw [hq9_split (e.ab 0 + 889#64),
      show e.ab 0 + 889#64 + 15#64 = e.ab 0 + 904#64 by rw [BitVec.add_assoc]; rfl]
    have ub : ptsTo (e.ab 0 + 904#64) .full [mb24] ⊢ |==> ptsToUninit (e.ab 0 + 904#64) 1 :=
      AtomSep.IPM.ptsTo_to_uninit (e.ab 0 + 904#64) [mb24]
    have hp : (ptsTo (e.ab 0 + 904#64) .full [mb24] ∗ ptsToUninit (e.ab 0 + 905#64) 15) ⊢
        |==> (ptsToUninit (e.ab 0 + 904#64) 1 ∗ ptsToUninit (e.ab 0 + 905#64) 15) :=
      ProofLib.Core.V5.bupd_sep_pair ub (AtomSep.bupd_intro _)
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hp) (Entails.trans (AtomSep.bupd_frame_r _ _)
        (AtomSep.bupd_mono ?_)))
    have m1 := (ptsToUninit_split2 (e.ab 0 + 904#64) 1 15 (by omega)).symm
    rw [show e.ab 0 + 904#64 + 1#64 = e.ab 0 + 905#64 by rw [BitVec.add_assoc]; rfl] at m1
    rw [m1]; sep_perm
  refine wpOps_bupd_store
    (Q := (ptsTo (e.ab 0 + 889#64) .full mh15 ∗ ptsToUninit (e.ab 0 + 904#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ h904_bupd) (AtomSep.bupd_frame_r _ _))) ?_
  prog_steps 1
  -- Reassemble `MessageOwnCt1AckByte` at `880`!
  have hmsg880 : (ptsTo (e.ab 0 + 880#64) .full (Val.encodeLE .w64 (.int .w64 mw0)) ∗
      ptsTo (e.ab 0 + 888#64) .full [mb8] ∗
      ptsTo (e.ab 0 + 889#64) .full mh15 ∗
      ptsTo (e.ab 0 + 904#64) .full (Val.encodeLE .w128 (.v128 mq24)) ∗
      ptsTo (e.ab 0 + 920#64) .full (Val.encodeLE .w64 (.int .w64 mw40))) ⊢
      MessageOwnCt1AckByte (e.ab 0 + 880#64) .full sckaMsg := by
    refine Entails.trans ?_ (hmsg_re (e.ab 0 + 880#64) (ab_off_bnd e.hab_bnd 880 0x30 (by omega)))
    rw [hmsg_pts (e.ab 0 + 880#64),
      show e.ab 0 + 880#64 + 8#64 = e.ab 0 + 888#64 by rw [BitVec.add_assoc]; rfl,
      show e.ab 0 + 880#64 + 9#64 = e.ab 0 + 889#64 by rw [BitVec.add_assoc]; rfl,
      show e.ab 0 + 880#64 + 24#64 = e.ab 0 + 904#64 by rw [BitVec.add_assoc]; rfl,
      show e.ab 0 + 880#64 + 40#64 = e.ab 0 + 920#64 by rw [BitVec.add_assoc]; rfl]
    dsimp only [Val.encodeLE, Val.as64, Val.as128, ptsToU64, ptsToU8]
    sep_perm
  sep_rw [hmsg880]
  -- Reclaim `1936..1984` (48 B) + `1984..2896` (912 B) -> `ptsToUninit 1936 960`
  have h1936_960 : (ptsToU64 (e.ab 0 + 1936#64) .full mw0 ∗
      ptsToU8 (e.ab 0 + 1944#64) .full mb8 ∗
      ptsTo (e.ab 0 + 1945#64) .full (leBytes128 mq9) ∗
      ptsTo (e.ab 0 + 1961#64) .full mt15 ∗
      ptsToU64 (e.ab 0 + 1976#64) .full mw40 ∗
      ptsToUninit (e.ab 0 + 1984#64) 912) ⊢
      |==> ptsToUninit (e.ab 0 + 1936#64) 960 := by
    have u1 : ptsToU64 (e.ab 0 + 1936#64) .full mw0 ⊢ |==> ptsToUninit (e.ab 0 + 1936#64) 8 :=
      ProofLib.Core.V5.ptsToU64_to_uninit _ _
    have u2 : ptsToU8 (e.ab 0 + 1944#64) .full mb8 ⊢ |==> ptsToUninit (e.ab 0 + 1944#64) 1 :=
      AtomSep.IPM.ptsTo_to_uninit (e.ab 0 + 1944#64) [mb8]
    have u3 : ptsTo (e.ab 0 + 1945#64) .full (leBytes128 mq9) ⊢ |==> ptsToUninit (e.ab 0 + 1945#64) 16 :=
      AtomSep.IPM.ptsTo_to_uninit _ _
    have u4 : ptsTo (e.ab 0 + 1961#64) .full mt15 ⊢ |==> ptsToUninit (e.ab 0 + 1961#64) 15 := by
      have h : ptsTo (e.ab 0 + 1961#64) .full mt15 ⊢ |==> ptsToUninit (e.ab 0 + 1961#64) mt15.length :=
        AtomSep.IPM.ptsTo_to_uninit _ _
      rwa [hmt15] at h
    have u5 : ptsToU64 (e.ab 0 + 1976#64) .full mw40 ⊢ |==> ptsToUninit (e.ab 0 + 1976#64) 8 :=
      ProofLib.Core.V5.ptsToU64_to_uninit _ _
    have hp : (ptsToU64 (e.ab 0 + 1936#64) .full mw0 ∗
        ptsToU8 (e.ab 0 + 1944#64) .full mb8 ∗
        ptsTo (e.ab 0 + 1945#64) .full (leBytes128 mq9) ∗
        ptsTo (e.ab 0 + 1961#64) .full mt15 ∗
        ptsToU64 (e.ab 0 + 1976#64) .full mw40 ∗
        ptsToUninit (e.ab 0 + 1984#64) 912) ⊢
        |==> (ptsToUninit (e.ab 0 + 1936#64) 8 ∗ ptsToUninit (e.ab 0 + 1944#64) 1 ∗
              ptsToUninit (e.ab 0 + 1945#64) 16 ∗ ptsToUninit (e.ab 0 + 1961#64) 15 ∗
              ptsToUninit (e.ab 0 + 1976#64) 8 ∗ ptsToUninit (e.ab 0 + 1984#64) 912) :=
      ProofLib.Core.V5.bupd_sep_pair u1 (ProofLib.Core.V5.bupd_sep_pair u2
        (ProofLib.Core.V5.bupd_sep_pair u3 (ProofLib.Core.V5.bupd_sep_pair u4
          (ProofLib.Core.V5.bupd_sep_pair u5 (AtomSep.bupd_intro _)))))
    refine Entails.trans hp (AtomSep.bupd_mono (Entails.of_eq ?_))
    have m1 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 8 1 (by omega)).symm
    have m2 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 9 16 (by omega)).symm
    have m3 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 25 15 (by omega)).symm
    have m4 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 40 8 (by omega)).symm
    have m5 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 48 912 (by omega)).symm
    have ha : ∀ a b : Nat, e.ab 0 + BitVec.ofNat 64 a + BitVec.ofNat 64 b = e.ab 0 + BitVec.ofNat 64 (a + b) := by
      intro a b; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [ha, Nat.reduceAdd] at m1 m2 m3 m4 m5
    rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, m1, m2, m3, m4, m5]
  refine wpOps_bupd_left
    (Q := ptsToUninit (e.ab 0 + 1936#64) 960 ∗ _)
    (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ h1936_960) (AtomSep.bupd_frame_r _ _))) ?_
  have hpa_sfp : d.statesFromPbPhys w.st.into_pb ≤ pa2 := by
    cases hcase with
    | greater hgt _ _ _ => rw [hver] at hgt; exact absurd hgt (by decide)
    | v1States sckaMsg' _ hdes' hfpb' hpan =>
      have hmeq : sckaMsg' = sckaMsg := by rw [hdes] at hdes'; exact (Except.ok.inj hdes').symm
      subst hmeq
      have hcp := spqrRecvPanicBranchCost_v1States
        (decodeCost := d.decodePhys) (msgDeserCost := d.msgDeserPhys)
        (statesFromPbCost := d.statesFromPbPhys) (statesRecvOkCost := d.statesRecvPhys)
        (statesRecvPanicCost := e.statesPanicPhys) (chainFromPbCost := d.chainFromPbPhys)
        (chainNewCost := d.chainNewPhys) (chainFromCost := d.chainFromPhys)
        (chainAddEpochCost := d.chainAddEpochPhys) (rkPanicCost := e.rkPanicPhys)
        hmp hdec_top hver hdes hfpb hpan
      rw [hcp] at hpa2; omega
    | v1Chain sckaMsg' rOut ch1 secret1 _ hdes' hfpb' hsr _ hcf hadd _ _ _ =>
      have hmeq : sckaMsg' = sckaMsg := by rw [hdes] at hdes'; exact (Except.ok.inj hdes').symm
      subst hmeq
      have hcp := spqrRecvPanicBranchCost_v1Chain
        (decodeCost := d.decodePhys) (msgDeserCost := d.msgDeserPhys)
        (statesFromPbCost := d.statesFromPbPhys) (statesRecvOkCost := d.statesRecvPhys)
        (statesRecvPanicCost := e.statesPanicPhys) (chainFromPbCost := d.chainFromPbPhys)
        (chainNewCost := d.chainNewPhys) (chainFromCost := d.chainFromPhys)
        (chainAddEpochCost := d.chainAddEpochPhys) (rkPanicCost := e.rkPanicPhys)
        hmp hdec_top hver hdes hfpb hsr hcf hadd
      rw [hcp] at hpa2; omega
  have hsa_sfp : d.statesFromPbSlots w.st.into_pb ≤ sa2 := by
    cases hcase with
    | greater hgt _ _ _ => rw [hver] at hgt; exact absurd hgt (by decide)
    | v1States sckaMsg' _ hdes' hfpb' hpan =>
      have hmeq : sckaMsg' = sckaMsg := by rw [hdes] at hdes'; exact (Except.ok.inj hdes').symm
      subst hmeq
      have hcs := spqrRecvPanicBranchCost_v1States
        (decodeCost := d.decodeSlots) (msgDeserCost := d.msgDeserSlots)
        (statesFromPbCost := d.statesFromPbSlots) (statesRecvOkCost := d.statesRecvSlots)
        (statesRecvPanicCost := e.statesPanicSlots) (chainFromPbCost := d.chainFromPbSlots)
        (chainNewCost := d.chainNewSlots) (chainFromCost := d.chainFromSlots)
        (chainAddEpochCost := d.chainAddEpochSlots) (rkPanicCost := e.rkPanicSlots)
        hmp hdec_top hver hdes hfpb hpan
      rw [hcs] at hsa2; omega
    | v1Chain sckaMsg' rOut ch1 secret1 _ hdes' hfpb' hsr _ hcf hadd _ _ _ =>
      have hmeq : sckaMsg' = sckaMsg := by rw [hdes] at hdes'; exact (Except.ok.inj hdes').symm
      subst hmeq
      have hcs := spqrRecvPanicBranchCost_v1Chain
        (decodeCost := d.decodeSlots) (msgDeserCost := d.msgDeserSlots)
        (statesFromPbCost := d.statesFromPbSlots) (statesRecvOkCost := d.statesRecvSlots)
        (statesRecvPanicCost := e.statesPanicSlots) (chainFromPbCost := d.chainFromPbSlots)
        (chainNewCost := d.chainNewSlots) (chainFromCost := d.chainFromSlots)
        (chainAddEpochCost := d.chainAddEpochSlots) (rkPanicCost := e.rkPanicSlots)
        hmp hdec_top hver hdes hfpb hsr hcf hadd
      rw [hcs] at hsa2; omega
  have hp480 := ab_off_props e.hab_al16 e.hab_bnd 480 0xe0 (by omega) (by omega) (by omega) (by omega)
  have hp2896 := ab_off_props e.hab_al16 e.hab_bnd 2896 0x3a0 (by omega) (by omega) (by omega) (by omega)
  prog_ext_call (e.call_statesFromPb w.st.into_pb pa2 sa2) with
    (ptsToUninit (e.ab 0 + 1936#64) 960 ∗
     MessageOwnCt1AckByte (e.ab 0 + 880#64) .full sckaMsg ∗
     OptChainPBOwn m.Block (e.ab 0 + 400#64) .full (w.ch?.map Chain.intoPb) ∗
     OptVersionNegotiationPBOwn m.Block (e.ab 0 + 352#64) .full w.vn? ∗
     ptsTo (e.ab 0 + 928#64) .full mh15 ∗
     ptsTo (e.ab 0 + 943#64) .full (leBytes128 mq24) ∗
     ptsToUninit (e.ab 0 + 959#64) 1 ∗
     ptsToUninit (e.ab 0 + 960#64) 944 ∗
     ptsToUninit (e.ab 0 + 1904#64) 16 ∗
     ptsToUninit (e.ab 0 + 1920#64) 8 ∗
     ptsToUninit (e.ab 0 + 1928#64) 8 ∗
     ptsToUninit (e.ab 0 + 3832#64) 928 ∗
     ptsToUninit (e.ab 0 + 4760#64) 88 ∗
     ptsToUninit (e.ab 0 + 4848#64) 16 ∗
     ptsToUninit (e.ab 0 + 4864#64) 8 ∗
     e.abortPre)
  · dsimp only [mkV4StatesFromPbSpec]
    refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨hp480.2.2, hp480.2.1, hp2896.2.2, hp2896.2.1, hpa_sfp, hsa_sfp⟩ Entails.rfl))
  · rintro (_ | _)
    · dsimp only [mkV4StatesFromPbSpec, List.reverse_nil, List.nil_append]
      rw [hfpb]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pa3 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa3 => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hpa3, hsa3⟩ => ?_
      unfold StatesResultOwn; dsimp only
      sep_rw [statesOwn_split_head_ne_neg1 m.Block (e.ab 0 + 2896#64) w.st hp2896.2.2]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun st928 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun Hst => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hst928, hst_ne, hst_re⟩ => ?_
      have hst_split : ptsTo (e.ab 0 + 2896#64) .full st928 =
          (ptsToU64 (e.ab 0 + 2896#64) .full (word64OfBytesLE st928 0) ∗
           ptsTo (e.ab 0 + 2904#64) .full (leBytes128 (word128OfBytesLE st928 8)) ∗
           ptsToU64 (e.ab 0 + 2920#64) .full (word64OfBytesLE st928 24) ∗
           ptsTo (e.ab 0 + 2928#64) .full (st928.drop 32)) := by
        have h := ptsTo_split_w128_w64_tail (e.ab 0 + 2896#64) (bs := st928) (n := 896)
          (by omega) (by omega)
        have ha1 : e.ab 0 + 2896#64 + 8#64 = e.ab 0 + 2904#64 := by rw [BitVec.add_assoc]; rfl
        have ha2 : e.ab 0 + 2896#64 + 24#64 = e.ab 0 + 2920#64 := by rw [BitVec.add_assoc]; rfl
        have ha3 : e.ab 0 + 2896#64 + 32#64 = e.ab 0 + 2928#64 := by rw [BitVec.add_assoc]; rfl
        rw [h, ha1, ha2, ha3]
      set stW0 := word64OfBytesLE st928 0 with hstW0_def
      set stQ1 := word128OfBytesLE st928 8 with hstQ1_def
      set stW3 := word64OfBytesLE st928 24 with hstW3_def
      set stTail := st928.drop 32 with hstTail_def
      have hstTail : stTail.length = 896 := by simp [hstTail_def, hst928]
      have hst928_eq : st928 = leBytes64 stW0 ++ leBytes128 stQ1 ++ leBytes64 stW3 ++ stTail :=
        bytes928_split_w64_w128_w64 st928 hst928
      rw [hst_split]
      clear_value stW0 stQ1 stW3 stTail
      clear hstW0_def hstQ1_def hstW3_def hstTail_def hst_split
      have h3832_s : ptsToUninit (e.ab 0 + 3832#64) 928 =
          (ptsToUninit (e.ab 0 + 3832#64) 8 ∗ ptsToUninit (e.ab 0 + 3840#64) 16 ∗
           ptsToUninit (e.ab 0 + 3856#64) 8 ∗ ptsToUninit (e.ab 0 + 3864#64) stTail.length) := by
        rw [hstTail]
        have s1 := ptsToUninit_split2 (e.ab 0 + 3832#64) 8 920 (by omega)
        have s2 := ptsToUninit_split2 (e.ab 0 + 3840#64) 16 904 (by omega)
        have s3 := ptsToUninit_split2 (e.ab 0 + 3856#64) 8 896 (by omega)
        have ha : ∀ a b : Nat, e.ab 0 + BitVec.ofNat 64 a + BitVec.ofNat 64 b = e.ab 0 + BitVec.ofNat 64 (a + b) := by
          intro a b; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        simp only [ha, Nat.reduceAdd] at s1 s2 s3
        exact s1.trans (by rw [s2, s3])
      rw [h3832_s]
      prog_steps_block
      rw [ite_bool_false hst_ne]
      prog_steps_block
      prog_ext_call (e.call_memcpy .full stTail) with
        (ptsTo (e.ab 0 + 4864#64) .full (Val.encodeLE .w64 (.int .w64 stW3)) ∗
         ptsTo (e.ab 0 + 4848#64) .full (Val.encodeLE .w128 (.v128 stQ1)) ∗
         ptsToU64 (e.ab 0 + 2896#64) .full stW0 ∗
         ptsTo (e.ab 0 + 2904#64) .full (leBytes128 stQ1) ∗
         ptsToU64 (e.ab 0 + 2920#64) .full stW3 ∗ Hst ∗
         ptsToUninit (e.ab 0 + 480#64) 224 ∗ m.Heap pa3 sa3 ∗
         ptsToUninit (e.ab 0 + 1936#64) 960 ∗
         MessageOwnCt1AckByte (e.ab 0 + 880#64) .full sckaMsg ∗
         OptChainPBOwn m.Block (e.ab 0 + 400#64) .full (w.ch?.map Chain.intoPb) ∗
         OptVersionNegotiationPBOwn m.Block (e.ab 0 + 352#64) .full w.vn? ∗
         ptsTo (e.ab 0 + 928#64) .full mh15 ∗
         ptsTo (e.ab 0 + 943#64) .full (leBytes128 mq24) ∗
         ptsToUninit (e.ab 0 + 959#64) 1 ∗
         ptsToUninit (e.ab 0 + 960#64) 944 ∗
         ptsToUninit (e.ab 0 + 1904#64) 16 ∗
         ptsToUninit (e.ab 0 + 1920#64) 8 ∗
         ptsToUninit (e.ab 0 + 1928#64) 8 ∗
         ptsToUninit (e.ab 0 + 3832#64) 8 ∗
         ptsToUninit (e.ab 0 + 3840#64) 16 ∗
         ptsToUninit (e.ab 0 + 3856#64) 8 ∗
         ptsToUninit (e.ab 0 + 4760#64) 88 ∗
         e.abortPre)
      · dsimp only [mkV4MemcpySpec]
        refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by rw [hstTail], by omega,
            by rw [hstTail]; exact ab_off_bnd e.hab_bnd 3864 896 (by omega),
            by rw [hstTail]; exact ab_off_bnd e.hab_bnd 2928 896 (by omega)⟩ Entails.rfl))
      · rintro (_ | ⟨_r0, _ | _⟩)
        · dsimp only [mkV4MemcpySpec]; exact pure_sepConj_elim_left False.elim
        · dsimp only [mkV4MemcpySpec, List.reverse_singleton, List.singleton_append]
          prog_steps_block
          have hst3832 : (ptsTo (e.ab 0 + 3832#64) .full (Val.encodeLE .w64 (.int .w64 stW0)) ∗
              ptsTo (e.ab 0 + 3840#64) .full (Val.encodeLE .w128 (.v128 stQ1)) ∗
              ptsTo (e.ab 0 + 3856#64) .full (Val.encodeLE .w64 (.int .w64 stW3)) ∗
              ptsTo (e.ab 0 + 3864#64) .full stTail ∗ Hst) ⊢
              StatesOwn m.Block (e.ab 0 + 3832#64) .full w.st := by
            refine Entails.trans ?_ (hst_re (e.ab 0 + 3832#64) (ab_off_bnd e.hab_bnd 3832 0x3a0 (by omega)))
            rw [hst928_eq]
            simp only [List.append_assoc]
            rw [ptsTo_append (by simp [leBytes64, leBytes128, hstTail]),
              show (leBytes64 stW0).length = 8 by simp [leBytes64],
              ptsTo_append (by simp [leBytes128, leBytes64, hstTail]),
              show (leBytes128 stQ1).length = 16 by simp [leBytes128],
              ptsTo_append (by simp [leBytes64, hstTail]),
              show (leBytes64 stW3).length = 8 by simp [leBytes64],
              show e.ab 0 + 3832#64 + 8#64 = e.ab 0 + 3840#64 by rw [BitVec.add_assoc]; rfl,
              show e.ab 0 + 3840#64 + 16#64 = e.ab 0 + 3856#64 by rw [BitVec.add_assoc]; rfl,
              show e.ab 0 + 3856#64 + 8#64 = e.ab 0 + 3864#64 by rw [BitVec.add_assoc]; rfl]
            dsimp only [Val.encodeLE, Val.as64, Val.as128]
            sep_perm
          sep_rw [hst3832]
          have hp1936_960 := ab_off_props e.hab_al16 e.hab_bnd 1936 0x3c0 (by omega) (by omega) (by omega) (by omega)
          have hp3832_928 := ab_off_props e.hab_al16 e.hab_bnd 3832 0x3a0 (by omega) (by omega) (by omega) (by omega)
          have hp880_48 := ab_off_props e.hab_al16 e.hab_bnd 880 0x30 (by omega) (by omega) (by omega) (by omega)
          cases hcase with
          | greater hgt _ _ _ => rw [hver] at hgt; exact absurd hgt (by decide)
          | v1States sckaMsg' _ hdes' hfpb' hpan =>
            have hmeq : sckaMsg = sckaMsg' := Except.ok.inj (hdes.symm.trans hdes')
            rcases hmeq with rfl
            have hcp := spqrRecvPanicBranchCost_v1States
              (decodeCost := d.decodePhys) (msgDeserCost := d.msgDeserPhys)
              (statesFromPbCost := d.statesFromPbPhys) (statesRecvOkCost := d.statesRecvPhys)
              (statesRecvPanicCost := e.statesPanicPhys) (chainFromPbCost := d.chainFromPbPhys)
              (chainNewCost := d.chainNewPhys) (chainFromCost := d.chainFromPhys)
              (chainAddEpochCost := d.chainAddEpochPhys) (rkPanicCost := e.rkPanicPhys)
              hmp hdec_top hver hdes hfpb hpan
            have hcs := spqrRecvPanicBranchCost_v1States
              (decodeCost := d.decodeSlots) (msgDeserCost := d.msgDeserSlots)
              (statesFromPbCost := d.statesFromPbSlots) (statesRecvOkCost := d.statesRecvSlots)
              (statesRecvPanicCost := e.statesPanicSlots) (chainFromPbCost := d.chainFromPbSlots)
              (chainNewCost := d.chainNewSlots) (chainFromCost := d.chainFromSlots)
              (chainAddEpochCost := d.chainAddEpochSlots) (rkPanicCost := e.rkPanicSlots)
              hmp hdec_top hver hdes hfpb hpan
            rw [hcp] at hpa2; rw [hcs] at hsa2
            prog_ext_call (e.call_statesRecvPanic .full w.st sckaMsg pa3 sa3 hw.hbok.1 hpan) with
              (ptsTo (e.ab 0 + 4864#64) .full (leBytes64 stW3) ∗
               ptsTo (e.ab 0 + 4848#64) .full (leBytes128 stQ1) ∗
               ptsTo (e.ab 0 + 2928#64) .full stTail ∗
               ptsToU64 (e.ab 0 + 2896#64) .full stW0 ∗
               ptsTo (e.ab 0 + 2904#64) .full (leBytes128 stQ1) ∗
               ptsToU64 (e.ab 0 + 2920#64) .full stW3 ∗
               ptsToUninit (e.ab 0 + 480#64) 224 ∗
               OptChainPBOwn m.Block (e.ab 0 + 400#64) .full (w.ch?.map Chain.intoPb) ∗
               OptVersionNegotiationPBOwn m.Block (e.ab 0 + 352#64) .full w.vn? ∗
               ptsTo (e.ab 0 + 928#64) .full mh15 ∗
               ptsTo (e.ab 0 + 943#64) .full (leBytes128 mq24) ∗
               ptsToUninit (e.ab 0 + 959#64) 1 ∗
               ptsToUninit (e.ab 0 + 960#64) 944 ∗
               ptsToUninit (e.ab 0 + 1904#64) 16 ∗
               ptsToUninit (e.ab 0 + 1920#64) 8 ∗
               ptsToUninit (e.ab 0 + 1928#64) 8 ∗
               ptsToUninit (e.ab 0 + 4760#64) 88)
            · dsimp only [mkV4StatesRecvPanicSpec]
              refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
                ⟨hp1936_960.1, hp1936_960.2.1, hp1936_960.2.2,
                 hp3832_928.1, hp3832_928.2.1, hp3832_928.2.2,
                 hp880_48.1, hp880_48.2.1, hp880_48.2.2,
                 hw.hbok.1, hpan, by omega, by omega⟩ Entails.rfl))
            · intro _; dsimp only [mkV4StatesRecvPanicSpec]; exact pure_sepConj_elim_left False.elim
          | v1Chain sckaMsg' rOut ch1 secret1 _ hdes' hfpb' hsr _ hcf hadd hok1 hsmall1 hpan =>
            have hmeq : sckaMsg = sckaMsg' := Except.ok.inj (hdes.symm.trans hdes')
            rcases hmeq with rfl
            have hcp := spqrRecvPanicBranchCost_v1Chain
              (decodeCost := d.decodePhys) (msgDeserCost := d.msgDeserPhys)
              (statesFromPbCost := d.statesFromPbPhys) (statesRecvOkCost := d.statesRecvPhys)
              (statesRecvPanicCost := e.statesPanicPhys) (chainFromPbCost := d.chainFromPbPhys)
              (chainNewCost := d.chainNewPhys) (chainFromCost := d.chainFromPhys)
              (chainAddEpochCost := d.chainAddEpochPhys) (rkPanicCost := e.rkPanicPhys)
              hmp hdec_top hver hdes hfpb hsr hcf hadd
            have hcs := spqrRecvPanicBranchCost_v1Chain
              (decodeCost := d.decodeSlots) (msgDeserCost := d.msgDeserSlots)
              (statesFromPbCost := d.statesFromPbSlots) (statesRecvOkCost := d.statesRecvSlots)
              (statesRecvPanicCost := e.statesPanicSlots) (chainFromPbCost := d.chainFromPbSlots)
              (chainNewCost := d.chainNewSlots) (chainFromCost := d.chainFromSlots)
              (chainAddEpochCost := d.chainAddEpochSlots) (rkPanicCost := e.rkPanicSlots)
              hmp hdec_top hver hdes hfpb hsr hcf hadd
            rw [hcp] at hpa2; rw [hcs] at hsa2
            have hnotpan : !(w.st.recv K sckaMsg).isPanic = true := by rw [hsr]; rfl
            prog_ext_call (e.call_statesRecvOk .full w.st sckaMsg pa3 sa3 hw.hbok.1) with
              (ptsTo (e.ab 0 + 4864#64) .full (leBytes64 stW3) ∗
               ptsTo (e.ab 0 + 4848#64) .full (leBytes128 stQ1) ∗
               ptsTo (e.ab 0 + 2928#64) .full stTail ∗
               ptsToU64 (e.ab 0 + 2896#64) .full stW0 ∗
               ptsTo (e.ab 0 + 2904#64) .full (leBytes128 stQ1) ∗
               ptsToU64 (e.ab 0 + 2920#64) .full stW3 ∗
               ptsToUninit (e.ab 0 + 480#64) 224 ∗
               OptChainPBOwn m.Block (e.ab 0 + 400#64) .full (w.ch?.map Chain.intoPb) ∗
               OptVersionNegotiationPBOwn m.Block (e.ab 0 + 352#64) .full w.vn? ∗
               ptsTo (e.ab 0 + 928#64) .full mh15 ∗
               ptsTo (e.ab 0 + 943#64) .full (leBytes128 mq24) ∗
               ptsToUninit (e.ab 0 + 959#64) 1 ∗
               ptsToUninit (e.ab 0 + 960#64) 944 ∗
               ptsToUninit (e.ab 0 + 1904#64) 16 ∗
               ptsToUninit (e.ab 0 + 1920#64) 8 ∗
               ptsToUninit (e.ab 0 + 1928#64) 8 ∗
               ptsToUninit (e.ab 0 + 4760#64) 88 ∗ e.abortPre)
            · dsimp only [mkV4StatesRecvOkSpec]
              refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
                ⟨hp1936_960.1, hp1936_960.2.1, hp1936_960.2.2,
                 hp3832_928.1, hp3832_928.2.1, hp3832_928.2.2,
                 hp880_48.1, hp880_48.2.1, hp880_48.2.2,
                 hnotpan, by omega, by omega⟩ Entails.rfl))
            · rintro (_ | _)
              · dsimp only [mkV4StatesRecvOkSpec, List.reverse_nil, List.nil_append]
                rw [hsr]
                rw [sepExists_sepConj_left]; refine sepExists_elim fun pa4 => ?_
                rw [sepExists_sepConj_left]; refine sepExists_elim fun sa4 => ?_
                rw [sepConj_assoc]
                refine pure_sepConj_elim_left fun ⟨hpa4, hsa4⟩ => ?_
                unfold StatesRecvResultOwn; dsimp only
                rw [show e.ab 0 + 1936#64 + 0x3a0#64 = e.ab 0 + 2864#64 by rw [BitVec.add_assoc]; rfl]
                sep_rw [statesOwn_split_head_ne_neg1 m.Block (e.ab 0 + 1936#64) rOut.state
                  (ab_off_bnd e.hab_bnd 1936 0x3a0 (by omega))]
                rw [sepExists_sepConj_left]; refine sepExists_elim fun rOut928 => ?_
                rw [sepExists_sepConj_left]; refine sepExists_elim fun HrOut => ?_
                rw [sepConj_assoc]
                refine pure_sepConj_elim_left fun ⟨hrOut928, hrOut_ne, hrOut_re⟩ => ?_
                have hrOut_split : ptsTo (e.ab 0 + 1936#64) .full rOut928 =
                    (ptsToU64 (e.ab 0 + 1936#64) .full (word64OfBytesLE rOut928 0) ∗
                     ptsTo (e.ab 0 + 1944#64) .full (leBytes128 (word128OfBytesLE rOut928 8)) ∗
                     ptsToU64 (e.ab 0 + 1960#64) .full (word64OfBytesLE rOut928 24) ∗
                     ptsTo (e.ab 0 + 1968#64) .full (rOut928.drop 32)) := by
                  have h := ptsTo_split_w128_w64_tail (e.ab 0 + 1936#64) (bs := rOut928) (n := 896)
                    (by omega) (by omega)
                  have ha1 : e.ab 0 + 1936#64 + 8#64 = e.ab 0 + 1944#64 := by rw [BitVec.add_assoc]; rfl
                  have ha2 : e.ab 0 + 1936#64 + 24#64 = e.ab 0 + 1960#64 := by rw [BitVec.add_assoc]; rfl
                  have ha3 : e.ab 0 + 1936#64 + 32#64 = e.ab 0 + 1968#64 := by rw [BitVec.add_assoc]; rfl
                  rw [h, ha1, ha2, ha3]
                set rW0 := word64OfBytesLE rOut928 0 with hrW0_def
                set rQ1 := word128OfBytesLE rOut928 8 with hrQ1_def
                set rW3 := word64OfBytesLE rOut928 24 with hrW3_def
                set rTail := rOut928.drop 32 with hrTail_def
                have hrTail : rTail.length = 896 := by simp [hrTail_def, hrOut928]
                rw [hrOut_split]
                clear_value rW0 rQ1 rW3 rTail
                clear hrW0_def hrQ1_def hrW3_def hrTail_def hrOut_split
                prog_steps_block
                rw [ite_bool_false hrOut_ne]
                exact Entails.trans (by sep_perm)
                  (PanicReaches.frame_r
                    (HrOut ∗ ptsToUninit (e.ab 0 + 3832#64) 928 ∗
                     MessageOwn (e.ab 0 + 880#64) .full sckaMsg ∗
                     ptsTo (e.ab 0 + 4864#64) .full (leBytes64 stW3) ∗
                     ptsTo (e.ab 0 + 4848#64) .full (leBytes128 stQ1) ∗
                     ptsTo (e.ab 0 + 2928#64) .full stTail ∗
                     ptsToU64 (e.ab 0 + 2920#64) .full stW3 ∗
                     ptsToUninit (e.ab 0 + 480#64) 224 ∗
                     ptsTo (e.ab 0 + 928#64) .full mh15 ∗
                     ptsTo (e.ab 0 + 943#64) .full (leBytes128 mq24) ∗
                     ptsToUninit (e.ab 0 + 959#64) 1 ∗
                     ptsToUninit (e.ab 0 + 1928#64) 8)
                    (panic_v1_chain_reaches e w mp rOut.key ch1 idx64 vnW0 rW0 stW0 rW3 rQ1 stQ1 rTail
                      pa4 sa4 hep_nz hidx_eq hrTail hcf (by cases hk : rOut.key <;> simp_all) hok1 hsmall1 hpan
                      (by cases hk : rOut.key <;> simp only [hk, Option.elim] at * <;> omega)
                      (by cases hk : rOut.key <;> simp only [hk, Option.elim] at * <;> omega)))
              · dsimp only [mkV4StatesRecvOkSpec]; exact pure_sepConj_elim_left False.elim
        · dsimp only [mkV4MemcpySpec]; exact pure_sepConj_elim_left False.elim
    · dsimp only [mkV4StatesFromPbSpec]; exact pure_sepConj_elim_left False.elim

end

section
set_option maxHeartbeats 400000

private theorem panic_v1_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : PanicEnv F K m d) (w : TopWitness F) (mp : MsgPreamble)
    (idx64 remPtr vnW0 : BitVec 64) (S1936 S2896 : SepProp) (pa1 sa1 : Nat)
    (hS1936 : S1936 ⊢ |==> ptsToUninit (e.ab 0 + 1936#64) 352)
    (hS2896 : S2896 ⊢ |==> ptsToUninit (e.ab 0 + 2896#64) 24)
    (hw : TopStateTightW F K e.stateBs w)
    (hmp : msgPreamble e.msgBs = .ok mp) (hep_nz : mp.epoch ≠ 0#64)
    (hlt32 : idx64.toNat < 2 ^ 32) (hidx_eq : mp.index = idx64.setWidth 32)
    (hrem_nz : mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64)
    (hrem_lt : mp.remaining.length < 2 ^ 61)
    (hdec_top : decodeState (spqrDeps F K) e.stateBs = .ok (topPb w.st w.vn? w.ch?))
    (hver : mp.version = 1#8)
    (hcase : TopRecvPanicCase F K w mp)
    (hpa1 : spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
      e.statesPanicPhys d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys
      e.rkPanicPhys e.stateBs e.msgBs - d.decodePhys e.stateBs ≤ pa1)
    (hsa1 : spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
      e.statesPanicSlots d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots
      e.rkPanicSlots e.stateBs e.msgBs - d.decodeSlots e.stateBs ≤ sa1) :
    PanicReaches e 34
      [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64), .int .w64 idx64, .int .w64 mp.epoch,
       .int .w64 (BitVec.ofNat 64 mp.remaining.length), .int .w64 remPtr, .int .w64 vnW0,
       .int .w64 (e.ab 0 + 1936#64)]
      (OptVersionNegotiationPBOwn m.Block (e.ab 0) .full w.vn? ∗
       OptChainPBOwn m.Block (e.ab 0 + 48#64) .full (w.ch?.map Chain.intoPb) ∗
       V1StatePBOwn m.Block (e.ab 0 + 128#64) .full w.st.into_pb ∗
       ptsTo remPtr e.dqMsg mp.remaining ∗
       ptsToUninit (e.ab 0 + 352#64) 448 ∗
       ptsToUninit (e.ab 0 + 808#64) 1128 ∗
       S1936 ∗
       ptsToUninit (e.ab 0 + 2288#64) 608 ∗
       S2896 ∗
       ptsToUninit (e.ab 0 + 2920#64) 1976 ∗
       m.Heap pa1 sa1 ∗ e.abortPre) := by
  have hb0_48 : (e.ab 0).toNat + 0x30 ≤ 2 ^ 64 := by have := e.hab_bnd; omega
  have hb48_80 : (e.ab 0 + 48#64).toNat + 0x50 ≤ 2 ^ 64 := ab_off_bnd e.hab_bnd 48 0x50 (by omega)
  have hb128_224 : (e.ab 0 + 128#64).toNat + 0xe0 ≤ 2 ^ 64 := ab_off_bnd e.hab_bnd 128 0xe0 (by omega)
  sep_rw [optVn_split_48 m.Block (e.ab 0) w.vn? hb0_48]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs48 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun Hvn => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs48, _, _, _, hvn_re⟩ => ?_
  sep_rw [relocatable_optChainPBOwn m.Block (w.ch?.map Chain.intoPb) (e.ab 0 + 48#64) hb48_80]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs80 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun Hch => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs80, hch_re⟩ => ?_
  sep_rw [relocatable_v1StatePBOwn m.Block w.st.into_pb (e.ab 0 + 128#64) hb128_224]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs224 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun Hv1 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs224, hv1_re⟩ => ?_
  set pq352 := bs48 ++ bs80 ++ bs224 with hpq352_def
  have hpq352 : pq352.length = 352 := by simp [hpq352_def, hbs48, hbs80, hbs224]
  have hpq352_pts : ∀ p : BitVec 64,
      ptsTo p .full pq352 =
        (ptsTo p .full bs48 ∗ ptsTo (p + 48#64) .full bs80 ∗ ptsTo (p + 128#64) .full bs224) := by
    intro p
    rw [hpq352_def, List.append_assoc, ptsTo_append (by simp [hbs48, hbs80, hbs224]), hbs48,
      ptsTo_append (by simp [hbs80, hbs224]), hbs80,
      show p + 48#64 + 80#64 = p + 128#64 by rw [BitVec.add_assoc]; rfl]
  have hmerge352 : (ptsTo (e.ab 0) .full bs48 ∗ ptsTo (e.ab 0 + 48#64) .full bs80 ∗
      ptsTo (e.ab 0 + 128#64) .full bs224) ⊢ ptsTo (e.ab 0) .full pq352 := by
    rw [hpq352_pts (e.ab 0)]; exact Entails.rfl
  sep_rw [hmerge352]
  have h352_s : ptsToUninit (e.ab 0 + 352#64) 448 =
      (ptsToUninit (e.ab 0 + 352#64) pq352.length ∗ ptsToUninit (e.ab 0 + 704#64) 96) := by
    rw [hpq352]
    have h := ptsToUninit_split2 (e.ab 0 + 352#64) 352 96 (by omega)
    rw [show e.ab 0 + 352#64 + 352#64 = e.ab 0 + 704#64 by rw [BitVec.add_assoc]; rfl] at h
    exact h
  rw [h352_s]
  clear_value pq352
  clear hpq352_def hmerge352 h352_s
  prog_steps_block
  prog_ext_call (e.call_memcpy .full pq352) with
    (Hv1 ∗ Hch ∗ Hvn ∗
     ptsTo remPtr e.dqMsg mp.remaining ∗
     ptsToUninit (e.ab 0 + 704#64) 96 ∗
     ptsToUninit (e.ab 0 + 808#64) 1128 ∗
     S1936 ∗ ptsToUninit (e.ab 0 + 2288#64) 608 ∗
     S2896 ∗ ptsToUninit (e.ab 0 + 2920#64) 1976 ∗
     m.Heap pa1 sa1 ∗ e.abortPre)
  · dsimp only [mkV4MemcpySpec]
    refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by rw [hpq352], by omega,
        by rw [hpq352]; exact ab_off_bnd e.hab_bnd 352 352 (by omega),
        by rw [hpq352]; have := e.hab_bnd; omega⟩ Entails.rfl))
  · rintro (_ | ⟨_r0, _ | _⟩)
    · dsimp only [mkV4MemcpySpec]; exact pure_sepConj_elim_left False.elim
    · dsimp only [mkV4MemcpySpec, List.reverse_singleton, List.singleton_append]
      rw [hpq352_pts (e.ab 0 + 352#64),
        show e.ab 0 + 352#64 + 48#64 = e.ab 0 + 400#64 by rw [BitVec.add_assoc]; rfl,
        show e.ab 0 + 352#64 + 128#64 = e.ab 0 + 480#64 by rw [BitVec.add_assoc]; rfl]
      have hvn352 : (ptsTo (e.ab 0 + 352#64) .full bs48 ∗ Hvn) ⊢
          OptVersionNegotiationPBOwn m.Block (e.ab 0 + 352#64) .full w.vn? :=
        hvn_re (e.ab 0 + 352#64) (ab_off_bnd e.hab_bnd 352 0x30 (by omega))
      have hch400 : (ptsTo (e.ab 0 + 400#64) .full bs80 ∗ Hch) ⊢
          OptChainPBOwn m.Block (e.ab 0 + 400#64) .full (w.ch?.map Chain.intoPb) :=
        hch_re (e.ab 0 + 400#64) (ab_off_bnd e.hab_bnd 400 0x50 (by omega))
      have hv1_480 : (ptsTo (e.ab 0 + 480#64) .full bs224 ∗ Hv1) ⊢
          V1StatePBOwn m.Block (e.ab 0 + 480#64) .full w.st.into_pb :=
        hv1_re (e.ab 0 + 480#64) (ab_off_bnd e.hab_bnd 480 0xe0 (by omega))
      sep_rw [hvn352]
      sep_rw [hch400]
      sep_rw [hv1_480]
      sep_rw [v1StatePBOwn_peek_head m.Block (e.ab 0 + 480#64) w.st.into_pb
        (ab_off_bnd e.hab_bnd 480 0xe0 (by omega))]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun v1W0 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun Rv1 => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hv1_ne3, hv1_re_peek⟩ => ?_
      prog_steps_block
      have hv1_bne3 : (v1W0 + 3#64 != 0#64) = true := by
        rw [bne_iff_ne]; intro heq; exact (beq_eq_false_iff_ne.mp hv1_ne3) heq
      rw [ite_bool_true hv1_bne3]
      sep_rw [hv1_re_peek]
      prog_steps_block
      have h2920_s : ptsToUninit (e.ab 0 + 2920#64) 1976 =
          (ptsToUninit (e.ab 0 + 2920#64) 904 ∗ ptsToUninit (e.ab 0 + 3824#64) 8 ∗
           ptsToUninit (e.ab 0 + 3832#64) 928 ∗ ptsToUninit (e.ab 0 + 4760#64) 88 ∗
           ptsToUninit (e.ab 0 + 4848#64) 24 ∗ ptsToUninit (e.ab 0 + 4872#64) 24) := by
        have h1 := ptsToUninit_split2 (e.ab 0 + 2920#64) 904 1072 (by omega)
        have h2 := ptsToUninit_split2 (e.ab 0 + 3824#64) 8 1064 (by omega)
        have h3 := ptsToUninit_split2 (e.ab 0 + 3832#64) 928 136 (by omega)
        have h4 := ptsToUninit_split2 (e.ab 0 + 4760#64) 88 48 (by omega)
        have h5 := ptsToUninit_split2 (e.ab 0 + 4848#64) 24 24 (by omega)
        have ha : ∀ a b : Nat, e.ab 0 + BitVec.ofNat 64 a + BitVec.ofNat 64 b = e.ab 0 + BitVec.ofNat 64 (a + b) := by
          intro a b; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        simp only [ha, Nat.reduceAdd] at h1 h2 h3 h4 h5
        exact h1.trans (by rw [h2, h3, h4, h5])
      rw [h2920_s]
      have hreclaim : (S1936 ∗ ptsToUninit (e.ab 0 + 2288#64) 608 ∗
          S2896 ∗ ptsToUninit (e.ab 0 + 2920#64) 904) ⊢
          |==> (ptsToUninit (e.ab 0 + 1936#64) 48 ∗ ptsToUninit (e.ab 0 + 1984#64) 912 ∗
                ptsToUninit (e.ab 0 + 2896#64) 928) := by
        have h1 : (S1936 ∗ ptsToUninit (e.ab 0 + 2288#64) 608) ⊢
            |==> (ptsToUninit (e.ab 0 + 1936#64) 352 ∗ ptsToUninit (e.ab 0 + 2288#64) 608) :=
          ProofLib.Core.V5.bupd_sep_pair hS1936 (AtomSep.bupd_intro _)
        have h2 : (S2896 ∗ ptsToUninit (e.ab 0 + 2920#64) 904) ⊢
            |==> (ptsToUninit (e.ab 0 + 2896#64) 24 ∗ ptsToUninit (e.ab 0 + 2920#64) 904) :=
          ProofLib.Core.V5.bupd_sep_pair hS2896 (AtomSep.bupd_intro _)
        have hp : ((S1936 ∗ ptsToUninit (e.ab 0 + 2288#64) 608) ∗
            (S2896 ∗ ptsToUninit (e.ab 0 + 2920#64) 904)) ⊢
            |==> ((ptsToUninit (e.ab 0 + 1936#64) 352 ∗ ptsToUninit (e.ab 0 + 2288#64) 608) ∗
                  (ptsToUninit (e.ab 0 + 2896#64) 24 ∗ ptsToUninit (e.ab 0 + 2920#64) 904)) :=
          ProofLib.Core.V5.bupd_sep_pair h1 h2
        refine Entails.trans (by sep_perm) (Entails.trans hp (AtomSep.bupd_mono (Entails.of_eq ?_)))
        have m1 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 352 608 (by omega)).symm
        have s1 := ptsToUninit_split2 (e.ab 0 + 1936#64) 48 912 (by omega)
        have m2 := (ptsToUninit_split2 (e.ab 0 + 2896#64) 24 904 (by omega)).symm
        rw [show e.ab 0 + 1936#64 + 352#64 = e.ab 0 + 2288#64 by rw [BitVec.add_assoc]; rfl] at m1
        rw [show e.ab 0 + 1936#64 + 48#64 = e.ab 0 + 1984#64 by rw [BitVec.add_assoc]; rfl] at s1
        rw [show e.ab 0 + 2896#64 + 24#64 = e.ab 0 + 2920#64 by rw [BitVec.add_assoc]; rfl] at m2
        rw [m1, s1, m2, sepConj_assoc]
      refine wpOps_bupd_left
        (Q := (ptsToUninit (e.ab 0 + 1936#64) 48 ∗ ptsToUninit (e.ab 0 + 1984#64) 912 ∗
               ptsToUninit (e.ab 0 + 2896#64) 928) ∗
          (V1StatePBOwn m.Block (e.ab 0 + 480#64) .full w.st.into_pb ∗
           OptChainPBOwn m.Block (e.ab 0 + 400#64) .full (w.ch?.map Chain.intoPb) ∗
           OptVersionNegotiationPBOwn m.Block (e.ab 0 + 352#64) .full w.vn? ∗
           ptsTo (e.ab 0) .full pq352 ∗
           ptsTo remPtr e.dqMsg mp.remaining ∗
           ptsToUninit (e.ab 0 + 704#64) 96 ∗
           ptsToUninit (e.ab 0 + 808#64) 1128 ∗
           ptsToUninit (e.ab 0 + 3824#64) 8 ∗
           ptsToUninit (e.ab 0 + 3832#64) 928 ∗
           ptsToUninit (e.ab 0 + 4760#64) 88 ∗
           ptsToUninit (e.ab 0 + 4848#64) 24 ∗
           ptsToUninit (e.ab 0 + 4872#64) 24 ∗
           m.Heap pa1 sa1 ∗ e.abortPre))
        (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hreclaim) (AtomSep.bupd_frame_r _ _))) ?_
      have hv1_data : ∃ (sckaMsg : Message spqrPolyApi),
          Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg ∧
          States.from_pb spqrPolyApi (spqrAuthApi F) w.st.into_pb = .ok w.st ∧
          d.msgDeserPhys mp.epoch mp.remaining ≤ pa1 ∧
          d.msgDeserSlots mp.epoch mp.remaining ≤ sa1 := by
        cases hcase with
        | greater hgt _ _ _ => rw [hver] at hgt; exact absurd hgt (by decide)
        | v1States sckaMsg _ hdes hfpb hpan =>
          have hcp := spqrRecvPanicBranchCost_v1States
            (decodeCost := d.decodePhys) (msgDeserCost := d.msgDeserPhys)
            (statesFromPbCost := d.statesFromPbPhys) (statesRecvOkCost := d.statesRecvPhys)
            (statesRecvPanicCost := e.statesPanicPhys) (chainFromPbCost := d.chainFromPbPhys)
            (chainNewCost := d.chainNewPhys) (chainFromCost := d.chainFromPhys)
            (chainAddEpochCost := d.chainAddEpochPhys) (rkPanicCost := e.rkPanicPhys)
            hmp hdec_top hver hdes hfpb hpan
          have hcs := spqrRecvPanicBranchCost_v1States
            (decodeCost := d.decodeSlots) (msgDeserCost := d.msgDeserSlots)
            (statesFromPbCost := d.statesFromPbSlots) (statesRecvOkCost := d.statesRecvSlots)
            (statesRecvPanicCost := e.statesPanicSlots) (chainFromPbCost := d.chainFromPbSlots)
            (chainNewCost := d.chainNewSlots) (chainFromCost := d.chainFromSlots)
            (chainAddEpochCost := d.chainAddEpochSlots) (rkPanicCost := e.rkPanicSlots)
            hmp hdec_top hver hdes hfpb hpan
          rw [hcp] at hpa1; rw [hcs] at hsa1
          exact ⟨sckaMsg, hdes, hfpb, by omega, by omega⟩
        | v1Chain sckaMsg rOut ch1 secret1 _ hdes hfpb hsr _ hcf hadd _ _ _ =>
          have hcp := spqrRecvPanicBranchCost_v1Chain
            (decodeCost := d.decodePhys) (msgDeserCost := d.msgDeserPhys)
            (statesFromPbCost := d.statesFromPbPhys) (statesRecvOkCost := d.statesRecvPhys)
            (statesRecvPanicCost := e.statesPanicPhys) (chainFromPbCost := d.chainFromPbPhys)
            (chainNewCost := d.chainNewPhys) (chainFromCost := d.chainFromPhys)
            (chainAddEpochCost := d.chainAddEpochPhys) (rkPanicCost := e.rkPanicPhys)
            hmp hdec_top hver hdes hfpb hsr hcf hadd
          have hcs := spqrRecvPanicBranchCost_v1Chain
            (decodeCost := d.decodeSlots) (msgDeserCost := d.msgDeserSlots)
            (statesFromPbCost := d.statesFromPbSlots) (statesRecvOkCost := d.statesRecvSlots)
            (statesRecvPanicCost := e.statesPanicSlots) (chainFromPbCost := d.chainFromPbSlots)
            (chainNewCost := d.chainNewSlots) (chainFromCost := d.chainFromSlots)
            (chainAddEpochCost := d.chainAddEpochSlots) (rkPanicCost := e.rkPanicSlots)
            hmp hdec_top hver hdes hfpb hsr hcf hadd
          rw [hcp] at hpa1; rw [hcs] at hsa1
          exact ⟨sckaMsg, hdes, hfpb, by omega, by omega⟩
      obtain ⟨sckaMsg, hdes, hfpb, hpa_md, hsa_md⟩ := hv1_data
      have hp1936_48 := ab_off_props e.hab_al16 e.hab_bnd 1936 0x30 (by omega) (by omega) (by omega) (by omega)
      prog_ext_call (e.call_msgDeser e.dqMsg mp.epoch mp.remaining pa1 sa1) with
        (ptsToUninit (e.ab 0 + 1984#64) 912 ∗
         ptsToUninit (e.ab 0 + 2896#64) 928 ∗
         V1StatePBOwn m.Block (e.ab 0 + 480#64) .full w.st.into_pb ∗
         OptChainPBOwn m.Block (e.ab 0 + 400#64) .full (w.ch?.map Chain.intoPb) ∗
         OptVersionNegotiationPBOwn m.Block (e.ab 0 + 352#64) .full w.vn? ∗
         ptsTo (e.ab 0) .full pq352 ∗
         ptsToUninit (e.ab 0 + 704#64) 96 ∗
         ptsToUninit (e.ab 0 + 808#64) 1128 ∗
         ptsToUninit (e.ab 0 + 3824#64) 8 ∗
         ptsToUninit (e.ab 0 + 3832#64) 928 ∗
         ptsToUninit (e.ab 0 + 4760#64) 88 ∗
         ptsToUninit (e.ab 0 + 4848#64) 24 ∗
         ptsToUninit (e.ab 0 + 4872#64) 24 ∗
         e.abortPre)
      · dsimp only [mkV4MsgDeserSpec]
        refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by simp, by simp, hp1936_48.1, hp1936_48.2.1, hp1936_48.2.2, by omega, hrem_nz,
            hpa_md, hsa_md⟩ Entails.rfl))
      · rintro (_ | ⟨_r0, _ | ⟨_r1, _ | _⟩⟩)
        · dsimp only [mkV4MsgDeserSpec]; exact pure_sepConj_elim_left False.elim
        · dsimp only [mkV4MsgDeserSpec]; exact pure_sepConj_elim_left False.elim
        · dsimp only [mkV4MsgDeserSpec, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          rw [hdes]
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa2 => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa2 => ?_
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hpa2, hsa2⟩ => ?_
          unfold MessageDeserializeOutOwnCt1AckByte; dsimp only
          sep_rw [messageOwnCt1AckByte_split_48 (e.ab 0 + 1936#64) sckaMsg hp1936_48.2.2]
          rw [sepExists_sepConj_left]; refine sepExists_elim fun msg48 => ?_
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hmsg48, hmsg_b8_ne, hmsg_re⟩ => ?_
          obtain ⟨mw0, mb8, mb24, mq9, mq24, mw40, mh15, mt15, hmb8_eq, hmh15, hmt15,
            hmq9, hmq24, hmsg48_eq⟩ := msg48_split_b63 msg48 hmsg48
          have hmsg_pts : ptsTo (e.ab 0 + 1936#64) .full msg48 =
              (ptsToU64 (e.ab 0 + 1936#64) .full mw0 ∗ ptsToU8 (e.ab 0 + 1944#64) .full mb8 ∗
               ptsTo (e.ab 0 + 1945#64) .full mh15 ∗ ptsTo (e.ab 0 + 1960#64) .full (leBytes128 mq24) ∗
               ptsToU64 (e.ab 0 + 1976#64) .full mw40) := by
            rw [hmsg48_eq]
            dsimp only [ptsToU64, ptsToU8]
            simp only [List.append_assoc]
            rw [ptsTo_append (by simp [leBytes64, hmh15, leBytes128]),
              show (leBytes64 mw0).length = 8 by simp [leBytes64],
              ptsTo_append (by simp [hmh15, leBytes128, leBytes64]),
              show ([mb8] : List (BitVec 8)).length = 1 by rfl,
              ptsTo_append (by simp [hmh15, leBytes128, leBytes64]), hmh15,
              ptsTo_append (by simp [leBytes128, leBytes64]),
              show (leBytes128 mq24).length = 16 by simp [leBytes128],
              show e.ab 0 + 1936#64 + 8#64 = e.ab 0 + 1944#64 by rw [BitVec.add_assoc]; rfl,
              show e.ab 0 + 1944#64 + 1#64 = e.ab 0 + 1945#64 by rw [BitVec.add_assoc]; rfl,
              show e.ab 0 + 1945#64 + 15#64 = e.ab 0 + 1960#64 by rw [BitVec.add_assoc]; rfl,
              show e.ab 0 + 1960#64 + 16#64 = e.ab 0 + 1976#64 by rw [BitVec.add_assoc]; rfl]
          rw [hmsg_pts]
          prog_steps_block
          have hmb8_ne_ff : (BitVec.zeroExtend 32 mb8 == 0xff#32) = false := by
            rw [beq_eq_false_iff_ne]; intro heq
            apply hmsg_b8_ne; rw [← hmb8_eq]
            apply BitVec.eq_of_toNat_eq
            have h := congrArg BitVec.toNat heq
            simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              show (0xff#8 : BitVec 8).toNat = 255 from rfl] at h ⊢
            have hlt := mb8.isLt; omega
          rw [ite_bool_false hmb8_ne_ff]
          have h808_s : ptsToUninit (e.ab 0 + 808#64) 1128 =
              (ptsToUninit (e.ab 0 + 808#64) 72 ∗ ptsToUninit (e.ab 0 + 880#64) 80 ∗
               ptsToUninit (e.ab 0 + 960#64) 944 ∗ ptsToUninit (e.ab 0 + 1904#64) 32) := by
            have s1 := ptsToUninit_split2 (e.ab 0 + 808#64) 72 1056 (by omega)
            have s2 := ptsToUninit_split2 (e.ab 0 + 880#64) 80 976 (by omega)
            have s3 := ptsToUninit_split2 (e.ab 0 + 960#64) 944 32 (by omega)
            have ha : ∀ a b : Nat, e.ab 0 + BitVec.ofNat 64 a + BitVec.ofNat 64 b = e.ab 0 + BitVec.ofNat 64 (a + b) := by
              intro a b; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            simp only [ha, Nat.reduceAdd] at s1 s2 s3
            exact s1.trans (by rw [s2, s3])
          rw [h808_s]
          exact Entails.trans (by sep_perm)
            (PanicReaches.frame_r
              (ptsTo remPtr e.dqMsg mp.remaining ∗ ptsTo (e.ab 0) .full pq352 ∗
               ptsToUninit (e.ab 0 + 704#64) 96 ∗ ptsToUninit (e.ab 0 + 808#64) 72 ∗
               ptsToUninit (e.ab 0 + 3824#64) 8 ∗ ptsToUninit (e.ab 0 + 4872#64) 24)
              (panic_v1_b63_reaches e w mp sckaMsg msg48 idx64 vnW0 _r1
                mw0 mb8 mb24 mq9 mq24 mw40 mh15 mt15 pa2 sa2 hw hmp hep_nz hlt32 hidx_eq hdec_top
                hver hdes hfpb hcase hmh15 hmt15 hmq9 hmq24 hmsg48_eq hmsg_re (by omega) (by omega)))
        · dsimp only [mkV4MsgDeserSpec]; exact pure_sepConj_elim_left False.elim
    · dsimp only [mkV4MemcpySpec]; exact pure_sepConj_elim_left False.elim

end

section
set_option maxHeartbeats 400000

private theorem panic_b17_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : PanicEnv F K m d) (w : TopWitness F) (mp : MsgPreamble)
    (idx64 remPtr : BitVec 64) (pa sa : Nat)
    (hst_al : e.stateVecPtr.toNat % 8 = 0) (hst_bnd : e.stateVecPtr.toNat + 24 ≤ 2 ^ 64)
    (hw : TopStateTightW F K e.stateBs w) (hst_len : e.stateBs.length ≤ 286196)
    (hmp : msgPreamble e.msgBs = .ok mp) (hep_nz : mp.epoch ≠ 0#64)
    (hlt32 : idx64.toNat < 2 ^ 32) (hidx_eq : mp.index = idx64.setWidth 32)
    (hrem_nz : mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64)
    (hrem_lt : mp.remaining.length < 2 ^ 61)
    (hdec_top : decodeState (spqrDeps F K) e.stateBs = .ok (topPb w.st w.vn? w.ch?))
    (hcase : TopRecvPanicCase F K w mp)
    (hphys : spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
      e.statesPanicPhys d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys
      e.rkPanicPhys e.stateBs e.msgBs ≤ pa)
    (hslots : spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
      e.statesPanicSlots d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots
      e.rkPanicSlots e.stateBs e.msgBs ≤ sa) :
    PanicReaches e 17
      [.int .w64 e.stateVecPtr, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
       .int .w64 idx64, .int .w64 mp.epoch, .int .w64 (BitVec.ofNat 64 mp.remaining.length),
       .int .w64 remPtr, .int .w64 (BitVec.zeroExtend 64 mp.version)]
      (ptsTo remPtr e.dqMsg mp.remaining ∗
       ptsToUninit (e.ab 0) 800 ∗
       ptsTo (e.ab 0 + 800#64) .full (leBytes64 0#64) ∗
       ptsToUninit (e.ab 0 + BitVec.ofNat 64 (800 + 8)) (4896 - (800 + 8)) ∗
       ptsToUninit e.sretPtr 0x30 ∗
       SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
       m.Heap pa sa ∗ e.abortPre) := by
  have hdec_pa : d.decodePhys e.stateBs ≤ pa := by
    cases hcase with
    | greater hgt hvn hcf hpan =>
      cases hch : w.ch? with
      | some ch0 =>
        have hcost := spqrRecvPanicBranchCost_greater_some
          (decodeCost := d.decodePhys) (msgDeserCost := d.msgDeserPhys)
          (statesFromPbCost := d.statesFromPbPhys) (statesRecvOkCost := d.statesRecvPhys)
          (statesRecvPanicCost := e.statesPanicPhys) (chainFromPbCost := d.chainFromPbPhys)
          (chainNewCost := d.chainNewPhys) (chainFromCost := d.chainFromPhys)
          (chainAddEpochCost := d.chainAddEpochPhys) (rkPanicCost := e.rkPanicPhys)
          hmp (hch ▸ hdec_top) hgt (by simpa [hch] using hcf)
        rw [hcost] at hphys; omega
      | none =>
        have hcost := spqrRecvPanicBranchCost_greater_none
          (decodeCost := d.decodePhys) (msgDeserCost := d.msgDeserPhys)
          (statesFromPbCost := d.statesFromPbPhys) (statesRecvOkCost := d.statesRecvPhys)
          (statesRecvPanicCost := e.statesPanicPhys) (chainFromPbCost := d.chainFromPbPhys)
          (chainNewCost := d.chainNewPhys) (chainFromCost := d.chainFromPhys)
          (chainAddEpochCost := d.chainAddEpochPhys) (rkPanicCost := e.rkPanicPhys)
          hmp (hch ▸ hvn ▸ hdec_top) hgt (by simpa [hch, hvn] using hcf)
        rw [hcost] at hphys; omega
    | v1States sckaMsg hver hdes hfpb hpan =>
      have hcost := spqrRecvPanicBranchCost_v1States
        (decodeCost := d.decodePhys) (msgDeserCost := d.msgDeserPhys)
        (statesFromPbCost := d.statesFromPbPhys) (statesRecvOkCost := d.statesRecvPhys)
        (statesRecvPanicCost := e.statesPanicPhys) (chainFromPbCost := d.chainFromPbPhys)
        (chainNewCost := d.chainNewPhys) (chainFromCost := d.chainFromPhys)
        (chainAddEpochCost := d.chainAddEpochPhys) (rkPanicCost := e.rkPanicPhys)
        hmp hdec_top hver hdes hfpb hpan
      rw [hcost] at hphys; omega
    | v1Chain sckaMsg rOut ch1 secret1 hver hdes hfpb hsr _ hcf hadd _ _ _ =>
      have hcost := spqrRecvPanicBranchCost_v1Chain
        (decodeCost := d.decodePhys) (msgDeserCost := d.msgDeserPhys)
        (statesFromPbCost := d.statesFromPbPhys) (statesRecvOkCost := d.statesRecvPhys)
        (statesRecvPanicCost := e.statesPanicPhys) (chainFromPbCost := d.chainFromPbPhys)
        (chainNewCost := d.chainNewPhys) (chainFromCost := d.chainFromPhys)
        (chainAddEpochCost := d.chainAddEpochPhys) (rkPanicCost := e.rkPanicPhys)
        hmp hdec_top hver hdes hfpb hsr hcf hadd
      rw [hcost] at hphys; omega
  have hdec_sa : d.decodeSlots e.stateBs ≤ sa := by
    cases hcase with
    | greater hgt hvn hcf hpan =>
      cases hch : w.ch? with
      | some ch0 =>
        have hcost := spqrRecvPanicBranchCost_greater_some
          (decodeCost := d.decodeSlots) (msgDeserCost := d.msgDeserSlots)
          (statesFromPbCost := d.statesFromPbSlots) (statesRecvOkCost := d.statesRecvSlots)
          (statesRecvPanicCost := e.statesPanicSlots) (chainFromPbCost := d.chainFromPbSlots)
          (chainNewCost := d.chainNewSlots) (chainFromCost := d.chainFromSlots)
          (chainAddEpochCost := d.chainAddEpochSlots) (rkPanicCost := e.rkPanicSlots)
          hmp (hch ▸ hdec_top) hgt (by simpa [hch] using hcf)
        rw [hcost] at hslots; omega
      | none =>
        have hcost := spqrRecvPanicBranchCost_greater_none
          (decodeCost := d.decodeSlots) (msgDeserCost := d.msgDeserSlots)
          (statesFromPbCost := d.statesFromPbSlots) (statesRecvOkCost := d.statesRecvSlots)
          (statesRecvPanicCost := e.statesPanicSlots) (chainFromPbCost := d.chainFromPbSlots)
          (chainNewCost := d.chainNewSlots) (chainFromCost := d.chainFromSlots)
          (chainAddEpochCost := d.chainAddEpochSlots) (rkPanicCost := e.rkPanicSlots)
          hmp (hch ▸ hvn ▸ hdec_top) hgt (by simpa [hch, hvn] using hcf)
        rw [hcost] at hslots; omega
    | v1States sckaMsg hver hdes hfpb hpan =>
      have hcost := spqrRecvPanicBranchCost_v1States
        (decodeCost := d.decodeSlots) (msgDeserCost := d.msgDeserSlots)
        (statesFromPbCost := d.statesFromPbSlots) (statesRecvOkCost := d.statesRecvSlots)
        (statesRecvPanicCost := e.statesPanicSlots) (chainFromPbCost := d.chainFromPbSlots)
        (chainNewCost := d.chainNewSlots) (chainFromCost := d.chainFromSlots)
        (chainAddEpochCost := d.chainAddEpochSlots) (rkPanicCost := e.rkPanicSlots)
        hmp hdec_top hver hdes hfpb hpan
      rw [hcost] at hslots; omega
    | v1Chain sckaMsg rOut ch1 secret1 hver hdes hfpb hsr _ hcf hadd _ _ _ =>
      have hcost := spqrRecvPanicBranchCost_v1Chain
        (decodeCost := d.decodeSlots) (msgDeserCost := d.msgDeserSlots)
        (statesFromPbCost := d.statesFromPbSlots) (statesRecvOkCost := d.statesRecvSlots)
        (statesRecvPanicCost := e.statesPanicSlots) (chainFromPbCost := d.chainFromPbSlots)
        (chainNewCost := d.chainNewSlots) (chainFromCost := d.chainFromSlots)
        (chainAddEpochCost := d.chainAddEpochSlots) (rkPanicCost := e.rkPanicSlots)
        hmp hdec_top hver hdes hfpb hsr hcf hadd
      rw [hcost] at hslots; omega
  have hp1936 := ab_off_props e.hab_al16 e.hab_bnd 1936 0x160 (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub]
  rw [ptsToUninit_split_b17_lo (e.ab 0), ptsToUninit_split_b17_hi (e.ab 0)]
  dsimp only [PanicReaches]
  prog_steps_block
  prog_ext_call! (e.call_decode e.dqSt e.stateBs pa sa) => _
  rw [decodeState_ok_spqrDecodeState hdec_top]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun pa1 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun sa1 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hpa1, hsa1⟩ => ?_
  unfold PqRatchetStateResultOwn PqRatchetStatePBOwn OptPqRatchetInnerPBOwn
  dsimp only
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  have hb1936_48 : (e.ab 0 + 1936#64).toNat + 0x30 ≤ 2 ^ 64 := ab_off_bnd e.hab_bnd 1936 0x30 (by omega)
  have hb1984_80 : (e.ab 0 + 1984#64).toNat + 0x50 ≤ 2 ^ 64 := ab_off_bnd e.hab_bnd 1984 0x50 (by omega)
  have hb2064_224 : (e.ab 0 + 2064#64).toNat + 0xe0 ≤ 2 ^ 64 := ab_off_bnd e.hab_bnd 2064 0xe0 (by omega)
  have ha1984 : e.ab 0 + 1936#64 + 0x30#64 = e.ab 0 + 1984#64 := by rw [BitVec.add_assoc]; rfl
  have ha2064 : e.ab 0 + 1936#64 + 0x80#64 = e.ab 0 + 2064#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1984, ha2064]
  sep_rw [optVn_split_48 m.Block (e.ab 0 + 1936#64) w.vn? hb1936_48]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs48 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun Hvn => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs48, hvn_ne2, hvn_ne1, hvn_b40, hvn_re⟩ => ?_
  sep_rw [relocatable_optChainPBOwn m.Block (w.ch?.map Chain.intoPb) (e.ab 0 + 1984#64) hb1984_80]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs80 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun Hch => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs80, hch_re⟩ => ?_
  sep_rw [relocatable_v1StatePBOwn m.Block w.st.into_pb (e.ab 0 + 2064#64) hb2064_224]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs224 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun Hv1 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbs224, hv1_re⟩ => ?_
  have h48_split : ptsTo (e.ab 0 + 1936#64) .full bs48 =
      (ptsToU64 (e.ab 0 + 1936#64) .full (word64OfBytesLE bs48 0) ∗
       ptsTo (e.ab 0 + 1944#64) .full (leBytes128 (word128OfBytesLE bs48 8)) ∗
       ptsToU64 (e.ab 0 + 1960#64) .full (word64OfBytesLE bs48 24) ∗
       ptsTo (e.ab 0 + 1968#64) .full (bs48.drop 32)) := by
    have h := ptsTo_split_w128_w64_tail (e.ab 0 + 1936#64) (bs := bs48) (n := 16)
      (by omega) (by omega)
    have ha1 : e.ab 0 + 1936#64 + 8#64 = e.ab 0 + 1944#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : e.ab 0 + 1936#64 + 24#64 = e.ab 0 + 1960#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : e.ab 0 + 1936#64 + 32#64 = e.ab 0 + 1968#64 := by rw [BitVec.add_assoc]; rfl
    rw [h, ha1, ha2, ha3]
  set vnW0 := word64OfBytesLE bs48 0 with hvnW0_def
  set vnQ1 := word128OfBytesLE bs48 8 with hvnQ1_def
  set vnW3 := word64OfBytesLE bs48 24 with hvnW3_def
  set tail16 := bs48.drop 32 with htail16_def
  have htail16 : tail16.length = 16 := by simp [htail16_def, hbs48]
  have hbs48_eq : bs48 = leBytes64 vnW0 ++ leBytes128 vnQ1 ++ leBytes64 vnW3 ++ tail16 :=
    bytes48_split_w64_w128_w64 bs48 hbs48
  set tail320 := tail16 ++ bs80 ++ bs224 with htail320_def
  have htail320 : tail320.length = 320 := by simp [htail320_def, htail16, hbs80, hbs224]
  have htail320_pts : ∀ p : BitVec 64,
      ptsTo p .full tail320 =
        (ptsTo p .full tail16 ∗ ptsTo (p + 16#64) .full bs80 ∗ ptsTo (p + 96#64) .full bs224) := by
    intro p
    rw [htail320_def, List.append_assoc, ptsTo_append (by simp [htail16, hbs80, hbs224]), htail16,
      ptsTo_append (by simp [hbs80, hbs224]), hbs80, show p + 16#64 + 80#64 = p + 96#64 by rw [BitVec.add_assoc]; rfl]
  rw [h48_split]
  have hmerge320 : (ptsTo (e.ab 0 + 1968#64) .full tail16 ∗
      ptsTo (e.ab 0 + 1984#64) .full bs80 ∗ ptsTo (e.ab 0 + 2064#64) .full bs224) ⊢
      ptsTo (e.ab 0 + 1968#64) .full tail320 := by
    rw [htail320_pts (e.ab 0 + 1968#64)]
    have ha1 : e.ab 0 + 1968#64 + 16#64 = e.ab 0 + 1984#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : e.ab 0 + 1968#64 + 96#64 = e.ab 0 + 2064#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha1, ha2]; exact Entails.rfl
  sep_rw [hmerge320]
  have htail16_b8 : tail16.getD 8 0#8 = bs48.getD 40 0#8 := by
    simp [htail16_def, List.getD, List.getElem?_drop]
  clear_value vnW0 vnQ1 vnW3 tail16 tail320
  clear hvnW0_def hvnQ1_def hvnW3_def htail16_def htail320_def h48_split hmerge320
  prog_steps_block
  rw [ite_bool_true hvn_ne2]
  prog_steps_block
  rw [show ptsToUninit (e.ab 0 + 32#64) 320 = ptsToUninit (e.ab 0 + 32#64) tail320.length by rw [htail320]]
  prog_ext_call (e.call_memcpy .full tail320) with
    (ptsTo (e.ab 0 + 2912#64) .full (Val.encodeLE .w64 (.int .w64 vnW3)) ∗
     ptsTo (e.ab 0 + 2896#64) .full (Val.encodeLE .w128 (.v128 vnQ1)) ∗
     Hv1 ∗ Hch ∗
     ptsToU64 (e.ab 0 + 1936#64) .full vnW0 ∗
     ptsTo (e.ab 0 + 1944#64) .full (leBytes128 vnQ1) ∗
     ptsToU64 (e.ab 0 + 1960#64) .full vnW3 ∗ Hvn ∗
     SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
     m.Heap pa1 sa1 ∗
     ptsTo remPtr e.dqMsg mp.remaining ∗
     ptsToUninit (e.ab 0) 8 ∗
     ptsToUninit (e.ab 0 + 8#64) 16 ∗
     ptsToUninit (e.ab 0 + 24#64) 8 ∗
     ptsToUninit (e.ab 0 + 352#64) 448 ∗
     ptsTo (e.ab 0 + 800#64) .full (leBytes64 0#64) ∗
     ptsToUninit (e.ab 0 + 808#64) 1128 ∗
     ptsToUninit (e.ab 0 + 2288#64) 608 ∗
     ptsToUninit (e.ab 0 + 2920#64) 1976 ∗
     ptsToUninit e.sretPtr 48 ∗ e.abortPre)
  · dsimp only [mkV4MemcpySpec]
    refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨by rw [htail320], by omega,
        by rw [htail320]; exact ab_off_bnd e.hab_bnd 32 320 (by omega),
        by rw [htail320]; exact ab_off_bnd e.hab_bnd 1968 320 (by omega)⟩ Entails.rfl))
  · rintro (_ | ⟨_r0, _ | _⟩)
    · dsimp only [mkV4MemcpySpec]; exact pure_sepConj_elim_left False.elim
    · dsimp only [mkV4MemcpySpec, List.reverse_singleton, List.singleton_append]
      rw [htail320_pts (e.ab 0 + 32#64)]
      have ha48 : e.ab 0 + 32#64 + 16#64 = e.ab 0 + 48#64 := by rw [BitVec.add_assoc]; rfl
      have ha128 : e.ab 0 + 32#64 + 96#64 = e.ab 0 + 128#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha48, ha128]
      have hch48 : (ptsTo (e.ab 0 + 48#64) .full bs80 ∗ Hch) ⊢
          OptChainPBOwn m.Block (e.ab 0 + 48#64) .full (w.ch?.map Chain.intoPb) :=
        hch_re (e.ab 0 + 48#64) (ab_off_bnd e.hab_bnd 48 0x50 (by omega))
      have hv1_128 : (ptsTo (e.ab 0 + 128#64) .full bs224 ∗ Hv1) ⊢
          V1StatePBOwn m.Block (e.ab 0 + 128#64) .full w.st.into_pb :=
        hv1_re (e.ab 0 + 128#64) (ab_off_bnd e.hab_bnd 128 0xe0 (by omega))
      sep_rw [hch48]
      sep_rw [hv1_128]
      sep_rw [v1StatePBOwn_peek_head m.Block (e.ab 0 + 128#64) w.st.into_pb
        (ab_off_bnd e.hab_bnd 128 0xe0 (by omega))]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun v1W0 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun Rv1 => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hv1_ne3, hv1_re_peek⟩ => ?_
      prog_steps_block
      have hre_bs48 : (ptsTo (e.ab 0) .full (Val.encodeLE .w64 (.int .w64 vnW0)) ∗
          ptsTo (e.ab 0 + 8#64) .full (Val.encodeLE .w128 (.v128 vnQ1)) ∗
          ptsTo (e.ab 0 + 24#64) .full (Val.encodeLE .w64 (.int .w64 vnW3)) ∗
          ptsTo (e.ab 0 + 32#64) .full tail16) ⊢
          ptsTo (e.ab 0) .full bs48 := by
        rw [hbs48_eq]
        simp only [List.append_assoc]
        rw [ptsTo_append (by simp [leBytes64, leBytes128, htail16]),
          show (leBytes64 vnW0).length = 8 by simp [leBytes64],
          ptsTo_append (by simp [leBytes128, leBytes64, htail16]),
          show (leBytes128 vnQ1).length = 16 by simp [leBytes128],
          ptsTo_append (by simp [leBytes64, htail16]),
          show (leBytes64 vnW3).length = 8 by simp [leBytes64],
          show e.ab 0 + 8#64 + 16#64 = e.ab 0 + 24#64 by rw [BitVec.add_assoc]; rfl,
          show e.ab 0 + 24#64 + 8#64 = e.ab 0 + 32#64 by rw [BitVec.add_assoc]; rfl]
        dsimp only [Val.encodeLE, Val.as64, Val.as128]
        exact Entails.rfl
      have hv1_sel : (if (v1W0 + 3#64 == 0#64) = true then 0#32 else 1#32) = 1#32 := by
        rw [ite_bool_false hv1_ne3]
      have hS1936_v1 : (ptsToU64 (e.ab 0 + 1936#64) .full vnW0 ∗
          ptsTo (e.ab 0 + 1944#64) .full (leBytes128 vnQ1) ∗
          ptsToU64 (e.ab 0 + 1960#64) .full vnW3 ∗
          ptsTo (e.ab 0 + 1968#64) .full tail320) ⊢
          |==> ptsToUninit (e.ab 0 + 1936#64) 352 := by
        have u1 : ptsToU64 (e.ab 0 + 1936#64) .full vnW0 ⊢ |==> ptsToUninit (e.ab 0 + 1936#64) 8 :=
          ProofLib.Core.V5.ptsToU64_to_uninit _ _
        have u2 : ptsTo (e.ab 0 + 1944#64) .full (leBytes128 vnQ1) ⊢ |==> ptsToUninit (e.ab 0 + 1944#64) 16 :=
          AtomSep.IPM.ptsTo_to_uninit _ _
        have u3 : ptsToU64 (e.ab 0 + 1960#64) .full vnW3 ⊢ |==> ptsToUninit (e.ab 0 + 1960#64) 8 :=
          ProofLib.Core.V5.ptsToU64_to_uninit _ _
        have u4 : ptsTo (e.ab 0 + 1968#64) .full tail320 ⊢ |==> ptsToUninit (e.ab 0 + 1968#64) 320 := by
          have h : ptsTo (e.ab 0 + 1968#64) .full tail320 ⊢ |==> ptsToUninit (e.ab 0 + 1968#64) tail320.length :=
            AtomSep.IPM.ptsTo_to_uninit _ _
          rwa [htail320] at h
        have hp : (ptsToU64 (e.ab 0 + 1936#64) .full vnW0 ∗
            ptsTo (e.ab 0 + 1944#64) .full (leBytes128 vnQ1) ∗
            ptsToU64 (e.ab 0 + 1960#64) .full vnW3 ∗
            ptsTo (e.ab 0 + 1968#64) .full tail320) ⊢
            |==> (ptsToUninit (e.ab 0 + 1936#64) 8 ∗ ptsToUninit (e.ab 0 + 1944#64) 16 ∗
                  ptsToUninit (e.ab 0 + 1960#64) 8 ∗ ptsToUninit (e.ab 0 + 1968#64) 320) :=
          ProofLib.Core.V5.bupd_sep_pair u1 (ProofLib.Core.V5.bupd_sep_pair u2
            (ProofLib.Core.V5.bupd_sep_pair u3 u4))
        refine Entails.trans hp (AtomSep.bupd_mono (Entails.of_eq ?_))
        have m1 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 8 16 (by omega)).symm
        have m2 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 24 8 (by omega)).symm
        have m3 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 32 320 (by omega)).symm
        rw [show e.ab 0 + 1936#64 + 8#64 = e.ab 0 + 1944#64 by rw [BitVec.add_assoc]; rfl] at m1
        rw [show e.ab 0 + 1936#64 + 24#64 = e.ab 0 + 1960#64 by rw [BitVec.add_assoc]; rfl] at m2
        rw [show e.ab 0 + 1936#64 + 32#64 = e.ab 0 + 1968#64 by rw [BitVec.add_assoc]; rfl] at m3
        rw [← sepConj_assoc, ← sepConj_assoc, m1, m2, m3]
      have hS2896_v1 : (ptsTo (e.ab 0 + 2896#64) .full (leBytes128 vnQ1) ∗
          ptsTo (e.ab 0 + 2912#64) .full (leBytes64 vnW3)) ⊢
          |==> ptsToUninit (e.ab 0 + 2896#64) 24 := by
        have u1 : ptsTo (e.ab 0 + 2896#64) .full (leBytes128 vnQ1) ⊢ |==> ptsToUninit (e.ab 0 + 2896#64) 16 :=
          AtomSep.IPM.ptsTo_to_uninit _ _
        have u2 : ptsTo (e.ab 0 + 2912#64) .full (leBytes64 vnW3) ⊢ |==> ptsToUninit (e.ab 0 + 2912#64) 8 :=
          AtomSep.IPM.ptsTo_to_uninit _ _
        have hp : (ptsTo (e.ab 0 + 2896#64) .full (leBytes128 vnQ1) ∗
            ptsTo (e.ab 0 + 2912#64) .full (leBytes64 vnW3)) ⊢
            |==> (ptsToUninit (e.ab 0 + 2896#64) 16 ∗ ptsToUninit (e.ab 0 + 2912#64) 8) :=
          ProofLib.Core.V5.bupd_sep_pair u1 u2
        refine Entails.trans hp (AtomSep.bupd_mono (Entails.of_eq ?_))
        have m1 := (ptsToUninit_split2 (e.ab 0 + 2896#64) 16 8 (by omega)).symm
        rw [show e.ab 0 + 2896#64 + 16#64 = e.ab 0 + 2912#64 by rw [BitVec.add_assoc]; rfl] at m1
        exact m1
      rcases hw.htop.hvn with hvn_none | hvn_some
      · -- `w.vn? = none`: `b19 -> b29 -> b32 -> b33 -> b34`
        rw [hvn_none] at hvn_ne1
        rw [ite_bool_true (by simpa using hvn_ne1)]
        have hver1 : mp.version = 1#8 := by
          cases hcase with
          | greater _ hvn _ _ => rw [hvn_none] at hvn; cases hvn
          | v1States _ hver _ _ _ => exact hver
          | v1Chain _ _ _ _ hver _ _ _ _ _ _ _ _ _ => exact hver
        rw [hver1, hv1_sel]
        prog_steps_block
        rw [ite_bool_true (by decide)]
        prog_steps_block
        rw [ite_bool_true (by decide)]
        prog_steps_block
        rw [ite_bool_false hv1_ne3]
        sep_rw [hre_bs48]
        sep_rw [hvn_re (e.ab 0) (by have := e.hab_bnd; omega)]
        sep_rw [hv1_re_peek]
        exact Entails.trans (by sep_perm)
          (PanicReaches.frame_r
            (SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
             ptsTo (e.ab 0 + 800#64) .full (leBytes64 0#64) ∗
             ptsToUninit e.sretPtr 48)
            (panic_v1_reaches e w mp idx64 remPtr vnW0 _ _ pa1 sa1 hS1936_v1 hS2896_v1
              hw hmp hep_nz hlt32 hidx_eq hrem_nz hrem_lt hdec_top hver1 hcase (by omega) (by omega)))
      · -- `w.vn? = some (vnOf w.dir w.authKey)`: `b19 -> b20 -> b21 -> b22 -> b23/b34`
        rw [hvn_some] at hvn_ne1
        rw [ite_bool_false (by simpa using hvn_ne1)]
        have hb40_eq : tail16.getD 8 0#8 = 1#8 := by
          have h1 := hvn_b40 (vnOf w.dir w.authKey) hvn_some
          rw [htail16_b8, h1]; rfl
        rw [ptsTo_split_tail16_at8 (e.ab 0 + 32#64) tail16 htail16, hb40_eq,
          show e.ab 0 + 32#64 + 8#64 = e.ab 0 + 40#64 by rw [BitVec.add_assoc]; rfl,
          show e.ab 0 + 32#64 + 9#64 = e.ab 0 + 41#64 by rw [BitVec.add_assoc]; rfl]
        prog_steps_block
        have hge1 : ((BitVec.truncate 32 (BitVec.zeroExtend 64 mp.version)).ult 1#32) = false := by
          have hv_ge : 1 ≤ mp.version.toNat := by
            cases hcase with
            | greater hgt _ _ _ =>
              have : (1#8 : BitVec 8).toNat < mp.version.toNat := hgt; omega
            | v1States _ hver _ _ _ => rw [hver]; decide
            | v1Chain _ _ _ _ hver _ _ _ _ _ _ _ _ _ => rw [hver]; decide
          simp only [BitVec.ult, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
            show (1#32 : BitVec 32).toNat = 1 from rfl]
          have hm : mp.version.toNat < 2 ^ 8 := mp.version.isLt
          exact decide_eq_false (by omega)
        rw [ite_bool_false hge1]
        prog_steps_block
        rw [ite_bool_false hv1_ne3]
        prog_steps_block
        have htail16_re : (ptsTo (e.ab 0 + 32#64) .full (tail16.take 8) ∗
            ptsToU8 (e.ab 0 + 40#64) .full 1#8 ∗
            ptsTo (e.ab 0 + 41#64) .full (tail16.drop 9)) ⊢
            ptsTo (e.ab 0 + 32#64) .full tail16 := by
          rw [ptsTo_split_tail16_at8 (e.ab 0 + 32#64) tail16 htail16, hb40_eq,
            show e.ab 0 + 32#64 + 8#64 = e.ab 0 + 40#64 by rw [BitVec.add_assoc]; rfl,
            show e.ab 0 + 32#64 + 9#64 = e.ab 0 + 41#64 by rw [BitVec.add_assoc]; rfl]
          exact Entails.rfl
        sep_rw [htail16_re]
        sep_rw [hre_bs48]
        sep_rw [hvn_re (e.ab 0) (by have := e.hab_bnd; omega)]
        sep_rw [hv1_re_peek]
        rw [hv1_sel]
        cases hcase with
        | greater hgt hvn hcf hpan =>
          have hgt_nat : 1 < mp.version.toNat := hgt
          have hule1 : (1#32 : BitVec 32).ule (BitVec.truncate 32 (BitVec.zeroExtend 64 mp.version)) = true := by
            simp only [BitVec.ule, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
              show (1#32 : BitVec 32).toNat = 1 from rfl]
            have hm : mp.version.toNat < 2 ^ 8 := mp.version.isLt
            exact decide_eq_true (by omega)
          have hule2 : (BitVec.truncate 32 (BitVec.zeroExtend 64 mp.version)).ule 1#32 = false := by
            simp only [BitVec.ule, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
              show (1#32 : BitVec 32).toNat = 1 from rfl]
            have hm : mp.version.toNat < 2 ^ 8 := mp.version.isLt
            exact decide_eq_false (by omega)
          rw [hule1, hule2]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [ite_bool_false (by decide : ((1#32 : BitVec 32) &&& 0xff#32 == 0#32) = false)]
          prog_steps_block
          rw [ite_bool_false (by decide : ((1#32 : BitVec 32) &&& 0xff#32 != 1#32) = false)]
          have h352_s : ptsToUninit (e.ab 0 + 352#64) 448 =
              (ptsToUninit (e.ab 0 + 352#64) 352 ∗ ptsToUninit (e.ab 0 + 704#64) 88 ∗
               ptsToUninit (e.ab 0 + 792#64) 8) := by
            have h1 := ptsToUninit_split2 (e.ab 0 + 352#64) 352 96 (by omega)
            have h2 := ptsToUninit_split2 (e.ab 0 + 704#64) 88 8 (by omega)
            rw [show e.ab 0 + 352#64 + 352#64 = e.ab 0 + 704#64 by rw [BitVec.add_assoc]; rfl] at h1
            rw [show e.ab 0 + 704#64 + 88#64 = e.ab 0 + 792#64 by rw [BitVec.add_assoc]; rfl] at h2
            exact h1.trans (by rw [h2])
          have h808_s : ptsToUninit (e.ab 0 + 808#64) 1128 =
              (ptsToUninit (e.ab 0 + 808#64) 72 ∗ ptsToUninit (e.ab 0 + 880#64) 24 ∗
               ptsToUninit (e.ab 0 + 904#64) 1032) := by
            have h1 := ptsToUninit_split2 (e.ab 0 + 808#64) 72 1056 (by omega)
            have h2 := ptsToUninit_split2 (e.ab 0 + 880#64) 24 1032 (by omega)
            rw [show e.ab 0 + 808#64 + 72#64 = e.ab 0 + 880#64 by rw [BitVec.add_assoc]; rfl] at h1
            rw [show e.ab 0 + 880#64 + 24#64 = e.ab 0 + 904#64 by rw [BitVec.add_assoc]; rfl] at h2
            exact h1.trans (by rw [h2])
          have h2920_s : ptsToUninit (e.ab 0 + 2920#64) 1976 =
              (ptsToUninit (e.ab 0 + 2920#64) 64 ∗ ptsToUninit (e.ab 0 + 2984#64) 1864 ∗
               ptsToUninit (e.ab 0 + 4848#64) 16 ∗ ptsToUninit (e.ab 0 + 4864#64) 32) := by
            have h1 := ptsToUninit_split2 (e.ab 0 + 2920#64) 64 1912 (by omega)
            have h2 := ptsToUninit_split2 (e.ab 0 + 2984#64) 1864 48 (by omega)
            have h3 := ptsToUninit_split2 (e.ab 0 + 4848#64) 16 32 (by omega)
            rw [show e.ab 0 + 2920#64 + 64#64 = e.ab 0 + 2984#64 by rw [BitVec.add_assoc]; rfl] at h1
            rw [show e.ab 0 + 2984#64 + 1864#64 = e.ab 0 + 4848#64 by rw [BitVec.add_assoc]; rfl] at h2
            rw [show e.ab 0 + 4848#64 + 16#64 = e.ab 0 + 4864#64 by rw [BitVec.add_assoc]; rfl] at h3
            exact h1.trans (by rw [h2, h3])
          have ht320_s : ptsTo (e.ab 0 + 1968#64) .full tail320 =
              (ptsTo (e.ab 0 + 1968#64) .full (tail320.take 56) ∗
               ptsTo (e.ab 0 + 2024#64) .full (tail320.drop 56)) := by
            conv_lhs => rw [← List.take_append_drop 56 tail320]
            rw [ptsTo_append (by simp [htail320]),
              show (tail320.take 56).length = 56 by simp [htail320],
              show e.ab 0 + 1968#64 + 56#64 = e.ab 0 + 2024#64 by rw [BitVec.add_assoc]; rfl]
          have hS1936 : (ptsToU64 (e.ab 0 + 1936#64) .full vnW0 ∗
              ptsTo (e.ab 0 + 1944#64) .full (leBytes128 vnQ1) ∗
              ptsToU64 (e.ab 0 + 1960#64) .full vnW3 ∗
              ptsTo (e.ab 0 + 1968#64) .full (tail320.take 56)) ⊢
              |==> ptsToUninit (e.ab 0 + 1936#64) 88 := by
            have u1 : ptsToU64 (e.ab 0 + 1936#64) .full vnW0 ⊢ |==> ptsToUninit (e.ab 0 + 1936#64) 8 :=
              ProofLib.Core.V5.ptsToU64_to_uninit _ _
            have u2 : ptsTo (e.ab 0 + 1944#64) .full (leBytes128 vnQ1) ⊢ |==> ptsToUninit (e.ab 0 + 1944#64) 16 :=
              AtomSep.IPM.ptsTo_to_uninit _ _
            have u3 : ptsToU64 (e.ab 0 + 1960#64) .full vnW3 ⊢ |==> ptsToUninit (e.ab 0 + 1960#64) 8 :=
              ProofLib.Core.V5.ptsToU64_to_uninit _ _
            have u4 : ptsTo (e.ab 0 + 1968#64) .full (tail320.take 56) ⊢ |==> ptsToUninit (e.ab 0 + 1968#64) 56 := by
              have hlen56 : (tail320.take 56).length = 56 := by simp [htail320]
              have h : ptsTo (e.ab 0 + 1968#64) .full (tail320.take 56) ⊢
                  |==> ptsToUninit (e.ab 0 + 1968#64) (tail320.take 56).length :=
                AtomSep.IPM.ptsTo_to_uninit _ _
              rwa [hlen56] at h
            have hp : (ptsToU64 (e.ab 0 + 1936#64) .full vnW0 ∗
                ptsTo (e.ab 0 + 1944#64) .full (leBytes128 vnQ1) ∗
                ptsToU64 (e.ab 0 + 1960#64) .full vnW3 ∗
                ptsTo (e.ab 0 + 1968#64) .full (tail320.take 56)) ⊢
                |==> (ptsToUninit (e.ab 0 + 1936#64) 8 ∗ ptsToUninit (e.ab 0 + 1944#64) 16 ∗
                      ptsToUninit (e.ab 0 + 1960#64) 8 ∗ ptsToUninit (e.ab 0 + 1968#64) 56) :=
              ProofLib.Core.V5.bupd_sep_pair u1 (ProofLib.Core.V5.bupd_sep_pair u2
                (ProofLib.Core.V5.bupd_sep_pair u3 u4))
            refine Entails.trans hp (AtomSep.bupd_mono (Entails.of_eq ?_))
            have m1 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 8 16 (by omega)).symm
            have m2 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 24 8 (by omega)).symm
            have m3 := (ptsToUninit_split2 (e.ab 0 + 1936#64) 32 56 (by omega)).symm
            rw [show e.ab 0 + 1936#64 + 8#64 = e.ab 0 + 1944#64 by rw [BitVec.add_assoc]; rfl] at m1
            rw [show e.ab 0 + 1936#64 + 24#64 = e.ab 0 + 1960#64 by rw [BitVec.add_assoc]; rfl] at m2
            rw [show e.ab 0 + 1936#64 + 32#64 = e.ab 0 + 1968#64 by rw [BitVec.add_assoc]; rfl] at m3
            rw [← sepConj_assoc, ← sepConj_assoc, m1, m2, m3]
          have hS2896 : (ptsTo (e.ab 0 + 2896#64) .full (leBytes128 vnQ1) ∗
              ptsTo (e.ab 0 + 2912#64) .full (leBytes64 vnW3) ∗
              ptsToUninit (e.ab 0 + 2920#64) 64) ⊢
              |==> ptsToUninit (e.ab 0 + 2896#64) 88 := by
            have u1 : ptsTo (e.ab 0 + 2896#64) .full (leBytes128 vnQ1) ⊢ |==> ptsToUninit (e.ab 0 + 2896#64) 16 :=
              AtomSep.IPM.ptsTo_to_uninit _ _
            have u2 : ptsTo (e.ab 0 + 2912#64) .full (leBytes64 vnW3) ⊢ |==> ptsToUninit (e.ab 0 + 2912#64) 8 :=
              AtomSep.IPM.ptsTo_to_uninit _ _
            have u3 : ptsToUninit (e.ab 0 + 2920#64) 64 ⊢ |==> ptsToUninit (e.ab 0 + 2920#64) 64 :=
              AtomSep.bupd_intro _
            have hp : (ptsTo (e.ab 0 + 2896#64) .full (leBytes128 vnQ1) ∗
                ptsTo (e.ab 0 + 2912#64) .full (leBytes64 vnW3) ∗
                ptsToUninit (e.ab 0 + 2920#64) 64) ⊢
                |==> (ptsToUninit (e.ab 0 + 2896#64) 16 ∗ ptsToUninit (e.ab 0 + 2912#64) 8 ∗
                      ptsToUninit (e.ab 0 + 2920#64) 64) :=
              ProofLib.Core.V5.bupd_sep_pair u1 (ProofLib.Core.V5.bupd_sep_pair u2 u3)
            refine Entails.trans hp (AtomSep.bupd_mono (Entails.of_eq ?_))
            have m1 := (ptsToUninit_split2 (e.ab 0 + 2896#64) 16 8 (by omega)).symm
            have m2 := (ptsToUninit_split2 (e.ab 0 + 2896#64) 24 64 (by omega)).symm
            rw [show e.ab 0 + 2896#64 + 16#64 = e.ab 0 + 2912#64 by rw [BitVec.add_assoc]; rfl] at m1
            rw [show e.ab 0 + 2896#64 + 24#64 = e.ab 0 + 2920#64 by rw [BitVec.add_assoc]; rfl] at m2
            rw [← sepConj_assoc, m1, m2]
          have hpa_g : (match w.ch? with
              | some ch0 => d.chainFromPbPhys ch0.intoPb
              | none => d.chainNewPhys w.authKey w.dir CryptoVerification.SpqrV1Sync.ChainSync.dparams) +
            e.rkPanicPhys w.chE 0#64 (BitVec.setWidth 32 idx64) ≤ pa1 := by
            rw [← hidx_eq]
            cases hch : w.ch? with
            | some ch0 =>
              have hcost := spqrRecvPanicBranchCost_greater_some
                (decodeCost := d.decodePhys) (msgDeserCost := d.msgDeserPhys)
                (statesFromPbCost := d.statesFromPbPhys) (statesRecvOkCost := d.statesRecvPhys)
                (statesRecvPanicCost := e.statesPanicPhys) (chainFromPbCost := d.chainFromPbPhys)
                (chainNewCost := d.chainNewPhys) (chainFromCost := d.chainFromPhys)
                (chainAddEpochCost := d.chainAddEpochPhys) (rkPanicCost := e.rkPanicPhys)
                hmp (hch ▸ hdec_top) hgt (by simpa [hch] using hcf)
              rw [hcost] at hphys; dsimp only; omega
            | none =>
              have hcost := spqrRecvPanicBranchCost_greater_none
                (decodeCost := d.decodePhys) (msgDeserCost := d.msgDeserPhys)
                (statesFromPbCost := d.statesFromPbPhys) (statesRecvOkCost := d.statesRecvPhys)
                (statesRecvPanicCost := e.statesPanicPhys) (chainFromPbCost := d.chainFromPbPhys)
                (chainNewCost := d.chainNewPhys) (chainFromCost := d.chainFromPhys)
                (chainAddEpochCost := d.chainAddEpochPhys) (rkPanicCost := e.rkPanicPhys)
                hmp (hch ▸ hvn ▸ hdec_top) hgt (by simpa [hch, hvn] using hcf)
              rw [hcost] at hphys; dsimp only; omega
          have hsa_g : (match w.ch? with
              | some ch0 => d.chainFromPbSlots ch0.intoPb
              | none => d.chainNewSlots w.authKey w.dir CryptoVerification.SpqrV1Sync.ChainSync.dparams) +
            e.rkPanicSlots w.chE 0#64 (BitVec.setWidth 32 idx64) ≤ sa1 := by
            rw [← hidx_eq]
            cases hch : w.ch? with
            | some ch0 =>
              have hcost := spqrRecvPanicBranchCost_greater_some
                (decodeCost := d.decodeSlots) (msgDeserCost := d.msgDeserSlots)
                (statesFromPbCost := d.statesFromPbSlots) (statesRecvOkCost := d.statesRecvSlots)
                (statesRecvPanicCost := e.statesPanicSlots) (chainFromPbCost := d.chainFromPbSlots)
                (chainNewCost := d.chainNewSlots) (chainFromCost := d.chainFromSlots)
                (chainAddEpochCost := d.chainAddEpochSlots) (rkPanicCost := e.rkPanicSlots)
                hmp (hch ▸ hdec_top) hgt (by simpa [hch] using hcf)
              rw [hcost] at hslots; dsimp only; omega
            | none =>
              have hcost := spqrRecvPanicBranchCost_greater_none
                (decodeCost := d.decodeSlots) (msgDeserCost := d.msgDeserSlots)
                (statesFromPbCost := d.statesFromPbSlots) (statesRecvOkCost := d.statesRecvSlots)
                (statesRecvPanicCost := e.statesPanicSlots) (chainFromPbCost := d.chainFromPbSlots)
                (chainNewCost := d.chainNewSlots) (chainFromCost := d.chainFromSlots)
                (chainAddEpochCost := d.chainAddEpochSlots) (rkPanicCost := e.rkPanicSlots)
                hmp (hch ▸ hvn ▸ hdec_top) hgt (by simpa [hch, hvn] using hcf)
              rw [hcost] at hslots; dsimp only; omega
          rw [h352_s, h808_s, h2920_s, ht320_s]
          refine Entails.trans (by sep_perm)
            (PanicReaches.frame_r
              (V1StatePBOwn m.Block (e.ab 0 + 128#64) .full w.st.into_pb ∗
               ptsTo (e.ab 0 + 2024#64) .full (tail320.drop 56) ∗
               SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
               ptsTo remPtr e.dqMsg mp.remaining ∗
               ptsToUninit (e.ab 0 + 352#64) 352 ∗
               ptsToUninit (e.ab 0 + 792#64) 8 ∗
               ptsTo (e.ab 0 + 800#64) .full (leBytes64 0#64) ∗
               ptsToUninit (e.ab 0 + 808#64) 72 ∗
               ptsToUninit (e.ab 0 + 904#64) 1032 ∗
               ptsToUninit (e.ab 0 + 2288#64) 608 ∗
               ptsToUninit (e.ab 0 + 2984#64) 1864 ∗
               ptsToUninit (e.ab 0 + 4864#64) 32 ∗
               ptsToUninit e.sretPtr 48)
              (panic_greater_reaches e w idx64 e.sretPtr vnW0 w.chE
                (ptsToU64 (e.ab 0 + 1936#64) .full vnW0 ∗
                 ptsTo (e.ab 0 + 1944#64) .full (leBytes128 vnQ1) ∗
                 ptsToU64 (e.ab 0 + 1960#64) .full vnW3 ∗
                 ptsTo (e.ab 0 + 1968#64) .full (tail320.take 56))
                (ptsTo (e.ab 0 + 2896#64) .full (leBytes128 vnQ1) ∗
                 ptsTo (e.ab 0 + 2912#64) .full (leBytes64 vnW3) ∗
                 ptsToUninit (e.ab 0 + 2920#64) 64)
                pa1 sa1 hS1936 hS2896 hvn hcf hw.htop.hok hw.hsmall (hidx_eq ▸ hpan) hpa_g hsa_g))
        | v1States sckaMsg hver hdes hfpb hpan =>
          rw [hver, show BitVec.truncate 32 (BitVec.zeroExtend 64 (1#8 : BitVec 8)) = 1#32 from rfl]
          rw [ite_bool_true (by decide)]
          exact Entails.trans (by sep_perm)
            (PanicReaches.frame_r
              (SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
               ptsTo (e.ab 0 + 800#64) .full (leBytes64 0#64) ∗
               ptsToUninit e.sretPtr 48)
              (panic_v1_reaches e w mp idx64 remPtr vnW0 _ _ pa1 sa1 hS1936_v1 hS2896_v1
                hw hmp hep_nz hlt32 hidx_eq hrem_nz hrem_lt hdec_top hver
                (.v1States sckaMsg hver hdes hfpb hpan) (by omega) (by omega)))
        | v1Chain sckaMsg rOut ch1 secret1 hver hdes hfpb hsr hkey_ok hcf hadd hok1 hsmall1 hpan =>
          rw [hver, show BitVec.truncate 32 (BitVec.zeroExtend 64 (1#8 : BitVec 8)) = 1#32 from rfl]
          rw [ite_bool_true (by decide)]
          exact Entails.trans (by sep_perm)
            (PanicReaches.frame_r
              (SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
               ptsTo (e.ab 0 + 800#64) .full (leBytes64 0#64) ∗
               ptsToUninit e.sretPtr 48)
              (panic_v1_reaches e w mp idx64 remPtr vnW0 _ _ pa1 sa1 hS1936_v1 hS2896_v1
                hw hmp hep_nz hlt32 hidx_eq hrem_nz hrem_lt hdec_top hver
                (.v1Chain sckaMsg rOut ch1 secret1 hver hdes hfpb hsr hkey_ok hcf hadd hok1 hsmall1 hpan)
                (by omega) (by omega)))
    · dsimp only [mkV4MemcpySpec]; exact pure_sepConj_elim_left False.elim

end

private theorem panic_entry_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {d : SpqrTopApiDeps F K onExit pl ctx m}
    (e : PanicEnv F K m d) (pa sa : Nat)
    (_hst_ne : e.stateVecPtr ≠ 0#64) (hst_al : e.stateVecPtr.toNat % 8 = 0)
    (hst_bnd : e.stateVecPtr.toNat + 24 ≤ 2 ^ 64)
    (_hmsg_ne : e.msgVecPtr ≠ 0#64) (_hmsg_al : e.msgVecPtr.toNat % 8 = 0)
    (_hmsg_bnd : e.msgVecPtr.toNat + 24 ≤ 2 ^ 64)
    (_hsret_ne : e.sretPtr ≠ 0#64) (_hsret_al : e.sretPtr.toNat % 8 = 0)
    (_hsret_bnd : e.sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (htight : TopStateTight F K e.stateBs) (hmsg_lt : e.msgBs.length < 2 ^ 61)
    (hpan : (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs).isPanic = true)
    (hphys : spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
      e.statesPanicPhys d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys
      e.rkPanicPhys e.stateBs e.msgBs ≤ pa)
    (hslots : spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
      e.statesPanicSlots d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots
      e.rkPanicSlots e.stateBs e.msgBs ≤ sa) :
    PanicReaches e 0 [.int .w64 e.sretPtr, .int .w64 e.stateVecPtr, .int .w64 e.msgVecPtr]
      (ptsToUninit (e.ab 0) 4896 ∗ ptsToUninit e.sretPtr 0x30 ∗
        SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
        SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗
        m.Heap pa sa ∗ e.abortPre) := by
  obtain ⟨w, mp, rest1, rest2, idx64, hw, hst_len, hmp, hms_eq, hd1, hep_nz, hd2, hlt32,
    hidx_eq, hdec_top, hcase⟩ := topStateTight_recv_panic_cases htight hpan
  have hrest1_ne : rest1 ≠ [] := by
    rintro rfl; simp [decode_varint, decodeVarintLoop] at hd1
  have hrest2_ne : rest2 ≠ [] := by
    rintro rfl; simp [decode_varint, decodeVarintLoop] at hd2
  have hmsg_pos : 0 < e.msgBs.length := by rw [hms_eq]; simp
  have hmsg_ge2 : 2 ≤ e.msgBs.length := by
    rw [hms_eq]; cases rest1 with | nil => exact absurd rfl hrest1_ne | cons _ _ => simp
  -- Unpack ONLY `SpqrByteVecOwn` of `e.msgVecPtr`
  have hmsg_unpack : SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ⊢
      ∃ₛ (msgCap : Nat) (msgDataPtr : BitVec 64),
        ⌜e.msgVecPtr.toNat + 24 ≤ 2 ^ 64 ∧ e.msgBs.length ≤ msgCap ∧ msgCap < 2 ^ 63 ∧
          msgDataPtr ≠ 0#64 ∧ msgDataPtr.toNat + msgCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 e.msgVecPtr e.dqMsg (BitVec.ofNat 64 msgCap) ∗
        ptsToU64 (e.msgVecPtr + 8#64) e.dqMsg msgDataPtr ∗
        ptsToU64 (e.msgVecPtr + 16#64) e.dqMsg (BitVec.ofNat 64 e.msgBs.length) ∗
        ptsTo msgDataPtr e.dqMsg e.msgBs ∗
        (if e.dqMsg = .full then
          ptsToUninit (msgDataPtr + BitVec.ofNat 64 e.msgBs.length) (msgCap - e.msgBs.length) ∗
          m.Block msgDataPtr msgCap
        else emp) := by
    unfold SpqrByteVecOwn
    refine AtomSep.sepExists_mono fun cap => AtomSep.sepExists_mono fun ptr =>
      pure_sepConj_elim_left fun h => ?_
    have hcap_nz : cap ≠ 0 := by omega
    simp only [hcap_nz, ↓reduceIte]
    exact pure_sepConj_intro_left h Entails.rfl
  sep_rw [hmsg_unpack]
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun msgCap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun msgDataPtr => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, hlen_le, hcap_lt, hdata_nz, hdata_bnd⟩ => ?_
  have hlen_ne0 : (BitVec.ofNat 64 e.msgBs.length == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp [ht] at hmsg_pos
  have hlen_ne1 : (BitVec.ofNat 64 e.msgBs.length == 1#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht; omega
  prog_steps_block
  rw [hlen_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  rw [hlen_ne1]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hmsgLen : e.msgBs.length = 1 + rest1.length := by rw [hms_eq]; simp; omega
  have hpts_cons : ptsTo msgDataPtr e.dqMsg e.msgBs =
      (ptsToU8 msgDataPtr e.dqMsg mp.version ∗ ptsTo (msgDataPtr + 1#64) e.dqMsg rest1) := by
    rw [hms_eq, ptsTo_cons_eq _ _ _ _ (by omega)]
  sep_rw [Entails.of_eq hpts_cons]
  prog_steps_block
  have hlim1 : (if (BitVec.ofNat 64 e.msgBs.length - 1#64).ult 10#64 = true
      then BitVec.ofNat 64 e.msgBs.length - 1#64 else 10#64) =
      BitVec.ofNat 64 (min 10 rest1.length) := by
    have hsub : BitVec.ofNat 64 e.msgBs.length - 1#64 = BitVec.ofNat 64 rest1.length := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        bv64_ofNat_sub (by omega) (by omega), show e.msgBs.length - 1 = rest1.length by omega]
    rw [hsub]
    by_cases h10 : rest1.length < 10
    · have hult : (BitVec.ofNat 64 rest1.length).ult 10#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rest1.length < 2 ^ 64 by omega)]
        exact decide_eq_true (by omega)
      rw [ite_bool_true hult, Nat.min_eq_right (by omega)]
    · have hult : (BitVec.ofNat 64 rest1.length).ult 10#64 = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rest1.length < 2 ^ 64 by omega)]
        exact decide_eq_false (by omega)
      rw [ite_bool_false hult, Nat.min_eq_left (by omega)]
  rw [hlim1]
  have hrest1_pos : 0 < min 10 rest1.length := by
    cases rest1 with | nil => exact absurd rfl hrest1_ne | cons _ _ => simp
  refine Entails.trans (by sep_cancel :
    _ ⊢ ptsTo (msgDataPtr + 1#64) e.dqMsg rest1 ∗
      (ptsToUninit (e.ab 0) 800 ∗ ptsTo (e.ab 0 + 800#64) .full (leBytes64 0#64) ∗
       ptsToUninit (e.ab 0 + BitVec.ofNat 64 (800 + 8)) (4896 - (800 + 8)) ∗
       ptsToUninit e.sretPtr 0x30 ∗ SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
       m.Heap pa sa ∗ e.abortPre)) ?_
  refine varint_loop1_reaches e msgDataPtr (BitVec.zeroExtend 64 mp.version)
    rest1 rest2 mp.epoch e.msgBs.length hmsgLen hmsg_lt hd1 _ ?_ rest1 [] 0#64 rfl hrest1_pos rfl
  intro k1 bLast1 hk1_lo hk1_hi hlen1 hbLast1
  dsimp only [PanicReaches]
  prog_steps_block
  have hbne1 : ((BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 bLast1 <<< 24).sshiftRight 24) &&&
      0x80000000#64) != 0#64) = false := by rw [bv8_sign_bit7_and_ne, hbLast1]
  rw [ite_bool_false hbne1]
  prog_steps_block
  have hep_be : (mp.epoch == 0#64) = false := beq_false_of_ne hep_nz
  rw [ite_bool_false hep_be]
  prog_steps_block
  have hrest2_pos : 0 < rest2.length := by
    cases rest2 with | nil => exact absurd rfl hrest2_ne | cons _ _ => simp
  have hule7 : (BitVec.ofNat 64 e.msgBs.length).ule (BitVec.ofNat 64 (k1 + 1)) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show e.msgBs.length < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k1 + 1 < 2 ^ 64 by omega)]
    exact decide_eq_false (by omega)
  rw [ite_bool_false hule7]
  prog_steps_block
  have hk1_sub1 : BitVec.ofNat 64 (k1 + 1) - 1#64 = BitVec.ofNat 64 k1 := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      bv64_ofNat_sub (by omega) (by omega), show k1 + 1 - 1 = k1 by omega]
  have hk1_sub2 : BitVec.ofNat 64 (k1 + 1) - 2#64 = BitVec.ofNat 64 (k1 - 1) := by
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      bv64_ofNat_sub (by omega) (by omega), show k1 + 1 - 2 = k1 - 1 by omega]
  have hml_sub2 : BitVec.ofNat 64 e.msgBs.length - 2#64 = BitVec.ofNat 64 (e.msgBs.length - 2) := by
    rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      bv64_ofNat_sub (by omega) (by omega)]
  have hlim2 : (if (BitVec.ofNat 64 e.msgBs.length - BitVec.ofNat 64 (k1 + 1)).ult 10#64 = true
      then BitVec.ofNat 64 e.msgBs.length - BitVec.ofNat 64 (k1 + 1) else 10#64) =
      BitVec.ofNat 64 (min 10 rest2.length) := by
    have hsub : BitVec.ofNat 64 e.msgBs.length - BitVec.ofNat 64 (k1 + 1) =
        BitVec.ofNat 64 rest2.length := by
      rw [bv64_ofNat_sub (by omega) (by omega), show e.msgBs.length - (k1 + 1) = rest2.length by omega]
    rw [hsub]
    by_cases h10 : rest2.length < 10
    · have hult : (BitVec.ofNat 64 rest2.length).ult 10#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rest2.length < 2 ^ 64 by omega)]
        exact decide_eq_true (by omega)
      rw [ite_bool_true hult, Nat.min_eq_right (by omega)]
    · have hult : (BitVec.ofNat 64 rest2.length).ult 10#64 = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rest2.length < 2 ^ 64 by omega)]
        exact decide_eq_false (by omega)
      rw [ite_bool_false hult, Nat.min_eq_left (by omega)]
  rw [hk1_sub1, hk1_sub2, hml_sub2, hlim2]
  have hrest2_min_pos : 0 < min 10 rest2.length := by omega
  refine varint_loop2_reaches e msgDataPtr (BitVec.zeroExtend 64 mp.version) mp.epoch
    rest1 rest2 mp.remaining idx64 e.msgBs.length k1 hmsgLen hmsg_lt hk1_lo hlen1 hd2 _ ?_
    rest2 [] 0#64 rfl hrest2_min_pos rfl
  intro k2 bLast2 hk2_lo hk2_hi hlen2 hbLast2
  dsimp only [PanicReaches]
  prog_steps_block
  have hbne2 : ((BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 bLast2 <<< 24).sshiftRight 24) &&&
      0x80000000#64) != 0#64) = false := by rw [bv8_sign_bit7_and_ne, hbLast2]
  rw [ite_bool_false hbne2]
  prog_steps_block
  have hlsr : (idx64 >>> 32 != 0#64) = false := by
    rw [bne_eq_false_iff_eq, lsr32_eq_zero_iff]; exact hlt32
  rw [ite_bool_false hlsr]
  prog_steps_block
  have hremLen : ~~~BitVec.ofNat 64 (k1 + k2) + BitVec.ofNat 64 e.msgBs.length =
      BitVec.ofNat 64 mp.remaining.length :=
    mvn_add_rem (k := k1 + k2) (total := e.msgBs.length) (rem := mp.remaining.length)
      (by omega) (by omega)
  have hremPtr : msgDataPtr + 1#64 + BitVec.ofNat 64 (k1 + k2) =
      msgDataPtr + BitVec.ofNat 64 (1 + k1 + k2) := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    congr 2; omega
  rw [hremLen, hremPtr]
  have hrem_nz : mp.remaining ≠ [] →
      msgDataPtr + BitVec.ofNat 64 (1 + k1 + k2) ≠ 0#64 ∧
      (msgDataPtr + BitVec.ofNat 64 (1 + k1 + k2)).toNat + mp.remaining.length ≤ 2 ^ 64 := by
    intro hne
    have hrem_pos : 0 < mp.remaining.length := by
      cases h : mp.remaining with | nil => exact absurd h hne | cons _ _ => simp
    have hlo : (msgDataPtr + BitVec.ofNat 64 (1 + k1 + k2)).toNat =
        msgDataPtr.toNat + (1 + k1 + k2) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 1 + k1 + k2 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, by omega⟩
    intro hz
    have h0 := congrArg BitVec.toNat hz
    rw [hlo] at h0; simp at h0
  exact panic_b17_reaches e w mp idx64 (msgDataPtr + BitVec.ofNat 64 (1 + k1 + k2)) pa sa
    hst_al hst_bnd hw hst_len hmp hep_nz hlt32 hidx_eq hrem_nz (by omega) hdec_top hcase hphys hslots

/-! ## 3. Top-Level Panic Contract (`spqr_recv_panic_of_deps_ok`) -/

/-- Verifies `spqrRecvSym` (`spqr::recv`) on reachable panics given `SpqrTopApiDeps` and callee panic contracts. -/
theorem spqr_recv_panic_of_deps_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrTopApiDeps F K onExit pl ctx m)
    (statesPanicPhys statesPanicSlots :
      States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
    (rkPanicPhys rkPanicSlots : Chain → Epoch → BitVec 32 → Nat)
    (statesPanicSN rkPanicSN : Nat) (abortPre : SepProp)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (physAvail slotsAvail stackNeed : Nat)
    (hpl : SpqrTopApiPlacement pl) (hcode : ctx ⊢ SpqrTopApiCodeCtx pl)
    (hstates_panic : ∀ outPtr selfPtr msgPtr dqM st msg pa sa,
      BOk st → (st.recv K msg).isPanic = true →
      AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
        (statesRecvCt1AckBytePanicSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqM st msg abortPre
          pa sa (statesPanicPhys st msg) (statesPanicSlots st msg) statesPanicSN))
    (hchain_recv_panic : ∀ {ak dir sec sCtr rSet} sretP selfP ch ep idx pa sa,
      ChainOk F ak dir sec sCtr rSet ch → RecvSmallTight ch →
      AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
        (chainRecvKeyPanicBudgetSpec F m.Heap m.Block sretP selfP ch ep idx abortPre
          pa sa (rkPanicPhys ch ep idx) (rkPanicSlots ch ep idx) rkPanicSN))
    (hstack : spqrRecvPanicStackNeed d statesPanicSN rkPanicSN ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvPanicSpec F K m.Heap m.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs abortPre
        physAvail slotsAvail
        (spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
          statesPanicPhys d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys rkPanicPhys stateBs msgBs)
        (spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
          statesPanicSlots d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots rkPanicSlots stateBs msgBs)
        stackNeed) := by
  let symAddr := spqrRecvSymAddr pl
  let stackOf := spqrRecvPanicStackOf d statesPanicSN rkPanicSN
  let ext0 := Arm64EnvCtx.empty symAddr cliSpqrTopRecv_ccTable
  let ext1 := ext0.withCallFam 1 1 fun (p : Dfrac × List (BitVec 8) × Nat × Nat) =>
    mkV4DecodeStateSpec m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2
      (d.decodePhys p.2.1) (d.decodeSlots p.2.1)
  let ext2 := ext1.withCallFam 2 2 fun (p : Dfrac × List (BitVec 8)) =>
    mkV4MemcpySpec p.1 p.2
  let ext3 := ext2.withCallFam 3 1 fun (p : ChainPB × Nat × Nat) =>
    mkV4ChainFromPbSpec m.Heap m.Block p.1 p.2.1 p.2.2
      (d.chainFromPbPhys p.1) (d.chainFromPbSlots p.1)
  let ext4 := ext3.withCallFam 22 11
    fun (p : Dfrac × List (BitVec 8) × Direction × CryptoVerification.LibsignalSpqrV1.ChainParamsPB × Nat × Nat) =>
      mkV4ChainNewSpec F m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
        (d.chainNewPhys p.2.1 p.2.2.1 p.2.2.2.1) (d.chainNewSlots p.2.1 p.2.2.1 p.2.2.2.1)
  let ext5 := ext4.withCallFam 13 5
    fun (p : Dfrac × Option ChainPB × Option VersionNegotiationPB × Nat × Nat) =>
      mkV4ChainFromSpec F m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
        (d.chainFromPhys p.2.1 p.2.2.1) (d.chainFromSlots p.2.1 p.2.2.1)
  let ext6 := ext5.withCallFam 17 10
    fun (p : Chain × Chain × EpochSecret × Nat × Nat) =>
      mkV4ChainAddEpochSpec F m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
        (d.chainAddEpochPhys p.1 p.2.2.1) (d.chainAddEpochSlots p.1 p.2.2.1)
  let ext7 := ext6.withCallFam 4 3
    fun (p : Σ (ch : Chain) (ep : Epoch) (idx : BitVec 32) (pa sa : Nat),
        PLift (∃ ak dir sec sCtr rSet, ChainOk F ak dir sec sCtr rSet ch ∧ RecvSmallTight ch)) =>
      mkV4ChainRecvKeyPanicSpec F m.Heap m.Block p.1 p.2.1 p.2.2.1 abortPre p.2.2.2.1 p.2.2.2.2.1
        (rkPanicPhys p.1 p.2.1 p.2.2.1) (rkPanicSlots p.1 p.2.1 p.2.2.1)
  let ext8 := ext7.withCallFam 15 8
    fun (p : Dfrac × Epoch × List (BitVec 8) × Nat × Nat) =>
      mkV4MsgDeserSpec m.Heap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
        (d.msgDeserPhys p.2.1 p.2.2.1) (d.msgDeserSlots p.2.1 p.2.2.1)
  let ext9 := ext8.withCallFam 16 9 fun (p : V1State × Nat × Nat) =>
    mkV4StatesFromPbSpec F m.Heap m.Block p.1 p.2.1 p.2.2
      (d.statesFromPbPhys p.1) (d.statesFromPbSlots p.1)
  let ext10 := ext9.withCallFam 23 12
    fun (p : Σ (dqM : Dfrac) (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
        (pa sa : Nat), PLift (BOk st)) =>
      mkV4StatesRecvOkSpec F K m.Heap m.Block p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        (d.statesRecvPhys p.2.1 p.2.2.1) (d.statesRecvSlots p.2.1 p.2.2.1)
  let ext := ext10.withCallFam 23 12
    fun (p : Σ (dqM : Dfrac) (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
        (pa sa : Nat), PLift (BOk st ∧ (st.recv K msg).isPanic = true)) =>
      mkV4StatesRecvPanicSpec F K m.Heap m.Block p.1 p.2.1 p.2.2.1 abortPre p.2.2.2.1 p.2.2.2.2.1
        (statesPanicPhys p.2.1 p.2.2.1) (statesPanicSlots p.2.1 p.2.2.1)
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty symAddr cliSpqrTopRecv_ccTable stackOf
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCallFam_dep (recvCc 1)
      (fun p rb => spqrDecodeStateSpec m.Heap m.Block rb.x0 rb.x8 p.1 p.2.1 p.2.2.1 p.2.2.2
        (d.decodePhys p.2.1) (d.decodeSlots p.2.1) d.decodeSN)
      hExt0 rfl rfl rfl (fun _ _ => Nat.le_refl _)
      (fun p rb => by
        dsimp only [mkV4DecodeStateSpec, spqrDecodeStateSpec, readCallConvArgs, recvCc,
          List.map, Arm64Loc.readMachineRegs]
        refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨rfl, rfl, h⟩ Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p rb => d.decode_state_ok rb.x0 rb.x8 p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
    arm64ExtSound_withCallFam_dep (recvCc 2)
      (fun p _ => memcpyUninitSpec p.1 p.2)
      hExt1 rfl rfl rfl
      (fun _ _ => by dsimp only [memcpyUninitSpec, stackOf, spqrRecvPanicStackOf]; omega)
      (fun p rb => by
        dsimp only [mkV4MemcpySpec, memcpyUninitSpec, readCallConvArgs, recvCc,
          List.map, Arm64Loc.readMachineRegs]
        refine pure_sepConj_elim_left fun ⟨hlen, hlt, hdst, hsrc⟩ => ?_
        have hlen' : rb.x2 = BitVec.ofNat 64 p.2.length := hlen
        have htoNat : rb.x2.toNat = p.2.length := by
          rw [hlen', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [htoNat]
        exact pure_sepConj_intro_left ⟨rfl, hdst, hsrc⟩ Entails.rfl)
      (fun p rb rb' => by
        dsimp only [mkV4MemcpySpec, memcpyUninitSpec, readCallConvArgs, readCallConvRets, recvCc,
          List.map, Arm64Loc.readMachineRegs]
        change ptsTo rb.x0 .full p.2 ∗ ptsTo rb.x1 p.1 p.2 ∗ ⌜rb'.x0 = rb.x0⌝ ⊢
          ptsTo rb.x0 .full p.2 ∗ ptsTo rb.x1 p.1 p.2
        sep_cancel)
      (fun p _ => d.memcpy_ok p.1 p.2)
  have hExt3 : Arm64ExtSound onExit ctx ext3 stackOf .sysv :=
    arm64ExtSound_withCallFam_dep (recvCc 1)
      (fun p rb => chainFromPbSpec m.Heap m.Block rb.x0 rb.x8 p.1 p.2.1 p.2.2
        (d.chainFromPbPhys p.1) (d.chainFromPbSlots p.1) d.chainFromPbSN)
      hExt2 rfl rfl rfl (fun _ _ => Nat.le_refl _)
      (fun p rb => by
        dsimp only [mkV4ChainFromPbSpec, chainFromPbSpec, readCallConvArgs, recvCc,
          List.map, Arm64Loc.readMachineRegs]
        refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨rfl, rfl, h⟩ Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p rb => d.chain_from_pb_ok rb.x0 rb.x8 p.1 p.2.1 p.2.2)
  have hExt4 : Arm64ExtSound onExit ctx ext4 stackOf .sysv :=
    arm64ExtSound_withCallFam_dep (recvCc 11)
      (fun p rb => chainNewSpec F m.Heap m.Block rb.x0 rb.x1 p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2
        (d.chainNewPhys p.2.1 p.2.2.1 p.2.2.2.1) (d.chainNewSlots p.2.1 p.2.2.1 p.2.2.2.1) d.chainNewSN)
      hExt3 rfl rfl rfl (fun _ _ => Nat.le_refl _)
      (fun p rb => by
        dsimp only [mkV4ChainNewSpec, chainNewSpec, readCallConvArgs, recvCc,
          List.map, Arm64Loc.readMachineRegs]
        refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨rfl, rfl, h⟩ Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p rb => d.chain_new_ok rb.x0 rb.x1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  have hExt5 : Arm64ExtSound onExit ctx ext5 stackOf .sysv :=
    arm64ExtSound_withCallFam_dep (recvCc 5)
      (fun p rb => chainFromSpec F m.Heap m.Block rb.x0 rb.x1 rb.x2 p.1 p.2.1 p.2.2.1
        p.2.2.2.1 p.2.2.2.2
        (d.chainFromPhys p.2.1 p.2.2.1) (d.chainFromSlots p.2.1 p.2.2.1) d.chainFromSN)
      hExt4 rfl rfl rfl (fun _ _ => Nat.le_refl _)
      (fun p rb => by
        dsimp only [mkV4ChainFromSpec, chainFromSpec, readCallConvArgs, recvCc,
          List.map, Arm64Loc.readMachineRegs]
        refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨rfl, rfl, rfl, h⟩ Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p rb => d.chain_from_ok rb.x0 rb.x1 rb.x2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have hExt6 : Arm64ExtSound onExit ctx ext6 stackOf .sysv :=
    arm64ExtSound_withCallFam_dep (recvCc 10)
      (fun p rb => chainAddEpochSpec F m.Heap m.Block rb.x0 rb.x1 p.1 p.2.1 p.2.2.1
        p.2.2.2.1 p.2.2.2.2
        (d.chainAddEpochPhys p.1 p.2.2.1) (d.chainAddEpochSlots p.1 p.2.2.1) d.chainAddEpochSN)
      hExt5 rfl rfl rfl (fun _ _ => Nat.le_refl _)
      (fun p rb => by
        dsimp only [mkV4ChainAddEpochSpec, chainAddEpochSpec, readCallConvArgs, recvCc,
          List.map, Arm64Loc.readMachineRegs]
        refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨rfl, rfl, h⟩ Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p rb => d.chain_add_epoch_ok rb.x0 rb.x1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have hExt7 : Arm64ExtSound onExit ctx ext7 stackOf .sysv :=
    arm64ExtSound_withCallFam_dep (recvCc 3)
      (fun p rb => chainRecvKeyPanicBudgetSpec F m.Heap m.Block rb.x0 rb.x1 p.1 p.2.1 p.2.2.1 abortPre
        p.2.2.2.1 p.2.2.2.2.1 (rkPanicPhys p.1 p.2.1 p.2.2.1) (rkPanicSlots p.1 p.2.1 p.2.2.1) rkPanicSN)
      hExt6 rfl rfl rfl (fun _ _ => Nat.le_refl _)
      (fun p rb => by
        dsimp only [mkV4ChainRecvKeyPanicSpec, chainRecvKeyPanicBudgetSpec, readCallConvArgs, recvCc,
          List.map, Arm64Loc.readMachineRegs]
        refine pure_sepConj_elim_left fun ⟨h1, h2, hrest⟩ =>
          pure_sepConj_intro_left ⟨rfl, rfl, h1, h2, hrest⟩ Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p rb => by
        rcases p with ⟨ch, ep, idx, pa, sa, ⟨ak, dir, sec, sCtr, rSet, hok, hsm⟩⟩
        exact hchain_recv_panic rb.x0 rb.x1 ch ep idx pa sa hok hsm)
  have hExt8 : Arm64ExtSound onExit ctx ext8 stackOf .sysv :=
    arm64ExtSound_withCallFam_dep (recvCc 8)
      (fun p rb => messageDeserializeCt1AckByteSpec m.Heap rb.x0 rb.x2 p.1 p.2.1 p.2.2.1
        p.2.2.2.1 p.2.2.2.2
        (d.msgDeserPhys p.2.1 p.2.2.1) (d.msgDeserSlots p.2.1 p.2.2.1) d.msgDeserSN)
      hExt7 rfl rfl rfl (fun _ _ => Nat.le_refl _)
      (fun p rb => by
        dsimp only [mkV4MsgDeserSpec, messageDeserializeCt1AckByteSpec, readCallConvArgs, recvCc,
          List.map, Arm64Loc.readMachineRegs]
        refine pure_sepConj_elim_left fun ⟨h1, h2, hrest⟩ =>
          pure_sepConj_intro_left ⟨rfl, h1, rfl, h2, hrest⟩ Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p rb => d.msg_deserialize_ok rb.x0 rb.x2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have hExt9 : Arm64ExtSound onExit ctx ext9 stackOf .sysv :=
    arm64ExtSound_withCallFam_dep (recvCc 9)
      (fun p rb => statesFromPbSpec F m.Heap m.Block rb.x0 rb.x8 p.1 p.2.1 p.2.2
        (d.statesFromPbPhys p.1) (d.statesFromPbSlots p.1) d.statesFromPbSN)
      hExt8 rfl rfl rfl (fun _ _ => Nat.le_refl _)
      (fun p rb => by
        dsimp only [mkV4StatesFromPbSpec, statesFromPbSpec, readCallConvArgs, recvCc,
          List.map, Arm64Loc.readMachineRegs]
        refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨rfl, rfl, h⟩ Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p rb => d.states_from_pb_ok rb.x0 rb.x8 p.1 p.2.1 p.2.2)
  have hExt10 : Arm64ExtSound onExit ctx ext10 stackOf .sysv :=
    arm64ExtSound_withCallFam_dep (recvCc 12)
      (fun p rb => statesRecvCt1AckByteSpec F K m.Heap m.Block rb.x0 rb.x1 rb.x2
        p.1 p.2.1 p.2.2.1 emp emp p.2.2.2.1 p.2.2.2.2.1
        (d.statesRecvPhys p.2.1 p.2.2.1) (d.statesRecvSlots p.2.1 p.2.2.1) d.statesRecvSN)
      hExt9 rfl rfl rfl (fun _ _ => Nat.le_max_left _ _)
      (fun p rb => by
        dsimp only [mkV4StatesRecvOkSpec, statesRecvCt1AckByteSpec, readCallConvArgs, recvCc,
          List.map, Arm64Loc.readMachineRegs]
        refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨rfl, rfl, rfl, h⟩ Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p rb => d.states_recv_ok rb.x0 rb.x1 rb.x2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        (statesWf_of_bok p.2.2.2.2.2.down))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_dep (recvCc 12)
      (fun p rb => statesRecvCt1AckBytePanicSpec F K m.Heap m.Block rb.x0 rb.x1 rb.x2
        p.1 p.2.1 p.2.2.1 abortPre p.2.2.2.1 p.2.2.2.2.1
        (statesPanicPhys p.2.1 p.2.2.1) (statesPanicSlots p.2.1 p.2.2.1) statesPanicSN)
      hExt10 rfl rfl rfl (fun _ _ => Nat.le_max_right _ _)
      (fun p rb => by
        dsimp only [mkV4StatesRecvPanicSpec, statesRecvCt1AckBytePanicSpec, readCallConvArgs, recvCc,
          List.map, Arm64Loc.readMachineRegs]
        refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨rfl, rfl, rfl, h⟩ Entails.rfl)
      (fun _ _ _ => Entails.rfl)
      (fun p rb => hstates_panic rb.x0 rb.x1 rb.x2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2.down.1 p.2.2.2.2.2.down.2)
  have hCodeAtom : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl :=
    Entails.trans hcode (by unfold SpqrTopApiCodeCtx; sep_cancel)
  have hLiveVen : ctx ⊢ AtomLiveVeneersLoaded spqrRecvAtom cliSpqrTopRecv_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (spqrRecv_liveVeneers_of_placement hpl)
  let maxCS := spqrRecvPanicStackNeed d statesPanicSN rkPanicSN - 0x1380
  have hLinked : Arm64ProgLinked onExit ctx spqrRecvProg ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym _ _ hCalls => by
      have hfs : cliSpqrTopRecv_hints.frameSize = 0x1380 := rfl
      have hSnEq : cliSpqrTopRecv_hints.frameSize + maxCS = stackOf 100 := by
        rw [hfs]
        dsimp only [maxCS, stackOf, spqrRecvPanicStackOf, spqrRecvPanicStackNeed]
        rw [Nat.add_sub_cancel_left]
        rfl
      rw [← hSnEq]
      refine cliSpqrTopRecv_lowerSoundWith_liveVeneers onExit pl ctx envCtx maxCS
        (fun desc => stackOf desc.sym) hCodeAtom hLiveVen ?_ ?_ ?_
      · intro desc hmem
        have hne : desc.sym ≠ 100 := by
          simp only [cliSpqrTopRecv_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact spqrRecvPanicStackOf_le_maxCS d statesPanicSN rkPanicSN desc.sym hne
      · intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [cliSpqrTopRecv_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · refine ⟨rfl, ?_⟩
          have hfn := hCalls _ _ calleeCc sig spec hcc hsig hcall
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          simp only [show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
          exact hfn
      · intro desc hmem
        rw [hSym]
        simp only [cliSpqrTopRecv_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;>
        · change pl.resolveTarget _ _ + 0#64 = pl.resolveTarget _ _
          exact BitVec.add_zero _
  let topV4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [.int .w64 sr, .int .w64 st, .int .w64 mg] =>
          ⌜sr = sretPtr ∧ st = stateVecPtr ∧ mg = msgVecPtr ∧
            stateVecPtr ≠ 0#64 ∧ stateVecPtr.toNat % 8 = 0 ∧ stateVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
            msgVecPtr ≠ 0#64 ∧ msgVecPtr.toNat % 8 = 0 ∧ msgVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
            sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
            TopStateTight F K stateBs ∧ msgBs.length < 2 ^ 61 ∧
            (recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs).isPanic = true ∧
            spqrRecvPanicBranchCost F K d.decodePhys d.msgDeserPhys d.statesFromPbPhys d.statesRecvPhys
              statesPanicPhys d.chainFromPbPhys d.chainNewPhys d.chainFromPhys d.chainAddEpochPhys
              rkPanicPhys stateBs msgBs ≤ physAvail ∧
            spqrRecvPanicBranchCost F K d.decodeSlots d.msgDeserSlots d.statesFromPbSlots d.statesRecvSlots
              statesPanicSlots d.chainFromPbSlots d.chainNewSlots d.chainFromSlots d.chainAddEpochSlots
              rkPanicSlots stateBs msgBs ≤ slotsAvail⌝ ∗
          ptsToUninit sretPtr 0x30 ∗ SpqrByteVecOwn m.Block stateVecPtr dqSt stateBs ∗
          SpqrByteVecOwn m.Block msgVecPtr dqMsg msgBs ∗ m.Heap physAvail slotsAvail ∗ abortPre
        | _ => ⌜False⌝
      post := fun _ _ => ⌜False⌝ }
  let topSig : CallSig :=
    { argLocs := [.sret, .x ⟨0, by omega⟩, .x ⟨1, by omega⟩]
      retLocs := [], stackNeed := stackOf 100, flavor := .sysv }
  have hFnTop : ctx ⊢ FnSpecAt onExit (ext.symAddr 100) (toCallSpec topSig topV4Spec) := by
    refine fnSpecAt_of_wpProgCall_ctx (tp := 0#64) (sym := 100) (ccId := 0) hLinked rfl rfl ?_
    intro args
    dsimp only [topV4Spec]
    cases args with
    | nil =>
      dsimp only
      exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
    | cons a0 tl0 => cases a0 with
      | int w0 sr => cases w0 with
        | w64 => cases tl0 with
          | nil =>
            dsimp only
            exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
          | cons a1 tl1 => cases a1 with
            | int w1 st => cases w1 with
              | w64 => cases tl1 with
                | nil =>
                  dsimp only
                  exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
                | cons a2 tl2 => cases a2 with
                  | int w2 mg => cases w2 with
                    | w64 => cases tl2 with
                      | cons _ _ =>
                        dsimp only
                        exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
                      | nil =>
                        dsimp only
                        rw [AtomSep.sepConj_left_comm]
                        refine pure_sepConj_elim_left fun
                          ⟨hsr, hst, hmg, hst_ne, hst_al, hst_bnd, hmsg_ne, hmsg_al, hmsg_bnd,
                            hsret_ne, hsret_al, hsret_bnd, htight, hmsg_lt, hpan, hphys, hslots⟩ => ?_
                        subst hsr hst hmg
                        prog_inline
                        intro ab hab
                        dsimp only [List.map]
                        have hab_al16 : (ab 0).toNat % 16 = 0 := by
                          rcases hab with ⟨sp0, hsp0, rfl⟩
                          have h0 : ProofLib.Arm64.V4.frameChunksAb sp0 cliSpqrTopRecv_hints.frameSize
                              cliSpqrTopRecv_hints.chunks 0 = sp0 + BitVec.ofInt 64 (-4992) := rfl
                          rw [h0, BitVec.toNat_add]
                          have hoff : (BitVec.ofInt 64 (-4992)).toNat % 16 = 0 := by decide
                          omega
                        have hall : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep
                            cliSpqrTopRecv_l2.allocas ab =
                            ⌜(ab 0).toNat + 4896 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4896 ∗ emp := rfl
                        refine Entails.trans
                          (Entails.trans (sepConj_mono_right _ (by rw [hall]; exact Entails.rfl))
                            (by sep_perm : _ ⊢
                              ⌜(ab 0).toNat + 4896 ≤ 2 ^ 64⌝ ∗
                              (ctx ∗ ptsToUninit (ab 0) 4896 ∗ ptsToUninit sr 0x30 ∗
                               SpqrByteVecOwn m.Block st dqSt stateBs ∗
                               SpqrByteVecOwn m.Block mg dqMsg msgBs ∗
                               m.Heap physAvail slotsAvail ∗ abortPre))) ?_
                        refine pure_sepConj_elim_left fun hab_bnd => ?_
                        let env : PanicEnv F K m d :=
                          { ext := ext, ab := ab
                            statesPanicPhys := statesPanicPhys, statesPanicSlots := statesPanicSlots
                            rkPanicPhys := rkPanicPhys, rkPanicSlots := rkPanicSlots
                            abortPre := abortPre, stateVecPtr := st
                            msgVecPtr := mg, sretPtr := sr
                            dqSt := dqSt, dqMsg := dqMsg, stateBs := stateBs, msgBs := msgBs
                            hab_al16 := hab_al16, hab_bnd := hab_bnd
                            call_decode := fun dq bs pa sa => by
                              iterate 10 apply Arm64EnvCtx.withCallFam_prev
                              exact Arm64EnvCtx.withCallFam_self ext0 1 1 _ (dq, bs, pa, sa)
                            call_memcpy := fun dq srcBs => by
                              iterate 9 apply Arm64EnvCtx.withCallFam_prev
                              exact Arm64EnvCtx.withCallFam_self ext1 2 2 _ (dq, srcBs)
                            call_chainFromPb := fun pb pa sa => by
                              iterate 8 apply Arm64EnvCtx.withCallFam_prev
                              exact Arm64EnvCtx.withCallFam_self ext2 3 1 _ (pb, pa, sa)
                            call_chainNew := fun dqAk ak dir cp pa sa => by
                              iterate 7 apply Arm64EnvCtx.withCallFam_prev
                              exact Arm64EnvCtx.withCallFam_self ext3 22 11 _ (dqAk, ak, dir, cp, pa, sa)
                            call_chainFrom := fun dqVn oc ov pa sa => by
                              iterate 6 apply Arm64EnvCtx.withCallFam_prev
                              exact Arm64EnvCtx.withCallFam_self ext4 13 5 _ (dqVn, oc, ov, pa, sa)
                            call_chainAddEpoch := fun ch ch' es pa sa => by
                              iterate 5 apply Arm64EnvCtx.withCallFam_prev
                              exact Arm64EnvCtx.withCallFam_self ext5 17 10 _ (ch, ch', es, pa, sa)
                            call_chainRecvKeyPanic := fun ch ep idx pa sa hok hsm => by
                              iterate 4 apply Arm64EnvCtx.withCallFam_prev
                              exact Or.inl ⟨rfl, rfl,
                                ⟨ch, ep, idx, pa, sa, ⟨_, _, _, _, _, hok, hsm⟩⟩, rfl⟩
                            call_msgDeser := fun dqRem ep rem pa sa => by
                              iterate 3 apply Arm64EnvCtx.withCallFam_prev
                              exact Arm64EnvCtx.withCallFam_self ext7 15 8 _ (dqRem, ep, rem, pa, sa)
                            call_statesFromPb := fun pb pa sa => by
                              iterate 2 apply Arm64EnvCtx.withCallFam_prev
                              exact Arm64EnvCtx.withCallFam_self ext8 16 9 _ (pb, pa, sa)
                            call_statesRecvOk := fun dqM st msg pa sa hbok => by
                              apply Arm64EnvCtx.withCallFam_prev
                              exact Or.inl ⟨rfl, rfl, ⟨dqM, st, msg, pa, sa, ⟨hbok⟩⟩, rfl⟩
                            call_statesRecvPanic := fun dqM st msg pa sa hbok hpan =>
                              Or.inl ⟨rfl, rfl, ⟨dqM, st, msg, pa, sa, ⟨hbok, hpan⟩⟩, rfl⟩ }
                        refine Entails.trans (by dsimp only [env]; sep_cancel : _ ⊢
                          ptsToUninit (env.ab 0) 4896 ∗ ptsToUninit env.sretPtr 0x30 ∗
                          SpqrByteVecOwn m.Block env.stateVecPtr env.dqSt env.stateBs ∗
                          SpqrByteVecOwn m.Block env.msgVecPtr env.dqMsg env.msgBs ∗
                          m.Heap physAvail slotsAvail ∗ env.abortPre) ?_
                        exact panic_entry_reaches env physAvail slotsAvail
                          hst_ne hst_al hst_bnd hmsg_ne hmsg_al hmsg_bnd hsret_ne hsret_al hsret_bnd
                          htight hmsg_lt hpan hphys hslots
                    | _ =>
                      dsimp only
                      exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
                  | _ =>
                    dsimp only
                    exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
              | _ =>
                dsimp only
                exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
            | _ =>
              dsimp only
              exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
        | _ =>
          dsimp only
          exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
      | _ =>
        dsimp only
        exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
  have hAbiTop := abiCallOk_of_fnSpecAt hFnTop
  have hSig0 : callConvToCallSig? cliSpqrTopRecv_cc (stackOf 100) .sysv = some topSig := rfl
  rw [toCallSpec_toAbiSpec_eq hSig0] at hAbiTop
  have hAbiTop' : AbiCallOk onExit (pl.atomAddr spqrRecvAtom.id) ctx
      (toAbiSpec cliSpqrTopRecv_cc (stackOf 100) topV4Spec) .sysv := hAbiTop
  rw [hpl.sym_recv]
  exact AbiCallOk.conseq (spec := toAbiSpec cliSpqrTopRecv_cc (stackOf 100) topV4Spec)
    (by dsimp only [toAbiSpec, spqrRecvPanicSpec, stackOf, spqrRecvPanicStackOf]; exact hstack)
    (fun rb => by
      dsimp only [spqrRecvPanicSpec, toAbiSpec, topV4Spec, readCallConvArgs, cliSpqrTopRecv_cc,
        List.map, Arm64Loc.readMachineRegs]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h8, hrest⟩ =>
        pure_sepConj_intro_left ⟨h8, h0, h1, hrest⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) hAbiTop'

end LibsignalBinary.Proofs.Cli.LinkSpqrPanics3
