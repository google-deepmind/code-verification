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
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.Gf16Accel
public import LibsignalBinary.Proofs.Spqr.InitApiDefs
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.MainExecStartup
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement
import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps
import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs
import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf
import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk
import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2
import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid
import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendCt
import LibsignalBinary.Proofs.Spqr.StatesRecv
import LibsignalBinary.Proofs.Spqr.MsgCodecDefs
import LibsignalBinary.Proofs.Spqr.TopApiDefs
import LibsignalBinary.Proofs.Spqr.TopApi
import LibsignalBinary.Proofs.Spqr.PoolAlloc1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc2a
import LibsignalBinary.Proofs.Spqr.PoolAlloc2c
import LibsignalBinary.Proofs.Spqr.PoolAlloc3b1
import LibsignalBinary.Proofs.Spqr.PoolAlloc3b
import LibsignalBinary.Proofs.Spqr.PoolAlloc3c1
import LibsignalBinary.Proofs.Spqr.PoolAlloc3c
import LibsignalBinary.Proofs.Spqr.PoolAlloc3d
import LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc3e
import LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc3f
import LibsignalBinary.Proofs.Spqr.PoolAlloc3g
import LibsignalBinary.Proofs.Spqr.PoolAlloc4
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a
import LibsignalBinary.Proofs.Spqr.PoolAlloc5b
import LibsignalBinary.Proofs.Spqr.PoolAlloc
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.Cli.MainExecStartup1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3

/-!
# Excuse-Free Pooled `spqr::recv` on `.noHeaderReceived` States (`SpqrRecvNoDecaps`)

Proves `cli_spqr_recv_noHdr_pool_of_nonProtocol` for `spqr::recv` restricted to
`SpqrRecvNoHdrDom` (any non-panicking `v1` `.noHeaderReceived` state — covering
all fresh `.b2a` PQXDH sessions as well as 1-message received states like
`bobSkippedSd0`, across any `msgBs`) **without** `SampleNttExcuseCtx` or
`mlkem768::decapsulate`, strictly inside `Tier1a/` with zero edits to
`LibsignalBinary/`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails GName MachineRegs Reaches SepPersistent
  SepProp StackBelow emp pers_dup ptsTo ptsToU8 ptsToU64 ptsToUninit
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim
  sepExists_intro sepExists_mono sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (
  CALLOC_ALLZEROP_ZERO_MAX Gib2IfacePred MallocngBlock MallocngHeapPAt
  MallocngIface callocNonOomSpec
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chunk Epoch Message MlKem States decodeState msgPreamble recv spqrAuthApi
  spqrDeps spqrHkdfWith spqrPolyApi stateVersion
)
open CryptoVerification.SignalSession (
  Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers (
  hmacPhysCost hmacSlotsCost libcruxHmacSha256VecSpec
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (
  abiCallOk_frame_conseq mallocngWithFrame
)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn spqrRecvSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrExtRoCtx SpqrFullLoadedCtx SpqrFullPlacement spqrLoaded_to_recvCodeCtx
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  LogFilterOff SpqrRecvCodeCtx SpqrRecvPlacement StatesWf
  ekSentCt1RecvRecvCt2ChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts ekSentCt1RecvRecvCt2ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedEkSentCt1ReceivedOwn StatesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  RecvResultOwn spqrRecvSpec statesRecvAtom statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvPhysNeed statesRecvSlotsNeed statesRecvStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendCt (
  arm_noHeaderReceived_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecv (statesRecvCt1AckByteSpec)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (
  messageOwnCt1AckByte_to_MessageOwn
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvBranchCost recvPhysNeed recvSlotsNeed recvStackNeed
  recvV1CoreCost
)
open LibsignalBinary.Proofs.Spqr.TopApi (spqr_recv_sym_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (
  SpqrPoolEnv SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS
  SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
  enter_spqrSharedPool exit_spqrSharedPool
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (
  SpqrPoolExtDeps SpqrPooledSiblingDeps authUpdateLe32Phys authUpdateLe32Slots
  calloc_mShared_ok mSharedOnce mSharedOnce_block mSharedOnce_heap
  mSharedOnce_heap_le_max mSharedSha mSharedSha_block mSharedSha_freeStackNeed
  mSharedSha_heap mSharedSha_mallocStackNeed
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a (
  mkSpqrRecvDepsOnce mkSpqrTopApiDepsOnce
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5b (
  SpqrSiblingBudgetsOk topStateTight_recv_budget_le
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliMkMallocngGib2 cliMkMallocngGib2Raw cliShaHwStorageInv
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliStartupPlacement_of_full
  cli_memcpy_uninit_of_nonProtocol cli_memmove_in_buf_of_nonProtocol
  cli_memmove_of_nonProtocol cli_memset_of_nonProtocol
  cli_memset_uninit_of_nonProtocol nonProtocol_to_calloc_allzerop
  nonProtocol_to_cryptoFull nonProtocol_to_panicHook nonProtocol_to_runtime
  nonProtocol_to_spqrExtRo nonProtocol_to_spqrFull nonProtocol_to_wire
)

/-! ## 1. Excuse-Free `.noHeaderReceived` Domain Predicate -/

/-- Decidable-friendly non-panicking `.noHeaderReceived` domain for `spqr::recv`
(serving all 9 Tier 1a receive-path disproofs without `SampleNttExcuseCtx`). -/
def SpqrRecvNoHdrDom (stBs msgBs : List (BitVec 8)) : Prop :=
  (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
    stBs msgBs).isPanic = false ∧
  match msgPreamble msgBs,
        decodeState (spqrDeps realCrypto.F realPqxdhPrims.K) stBs with
  | .ok mp, .ok pre =>
    let curVer : BitVec 8 := (stateVersion pre).toU8
    mp.version = curVer ∧ curVer ≠ 0#8 ∧
    (match pre.versionNegotiation with
     | some vn => ¬ (mp.version < vn.minVersion.truncate 8)
     | none => True) ∧
    (match pre.inner with
     | none => True
     | some pb =>
       match States.from_pb spqrPolyApi (spqrAuthApi realCrypto.F) pb with
       | .ok (.noHeaderReceived _) => True
       | .error _ => True
       | _ => False)
  | _, _ => True

/-- Vacuous panic-branch discharge under `SpqrRecvNoHdrDom`. -/
theorem spqr_recv_noHdr_not_panic {stBs msgBs : List (BitVec 8)}
    (hterm : SpqrRecvNoHdrDom stBs msgBs)
    (hpan : (recv (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic = true) : False := by
  rw [hterm.1] at hpan; cases hpan

/-! ## 2. Vacuous Discharges for Unreachable `decaps` & Non-`noHdr` Arms -/

private theorem abiCallOk_of_stackNeed_ge_2p64
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} (hsn : 2 ^ 64 ≤ spec.stackNeed) :
    AbiCallOk onExit entry ctx spec := fun rb cap _ hcap => by
  refine Reaches.mono_pre
    (P' := ⌜cap ≤ rb.sp.toNat⌝ ∗
      (ctx ∗ regsOwn rb ∗ ptsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
        spec.pre rb))
    (by unfold StackBelow; sep_perm)
    (Reaches.pure_left fun hle => False.elim (by have := rb.sp.isLt; omega))

private theorem ekSentCt1_vacuous {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl}
    (hheapMax : ∀ pa sa : Nat, m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id) ctx
      (ekSentCt1RecvRecvCt2ChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr
        dqChunk self ep chunk pa sa (MAX_MALLOC_REQ + 1) 0 0) :=
  fun rb cap _ _ => by
  dsimp only [ekSentCt1RecvRecvCt2ChunkSpec]
  refine Reaches.mono_pre
    (P' := ⌜MAX_MALLOC_REQ + 1 ≤ pa ∧ pa ≤ MAX_MALLOC_REQ⌝ ∗ emp)
    ?_ (Reaches.pure_left fun ⟨h1, h2⟩ => False.elim (by omega))
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = ep ∧ rb.x3 = chunkPtr ∧
      !(self.recv_ct2_chunk K ep chunk).isPanic ∧
      LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement.DecoderRecvWf
        self.receiving_ct2 ∧
      (self.uc.auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ ∨
        pa ≤ MAX_MALLOC_REQ) ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧
      chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
      MAX_MALLOC_REQ + 1 ≤ pa ∧ 0 ≤ sa⌝ ∗
    (m.Heap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsToUninit outPtr 0x1f8 ∗
      ChunkedEkSentCt1ReceivedOwn m.Block selfPtr .full self ∗
      LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn chunkPtr dqChunk chunk))) ?_
  refine pure_sepConj_elim_left
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, hge, _⟩ => ?_
  refine Entails.trans (AtomSep.sepConj_elim_left (m.Heap pa sa) _) ?_
  refine Entails.trans (hheapMax pa sa) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _).symm) ?_
  exact pure_sepConj_elim_left fun hle =>
    pure_sepConj_intro_left ⟨hge, hle⟩ Entails.rfl

private theorem statesRecv_nonNoHdr_vacuous {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl}
    (hheapMax : ∀ pa sa : Nat, m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (pa sa stackNeed : Nat) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg
        st msg emp emp pa sa (MAX_MALLOC_REQ + 1) 0 stackNeed) :=
  fun rb cap _ _ => by
  dsimp only [statesRecvCt1AckByteSpec]
  refine Reaches.mono_pre
    (P' := ⌜MAX_MALLOC_REQ + 1 ≤ pa ∧ pa ≤ MAX_MALLOC_REQ⌝ ∗ emp)
    ?_ (Reaches.pure_left fun ⟨h1, h2⟩ => False.elim (by omega))
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
      msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      !(st.recv K msg).isPanic ∧ MAX_MALLOC_REQ + 1 ≤ pa ∧ 0 ≤ sa⌝ ∗
    (m.Heap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      ptsToUninit outPtr 0x3c0 ∗ StatesOwn m.Block selfPtr .full st ∗
      LibsignalBinary.Proofs.Spqr.MsgCodecDefs.MessageOwnCt1AckByte
        msgPtr dqMsg msg ∗ emp))) ?_
  refine pure_sepConj_elim_left
    fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hge, _⟩ => ?_
  refine Entails.trans (AtomSep.sepConj_elim_left (m.Heap pa sa) _) ?_
  refine Entails.trans (hheapMax pa sa) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _).symm) ?_
  exact pure_sepConj_elim_left fun hle =>
    pure_sepConj_intro_left ⟨hge, hle⟩ Entails.rfl

private noncomputable def spqrChunkedContractsNoDecaps
    {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (hheapMax : ∀ pa sa : Nat, m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝) :
    SpqrChunkedRecvContracts F K onExit pl ctx m where
  ct2NextSN := LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf.ct2NextStackNeed deps
  ct1RecvEkSN := LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk.ct1RecvEkStackNeed deps
  sendCt2PN := LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2.sendCt2PhysNeed deps
  sendCt2SlN := LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2.sendCt2SlotsNeed deps
  sendCt2SN := LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2.sendCt2StackNeed deps
  sendCt2EncPN := LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf.sendCt2EncPhysNeed deps
  sendCt2EncSlN := LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf.sendCt2EncSlotsNeed deps
  sendCt2EncSN := LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf.sendCt2EncStackNeed deps
  ekRecvAckPN := LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ekRecvAckPhysNeed deps
  ekRecvAckSlN := LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ekRecvAckSlotsNeed deps
  ekRecvAckSN := LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ekRecvAckStackNeed deps
  ct1AckPN := LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ct1AckPhysNeed deps
  ct1AckSlN := LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ct1AckSlotsNeed deps
  ct1AckSN := LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ct1AckStackNeed deps
  noHdrPN := LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr.noHdrPhysNeed deps
  noHdrSlN := LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr.noHdrSlotsNeed deps
  noHdrSN := LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr.noHdrStackNeed deps
  keysSampledPN := LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.keysSampledPhysNeed deps
  keysSampledSlN := LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.keysSampledSlotsNeed deps
  keysSampledSN := LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.keysSampledStackNeed deps
  hdrSentPN := LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent.hdrSentPhysNeed deps
  hdrSentSlN := LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent.hdrSentSlotsNeed deps
  hdrSentSN := LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent.hdrSentStackNeed deps
  ct1RecvPN := LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.ct1RecvPhysNeed deps
  ct1RecvSlN := LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.ct1RecvSlotsNeed deps
  ct1RecvSN := LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.ct1RecvStackNeed deps
  ekSentCt1PN := fun _ => MAX_MALLOC_REQ + 1
  ekSentCt1SlN := fun _ => 0
  ekSentCt1SN := 0
  ct2_next_ok o s self ep r pa sa :=
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf.ct2_sampled_recv_next_epoch_ok
      hpl hctx deps o s self ep r pa sa
  ct1_recv_ek_ok o s e self ep ek pa sa :=
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk.ct1_sent_recv_ek_ok
      hpl hctx deps o s e self ep ek pa sa
  send_ct2_ok o s self r dqL lv pa sa :=
    LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2.ct1_sent_ek_recv_send_ct2_ok
      hpl hctx deps o s self r dqL lv pa sa
  send_ct2_enc_ok o c mp dqC dqM ct2 mac enc pa sa hc hm :=
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf.send_ct2_encoder_ok
      hpl hctx deps o c mp dqC dqM ct2 mac enc pa sa hc hm
  ek_recv_ack_ok o s self ep r dqL lv pa sa :=
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ek_recv_ct1_sampled_recv_ct1_ack_ok
      hpl hctx deps o s self ep r dqL lv pa sa
  ct1_ack_ok o s cp dqC self ep ch dqL lv pa sa :=
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ct1_ack_recv_ek_chunk_ok
      hpl hctx deps o s cp dqC self ep ch dqL lv pa sa
  no_hdr_ok o s cp dqC self ep ch pa sa :=
    LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr.no_hdr_recv_hdr_chunk_ok
      hpl hctx deps o s cp dqC self ep ch pa sa
  keys_sampled_ok o s cp dqC self ep ch r pa sa :=
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.keys_sampled_recv_ct1_chunk_ok
      hpl hctx deps o s cp dqC self ep ch r pa sa
  hdr_sent_ok o s cp dqC self ep ch r pa sa :=
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent.header_sent_recv_ct1_chunk_ok
      hpl hctx deps o s cp dqC self ep ch r pa sa
  ct1_recv_ok o s cp dqC self ep ch r pa sa :=
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.ct1_recv_recv_ct2_chunk_ok
      hpl hctx deps o s cp dqC self ep ch r pa sa
  ek_sent_ct1_ok o s cp dqC self ep ch pa sa :=
    ekSentCt1_vacuous hheapMax o s cp dqC self ep ch pa sa

private def noHdrStatesPhys {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (c : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (st : States spqrPolyApi (spqrAuthApi F)) : Nat :=
  match st with
  | .noHeaderReceived _ => statesRecvPhysNeed deps c st
  | _ => MAX_MALLOC_REQ + 1

private def noHdrStatesSlots {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (c : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (st : States spqrPolyApi (spqrAuthApi F)) : Nat :=
  match st with
  | .noHeaderReceived _ => statesRecvSlotsNeed deps c st
  | _ => 0

private theorem states_recv_noHdr_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrFullPlacement pl) (deps : SpqrRecvDeps F K onExit pl ctx m)
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hheapMax : ∀ pa sa : Nat, m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (pa sa : Nat) (hwf : StatesWf st) :
    let hrc := spqrLoaded_to_recvCodeCtx hctx hro
    let c := spqrChunkedContractsNoDecaps hpl.recv hrc deps hheapMax
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvCt1AckByteSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg
        st msg emp emp pa sa (noHdrStatesPhys deps c st)
        (noHdrStatesSlots deps c st) (statesRecvStackNeed deps c)) := by
  intro hrc c
  cases st with
  | noHeaderReceived s =>
    dsimp only [noHdrStatesPhys, noHdrStatesSlots]
    have hok := arm_noHeaderReceived_ok deps c outPtr selfPtr msgPtr dqMsg
      .discarded 0#64 s msg pa sa hrc hpl.recv hwf
    intro rb cap hsp hneed
    have hctx_log : ctx ⊢ ctx ∗ LogFilterOff pl .discarded 0#64 := by
      conv_lhs => rw [pers_dup ctx]
      refine sepConj_mono_right _ (Entails.trans hlog ?_)
      unfold SpqrMaxLogOffCtx LogFilterOff
      exact pure_sepConj_intro_left (by decide) Entails.rfl
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hok rb cap hsp hneed))
    · refine Entails.trans (sepConj_mono_left _ hctx_log) ?_
      dsimp only [statesRecvCt1AckByteSpec, statesRecvSpec]
      rw [sepConj_emp]
      sep_rw [messageOwnCt1AckByte_to_MessageOwn msgPtr dqMsg msg]
      sep_perm
    · intro _
      refine sepConj_mono_right _ (sepExists_mono fun _ => ?_)
      refine sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [statesRecvCt1AckByteSpec, statesRecvSpec]
      refine sepExists_mono fun _ => sepExists_mono fun _ => ?_
      refine sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      rw [sepConj_emp]
      exact AtomSep.sepConj_elim_left _ _
  | _ =>
    exact statesRecv_nonNoHdr_vacuous hheapMax outPtr selfPtr msgPtr dqMsg
      _ msg pa sa _

/-! ## 3. Concrete Excuse-Free `.gib2` Pool Assembly & Budget Congruence -/

section PoolNoDecaps

variable {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
  {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr)
  (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
    sp0 i Q phdrAddr phnum γ).Ctx)

private def poolEnv :
    SpqrPoolEnv (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx γ where
  hplM := hfull.mallocng
  muslDeps := LibsignalBinary.Proofs.Cli.MainExecStartup1.cliMuslAllocDepsGib2
    _ hfull.cliAll hfull.extra.sym_errno
  auxvPtr := AtomSep.Process.execveAuxvPtr sp0
    (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i)
  pairs := LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentAuxvEntries
    (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i)
    phdrAddr 56 phnum entryAddr
  randPtr := LibsignalBinary.Proofs.Runtime.StartupCli.Defs.transparentRandomAddr
    (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i)
  rand16 := (LibsignalBinary.Proofs.Cli.MainExecStartup1.cliInputs0 i).init.auxv.randomBytes
  secureByte := 0#8
  hplR := hfull.runtime
  hrt := nonProtocol_to_runtime hstat
  hm := hm

private theorem hmac_mShared_ok (gid0 ma0 m0 paFloor saFloor : Nat)
    (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac)
    (key data : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let env := poolEnv hfull i Q sp0 γ hstat hm
    AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Spqr.Defs.extLibcruxHmacSym) ctx
      (LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps.libcruxHmacSha256CallSpec
        realCrypto.F (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) sretPtr keyPtr dataPtr dqKey dqData key data
        pa sa hmacPhysCost hmacSlotsCost 5152) := by
  intro onExit env
  let mS := env.mShared gid0 ma0 m0 paFloor saFloor
  have ⟨hcalloc_c, hallzerop_c⟩ := nonProtocol_to_calloc_allzerop hstat
  have hvec := (LibsignalBinary.Proofs.Crypto.Top.crypto_full_satisfies
      hfull.cryptoFull).sym.libcrux_hmac_sha256_vec_ok
    mS sretPtr keyPtr dqKey key dataPtr dqData data (some 32#64)
    CALLOC_ALLZEROP_ZERO_MAX pa sa 4928 (by decide) env.hplR
    (Entails.trans (nonProtocol_to_cryptoFull hstat)
      (LibsignalBinary.Proofs.Crypto.BundleSpec.cryptoFullLoadedCtx_sym pl))
    env.hrt (env.hmShared gid0 ma0 m0 paFloor saFloor)
    (calloc_mShared_ok env hfull.cliAll.mallocngExt hcalloc_c hallzerop_c
      (cli_memset_uninit_of_nonProtocol hfull hstat)
      gid0 ma0 m0 paFloor saFloor pa sa)
  change AbiCallOk onExit
    (pl.symAddr LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers.libcruxHmacSym)
    ctx _
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps.libcruxHmacSha256CallSpec]
  sym_open_inv as
    ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx8, hk32, hd32, hkb, hdb, hsr_al,
     hsr24, hpa, hsa⟩
  have hx5_1 : rb.x5.truncate 32 &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq (by
    have h8 : rb.x5.toNat % 256 = 1 := by
      simpa [BitVec.truncate, BitVec.toNat_setWidth] using
        congrArg BitVec.toNat hx5
    change (rb.x5.toNat % 2 ^ 32) &&& 1 = 1
    rw [Nat.and_one_is_mod]; omega)
  refine Reaches.conseq ?_ (fun _ => ?_)
    (hvec rb 5152 hsp (by
      dsimp [libcruxHmacSha256VecSpec]
      rw [SpqrPoolEnv.mShared_mallocStackNeed, SpqrPoolEnv.mShared_freeStackNeed]
      decide))
  · dsimp only [libcruxHmacSha256VecSpec,
      LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers.libcruxHmacSha256Spec,
      LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers.EncodeTagOpt]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, hx1,
        by rw [hx2, BitVec.toNat_ofNat,
             Nat.mod_eq_of_lt (Nat.lt_trans hk32 (by decide))],
        hk32, hkb, hx3,
        by rw [hx4, BitVec.toNat_ofNat,
             Nat.mod_eq_of_lt (Nat.lt_trans hd32 (by decide))],
        hd32, hdb, ⟨hx5_1, hx6⟩, hx8, hsr_al, hsr24, hpa, hsa⟩ Entails.rfl)))
  · refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [libcruxHmacSha256VecSpec,
      LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers.hmacTagOutLen, realCrypto]
    rw [SpqrPoolEnv.mShared_block,
      LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge.sha256CompressState_eq_spqrSha256Compress]
    refine sepExists_elim fun outPtr =>
      pure_sepConj_elim_left fun ⟨honz, _, _, hobnd⟩ => ?_
    let tagBs := (CryptoGames.HMAC.hmacWith
      CryptoVerification.LibsignalSpqrV1.sha256Compress key data).take 32
    have htag32 : tagBs.length = 32 := by
      rw [List.length_take,
        LibsignalBinary.Proofs.Crypto.Sha2.HaclPure.hmacWith_length]
      decide
    refine Entails.trans ?_ (sepExists_intro _ (pa - hmacPhysCost))
    refine Entails.trans ?_ (sepExists_intro _ (sa - hmacSlotsCost))
    have hpack :
        (ptsToU64 sretPtr .full 32#64 ∗ ptsToU64 (sretPtr + 8#64) .full outPtr ∗
          ptsToU64 (sretPtr + 16#64) .full 32#64 ∗ ptsTo outPtr .full tagBs ∗
          ptsToUninit (outPtr + 32#64) 0 ∗ MallocngBlock γ outPtr 32) ⊢
          SpqrByteVecOwn (MallocngBlock γ) sretPtr .full tagBs := by
      unfold SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ 32)
      refine Entails.trans ?_ (sepExists_intro _ outPtr)
      simp only [htag32, show ¬(32 = 0) by decide, ↓reduceIte, Nat.sub_self]
      exact pure_sepConj_intro_left ⟨hsr24, Nat.le_refl 32, by decide,
        honz, hobnd⟩ (by sep_perm)
    exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩
      (Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hpack) (by sep_perm)))

private def poolExtDepsNoDecaps (hrt : RuntimeSatisfiesModule pl)
    (hplRtFmt : CliRuntimeFmtPlacement pl) (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl) :
    SpqrPoolExtDeps realCrypto.F realPqxdhPrims.K
      (poolEnv hfull i Q sp0 γ hstat hm) (cliShaHwStorageInv pl) :=
  let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
  let env := poolEnv hfull i Q sp0 γ hstat hm
  let cf := LibsignalBinary.Proofs.Crypto.Top.crypto_full_satisfies hfull.cryptoFull
  let hinc768 := Entails.trans
    (Entails.trans (nonProtocol_to_cryptoFull hstat)
      (LibsignalBinary.Proofs.Crypto.BundleSpec.cryptoFullLoadedCtx_mlkem pl))
    (LibsignalBinary.Proofs.Crypto.MlKem.Top.mlkemLoadedCtx_inc768 pl)
  let hspqr := nonProtocol_to_spqrFull hstat
  let ⟨hcalloc_c, hallzerop_c⟩ := nonProtocol_to_calloc_allzerop hstat
  let hmemsetU := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hstat
  let hcomp := LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3.cli_sha256_compress_spqr_ok
    hfull i Q sp0 γ hstat hm
  { compressSN := 208, validatePkSN := 5824, encaps2SN := 6128, decapsSN := 2 ^ 64
    fmtPhys := LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt.fmtInnerU8Phys
    fmtSlots := LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt.fmtInnerU8Slots
    fmtSN := 16384, allocZeroedSN := 4928, hmacSN := 5152, authUpdateSN := 13088
    authUpdatePhys := authUpdateLe32Phys
    authUpdateSlots := fun _ => authUpdateLe32Slots
    auth_update_phys_ge :=
      LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.authUpdateLe32Phys_ge_32
    compress_ok := hcomp
    validate_pk_ok := fun hdrP ekP dqH dqE hdr ek =>
      cf.mlkem.inc768.validate_pk_call_ok hinc768 5824 hdrP ekP dqH dqE hdr ek
        (Nat.le_refl _)
    encaps2_ok := fun esP ekP srP dqEs dqEk esV ekV =>
      cf.mlkem.inc768.encaps2_call_ok hinc768 6128 esP ekP srP dqEs dqEk esV ekV
        (Nat.le_refl _)
    decaps_ok := fun _ _ _ _ _ _ _ _ _ _ =>
      abiCallOk_of_stackNeed_ge_2p64 (Nat.le_refl _)
    fmt_u8_shared_ok := fun g m1 m2 pf sf argsP valP srP val pa sa => by
      have hms := SpqrPoolEnv.mShared_mallocStackNeed env g m1 m2 pf sf
      have hrs := SpqrPoolEnv.mShared_reallocStackNeed env g m1 m2 pf sf
      exact LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt.alloc_fmt_format_inner_u8_ok
        (env.mShared g m1 m2 pf sf) argsP valP srP .full val pa sa 16384
        (by dsimp only [LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt.fmtInnerU8Stack,
              LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1.allocCliWriteStrStack]
            rw [hms, hrs]; decide)
        ⟨by rw [hrs]; decide, by rw [hms, hrs]; decide⟩
        hplRtFmt hrt hfull.panicHook
        (LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.panicHookExtraPlacement_of_full hfull)
        env.hrt hctxRtFmt (nonProtocol_to_panicHook hstat)
        (Entails.trans hspqr (by extract_loaded_ctx))
        (env.hmShared g m1 m2 pf sf)
    alloc_zeroed_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.rust_alloc_zeroed_callout_mShared_ok
        env hfull.cliAll.mallocngExt hcalloc_c hallzerop_c hmemsetU g m1 m2 pf sf
    hmac_shared_ok := hmac_mShared_ok hfull i Q sp0 γ hstat hm
    auth_update_shared_ok := fun g m1 m2 pf sf selfP kP dqK auth ep k pa sa hk32 =>
      let mSha := mSharedSha env (cliShaHwStorageInv pl) g m1 m2 pf sf
      let hmS := env.hmShared g m1 m2 pf sf
      let hkdf : LibsignalBinary.Proofs.Spqr.KdfAuthDefs.SpqrKdfAuthExtDeps
          realCrypto.F onExit pl ctx mSha 4880 4928 1680 208 :=
        { shim_ok :=
            LibsignalBinary.Proofs.Runtime.AllocShims.rust_no_alloc_shim_in_runtime_ctx
              env.hplR env.hrt
          alloc_ok := fun a s =>
            mSharedSha_mallocStackNeed env (cliShaHwStorageInv pl) g m1 m2 pf sf ▸
            LibsignalBinary.Proofs.Runtime.AllocShims.rust_alloc_in_runtime_ctx
              mSha a s env.hplR env.hrt hmS
          alloc_zeroed_ok := fun a s =>
            LibsignalBinary.Proofs.Runtime.AllocShims.rust_alloc_zeroed_in_runtime_ctx
              mSha.Heap mSha.Block CALLOC_ALLZEROP_ZERO_MAX a s 4928 env.hplR env.hrt
              (abiCallOk_frame_conseq (cliShaHwStorageInv pl)
                (calloc_mShared_ok env hfull.cliAll.mallocngExt hcalloc_c
                  hallzerop_c hmemsetU g m1 m2 pf sf a s)
                (Nat.le_refl _)
                (fun _ => by
                  dsimp only [VerifiedLibraries.RustStd.callocNonOomSpec,
                    callocNonOomSpec, mSha, mSharedSha_heap, mSharedSha_block]
                  sep_perm)
                (fun _ _ => by
                  dsimp only [VerifiedLibraries.RustStd.callocNonOomSpec,
                    callocNonOomSpec, mSha, mSharedSha_heap, mSharedSha_block]
                  sep_perm))
          dealloc_ok := fun p r a s =>
            mSharedSha_freeStackNeed env (cliShaHwStorageInv pl) g m1 m2 pf sf ▸
            LibsignalBinary.Proofs.Runtime.AllocShims.rust_dealloc_block_in_runtime_ctx
              mSha p r a s env.hplR env.hrt hmS
          memcpy_ok := cli_memcpy_uninit_of_nonProtocol hfull hstat
          memset_ok := cli_memset_of_nonProtocol hfull hstat
          compress_ok :=
            LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.compress_mSharedSha_ok
              env (cliShaHwStorageInv pl) hcomp g m1 m2 pf sf }
      LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.auth_update_le32_sym_ok
        hfull.spqrFull hspqr (nonProtocol_to_spqrExtRo hstat) hkdf
        selfP kP dqK auth ep k pa sa hk32 }

private noncomputable def poolSibDeps (lseFlag : BitVec 8)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag) :
    SpqrPooledSiblingDeps (poolEnv hfull i Q sp0 γ hstat hm)
      (cliShaHwStorageInv pl) :=
  let env := poolEnv hfull i Q sp0 γ hstat hm
  let hspqr := nonProtocol_to_spqrFull hstat
  let hmemsetU := cli_memset_uninit_of_nonProtocol hfull hstat
  let hmemmoveB := cli_memmove_in_buf_of_nonProtocol hfull hstat
  { decodeSN := LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolSN
    decodePhys := LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolPhys
      realCrypto.F realPqxdhPrims.K
    decodeSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolSlots
      realCrypto.F realPqxdhPrims.K
    encodeBytesSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3b1.polyEncodeBytesPoolSN
    encodeBytesPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3b1.polyEncodeBytesPoolPhys
    encodeBytesSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3b1.polyEncodeBytesPoolSlots
    addChunkSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3c1.polyAddChunkPoolSN
    addChunkPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3c1.polyAddChunkPoolPhys
    addChunkSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3c1.polyAddChunkPoolSlots
    decodedMsgSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3g.polyDecodedMsgPoolSN 32
    decodedMsgPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3g.polyDecodedMsgPoolPhys
    decodedMsgSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3g.polyDecodedMsgPoolSlots
    encFromPbSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolSN
    encFromPbPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolPhys
    encFromPbSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolSlots
    decFromPbSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolSN
    decFromPbPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolPhys
    decFromPbSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolSlots
    encIntoPbSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolSN
    encIntoPbPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolPhys
    encIntoPbSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolSlots
    decIntoPbSN := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolSN
    decIntoPbPhys := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolPhys
    decIntoPbSlots := LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolSlots
    decode_state_shared_ok :=
      LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqr_decode_state_shared_sym_ok
        realCrypto.F realPqxdhPrims.K
        { env := env, hpl := hfull.spqrFull, hctx := hspqr,
          hro := nonProtocol_to_spqrExtRo hstat, hplW := hfull.wire,
          hwctx := nonProtocol_to_wire hstat }
    poly_encode_bytes_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3b.poly_encode_bytes_shared_ok
        env g m1 m2 pf sf hfull.spqrFull hspqr
    poly_add_chunk_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3c.poly_add_chunk_shared_ok
        env g m1 m2 pf sf hfull.spqrFull hspqr hmemmoveB
    poly_decoded_msg_once_ok := fun g m1 m2 pf sf selfP srP dqD dec optMsg pa sa =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc5a1.poly_decoded_msg_mSharedOnce_sha_ok
        env (cliShaHwStorageInv pl) g m1 m2 pf sf selfP srP dqD dec optMsg
        pa sa _ _ _
        (LibsignalBinary.Proofs.Spqr.PoolAlloc3g.poly_decoded_msg_mSharedOnce_ok
          env g m1 m2 pf sf hfull.spqrFull hspqr hmemsetU hmemmoveB
          (pl.symAddr "__aarch64_have_lse_atomics") lseFlag 32 hlse
          (LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes.cli_spqrCpuInitDeps_of_nonProtocol
            hfull i Q sp0 γ .discarded lseFlag hstat hm)
          selfP srP dqD dec optMsg pa sa)
    poly_enc_from_pb_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3e.poly_encoder_from_pb_shared_ok
        env g m1 m2 pf sf hfull.spqrFull hspqr hmemsetU hmemmoveB
    poly_dec_from_pb_shared_ok := fun g m1 m2 pf sf =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3f.poly_decoder_from_pb_shared_ok
        env g m1 m2 pf sf hfull.spqrFull hspqr hmemsetU hmemmoveB
    poly_enc_into_pb_shared_ok := fun g m1 m2 pf sf oP sP enc pa sa _ _ _ _ =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3d.poly_encoder_into_pb_shared_ok
        env g m1 m2 pf sf hfull.spqrFull hspqr oP sP enc pa sa
    poly_dec_into_pb_shared_ok := fun g m1 m2 pf sf oP sP dec pa sa _ _ _ _ =>
      LibsignalBinary.Proofs.Spqr.PoolAlloc3d.poly_decoder_into_pb_shared_ok
        env g m1 m2 pf sf hfull.spqrFull hspqr oP sP dec pa sa }

private theorem poolSibBudgetsOk (lseFlag : BitVec 8)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag) :
    SpqrSiblingBudgetsOk realCrypto.F realPqxdhPrims.K
      (poolSibDeps hfull i Q sp0 γ hstat hm lseFlag hlse) where
  decode_phys_le :=
    LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolPhys_le
      realCrypto.F realPqxdhPrims.K
  decode_slots_le :=
    LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolSlots_le
      realCrypto.F realPqxdhPrims.K
  encFromPb_phys_le :=
    LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolPhys_le
  encFromPb_slots_le :=
    LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolSlots_le
  decFromPb_phys_le pb h :=
    LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolPhys_le pb (Or.inr h)
  decFromPb_slots_le pb h :=
    LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolSlots_le pb (Or.inr h)
  encIntoPb_phys_le :=
    LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolPhys_le
  encIntoPb_slots_le :=
    LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolSlots_le
  decIntoPb_phys_le :=
    LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolPhys_le
  decIntoPb_slots_le :=
    LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolSlots_le

private theorem recvBranchCost_noHdrDom_congr (stBs msgBs : List (BitVec 8))
    (hdom : SpqrRecvNoHdrDom stBs msgBs)
    (decodeCost encCost initInnerCost msgDeserCost statesFromPbCost
     statesRecvCost1 statesRecvCost2 statesIntoPbCost chainFromPbCost
     chainNewCost chainFromCost chainIntoPbCost chainAddEpochCost
     chainRecvKeyCost)
    (hnoHdr : ∀ s m,
      statesRecvCost1 (.noHeaderReceived s) m =
      statesRecvCost2 (.noHeaderReceived s) m) :
    recvBranchCost realCrypto.F realPqxdhPrims.K decodeCost encCost
        initInnerCost msgDeserCost statesFromPbCost statesRecvCost1
        statesIntoPbCost chainFromPbCost chainNewCost chainFromCost
        chainIntoPbCost chainAddEpochCost chainRecvKeyCost stBs msgBs =
      recvBranchCost realCrypto.F realPqxdhPrims.K decodeCost encCost
        initInnerCost msgDeserCost statesFromPbCost statesRecvCost2
        statesIntoPbCost chainFromPbCost chainNewCost chainFromCost
        chainIntoPbCost chainAddEpochCost chainRecvKeyCost stBs msgBs := by
  have hd := hdom.2
  unfold recvBranchCost
  cases hmp : msgPreamble msgBs with
  | error _ => rfl
  | ok mp =>
    rw [hmp] at hd
    cases hdec : decodeState (spqrDeps realCrypto.F realPqxdhPrims.K) stBs with
    | error _ => rfl
    | ok pre =>
      rw [hdec] at hd
      dsimp only at hd ⊢
      rcases hd with ⟨hver, hcurNz, hmin, hinner⟩
      have hmin_f : ¬ (mp.version <
          (match pre.versionNegotiation with
           | some vn => (vn.minVersion.truncate 8, true)
           | none => ((stateVersion pre).toU8, (stateVersion pre).toU8 == 0#8)).1) := by
        cases hvn : pre.versionNegotiation with
        | some vn => rw [hvn] at hmin; exact hmin
        | none => dsimp only; rw [hver]; exact BitVec.lt_irrefl _
      have hne_f : (mp.version != (stateVersion pre).toU8) = false := by
        rw [hver]; simp
      have hzero_f : ((stateVersion pre).toU8 == 0#8) = false :=
        beq_false_of_ne hcurNz
      have hgt_f : ¬ (mp.version > (stateVersion pre).toU8) := by
        rw [hver]; exact BitVec.lt_irrefl _
      have heq_t : (mp.version == (stateVersion pre).toU8) = true := by
        rw [hver]; simp
      simp only [hne_f, Bool.false_and, hzero_f, hgt_f, heq_t,
        Bool.false_eq_true, ↓reduceIte]
      unfold recvV1CoreCost
      cases hin : pre.inner with
      | none => rfl
      | some pb =>
        rw [hin] at hinner
        dsimp only at hinner ⊢
        cases Message.deserialize spqrPolyApi mp.epoch mp.remaining with
        | error _ => rfl
        | ok sckaMsg =>
          dsimp only
          cases hfp : States.from_pb spqrPolyApi (spqrAuthApi realCrypto.F) pb with
          | error _ => rfl
          | ok st0 =>
            rw [hfp] at hinner
            cases st0 with
            | noHeaderReceived s => dsimp only; rw [hnoHdr s sckaMsg]
            | _ => exact False.elim hinner

private theorem maxUpTo_le {f : Nat → Nat} {c : Nat} :
    ∀ n, (∀ k ≤ n, f k ≤ c) →
      LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase.maxUpTo f n ≤ c
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h =>
    Nat.max_le.mpr ⟨maxUpTo_le n (fun k hk => h k (Nat.le_succ_of_le hk)),
      h (n + 1) (Nat.le_refl _)⟩

private theorem statesRecv_cost_le_noDecaps
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    {env : SpqrPoolEnv onExit pl ctx γ} {shaInv : SepProp}
    {F : ShaCompress} {K : MlKem}
    (hpl : LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrFullPlacement pl)
    (hctx : ctx ⊢ LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrExtRoCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv)
    (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit
      (pl.symAddr LibsignalBinary.Proofs.Spqr.Defs.extMemsetSym) ctx
      (VerifiedLibraries.MuslRust.memsetSpec oldBs))
    (g m1 m2 pf sf : Nat)
    (hc : sib.encodeBytesPhys = LibsignalBinary.Proofs.Spqr.PoolAlloc3b1.polyEncodeBytesPoolPhys ∧
      sib.encodeBytesSlots = LibsignalBinary.Proofs.Spqr.PoolAlloc3b1.polyEncodeBytesPoolSlots ∧
      sib.addChunkPhys = LibsignalBinary.Proofs.Spqr.PoolAlloc3c1.polyAddChunkPoolPhys ∧
      sib.addChunkSlots = LibsignalBinary.Proofs.Spqr.PoolAlloc3c1.polyAddChunkPoolSlots ∧
      sib.decodedMsgPhys = LibsignalBinary.Proofs.Spqr.PoolAlloc3g.polyDecodedMsgPoolPhys ∧
      sib.decodedMsgSlots = LibsignalBinary.Proofs.Spqr.PoolAlloc3g.polyDecodedMsgPoolSlots ∧
      ext.authUpdatePhys = authUpdateLe32Phys ∧
      ext.authUpdateSlots = (fun _ => authUpdateLe32Slots))
    {st : States spqrPolyApi (spqrAuthApi F)}
    (hbok : CryptoVerification.SpqrV1Sync.SendTotal.BOkTight st) :
    let rdeps := mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset g m1 m2 pf sf
    LibsignalBinary.Proofs.Spqr.StatesRecv.spqrStatesRecvPhysNeed
      hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro) rdeps st ≤ 18000000 ∧
    LibsignalBinary.Proofs.Spqr.StatesRecv.spqrStatesRecvSlotsNeed
      hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro) rdeps st ≤ 6000 := by
  intro rdeps
  rcases hbok with ⟨hb, _⟩
  rcases hc with ⟨heb_p, heb_s, hac_p, hac_s, hdm_p, hdm_s, hau_p, hau_s⟩
  cases st <;> dsimp only [
    LibsignalBinary.Proofs.Spqr.StatesRecv.spqrStatesRecvPhysNeed,
    LibsignalBinary.Proofs.Spqr.StatesRecv.spqrStatesRecvSlotsNeed,
    statesRecvPhysNeed, statesRecvSlotsNeed,
    LibsignalBinary.Proofs.Spqr.StatesRecv.spqrChunkedRecvContracts,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.keysSampledPhysNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.keysSampledSlotsNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent.hdrSentPhysNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent.hdrSentSlotsNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.ct1RecvPhysNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.ct1RecvSlotsNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2.ekSentCt1PhysNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2.ekSentCt1SlotsNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr.noHdrPhysNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr.noHdrSlotsNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2.sendCt2PhysNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2.sendCt2SlotsNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf.sendCt2EncPhysNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf.sendCt2EncSlotsNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ekRecvAckPhysNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck.ekRecvAckPhysNeedOf,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ekRecvAckSlotsNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck.ekRecvAckSlotsNeedOf,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ct1AckPhysNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ct1AckPhysNeedOf,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ct1AckSlotsNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ct1AckSlotsNeedOf,
    rdeps, mkSpqrRecvDepsOnce] <;>
    try exact ⟨by decide, by decide⟩
  · rw [hac_p, hac_s, heb_p, heb_s, hb.2.1.2]; exact ⟨by decide, by decide⟩
  · rw [hac_p, hac_s, hdm_p, hdm_s, hb.2.2.2.1]; exact ⟨by decide, by decide⟩
  · rw [hac_p, hac_s]; exact ⟨by decide, by decide⟩
  · rw [hac_p, hac_s, hdm_p, hdm_s, hau_p, hau_s, hb.2.2.1]
    dsimp only [authUpdateLe32Phys]; rw [hb.1.1]
    have hrP : LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase.maxUpTo
        VerifiedLibraries.Mallocng.Pure.reallocPhysCost 2174 ≤ 235424 :=
      maxUpTo_le 2174 fun k hk => by
        simp only [VerifiedLibraries.Mallocng.Pure.reallocPhysCost,
          VerifiedLibraries.Mallocng.Pure.mallocPhysCost,
          Nat.lt_of_le_of_lt hk
            (by decide : 2174 < VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD),
          ↓reduceIte]
        exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
    have hrS : LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase.maxUpTo
        VerifiedLibraries.Mallocng.Pure.reallocSlotsCost 2174 ≤ 36 :=
      maxUpTo_le 2174 fun _ _ => by
        dsimp only [VerifiedLibraries.Mallocng.Pure.reallocSlotsCost,
          VerifiedLibraries.Mallocng.Pure.mallocSlotsCost]
        split <;> omega
    exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_left hrP _) _) _) _) (by decide),
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_left hrS _) _) _) _) (by decide)⟩
  · rw [hac_p, hac_s, hdm_p, hdm_s, hb.2.1]; exact ⟨by decide, by decide⟩
  · rw [hac_p, hac_s, hdm_p, hdm_s, heb_p, heb_s, hb.2.2.2.1, hb.2.1.2.2]
    exact ⟨by decide, by decide⟩
  · rw [heb_p, heb_s, hb.2.1.2.1]; exact ⟨by decide, by decide⟩
  · rw [hac_p, hac_s, hdm_p, hdm_s, heb_p, heb_s, hb.2.2.1, hb.2.1.2.2]
    exact ⟨by decide, by decide⟩

private theorem recvStackNeed_noDecaps_le
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    {env : SpqrPoolEnv onExit pl ctx γ} {shaInv : SepProp}
    {F : ShaCompress} {K : MlKem}
    (hpl : LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrFullPlacement pl)
    (hctx : ctx ⊢ LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrExtRoCtx pl)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv)
    (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit
      (pl.symAddr LibsignalBinary.Proofs.Spqr.Defs.extMemsetSym) ctx
      (VerifiedLibraries.MuslRust.memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx
      (VerifiedLibraries.MuslRust.memmoveSpec .full dstBs srcBs))
    (g m1 m2 pf sf : Nat)
    (hsn : sib.decodeSN = LibsignalBinary.Proofs.Spqr.PoolAlloc4.spqrDecodeStatePoolSN ∧
      sib.encodeBytesSN = LibsignalBinary.Proofs.Spqr.PoolAlloc3b1.polyEncodeBytesPoolSN ∧
      sib.addChunkSN = LibsignalBinary.Proofs.Spqr.PoolAlloc3c1.polyAddChunkPoolSN ∧
      sib.decodedMsgSN = LibsignalBinary.Proofs.Spqr.PoolAlloc3g.polyDecodedMsgPoolSN 32 ∧
      sib.encFromPbSN = LibsignalBinary.Proofs.Spqr.PoolAlloc3e1a.polyEncFromPbPoolSN ∧
      sib.decFromPbSN = LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a.polyDecFromPbPoolSN ∧
      sib.encIntoPbSN = LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyEncIntoPbPoolSN ∧
      sib.decIntoPbSN = LibsignalBinary.Proofs.Spqr.PoolAlloc3d.polyDecIntoPbPoolSN ∧
      ext.compressSN = 208 ∧ ext.validatePkSN = 5824 ∧ ext.encaps2SN = 6128 ∧
      ext.fmtSN = 16384 ∧ ext.allocZeroedSN = 4928 ∧ ext.hmacSN = 5152 ∧
      ext.authUpdateSN = 13088) :
    let hrc := spqrLoaded_to_recvCodeCtx hctx hro
    let rdeps := mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset g m1 m2 pf sf
    let cNoDecaps := spqrChunkedContractsNoDecaps hpl.recv hrc rdeps
      (mSharedOnce_heap_le_max env shaInv g m1 m2 pf sf)
    let d0 := mkSpqrTopApiDepsOnce F K env hpl hctx hro hlog sib ext hmemset
      hmemmove g m1 m2 pf sf
    let d : SpqrTopApiDeps F K onExit pl ctx
        (mSharedOnce env shaInv g m1 m2 pf sf) :=
      { d0 with
        statesRecvSN := statesRecvStackNeed rdeps cNoDecaps
        statesRecvPhys := fun st _ => noHdrStatesPhys rdeps cNoDecaps st
        statesRecvSlots := fun st _ => noHdrStatesSlots rdeps cNoDecaps st
        states_recv_ok := states_recv_noHdr_ok hpl rdeps hctx hro hlog
          (mSharedOnce_heap_le_max env shaInv g m1 m2 pf sf) }
    recvStackNeed d ≤ cliProtocolOps.callStack := by
  intro hrc rdeps cNoDecaps d0 d
  rcases hsn with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  dsimp only [recvStackNeed, d, d0, mkSpqrTopApiDepsOnce, statesRecvStackNeed,
    LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.statesRecvMaxCalleeSN,
    cNoDecaps, spqrChunkedContractsNoDecaps, rdeps, mkSpqrRecvDepsOnce,
    LibsignalBinary.Proofs.Spqr.PoolAlloc5a.mkSpqrStatesFromPbDepsOnce,
    LibsignalBinary.Proofs.Spqr.PoolAlloc5a.mkSpqrInitApiDepsOnce,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf.ct2NextStackNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk.ct1RecvEkStackNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2.sendCt2StackNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf.sendCt2EncStackNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ekRecvAckStackNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck.ekRecvAckStackNeedOf,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ct1AckStackNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid.ct1AckStackNeedOf,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdr.noHdrStackNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.keysSampledStackNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkHdrSent.hdrSentStackNeed,
    LibsignalBinary.Proofs.Spqr.ChunkedRecvEkSimple.ct1RecvStackNeed,
    LibsignalBinary.Proofs.Spqr.StatesFromPbCommon.statesFromPbStackNeed,
    LibsignalBinary.Proofs.Spqr.StatesFromPbCommon.statesSubStackNeed,
    LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.statesIntoPbStackNeed,
    LibsignalBinary.Proofs.Spqr.InitApiDefs.initInnerStackNeed,
    LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase.pqRatchetEncodeStackNeed,
    LibsignalBinary.Proofs.Spqr.PoolAlloc2c.chainRecvKeyPoolSN,
    cliProtocolOps]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  decide

private theorem noHdrStatesPhys_eq_std {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hrc : ctx ⊢ SpqrRecvCodeCtx pl)
    (rdeps : SpqrRecvDeps F K onExit pl ctx m)
    (hheapMax : ∀ pa sa : Nat, m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F)) :
    noHdrStatesPhys rdeps (spqrChunkedContractsNoDecaps hpl hrc rdeps hheapMax)
        (.noHeaderReceived s) =
      LibsignalBinary.Proofs.Spqr.StatesRecv.spqrStatesRecvPhysNeed hpl hrc
        rdeps (.noHeaderReceived s) := by
  dsimp only [noHdrStatesPhys, statesRecvPhysNeed,
    LibsignalBinary.Proofs.Spqr.StatesRecv.spqrStatesRecvPhysNeed,
    spqrChunkedContractsNoDecaps,
    LibsignalBinary.Proofs.Spqr.StatesRecv.spqrChunkedRecvContracts]

private theorem noHdrStatesSlots_eq_std {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hrc : ctx ⊢ SpqrRecvCodeCtx pl)
    (rdeps : SpqrRecvDeps F K onExit pl ctx m)
    (hheapMax : ∀ pa sa : Nat, m.Heap pa sa ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F)) :
    noHdrStatesSlots rdeps (spqrChunkedContractsNoDecaps hpl hrc rdeps hheapMax)
        (.noHeaderReceived s) =
      LibsignalBinary.Proofs.Spqr.StatesRecv.spqrStatesRecvSlotsNeed hpl hrc
        rdeps (.noHeaderReceived s) := by
  dsimp only [noHdrStatesSlots, statesRecvSlotsNeed,
    LibsignalBinary.Proofs.Spqr.StatesRecv.spqrStatesRecvSlotsNeed,
    spqrChunkedContractsNoDecaps,
    LibsignalBinary.Proofs.Spqr.StatesRecv.spqrChunkedRecvContracts]

end PoolNoDecaps

/-! ## 4. Main Excuse-Free Pooled `spqr::recv` Contract (`0-sorry`) -/

/-- Excuse-free pooled `.gib2` `spqr::recv` contract under `SpqrRecvNoHdrDom`,
matching `CliExtProtocol.spqr_recv_ok` with zero `SampleNttExcuseCtx`. -/
theorem cli_spqr_recv_noHdr_pool_of_nonProtocol {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hplRtFmt : CliRuntimeFmtPlacement pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec
        realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid
        SpqrRecvNoHdrDom m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg
        stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots
        cliProtocolOps.callStack) := by
  intro onExit m rb cap hsp hcap
  let env := poolEnv hfull i Q sp0 γ hstat hm
  let sib := poolSibDeps hfull i Q sp0 γ hstat hm lseFlag hlse
  let ext := poolExtDepsNoDecaps hfull i Q sp0 γ hstat hm hrt hplRtFmt hctxRtFmt
  let hspqr := nonProtocol_to_spqrFull hstat
  let hro := nonProtocol_to_spqrExtRo hstat
  let hrc := spqrLoaded_to_recvCodeCtx hspqr hro
  have htopApi : ctx ⊢ LibsignalBinary.Proofs.Spqr.TopApiSpecs.SpqrTopApiCodeCtx pl :=
    Entails.trans (Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono hspqr hro)) (by extract_loaded_ctx)
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec,
    m, cliMkMallocngGib2, mallocngWithFrame]
  have hrawB : (cliMkMallocngGib2Raw (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Block = MallocngBlock γ := rfl
  have hrawH : (cliMkMallocngGib2Raw (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Heap =
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl := rfl
  rw [hrawB, hrawH]
  have hvec : RustVecU8Own = SpqrByteVecOwn := rfl
  have hres : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.SpqrRecvResultOwn =
      RecvResultOwn := rfl
  rw [hvec, hres]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = stPtr ∧ rb.x1 = msgPtr ∧ rb.x8 = sretPtr ∧
        stPtr ≠ 0#64 ∧ stPtr.toNat % 8 = 0 ∧ stPtr.toNat + 24 ≤ 2 ^ 64 ∧
        msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 24 ≤ 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        stBs.length ≤ 300000 ∧ cliProtocolOps.trPqrValid stBs ∧
        msgBs.length ≤ 2097152 ∧
        !(recv (spqrDeps realCrypto.F realPqxdhPrims.K)
          (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic ∧
        SpqrRecvNoHdrDom stBs msgBs ∧
        cliProtocolOps.spqrRecvPhys ≤ pa ∧ cliProtocolOps.spqrRecvSlots ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
        SpqrByteVecOwn (MallocngBlock γ) stPtr dqSt stBs ∗
        SpqrByteVecOwn (MallocngBlock γ) msgPtr dqMsg msgBs ∗
        MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa ∗
        (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz,
    hmsg_al, hmsg24, hsr_nz, hsr_al, hsr48, hst300k, hval, hmsg2m, hnoP, hdom,
    hpa, hsa⟩ => ?_
  have hpa_pool : SPQR_RECV_POOL_PHYS ≤ pa := Nat.le_trans (by decide) hpa
  have hsa_pool : SPQR_RECV_POOL_SLOTS ≤ sa := Nat.le_trans (by decide) hsa
  have henter := enter_spqrSharedPool env (physAvail := pa) (slotsAvail := sa)
    (paFloor := pa - SPQR_RECV_POOL_PHYS) (saFloor := sa - SPQR_RECV_POOL_SLOTS)
    (pa := SPQR_SHARED_MARGINAL_PHYS) (sa := SPQR_SHARED_MARGINAL_SLOTS)
    (by unfold DESER_WARMUP_PHYS SPQR_RECV_POOL_PHYS SPQR_SHARED_MARGINAL_PHYS at *; omega)
    (by unfold SPQR_RECV_POOL_SLOTS SPQR_SHARED_MARGINAL_SLOTS at *; omega)
  refine Reaches.mono_pre
    (P' := (∃ₛ gid0 ma0 m0 : Nat,
        (env.mShared gid0 ma0 m0 (pa - SPQR_RECV_POOL_PHYS)
          (sa - SPQR_RECV_POOL_SLOTS)).Heap
          SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
        SpqrByteVecOwn (MallocngBlock γ) stPtr dqSt stBs ∗
        SpqrByteVecOwn (MallocngBlock γ) msgPtr dqMsg msgBs ∗
        (SpqrOnceStorageInv pl ∗ cliShaHwStorageInv pl)))
    (by sep_rw [henter]; sep_frame) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ma0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun m0 => ?_
  let paFloor := pa - SPQR_RECV_POOL_PHYS
  let saFloor := sa - SPQR_RECV_POOL_SLOTS
  let rdeps := mkSpqrRecvDepsOnce realCrypto.F realPqxdhPrims.K env
    hfull.spqrFull hspqr hro sib ext
    (cli_memset_of_nonProtocol hfull hstat) gid0 ma0 m0 paFloor saFloor
  let hheapMax := mSharedOnce_heap_le_max env (cliShaHwStorageInv pl)
    gid0 ma0 m0 paFloor saFloor
  let cNoDecaps := spqrChunkedContractsNoDecaps hfull.spqrFull.recv hrc
    rdeps hheapMax
  let d0 := mkSpqrTopApiDepsOnce realCrypto.F realPqxdhPrims.K env
    hfull.spqrFull hspqr hro hlog sib ext
    (cli_memset_of_nonProtocol hfull hstat)
    (cli_memmove_of_nonProtocol hfull hstat .full) gid0 ma0 m0 paFloor saFloor
  let d : SpqrTopApiDeps realCrypto.F realPqxdhPrims.K onExit pl ctx
      (mSharedOnce env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor) :=
    { d0 with
      statesRecvSN := statesRecvStackNeed rdeps cNoDecaps
      statesRecvPhys := fun st _ => noHdrStatesPhys rdeps cNoDecaps st
      statesRecvSlots := fun st _ => noHdrStatesSlots rdeps cNoDecaps st
      states_recv_ok := states_recv_noHdr_ok hfull.spqrFull rdeps hspqr hro
        hlog hheapMax }
  have hbud0 := topStateTight_recv_budget_le realCrypto.F realPqxdhPrims.K env
    hfull.spqrFull hspqr hro hlog sib ext
    (cli_memset_of_nonProtocol hfull hstat)
    (cli_memmove_of_nonProtocol hfull hstat .full)
    gid0 ma0 m0 paFloor saFloor stBs msgBs hval
    (poolSibBudgetsOk hfull i Q sp0 γ hstat hm lseFlag hlse)
    (by dsimp [ext, poolExtDepsNoDecaps,
          LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt.fmtInnerU8Phys]; decide)
    (by dsimp [ext, poolExtDepsNoDecaps,
          LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt.fmtInnerU8Slots]; decide)
    (fun _ hb => (statesRecv_cost_le_noDecaps hfull.spqrFull hspqr hro sib ext
      (cli_memset_of_nonProtocol hfull hstat) gid0 ma0 m0 paFloor saFloor
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hb).1)
    (fun _ hb => (statesRecv_cost_le_noDecaps hfull.spqrFull hspqr hro sib ext
      (cli_memset_of_nonProtocol hfull hstat) gid0 ma0 m0 paFloor saFloor
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hb).2)
  have hp_eq : recvPhysNeed d stBs msgBs = recvPhysNeed d0 stBs msgBs :=
    recvBranchCost_noHdrDom_congr stBs msgBs hdom _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun s _ => noHdrStatesPhys_eq_std hfull.spqrFull.recv hrc rdeps hheapMax s)
  have hs_eq : recvSlotsNeed d stBs msgBs = recvSlotsNeed d0 stBs msgBs :=
    recvBranchCost_noHdrDom_congr stBs msgBs hdom _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun s _ => noHdrStatesSlots_eq_std hfull.spqrFull.recv hrc rdeps hheapMax s)
  have hp_need : recvPhysNeed d stBs msgBs ≤ SPQR_SHARED_MARGINAL_PHYS := by
    rw [hp_eq]; exact hbud0.1
  have hs_need : recvSlotsNeed d stBs msgBs ≤ SPQR_SHARED_MARGINAL_SLOTS := by
    rw [hs_eq]; exact hbud0.2
  have hstk_need : recvStackNeed d ≤ cliProtocolOps.callStack :=
    recvStackNeed_noDecaps_le hfull.spqrFull hspqr hro hlog sib ext
      (cli_memset_of_nonProtocol hfull hstat)
      (cli_memmove_of_nonProtocol hfull hstat .full) gid0 ma0 m0 paFloor saFloor
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmax : SPQR_SHARED_MARGINAL_PHYS ≤ MAX_MALLOC_REQ := by
    unfold SPQR_SHARED_MARGINAL_PHYS MAX_MALLOC_REQ; omega
  have hcall := spqr_recv_sym_ok realCrypto.F realPqxdhPrims.K
    (mSharedOnce env (cliShaHwStorageInv pl) gid0 ma0 m0 paFloor saFloor) d
    stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs emp
    SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
    hfull.spqrFull.topApi htopApi hlog (by omega) hmax
    rb cap hsp (Nat.le_trans hstk_need hcap)
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · dsimp only [spqrRecvSpec, mSharedOnce_heap, mSharedOnce_block]
    refine sepConj_mono_right _
      (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun pa0 => sepExists_elim fun sa0 =>
      pure_sepConj_elim_left fun _ => ?_
    have hexit := exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa0 sa0
    refine Entails.trans ?_ (sepExists_intro _ (paFloor + pa0))
    refine Entails.trans ?_ (sepExists_intro _ (saFloor + sa0))
    refine pure_sepConj_intro_left
      ⟨by dsimp only [paFloor, SPQR_RECV_POOL_PHYS, cliProtocolOps] at *; omega,
       by dsimp only [saFloor, SPQR_RECV_POOL_SLOTS, cliProtocolOps] at *; omega⟩ ?_
    rw [sepConj_emp]; sep_rw [hexit]; sep_perm
  · dsimp only [spqrRecvSpec, mSharedOnce_heap, mSharedOnce_block]
    rw [sepConj_emp]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left
          ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
           hsr_nz, hsr_al, hsr48, by omega, by omega, hnoP, hp_need, hs_need⟩
          Entails.rfl))))
    sep_perm

end BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps
