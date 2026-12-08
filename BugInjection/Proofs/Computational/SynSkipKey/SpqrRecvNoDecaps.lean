/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.IR.Tactics
public import ProofLib.VDec.IR.Ergonomics
public import ProofLib.VDec.Lift.AbiBridge
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.KdfPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.Chain
import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
import LibsignalBinary.Proofs.Spqr.KdfConcat
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoDrop
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.Spqr.TopApiDefs
import LibsignalBinary.Proofs.Spqr.TopApiJoin
import LibsignalBinary.Proofs.Spqr.TopApiReloc
import LibsignalBinary.Proofs.Spqr.TopApiV1Pure
import LibsignalBinary.Proofs.Spqr.TopApiV1Reloc
import LibsignalBinary.Proofs.Spqr.TopApiVDecBase
import LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup
import LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble
import LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate
import LibsignalBinary.Proofs.Spqr.Top
import LibsignalBinary.Proofs.Spqr.PoolAlloc2
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a2
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a
import GeneratedLean.VDec.SpqrTopRecvDecomp

/-!
# Unconditional `Ordering::Greater` `spqr::recv` Contract (`SynSkipKey.SpqrRecvNoDecaps`)

Proves `spqr_recv_greater_sym_ok` and pooled `.gib2` `spqr_recv_greater_cli_pool_ok` for
`spqr::recv` (`spqrRecvAtom`) on the `Ordering::Greater` chain-present ok arm
(`SpqrRecvGreaterChainOk`), with zero ML-KEM-768 decapsulation or `SampleNttExcuseCtx`
dependencies.

Used by computational disproofs whose whisper `recv` witnesses carry an `Ordering::Greater`
SPQR header (`[2, 1, 0]`) against an already-chained SPQR state (`pre.chain = some cpb`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynSkipKey.SpqrRecvNoDecaps

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails GName Reaches SepPersistent SepProp StackBelow
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  pers_dup ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_elim_left sepConj_elim_right sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim sepExists_intro sepExists_sepConj_left
)
open AtomSep.Pure (
  leBytes64_length leBytes128_length
  leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
  word64OfBytesLE_leBytes64 word128OfBytesLE_leBytes128
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (
  CALLOC_ALLZEROP_ZERO_MAX Gib2IfacePred MallocngBlock MallocngHeapPAt MallocngIface
  freeBlockBudgetSpec
)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok memmoveSpec memsetSpec)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rdlAllocZeroedSpec rdlReallocGrowSpec
  rustAllocSym rustAllocZeroedSym rustDeallocSym rustReallocSym
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chain ChainPB Epoch MlKem MsgPreamble PqRatchetState PqRatchetStatePB
  SpqrApiResult V1State Version VersionNegotiationPB
  chainFrom decodeState msgPreamble pbToPqRatchetState recv spqrDeps spqrHkdfWith stateVersion
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx rust_realloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WirePlacement)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (SpqrRecvResultOwn)
open LibsignalBinary.Proofs.Spqr.Defs (
  ChainOwn ChainPBOwn ChainResultOwn OptChainPBOwn OptVersionNegotiationPBOwn
  SpqrByteVecOwn SpqrOptByteVecOwn
  extMemcpySym extMemsetSym spqrChainFromPbSym spqrChainIntoPbSym
  spqrDecodeStateSym spqrRecvSym
)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrExtRoCtx SpqrFullLoadedCtx SpqrFullPlacement
  spqrLoaded_to_kdfAuthCodeCtx spqrLoaded_to_protoDropCodeCtx
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.KdfPure (sha256CompressSpec)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (
  SpqrKdfAuthExtDeps hkdf_to_slice_chain_ok hkdf_to_slice_sha_chain_ok slice_concat2_chain_ok
)
open LibsignalBinary.Proofs.Spqr.KdfConcat (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainDefs (chainRecvKeyAtom)
open LibsignalBinary.Proofs.Spqr.Chain (ChainExtDeps)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptPqRatchetInnerPBOwn PqRatchetStatePBOwn PqRatchetStateResultOwn V1StatePBOwn
  nicheMinus2Word
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  pqRatchetEncodePhysNeed pqRatchetEncodeSlotsNeed pqRatchetEncodeStackNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoDrop (drop_glue_pq_ratchet_state_pb_ok)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (RecvResultOwn spqrRecvAtom spqrRecvSpec)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (
  SpqrMaxLogOffCtx dropGluePqRatchetStatePbAtom pqRatchetEncodeToVecAtom
)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  ChainRecvKeyPostOwn SpqrTopApiCodeCtx SpqrTopApiPlacement
  chainFromPbSpec chainIntoPbCallSpec chainRecvKeySpec
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (opt_req_le_max_of_phys_avail recv_encode_len_lt)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (OptVnWordOwn RecvRelocFacts optVnWord_to_pb)
open LibsignalBinary.Proofs.Spqr.TopApiReloc (optPqInner_unpack_word0 recvRelocFacts_ok)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (pack_recvResult_ok_full)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (chainOwn_unpack_word0)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  topApiLiveCallOffs topApi_noVen_live
  uninit_merge uninit_merge_off uninit_split uninit_split_off
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup (
  add1_beq_zero_iff add3_beq_zero_iff forget_u64
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecPreamble (preamble_b0_gen)
open LibsignalBinary.Proofs.Spqr.TopApiVDecNegotiate (
  forget_ptsTo forget_q128 optChainPB_unpack_word0 optVnPB_unpack_b17
  optVnSome_repack_fields optVnSome_unpack_fields pqRatchetState_pack_3 pqRatchetState_split_3
  ptsToU32_split_b0 ptsTo_80_forget5_off ptsTo_80_rejoin5_off ptsTo_80_split5_off
  spqrDecodeState_eq_map
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1a (
  SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS
  SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS
  SpqrPoolEnv enter_spqrSharedPool exit_spqrSharedPool
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2c (
  chainRecvKeyPoolPhys chainRecvKeyPoolSN chainRecvKeyPoolSlots
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2 (chain_recv_key_shared_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4 (
  spqrDecodeStatePoolPhys spqrDecodeStatePoolSN spqrDecodeStatePoolSlots
  spqr_decode_state_shared_sym_ok
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (
  abiCallOk_frame_conseq compress_mSharedSha_ok
  mSharedOnce mSharedOnce_block mSharedOnce_heap
  mSharedSha mSharedSha_block mSharedSha_freeStackNeed mSharedSha_heap
  mSharedSha_mallocStackNeed mSharedSha_reallocStackNeed
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a2 (chain_from_pb_top_ok chain_into_pb_top_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a (
  alloc_once_ok chain_loaded_of_full dealloc_once_ok encode_to_vec_once_ok
  memcpy_ctx_ok shim_once_ok
)
open GeneratedLean.VDec.SpqrTopRecvDecomp (
  spqrTopRecvHints spqrTopRecvIR spqrTopRecvMachCFG
  spqrTopRecv_all64 spqrTopRecv_decompiled spqrTopRecv_noVen_at
)
open VDec.IR (AllocaBaseOk AllocaId CalleeEnv IRReaches Val allocasUninit)
open VDec.Lift (
  CalleeAbiEnv abiCallPostSret abiCallPreSret abiCallSpec abiCallSpecSret
  calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  calleeEntryOk_abi_sret calleeEntryOk_data calleeEnvOfList
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_ctx
)

/-! ## 1. Pure `Ordering::Greater` Chain-Present Witness & Reduction -/

/-- Structured witness that `spqr::recv` takes the `Ordering::Greater` chain-present ok arm
(never calling `States::from_pb`, `States::recv`, `States::into_pb`, or ML-KEM-768). -/
structure SpqrRecvGreaterWitness (F : ShaCompress) (K : MlKem)
    (stateBs msgBs : List (BitVec 8)) where
  mp : MsgPreamble
  pre : PqRatchetStatePB V1State
  vn : VersionNegotiationPB
  pb : V1State
  cpb : ChainPB
  ch0 : Chain
  ch1 : Chain
  rawKey : List (BitVec 8)
  hmp : msgPreamble msgBs = .ok mp
  hdec : decodeState (spqrDeps F K) stateBs = .ok pre
  hvn : pre.versionNegotiation = some vn
  hinner : pre.inner = some pb
  hmin : ¬ (mp.version < vn.minVersion.truncate 8)
  hgt : mp.version > 1#8
  hch : pre.chain = some cpb
  hfp : Chain.fromPb cpb = .ok ch0
  hrk : ch0.recvKey (spqrHkdfWith F) 0#64 mp.index = .ok (ch1, rawKey)

/-- Propositional existence of an `Ordering::Greater` chain-present witness. -/
@[expose] def SpqrRecvGreaterChainOk (F : ShaCompress) (K : MlKem)
    (stateBs msgBs : List (BitVec 8)) : Prop :=
  Nonempty (SpqrRecvGreaterWitness F K stateBs msgBs)

/-- Output `PqRatchetState` encoded on the `Ordering::Greater` chain-present ok arm. -/
@[expose] def SpqrRecvGreaterWitness.stOut {F : ShaCompress} {K : MlKem}
    {stateBs msgBs : List (BitVec 8)}
    (w : SpqrRecvGreaterWitness F K stateBs msgBs) : PqRatchetState :=
  { chain := some w.ch1.intoPb, versionNegotiation := some w.vn, inner := some (.v1 w.pb) }

theorem SpqrRecvGreaterWitness.recv_eq {F : ShaCompress} {K : MlKem}
    {stateBs msgBs : List (BitVec 8)}
    (w : SpqrRecvGreaterWitness F K stateBs msgBs) :
    recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs =
      .ok { key := some w.rawKey, state := encodeState w.stOut } := by
  unfold recv
  rw [w.hmp, w.hdec]
  dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind, stateVersion]
  rw [w.hinner, w.hvn]
  dsimp only [Version.toU8]
  have h1 : (w.mp.version < w.vn.minVersion.truncate 8) ↔ False := iff_false_intro w.hmin
  have hgt' : 1#8 < w.mp.version := w.hgt
  simp only [h1, ↓reduceIte, Bool.not_true, Bool.and_false, hgt']
  have hcf : chainFrom (spqrHkdfWith F) w.pre.chain (some w.vn) = .ok w.ch0 := by
    rw [w.hch]; exact w.hfp
  rw [hcf]; dsimp only [SpqrApiResult.ofChainResult]
  rw [w.hrk]; rfl

/-! ## 2. Minimal 7-Callee Bundle (`SpqrGreaterDeps`) & Callee Environment -/

/-- Only the 7 callees actually reached on the `Ordering::Greater` chain-present ok path of
`spqr::recv` (zero ML-KEM, zero `States::*`, zero `SampleNttExcuseCtx`). -/
structure SpqrGreaterDeps (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) where
  decodeSN : Nat
  chainFromPbSN : Nat
  chainRecvKeySN : Nat
  chainIntoPbSN : Nat
  encSN : Nat
  dropPqSN : Nat
  decodePhys : List (BitVec 8) → Nat
  decodeSlots : List (BitVec 8) → Nat
  chainFromPbPhys : ChainPB → Nat
  chainFromPbSlots : ChainPB → Nat
  chainRecvKeyPhys : Chain → Epoch → BitVec 32 → Nat
  chainRecvKeySlots : Chain → Epoch → BitVec 32 → Nat
  chainIntoPbPhys : Chain → Nat
  chainIntoPbSlots : Chain → Nat
  chainIntoPb_phys_ge : ∀ ch : Chain, optAllocPhysCost (112 * ch.links.length) ≤ chainIntoPbPhys ch
  encPhys : PqRatchetState → Nat
  encSlots : PqRatchetState → Nat
  memcpy_ok : ∀ dq src,
    AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq src)
  decode_state_ok : ∀ vecPtr sretPtr dq bs pa sa,
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq bs pa sa
        (decodePhys bs) (decodeSlots bs) decodeSN)
  chain_from_pb_ok : ∀ pbPtr sretPtr pb pa sa,
    AbiCallOk onExit (pl.symAddr spqrChainFromPbSym) ctx
      (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb pa sa
        (chainFromPbPhys pb) (chainFromPbSlots pb) chainFromPbSN)
  chain_recv_key_ok : ∀ sretPtr selfPtr ch ep idx pa sa,
    AbiCallOk onExit (pl.atomAddr chainRecvKeyAtom.id) ctx
      (chainRecvKeySpec F m.Heap m.Block sretPtr selfPtr ch ep idx pa sa
        (chainRecvKeyPhys ch ep idx) (chainRecvKeySlots ch ep idx) chainRecvKeySN)
  chain_into_pb_ok : ∀ selfPtr sretPtr ch pa sa,
    AbiCallOk onExit (pl.symAddr spqrChainIntoPbSym) ctx
      (chainIntoPbCallSpec m.Heap m.Block selfPtr sretPtr ch pa sa
        (chainIntoPbPhys ch) (chainIntoPbSlots ch) chainIntoPbSN)
  encode_to_vec_ok : ∀ outVecPtr selfPtr dq st pa sa,
    AbiCallOk onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id) ctx
      (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st pa sa
        (encPhys st) (encSlots st) encSN)
  drop_pq_state_ok : ∀ ptr st pa sa,
    AbiCallOk onExit (pl.atomAddr dropGluePqRatchetStatePbAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st) pa sa dropPqSN)

@[expose] def greaterMcs {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrGreaterDeps F K ctx m) : Nat :=
  max 16 (max d.decodeSN (max d.chainFromPbSN
    (max d.chainRecvKeySN (max d.chainIntoPbSN (max d.encSN d.dropPqSN)))))

@[expose] def greaterStackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrGreaterDeps F K ctx m) : Nat :=
  0x1380 + greaterMcs d

@[expose] def greaterPhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrGreaterDeps F K ctx m) {stateBs msgBs : List (BitVec 8)}
    (w : SpqrRecvGreaterWitness F K stateBs msgBs) : Nat :=
  d.decodePhys stateBs + d.chainFromPbPhys w.cpb +
    d.chainRecvKeyPhys w.ch0 0#64 w.mp.index + d.chainIntoPbPhys w.ch1 + d.encPhys w.stOut

@[expose] def greaterSlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrGreaterDeps F K ctx m) {stateBs msgBs : List (BitVec 8)}
    (w : SpqrRecvGreaterWitness F K stateBs msgBs) : Nat :=
  d.decodeSlots stateBs + d.chainFromPbSlots w.cpb +
    d.chainRecvKeySlots w.ch0 0#64 w.mp.index + d.chainIntoPbSlots w.ch1 + d.encSlots w.stOut

private theorem greaterMcs_pos {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrGreaterDeps F K ctx m) : 0 < greaterMcs d := by
  dsimp only [greaterMcs]; omega

private theorem greaterStackNeed_eq {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (d : SpqrGreaterDeps F K ctx m) :
    greaterStackNeed d = spqrTopRecvHints.layout.frameSize + greaterMcs d :=
  rfl

private def greaterCallees (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrGreaterDeps F K ctx m) : CalleeEnv :=
  calleeEnvOfList pl spqrTopRecvMachCFG.symSigs [
    -- 0: dealloc (unused)
    fun _ => False,
    -- 1: decode_state (sret 1, 0)
    fun s => ∃ (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq bs pa sa
          (d.decodePhys bs) (d.decodeSlots bs) d.decodeSN),
    -- 2, 3: States::from_pb, States::into_pb (unused)
    fun _ => False, fun _ => False,
    -- 4: Chain::from_pb (sret 1, 0)
    fun s => ∃ (pbPtr sretPtr : BitVec 64) (pb : ChainPB) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb pa sa
          (d.chainFromPbPhys pb) (d.chainFromPbSlots pb) d.chainFromPbSN),
    -- 5: Chain::into_pb (sret 1, 0)
    fun s => ∃ (selfPtr sretPtr : BitVec 64) (ch : Chain) (pa sa : Nat),
      s = abiCallSpecSret 1 0
        (chainIntoPbCallSpec m.Heap m.Block selfPtr sretPtr ch pa sa
          (d.chainIntoPbPhys ch) (d.chainIntoPbSlots ch) d.chainIntoPbSN),
    -- 6, 7: add_epoch, format_inner (unused)
    fun _ => False, fun _ => False,
    -- 8: memcpy (3, 1)
    fun s => ∃ (dq : Dfrac) (src : List (BitVec 8)),
      s = abiCallSpec 3 1 (memcpyUninitSpec dq src),
    -- 9, 10, 11: drops (unused)
    fun _ => False, fun _ => False, fun _ => False,
    -- 12: drop_glue<PqRatchetState> (1, 0)
    fun s => ∃ (ptr : BitVec 64) (st : PqRatchetState) (pa sa : Nat),
      s = abiCallSpec 1 0
        (dropGlueSpec m.Heap ptr 0x160 (PqRatchetStatePBOwn m.Block ptr .full st) pa sa d.dropPqSN),
    -- 13..20: unused
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    -- 21: Chain::recv_key (4, 0)
    fun s => ∃ (sretPtr selfPtr : BitVec 64) (ch : Chain) (ep : Epoch) (idx : BitVec 32)
        (pa sa : Nat),
      s = abiCallSpec 4 0
        (chainRecvKeySpec F m.Heap m.Block sretPtr selfPtr ch ep idx pa sa
          (d.chainRecvKeyPhys ch ep idx) (d.chainRecvKeySlots ch ep idx) d.chainRecvKeySN),
    -- 22: encode_to_vec (2, 0)
    fun s => ∃ (outVecPtr selfPtr : BitVec 64) (dq : Dfrac) (st : PqRatchetState) (pa sa : Nat),
      s = abiCallSpec 2 0
        (pqRatchetEncodeToVecSpec m.Heap m.Block outVecPtr selfPtr dq st pa sa
          (d.encPhys st) (d.encSlots st) d.encSN),
    -- 23..31: data
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]

private theorem greaterCallees_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrGreaterDeps F K ctx m)
    (hpl : SpqrTopApiPlacement pl) :
    CalleeAbiEnv onExit spqrRecvAtom pl ctx (greaterMcs d)
      spqrTopRecvMachCFG.symSigs (greaterCallees F K pl m d) spqrTopRecvMachCFG.sretSyms := by
  have hlive := topApi_noVen_live hpl
  apply calleeAbiEnv_ofList; intro i sym hget
  match i with
  | 1 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 1) (symName := spqrDecodeStateSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨vp, sp, dq, bs, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [spqrDecodeStateSpec, greaterMcs]; omega,
         d.decode_state_ok vp sp dq bs pa sa⟩
  | 4 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 4) (symName := spqrChainFromPbSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨pbp, sp, pb, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [chainFromPbSpec, greaterMcs]; omega,
         d.chain_from_pb_ok pbp sp pb pa sa⟩
  | 5 =>
    cases hget
    exact calleeEntryOk_abi_sret (symId := 5) (symName := spqrChainIntoPbSym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sfp, sp, ch, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [chainIntoPbCallSpec, greaterMcs]; omega,
         d.chain_into_pb_ok sfp sp ch pa sa⟩
  | 8 =>
    cases hget
    exact calleeEntryOk_abi (symId := 8) (symName := extMemcpySym) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨dq, src, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [memcpyUninitSpec, greaterMcs]; omega,
         d.memcpy_ok dq src⟩
  | 12 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 12) (calleeId := dropGluePqRatchetStatePbAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ptr, st, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [dropGlueSpec, greaterMcs]; omega,
         d.drop_pq_state_ok ptr st pa sa⟩
  | 21 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 21) (calleeId := chainRecvKeyAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨sp, sfp, ch, ep, idx, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [chainRecvKeySpec, greaterMcs]; omega,
         d.chain_recv_key_ok sp sfp ch ep idx pa sa⟩
  | 22 =>
    cases hget
    exact calleeEntryOk_abi_atom (symId := 22) (calleeId := pqRatchetEncodeToVecAtom.id) rfl
      (spqrTopRecv_noVen_at pl topApiLiveCallOffs hlive)
      fun _ ⟨ovp, sfp, dq, st, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by dsimp only [pqRatchetEncodeToVecSpec, greaterMcs]; omega,
         d.encode_to_vec_ok ovp sfp dq st pa sa⟩
  | 0 | 2 | 3 | 6 | 7 | 9 | 10 | 11 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20
  | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
    cases hget; exact calleeEntryOk_data
  | _ + 32 => cases hget

/-! ## 3. Local Byte-Split Helpers (Mirroring `TopApiVDecNegotiate`) -/

private theorem ptsTo_split_len {p : BitVec 64} {bs : List (BitVec 8)} (k : Nat)
    (hk : k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  have heq : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have hkt : (bs.take k).length = k := by simp [List.length_take]; omega
  conv_lhs => rw [heq]
  rw [ptsTo_append (by rw [← List.length_append, ← heq]; exact hlen), hkt]

private theorem ptsTo_take16_eq_leBytes128 {bs : List (BitVec 8)} (h : bs.length = 16) :
    bs = leBytes128 (word128OfBytesLE bs 0) := by
  have h1 := leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq h)] at h1
  exact h1.symm

private theorem ptsTo_48_split3_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 48) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs =
      (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 16)) .full
          (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 32)) .full
          (leBytes128 (word128OfBytesLE (bs.drop 32) 0))) := by
  have ha : ∀ a b : Nat, (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b =
      base + BitVec.ofNat 64 (a + b) := fun a b => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ptsTo_split_len (bs := bs) 16 (by omega) (by omega), ha,
    ptsTo_split_len (bs := bs.drop 16) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ← ptsTo_take16_eq_leBytes128 (bs := bs.take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 16).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := bs.drop 32) (by simp; omega)]

private theorem ptsTo_224_split14_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 224) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs =
      (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) := by
  have ha : ∀ a b : Nat, (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b =
      base + BitVec.ofNat 64 (a + b) := fun a b => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ptsTo_split_len (bs := bs) 16 (by omega) (by omega), ha,
    ptsTo_split_len (bs := bs.drop 16) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 32) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 48) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 64) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 80) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 96) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 112) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 128) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 144) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 160) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 176) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ptsTo_split_len (bs := bs.drop 192) 16 (by simp; omega) (by simp; omega), ha, List.drop_drop,
    ← ptsTo_take16_eq_leBytes128 (bs := bs.take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 16).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 32).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 48).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 64).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 80).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 96).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 112).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 128).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 144).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 160).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 176).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := (bs.drop 192).take 16) (by simp; omega),
    ← ptsTo_take16_eq_leBytes128 (bs := bs.drop 208) (by simp; omega)]

private theorem ptsTo_224_rejoin14_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 224) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full bs := by
  rw [ptsTo_224_split14_off base off bs hlen]; exact Entails.rfl

private theorem ptsTo_224_forget14_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (hlen : bs.length = 224) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
      ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 0xe0 := by
  rw [← ptsTo_224_split14_off base off bs hlen]; exact forget_ptsTo hlen

private theorem uninit_split14_off (base : BitVec 64) (off : Nat) :
    ptsToUninit (base + BitVec.ofNat 64 off) 0xe0 ⊢
      ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x10)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x20)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x30)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x40)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x50)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x60)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x70)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0x80)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x90)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0xa0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0xb0)) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 (off + 0xc0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0xd0)) 16 := by
  refine Entails.trans (uninit_split_off base off 16 208 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 16) 16 192 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 32) 16 176 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 48) 16 160 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 64) 16 144 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 80) 16 128 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 96) 16 112 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 112) 16 96 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 128) 16 80 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 144) 16 64 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 160) 16 48 (by decide)) (sepConj_mono_right _
    (Entails.trans (uninit_split_off base (off + 176) 16 32 (by decide)) (sepConj_mono_right _
    (uninit_split_off base (off + 192) 16 16 (by decide)))))))))))))))))))))))))

private theorem spqrByteVec_split_16_8 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ (w16 : BitVec 128) (w8 : BitVec 64) (H : SepProp),
        ⌜(∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsTo dst .full (leBytes128 w16) ∗ ptsToU64 (dst + 16#64) .full w8 ∗ H) ⊢
            SpqrByteVecOwn block dst .full bs)⌝ ∗
        ptsTo ptr .full (leBytes128 w16) ∗ ptsToU64 (ptr + 16#64) .full w8 ∗ H := by
  unfold SpqrByteVecOwn
  refine sepExists_elim fun cap => sepExists_elim fun buf => ?_
  refine pure_sepConj_elim_left fun ⟨hb, hle, hcap, hnz, hbb⟩ => ?_
  let b16 : List (BitVec 8) := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 buf
  have hb16 : b16.length = 16 := by simp [b16, leBytes64_length]
  let w16 : BitVec 128 := word128OfBytesLE b16 0
  have hw16 : leBytes128 w16 = b16 := (ptsTo_take16_eq_leBytes128 hb16).symm
  let H := if cap = 0 then emp else ptsTo buf .full bs ∗
    ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap
  refine Entails.trans ?_ (sepExists_intro _ w16)
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 bs.length))
  refine Entails.trans ?_ (sepExists_intro _ H)
  refine pure_sepConj_intro_left (fun dst hdst => ?_) ?_
  · refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ buf)
    refine pure_sepConj_intro_left ⟨hdst, hle, hcap, hnz, hbb⟩ ?_
    rw [hw16, ptsTo_append (by simp [leBytes64_length]), leBytes64_length]
    change (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full buf) ∗
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ H ⊢ _
    simp only [H, ↓reduceIte]; sep_frame
  · rw [hw16, ptsTo_append (by simp [leBytes64_length]), leBytes64_length]
    simp only [H, ↓reduceIte]; sep_frame

private theorem spqrByteVec_to_opt_some (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢ SpqrOptByteVecOwn block ptr .full (some bs) :=
  Entails.rfl

/-! ## 4. VDec Straight-Line Proof on `Ordering::Greater` Chain-Present Arm -/

section GreaterVDec

private structure GreaterEnv (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl)
    (d : SpqrGreaterDeps F K ctx m) where
  ab : AllocaId → BitVec 64
  hab : AllocaBaseOk spqrTopRecvIR.allocas ab
  stateVecPtr : BitVec 64
  msgVecPtr : BitVec 64
  sretPtr : BitVec 64
  dqSt : Dfrac
  dqMsg : Dfrac
  stateBs : List (BitVec 8)
  msgBs : List (BitVec 8)
  extraPre : SepProp
  physAvail : Nat
  slotsAvail : Nat
  w : SpqrRecvGreaterWitness F K stateBs msgBs
  hst_nz : stateVecPtr ≠ 0#64
  hst_al : stateVecPtr.toNat % 8 = 0
  hst_bnd : stateVecPtr.toNat + 24 ≤ 2 ^ 64
  hmsg_nz : msgVecPtr ≠ 0#64
  hmsg_al : msgVecPtr.toNat % 8 = 0
  hmsg_bnd : msgVecPtr.toNat + 24 ≤ 2 ^ 64
  hsret_nz : sretPtr ≠ 0#64
  hsret_al : sretPtr.toNat % 8 = 0
  hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64
  hstate_lt32 : stateBs.length < 2 ^ 32
  hmsg_lt61 : msgBs.length < 2 ^ 61
  hphys : greaterPhysNeed d w ≤ physAvail
  hslots : greaterSlotsNeed d w ≤ slotsAvail
  hmax : physAvail ≤ MAX_MALLOC_REQ
  hrel : RecvRelocFacts F m.Block

private abbrev GreaterEnv.ab0 {F K onExit pl ctx m d} (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d) :
    BitVec 64 := e.ab 0

private def GreaterEnv.spec {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d) : AbiSpec :=
  spqrRecvSpec F K m.Heap m.Block e.stateVecPtr e.msgVecPtr e.sretPtr e.dqSt e.dqMsg
    e.stateBs e.msgBs e.extraPre e.extraPre e.physAvail e.slotsAvail
    (greaterPhysNeed d e.w) (greaterSlotsNeed d e.w) (greaterStackNeed d)

private def GreaterEnv.tailPost {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d) : List Val → SepProp :=
  abiCallPostSret e.spec [.i64 e.sretPtr, .i64 e.stateVecPtr, .i64 e.msgVecPtr] 0

private def GreaterEnv.retPost {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d) : List Val → SepProp :=
  fun rv => e.tailPost rv ∗ allocasUninit e.ab spqrTopRecvIR.allocas 0

private def GreaterEnv.frame {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d) : SepProp :=
  ctx ∗ SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗
    SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs ∗ e.extraPre

private def GreaterEnv.frameNoMsg {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d) : SepProp :=
  ctx ∗ SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗ e.extraPre

private abbrev GreaterReaches {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d)
    (b : Nat) (args : List Val) (P : SepProp) : Prop :=
  IRReaches spqrTopRecvIR (greaterCallees F K pl m d) e.ab e.retPost b args P e.tailPost

private theorem GreaterEnv.ab0_ok {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d) :
    e.ab0 ≠ 0#64 ∧ e.ab0.toNat % 8 = 0 ∧ e.ab0.toNat + 4896 ≤ Arm64.USER_VA_LIMIT :=
  e.hab 0 4896 rfl

private theorem GreaterEnv.ab0_bnd {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d) :
    e.ab0.toNat + 4896 ≤ 2 ^ 64 := by
  have h := e.ab0_ok.2.2; dsimp only [Arm64.USER_VA_LIMIT] at h; omega

private theorem GreaterEnv.ab0_off_nz {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d)
    (off : Nat) (h : off ≤ 4896) : e.ab0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have ⟨hnz, _, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  intro heq
  have h0 : (e.ab0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  have hnz' : 0 < e.ab0.toNat := Nat.pos_of_ne_zero fun hz =>
    hnz (BitVec.eq_of_toNat_eq (by simpa using hz))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega

private theorem GreaterEnv.ab0_off_al8 {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d)
    (off : Nat) (hal : off % 8 = 0) (h : off ≤ 4896) :
    (e.ab0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have ⟨_, ha, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (e.ab0 + BitVec.ofNat 64 off).toNat = e.ab0.toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum]; omega

private theorem GreaterEnv.ab0_off_bnd {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d)
    (off sz : Nat) (h : off + sz ≤ 4896) :
    (e.ab0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have ⟨_, _, hb⟩ := e.ab0_ok; dsimp only [Arm64.USER_VA_LIMIT] at hb
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat]; omega
  have hsum : (e.ab0 + BitVec.ofNat 64 off).toNat = e.ab0.toNat + off := by
    rw [BitVec.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsum]; omega

private theorem greater_exit_b51 {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d) {pa' sa' : Nat}
    (hpa : e.physAvail - greaterPhysNeed d e.w ≤ pa')
    (hsa : e.slotsAvail - greaterSlotsNeed d e.w ≤ sa') :
    GreaterReaches e 51 []
      (e.frame ∗ ptsToUninit e.ab0 4896 ∗
        RecvResultOwn m.Block e.sretPtr .full
          (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa' sa') := by
  ir_enter
  dsimp only [GreaterEnv.retPost, GreaterEnv.tailPost, GreaterEnv.spec,
    GreaterEnv.frame, abiCallPostSret, spqrRecvSpec, spqrTopRecvIR, allocasUninit]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa'))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa'))
  have hp : e.physAvail - greaterPhysNeed d e.w ≤ pa' ∧
      e.slotsAvail - greaterSlotsNeed d e.w ≤ sa' := ⟨hpa, hsa⟩
  sep_frame

set_option maxHeartbeats 600000 in
private theorem greater_b78 {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d)
    {preVnWord : BitVec 64} {pa sa : Nat}
    (hpa_ci : d.chainIntoPbPhys e.w.ch1 + d.encPhys e.w.stOut ≤ pa)
    (hsa_ci : d.chainIntoPbSlots e.w.ch1 + d.encSlots e.w.stOut ≤ sa)
    (hpa_fin : e.physAvail - greaterPhysNeed d e.w ≤
      pa - d.chainIntoPbPhys e.w.ch1 - d.encPhys e.w.stOut)
    (hsa_fin : e.slotsAvail - greaterSlotsNeed d e.w ≤
      sa - d.chainIntoPbSlots e.w.ch1 - d.encSlots e.w.stOut)
    (hpa_le : pa ≤ e.physAvail) :
    GreaterReaches e 78 [.i64 e.sretPtr]
      (e.frame ∗
        OptVnWordOwn m.Block (e.ab 0) preVnWord (some e.w.vn) ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full e.w.pb ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x160 ∗
        ChainOwn m.Block (e.ab 0 + 0x2c0#64) .full e.w.ch1 ∗
        ptsToUninit (e.ab 0 + 0x318#64) 0x838 ∗
        SpqrByteVecOwn m.Block (e.ab 0 + 0xb50#64) .full e.w.rawKey ∗
        ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  let stOut := e.w.stOut
  have hrecv_ok := e.w.recv_eq
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_78) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_78, List.reverse]
  ir_open_inv (spqrByteVec_split_16_8 m.Block (e.ab 0 + 0xb50#64) e.w.rawKey) as [rk16, rk8, H_rk, hrkPack]
  have ha_b60 : ptsToU64 ((e.ab 0 + 0xb50#64) + 16#64) .full rk8 =
      ptsToU64 (e.ab 0 + 0xb60#64) .full rk8 := by rw [BitVec.add_assoc]; rfl
  ir_sep_rw [ha_b60]
  ir_sep_apply (uninit_split_off (e.ab 0) 0x318 0x58 0x7e0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x370 0x10 0x7d0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x380 0x8 0x7c8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x388 0x408 0x3c0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x30 0x390 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x7c0 0x50 0x340 (by decide))
  ir_steps
  ir_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) rk16)
  ir_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) rk8)
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
  have hch_max : 112 * e.w.ch1.links.length ≤ MAX_MALLOC_REQ :=
    opt_req_le_max_of_phys_avail (pa := e.physAvail)
      (le_trans (d.chainIntoPb_phys_ge e.w.ch1) (by omega)) e.hmax
  ir_call (chainIntoPbCallSpec m.Heap m.Block (e.ab 0 + 0x2c0#64) (e.ab 0 + 0x7c0#64) e.w.ch1
    pa sa (d.chainIntoPbPhys e.w.ch1) (d.chainIntoPbSlots e.w.ch1) d.chainIntoPbSN)
  swap
  · exact ⟨rfl, rfl, e.ab0_off_bnd 0x2c0 0x58 (by decide), e.ab0_off_al8 0x2c0 (by decide) (by decide),
      e.ab0_off_bnd 0x7c0 0x50 (by decide), e.ab0_off_al8 0x7c0 (by decide) (by decide),
      hch_max, by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  ir_sep_apply (optVnWord_to_pb m.Block (e.ab 0) preVnWord (some e.w.vn))
  ir_open_inv (e.hrel.reloc_vn (some e.w.vn) (e.ab 0) (by have h := e.ab0_bnd; dsimp only [GreaterEnv.ab0] at h; omega))
    as [vnBs, H_vn, hvnLen, hvnRepack]
  ir_open_inv (e.hrel.reloc_v1_pb e.w.pb (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0 (by decide)))
    as [v1Bs, H_v1, hv1Len, hv1Repack]
  have hvn_base : ptsTo (e.ab 0) .full vnBs = ptsTo (e.ab 0 + BitVec.ofNat 64 0) .full vnBs := by
    simp only [BitVec.add_zero]
  ir_sep_rw [hvn_base, ptsTo_48_split3_off (e.ab 0) 0 vnBs hvnLen]
  ir_sep_rw [ptsTo_224_split14_off (e.ab 0) 0x80 v1Bs hv1Len]
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x10 0x20 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x7a0 0x10 0x10 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x810 0xe0 0x260 (by decide))
  ir_sep_apply (uninit_split14_off (e.ab 0) 0x810)
  ir_steps
  simp only [word128OfBytesLE_leBytes128]
  have hrejoin_vn :
      (ptsTo (e.ab 0 + 0x790#64) .full (leBytes128 (word128OfBytesLE (vnBs.take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x7a0#64) .full (leBytes128 (word128OfBytesLE ((vnBs.drop 16).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x7b0#64) .full (leBytes128 (word128OfBytesLE (vnBs.drop 32) 0))) ⊢
      ptsTo (e.ab 0 + 0x790#64) .full vnBs := by
    rw [ptsTo_48_split3_off (e.ab 0) 0x790 vnBs hvnLen]; exact Entails.rfl
  have hforget_vn :
      (ptsTo (e.ab 0) .full (leBytes128 (word128OfBytesLE (vnBs.take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x10#64) .full (leBytes128 (word128OfBytesLE ((vnBs.drop 16).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x20#64) .full (leBytes128 (word128OfBytesLE (vnBs.drop 32) 0))) ⊢
      |==> ptsToUninit (e.ab 0) 48 := by
    have h0 := ptsTo_48_split3_off (e.ab 0) 0 vnBs hvnLen
    simp only [BitVec.add_zero] at h0; rw [← h0]; exact forget_ptsTo hvnLen
  ir_sep_apply hrejoin_vn; ir_sep_apply hforget_vn
  ir_sep_apply (ptsTo_224_rejoin14_off (e.ab 0) 0x810 v1Bs hv1Len)
  ir_sep_apply (ptsTo_224_forget14_off (e.ab 0) 0x80 v1Bs hv1Len)
  ir_sep_apply (hvnRepack (e.ab 0 + 0x790#64) (e.ab0_off_bnd 0x790 48 (by decide)))
  ir_sep_apply (hv1Repack (e.ab 0 + 0x810#64) (e.ab0_off_bnd 0x810 0xe0 (by decide)))
  have hpack_pq :
      (OptVersionNegotiationPBOwn m.Block (e.ab 0 + 0x790#64) .full (some e.w.vn) ∗
        ChainPBOwn m.Block (e.ab 0 + 0x7c0#64) .full e.w.ch1.intoPb ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x810#64) .full e.w.pb) ⊢
      PqRatchetStatePBOwn m.Block (e.ab 0 + 0x790#64) .full stOut := by
    refine Entails.trans ?_
      (pqRatchetState_pack_3 m.Block (e.ab 0 + 0x790#64) stOut (e.ab0_off_bnd 0x790 0x160 (by decide)))
    simp only [stOut, SpqrRecvGreaterWitness.stOut, OptChainPBOwn, OptPqRatchetInnerPBOwn, BitVec.add_assoc]
    exact Entails.rfl
  ir_sep_apply hpack_pq
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb68 0x10 0x7a8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb78 0x8 0x7a0 (by decide))
  have henc_len : (encodeState stOut).length < 2 ^ 62 :=
    recv_encode_len_lt F K e.hstate_lt32 hrecv_ok
  ir_call (pqRatchetEncodeToVecSpec m.Heap m.Block (e.ab 0 + 0xb50#64) (e.ab 0 + 0x790#64) .full stOut
    pa1 sa1 (d.encPhys stOut) (d.encSlots stOut) d.encSN)
  swap
  · exact ⟨rfl, rfl, e.ab0_off_bnd 0xb50 24 (by decide), e.ab0_off_al8 0xb50 (by decide) (by decide),
      e.ab0_off_bnd 0x790 0x160 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide),
      henc_len, by dsimp only [stOut]; omega, by dsimp only [stOut]; omega⟩
  ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
  ir_open_inv (spqrByteVec_split_16_8 m.Block (e.ab 0 + 0xb50#64) (encodeState stOut)) as [st16, st8, H_st, hstPack]
  have ha_b60' : ptsToU64 ((e.ab 0 + 0xb50#64) + 16#64) .full st8 =
      ptsToU64 (e.ab 0 + 0xb60#64) .full st8 := by rw [BitVec.add_assoc]; rfl
  ir_sep_rw [ha_b60']
  ir_steps
  simp only [word128OfBytesLE_leBytes128]
  let mid32 : List (BitVec 8) := leBytes64 st8 ++ leBytes128 rk16 ++ leBytes64 rk8
  have hmid32 : mid32.length = 32 := by simp [mid32, leBytes64_length, leBytes128_length]
  have hreslice_b60 :
      (ptsToU64 (e.ab 0 + 0xb60#64) .full st8 ∗
        ptsTo (e.ab 0 + 0xb68#64) .full (leBytes128 rk16) ∗
        ptsToU64 (e.ab 0 + 0xb78#64) .full rk8) ⊢
      ptsTo (e.ab 0 + 0xb60#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
      ptsTo (e.ab 0 + 0xb70#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0)) := by
    have ha1 : (e.ab 0 + 0xb60#64) + BitVec.ofNat 64 8 = e.ab 0 + 0xb68#64 := by bv_solve
    have ha2 : (e.ab 0 + 0xb60#64) + BitVec.ofNat 64 24 = e.ab 0 + 0xb78#64 := by bv_solve
    have ha3 : (e.ab 0 + 0xb60#64) + BitVec.ofNat 64 16 = e.ab 0 + 0xb70#64 := by bv_solve
    have hj : (ptsToU64 (e.ab 0 + 0xb60#64) .full st8 ∗
        ptsTo (e.ab 0 + 0xb68#64) .full (leBytes128 rk16) ∗
        ptsToU64 (e.ab 0 + 0xb78#64) .full rk8) = ptsTo (e.ab 0 + 0xb60#64) .full mid32 := by
      dsimp only [mid32, ptsToU64]
      rw [ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        List.length_append, leBytes64_length, leBytes128_length, ha1, ha2, sepConj_assoc]
    rw [hj, ptsTo_split_len 16 (by omega) (by omega), ha3,
      ← ptsTo_take16_eq_leBytes128 (bs := mid32.take 16) (by simp; omega),
      ← ptsTo_take16_eq_leBytes128 (bs := mid32.drop 16) (by simp; omega)]
    exact Entails.rfl
  ir_sep_apply hreslice_b60
  ir_sep_apply (uninit_split e.sretPtr 0x10 0x20 (by decide))
  ir_sep_apply (uninit_split_off e.sretPtr 0x10 0x10 0x10 (by decide))
  ir_steps
  ir_call (dropGlueSpec m.Heap (e.ab 0 + 0x790#64) 0x160
    (PqRatchetStatePBOwn m.Block (e.ab 0 + 0x790#64) .full stOut) pa2 sa2 d.dropPqSN)
  swap; exact ⟨rfl, e.ab0_off_bnd 0x790 0x160 (by decide)⟩
  ir_exists pa3; ir_pure_left hpa3
  ir_steps
  simp only [word128OfBytesLE_leBytes128]
  have hpack_sret :
      (ptsTo e.sretPtr .full (leBytes128 st16) ∗
        ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
        ptsTo (e.sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0)) ∗
        H_st ∗ H_rk) ⊢
      RecvResultOwn m.Block e.sretPtr .full
        (.ok { state := encodeState stOut, key := some e.w.rawKey }) := by
    have h16_mid :
        (ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
          ptsTo (e.sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0))) =
        (ptsToU64 (e.sretPtr + 0x10#64) .full st8 ∗
          ptsTo (e.sretPtr + 0x18#64) .full (leBytes128 rk16) ∗
          ptsToU64 (e.sretPtr + 0x28#64) .full rk8) := by
      have ha1 : (e.sretPtr + 0x10#64) + BitVec.ofNat 64 16 = e.sretPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      have ha2 : (e.sretPtr + 0x10#64) + BitVec.ofNat 64 8 = e.sretPtr + 0x18#64 := by rw [BitVec.add_assoc]; rfl
      have ha3 : (e.sretPtr + 0x10#64) + BitVec.ofNat 64 24 = e.sretPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
      have hl : ptsTo (e.sretPtr + 0x10#64) .full mid32 =
          (ptsTo (e.sretPtr + 0x10#64) .full (leBytes128 (word128OfBytesLE (mid32.take 16) 0)) ∗
            ptsTo (e.sretPtr + 0x20#64) .full (leBytes128 (word128OfBytesLE (mid32.drop 16) 0))) := by
        rw [ptsTo_split_len 16 (by omega) (by omega), ha1,
          ← ptsTo_take16_eq_leBytes128 (bs := mid32.take 16) (by simp; omega),
          ← ptsTo_take16_eq_leBytes128 (bs := mid32.drop 16) (by simp; omega)]
      rw [← hl]; dsimp only [mid32, ptsToU64]
      rw [ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        ptsTo_append (by simp [leBytes64_length, leBytes128_length]),
        List.length_append, leBytes64_length, leBytes128_length, ha2, ha3, sepConj_assoc]
    have ha_28 : (e.sretPtr + 0x18#64) + 16#64 = e.sretPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    have hsbnd1 : e.sretPtr.toNat + 24 ≤ 2 ^ 64 := by have := e.hsret_bnd; omega
    have hsbnd2 : (e.sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
      have h := e.hsret_bnd
      have h18 : (e.sretPtr + 0x18#64).toNat = e.sretPtr.toNat + 0x18 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      omega
    refine Entails.trans (by rw [ha_28, ← sepConj_assoc (ptsTo (e.sretPtr + 0x10#64) _ _), h16_mid]; sep_perm : _ ⊢
      (ptsTo e.sretPtr .full (leBytes128 st16) ∗ ptsToU64 (e.sretPtr + 16#64) .full st8 ∗ H_st) ∗
      (ptsTo (e.sretPtr + 0x18#64) .full (leBytes128 rk16) ∗ ptsToU64 ((e.sretPtr + 0x18#64) + 16#64) .full rk8 ∗ H_rk)) ?_
    exact Entails.trans (sepConj_mono (hstPack e.sretPtr hsbnd1)
      (Entails.trans (hrkPack (e.sretPtr + 0x18#64) hsbnd2) (spqrByteVec_to_opt_some _ _ _)))
      (pack_recvResult_ok_full m.Block e.sretPtr (encodeState stOut) (some e.w.rawKey) e.hsret_bnd)
  ir_sep_apply hpack_sret
  ir_sep_apply (forget_q128 (e.ab 0 + 0x370#64) rk16)
  ir_sep_apply (forget_u64 (e.ab 0 + 0x380#64) rk8)
  ir_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) st16)
  ir_sep_apply (forget_q128 (e.ab 0 + 0xb60#64) (word128OfBytesLE (mid32.take 16) 0))
  ir_sep_apply (forget_q128 (e.ab 0 + 0xb70#64) (word128OfBytesLE (mid32.drop 16) 0))
  ir_sep_apply (uninit_merge (e.ab 0) 0x30 0x50 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0x80 0xe0 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0x160 0x160 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0x2c0 0x58 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x370 0x10 0x8 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x318 0x58 0x18 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x318 0x70 0x408 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0x318 0x478 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x160 0x260 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0x790 0x3c0 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb60 0x10 0x10 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x20 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x30 0x7a0 (by decide))
  ir_sep_apply (uninit_merge (e.ab 0) 0xb50 0x7d0 (by decide))
  rw [← hrecv_ok]
  dsimp only [stOut] at hpa2 hsa2
  exact IRReaches.conseq (by sep_frame) (greater_exit_b51 e (pa' := pa3) (sa' := sa2) (by omega) (by omega))

set_option maxHeartbeats 600000 in
private theorem greater_b27 {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d)
    {chW0 preVnWord : BitVec 64} {pa sa : Nat}
    (hpa_rk : d.chainRecvKeyPhys e.w.ch0 0#64 e.w.mp.index +
      d.chainIntoPbPhys e.w.ch1 + d.encPhys e.w.stOut ≤ pa)
    (hsa_rk : d.chainRecvKeySlots e.w.ch0 0#64 e.w.mp.index +
      d.chainIntoPbSlots e.w.ch1 + d.encSlots e.w.stOut ≤ sa)
    (hpa_fin : e.physAvail - greaterPhysNeed d e.w ≤
      pa - (d.chainRecvKeyPhys e.w.ch0 0#64 e.w.mp.index +
        d.chainIntoPbPhys e.w.ch1 + d.encPhys e.w.stOut))
    (hsa_fin : e.slotsAvail - greaterSlotsNeed d e.w ≤
      sa - (d.chainRecvKeySlots e.w.ch0 0#64 e.w.mp.index +
        d.chainIntoPbSlots e.w.ch1 + d.encSlots e.w.stOut))
    (hpa_le : pa ≤ e.physAvail)
    {chTail : List (BitVec 8)} {H_ch : SepProp}
    (hchTail : chTail.length = 80)
    (hchRepack : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full chW0 ∗ ptsTo (dst + 8#64) .full chTail ∗ H_ch) ⊢
        ChainOwn m.Block dst .full e.w.ch0) :
    GreaterReaches e 27 [.i64 (BitVec.zeroExtend 64 e.w.mp.index), .i64 chW0, .i64 e.sretPtr, .i64 preVnWord]
      (e.frame ∗
        OptVnWordOwn m.Block (e.ab 0) preVnWord (some e.w.vn) ∗
        ptsToUninit (e.ab 0 + 0x30#64) 0x50 ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full e.w.pb ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x9f8 ∗
        ptsTo (e.ab 0 + 0xb58#64) .full chTail ∗ H_ch ∗
        ptsToUninit (e.ab 0 + 0xba8#64) 0x778 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_27) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_27, List.reverse]
  ir_sep_rw [ptsTo_80_split5_off (e.ab 0) 0xb58 chTail hchTail]
  ir_sep_apply (uninit_split_off (e.ab 0) 0x160 0x160 0x898 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x2c0 0x8 0x890 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x2c8 0x10 0x880 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x2d8 0x8 0x878 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x2e0 0x10 0x868 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x2f0 0x10 0x858 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x300 0x10 0x848 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x310 0x8 0x840 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x318 0x478 0x3c8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x20 0x3a8 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xba8 0x748 0x30 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
  have h12f0 : e.ab 0 + BitVec.ofInt 64 4896 + 0xffffffffffffffd0#64 = e.ab 0 + 0x12f0#64 := by bv_solve
  ir_steps
  simp only [word128OfBytesLE_leBytes128, h12f0]
  ir_sep_apply (ptsTo_80_rejoin5_off (e.ab 0) 0x2c8 chTail hchTail)
  ir_sep_apply (ptsTo_80_forget5_off (e.ab 0) 0xb58 chTail hchTail)
  ir_sep_apply (forget_q128 (e.ab 0 + 0x12f0#64) (word128OfBytesLE (chTail.take 16) 0))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0x12f0 0x10 0x20 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xba8 0x748 0x30 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb58 0x50 0x778 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x7b0 0x3a0 0x8 (by decide))
  ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x8 0x7c8 (by decide))
  have ha2c8 : (e.ab 0 + 0x2c0#64) + 8#64 = e.ab 0 + 0x2c8#64 := by bv_solve
  ir_sep_apply (show (ptsToU64 (e.ab 0 + 0x2c0#64) .full chW0 ∗ ptsTo (e.ab 0 + 0x2c8#64) .full chTail ∗ H_ch) ⊢
      ChainOwn m.Block (e.ab 0 + 0x2c0#64) .full e.w.ch0 by
    rw [← ha2c8]; exact hchRepack (e.ab 0 + 0x2c0#64) (e.ab0_off_bnd 0x2c0 0x58 (by decide)))
  have hnp_rk : !(SpqrApiResult.ofChainResult (e.w.ch0.recvKey (spqrHkdfWith F) 0#64 e.w.mp.index)).isPanic = true := by
    rw [e.w.hrk]; rfl
  ir_call (chainRecvKeySpec F m.Heap m.Block (e.ab 0 + 0x790#64) (e.ab 0 + 0x2c0#64) e.w.ch0 0#64 e.w.mp.index
    pa sa (d.chainRecvKeyPhys e.w.ch0 0#64 e.w.mp.index) (d.chainRecvKeySlots e.w.ch0 0#64 e.w.mp.index) d.chainRecvKeySN)
  swap
  · exact ⟨rfl, rfl, rfl, by bv_solve,
      e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x20 (by decide),
      e.ab0_off_nz 0x2c0 (by decide), e.ab0_off_al8 0x2c0 (by decide) (by decide), e.ab0_off_bnd 0x2c0 0x58 (by decide),
      hnp_rk, by omega, by omega⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb50 0x10 0x7c0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb60 0x8 0x7b8 (by decide))
  rw [show Chain.recvKey (spqrHkdfWith F) e.w.ch0 (OfNat.ofNat 0) e.w.mp.index =
      .ok (e.w.ch1, e.w.rawKey) from e.w.hrk]
  dsimp only [SpqrApiResult.ofChainResult, ChainRecvKeyPostOwn, LibsignalBinary.Proofs.Spqr.Defs.ByteVecResultOwn]
  ir_pure_left _
  ir_open_inv (spqrByteVec_split_16_8 m.Block (e.ab 0 + 0x790#64 + 8#64) e.w.rawKey) as [rk16, rk8, H_rk, hrkPack]
  simp only [BitVec.add_assoc]
  ir_steps; ir_branch_bv hbr
  · simp only [word128OfBytesLE_leBytes128]
    ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) 0#64)
    ir_sep_apply (forget_q128 (e.ab 0 + 0x798#64) rk16)
    ir_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) rk8)
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x20 0x3a0 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x318 0x478 0x3c0 (by decide))
    have ha_b60 : (e.ab 0 + 0xb50#64) + 16#64 = e.ab 0 + 0xb60#64 := by bv_solve
    ir_sep_apply (show (ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 rk16) ∗
        ptsToU64 (e.ab 0 + 0xb60#64) .full rk8 ∗ H_rk) ⊢
        SpqrByteVecOwn m.Block (e.ab 0 + 0xb50#64) .full e.w.rawKey by
      rw [← ha_b60]; exact hrkPack (e.ab 0 + 0xb50#64) (e.ab0_off_bnd 0xb50 24 (by decide)))
    ir_sep_apply (m.Heap_mono hpa1 hsa1)
    exact IRReaches.conseq (by sep_frame)
      (greater_b78 e (pa := pa - d.chainRecvKeyPhys e.w.ch0 0#64 e.w.mp.index)
        (sa := sa - d.chainRecvKeySlots e.w.ch0 0#64 e.w.mp.index)
        (by omega) (by omega) (by omega) (by omega) (by omega))
  · exfalso; exact absurd hbr (by decide)

set_option maxHeartbeats 600000 in
private theorem greater_b24 {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d)
    {preVnWord : BitVec 64} {pa sa : Nat}
    (hpa_gt : e.physAvail - d.decodePhys e.stateBs ≤ pa)
    (hsa_gt : e.slotsAvail - d.decodeSlots e.stateBs ≤ sa)
    (hpa_le : pa ≤ e.physAvail) :
    GreaterReaches e 24 [.i64 e.sretPtr, .i64 (BitVec.zeroExtend 64 e.w.mp.index), .i64 preVnWord]
      (e.frame ∗
        OptVnWordOwn m.Block (e.ab 0) preVnWord (some e.w.vn) ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x30#64) .full e.w.pre.chain ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x80#64) .full e.w.pb ∗
        ptsToUninit (e.ab 0 + 0x160#64) 0x11c0 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) := by
  have hpa_need := e.hphys; have hsa_need := e.hslots
  dsimp only [greaterPhysNeed] at hpa_need; dsimp only [greaterSlotsNeed] at hsa_need
  ir_open_inv (optChainPB_unpack_word0 m.Block (e.ab 0 + 0x30#64) e.w.pre.chain) as [chW0, H_och, hchW0, hrepack_och]
  ir_enter; ir_steps; ir_branch_bv hbr
  · exfalso
    have hnone : e.w.pre.chain = none := hchW0.mp ((add1_beq_zero_iff chW0).mp hbr)
    rw [e.w.hch] at hnone; cases hnone
  · ir_sep_apply hrepack_och
    rw [e.w.hch]
    dsimp only [OptChainPBOwn]
    apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_25) rfl
    dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_25, List.reverse]
    ir_sep_apply (uninit_split_off (e.ab 0) 0x160 0x210 0xfb0 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x370 0x10 0xfa0 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x380 0x8 0xf98 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x388 0x408 0xb90 (by decide))
    ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x58 0xb38 (by decide))
    ir_steps
    ir_call (chainFromPbSpec m.Heap m.Block (e.ab 0 + 0x30#64) (e.ab 0 + 0x790#64) e.w.cpb
      pa sa (d.chainFromPbPhys e.w.cpb) (d.chainFromPbSlots e.w.cpb) d.chainFromPbSN)
    swap
    · exact ⟨rfl, rfl, e.ab0_off_bnd 0x30 0x50 (by decide), e.ab0_off_al8 0x30 (by decide) (by decide),
        e.ab0_off_bnd 0x790 0x58 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide),
        by omega, by omega⟩
    ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
    rw [e.w.hfp]
    dsimp only [ChainResultOwn]
    ir_open_inv (chainOwn_unpack_word0 m.Block (e.ab 0 + 0x790#64) e.w.ch0)
      as [cW0, cTail, H_ch, _, hcW0_ne, hcTail, hcRepack]
    simp only [BitVec.add_assoc]
    ir_sep_rw [ptsTo_80_split5_off (e.ab 0) 0x798 cTail hcTail]
    ir_steps; ir_branch_bv hbr_fp
    · exfalso; exact hcW0_ne ((add1_beq_zero_iff cW0).mp hbr_fp)
    · apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_26) rfl
      dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_26, List.reverse]
      ir_sep_apply (uninit_split_off (e.ab 0) 0x7e8 0x370 0x7c8 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0xb58 0x10 0x7b8 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0xb68 0x8 0x7b0 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0xb70 0x10 0x7a0 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0xb80 0x10 0x790 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0xb90 0x10 0x780 (by decide))
      ir_sep_apply (uninit_split_off (e.ab 0) 0xba0 0x8 0x778 (by decide))
      ir_steps
      simp only [word128OfBytesLE_leBytes128]
      ir_sep_apply (ptsTo_80_rejoin5_off (e.ab 0) 0xb58 cTail hcTail)
      ir_sep_apply (ptsTo_80_forget5_off (e.ab 0) 0x798 cTail hcTail)
      ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) cW0)
      ir_sep_apply (forget_q128 (e.ab 0 + 0x370#64) (word128OfBytesLE (cTail.take 16) 0))
      ir_sep_apply (forget_u64 (e.ab 0 + 0x380#64) (word64OfBytesLE ((cTail.drop 16).take 8) 0))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x370 0x10 0x8 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x370 0x18 0x408 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 0x210 0x420 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x50 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x58 0x370 (by decide))
      ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 0x630 0x3c8 (by decide))
      ir_sep_apply (m.Heap_mono hpa1 hsa1)
      exact IRReaches.conseq (by sep_frame)
        (greater_b27 e (pa := pa - d.chainFromPbPhys e.w.cpb) (sa := sa - d.chainFromPbSlots e.w.cpb)
          (by omega) (by omega)
          (by dsimp only [greaterPhysNeed]; omega)
          (by dsimp only [greaterSlotsNeed]; omega)
          (by omega) hcTail hcRepack)

set_option maxHeartbeats 600000 in
private theorem greater_b17 {F K onExit pl ctx m d}
    (e : GreaterEnv F K (onExit := onExit) (pl := pl) (ctx := ctx) m d)
    {remPtr : BitVec 64} {msgRest : SepProp}
    (hrepack_msg : (ptsTo remPtr e.dqMsg e.w.mp.remaining ∗ msgRest) ⊢
      SpqrByteVecOwn m.Block e.msgVecPtr e.dqMsg e.msgBs) :
    GreaterReaches e 17
      [.i64 e.stateVecPtr, .i64 e.sretPtr, .i64 (BitVec.zeroExtend 64 e.w.mp.version),
       .i64 e.w.mp.epoch, .i64 remPtr, .i64 (BitVec.ofNat 64 e.w.mp.remaining.length),
       .i64 (BitVec.zeroExtend 64 e.w.mp.index)]
      (e.frameNoMsg ∗ ptsTo remPtr e.dqMsg e.w.mp.remaining ∗ msgRest ∗
        ptsToUninit (e.ab 0) 4896 ∗ ptsToUninit e.sretPtr 0x30 ∗
        m.Heap e.physAvail e.slotsAvail) := by
  have hrepack_frame : (ptsTo remPtr e.dqMsg e.w.mp.remaining ∗ (e.frameNoMsg ∗ msgRest)) ⊢ e.frame := by
    unfold GreaterEnv.frameNoMsg GreaterEnv.frame
    refine Entails.trans (by sep_perm : _ ⊢ (ptsTo remPtr e.dqMsg e.w.mp.remaining ∗ msgRest) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hrepack_msg) ?_; sep_perm
  have hunpack_st : e.frameNoMsg ⊢
      SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗ (ctx ∗ e.extraPre) := by
    unfold GreaterEnv.frameNoMsg; sep_frame
  have hrepack_st : (SpqrByteVecOwn m.Block e.stateVecPtr e.dqSt e.stateBs ∗ (ctx ∗ e.extraPre)) ⊢
      e.frameNoMsg := by
    unfold GreaterEnv.frameNoMsg; sep_frame
  ir_sep_apply hunpack_st
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_17) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_17, List.reverse]
  ir_sep_apply (uninit_split (e.ab 0) 0x790 0xb90 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x790 0x160 0xa30 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x8f0 0x260 0x7d0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb50 0x10 0x7c0 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0xb60 0x8 0x7b8 (by decide))
  ir_steps
  have hpa_dec : d.decodePhys e.stateBs ≤ e.physAvail := by
    have h := e.hphys; dsimp only [greaterPhysNeed] at h; omega
  have hsa_dec : d.decodeSlots e.stateBs ≤ e.slotsAvail := by
    have h := e.hslots; dsimp only [greaterSlotsNeed] at h; omega
  ir_call (spqrDecodeStateSpec m.Heap m.Block e.stateVecPtr (e.ab 0 + 0x790#64) e.dqSt e.stateBs
    e.physAvail e.slotsAvail (d.decodePhys e.stateBs) (d.decodeSlots e.stateBs) d.decodeSN)
  swap
  · exact ⟨rfl, rfl, e.hst_bnd, e.hst_al, e.ab0_off_bnd 0x790 0x160 (by decide),
      e.ab0_off_al8 0x790 (by decide) (by decide), Nat.lt_trans e.hstate_lt32 (by decide), hpa_dec, hsa_dec⟩
  ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
  ir_sep_apply hrepack_st
  rw [spqrDecodeState_eq_map F K e.stateBs, e.w.hdec]
  dsimp only [Functor.map, Except.map, PqRatchetStateResultOwn]
  let stPb : PqRatchetState := pbToPqRatchetState e.w.pre
  ir_sep_apply (pqRatchetState_split_3 m.Block (e.ab 0 + 0x790#64) stPb)
  simp only [stPb, pbToPqRatchetState, BitVec.add_assoc]
  ir_open_inv (optVnPB_unpack_b17 m.Block (e.ab 0 + 0x790#64) e.w.pre.versionNegotiation (e.ab0_off_bnd 0x790 48 (by decide)))
    as [vnW0, vnW16, vnW8, vnTail16, H_vn, hvnW0_ne2, hvnW0_none, hvnTail16, hvnRepack]
  ir_open_inv (e.hrel.reloc_opt_chain_pb e.w.pre.chain (e.ab 0 + 0x7c0#64) (e.ab0_off_bnd 0x7c0 0x50 (by decide)))
    as [chBs, H_ch, hchLen, hchRepack]
  ir_open_inv (e.hrel.reloc_opt_inner_pb (e.w.pre.inner.map PqRatchetState.Inner.v1)
    (e.ab 0 + 0x810#64) (e.ab0_off_bnd 0x810 0xe0 (by decide)))
    as [inBs, H_in, hinLen, hinRepack]
  simp only [BitVec.add_assoc]
  ir_steps; ir_branch_bv hbr
  swap
  · exfalso
    have heq2 : vnW0 = nicheMinus2Word := by
      have h0 : vnW0 + 2#64 = 0#64 := eq_of_beq (by simpa using hbr)
      unfold nicheMinus2Word; bv_omega
    exact hvnW0_ne2 heq2
  let tail320 : List (BitVec 8) := vnTail16 ++ chBs ++ inBs
  have htail320 : tail320.length = 320 := by simp [tail320, hvnTail16, hchLen, hinLen]
  have hjoin_src : (ptsTo (e.ab 0 + 0x7b0#64) .full vnTail16 ∗ ptsTo (e.ab 0 + 0x7c0#64) .full chBs ∗
      ptsTo (e.ab 0 + 0x810#64) .full inBs) = ptsTo (e.ab 0 + 0x7b0#64) .full tail320 := by
    have ha1 : (e.ab 0 + 0x7b0#64) + BitVec.ofNat 64 16 = e.ab 0 + 0x7c0#64 := by bv_solve
    have ha2 : (e.ab 0 + 0x7b0#64) + BitVec.ofNat 64 96 = e.ab 0 + 0x810#64 := by bv_solve
    dsimp only [tail320]
    rw [ptsTo_append (by simp [hvnTail16, hchLen, hinLen]),
      ptsTo_append (by simp [hvnTail16, hchLen]),
      List.length_append, hvnTail16, hchLen, ha1, ha2, sepConj_assoc]
  have hsplit_dst : ptsTo (e.ab 0 + 0x20#64) .full tail320 =
      (ptsTo (e.ab 0 + 0x20#64) .full vnTail16 ∗ ptsTo (e.ab 0 + 0x30#64) .full chBs ∗
        ptsTo (e.ab 0 + 0x80#64) .full inBs) := by
    have ha1 : (e.ab 0 + 0x20#64) + BitVec.ofNat 64 16 = e.ab 0 + 0x30#64 := by bv_solve
    have ha2 : (e.ab 0 + 0x20#64) + BitVec.ofNat 64 96 = e.ab 0 + 0x80#64 := by bv_solve
    dsimp only [tail320]
    rw [ptsTo_append (by simp [hvnTail16, hchLen, hinLen]),
      ptsTo_append (by simp [hvnTail16, hchLen]),
      List.length_append, hvnTail16, hchLen, ha1, ha2, sepConj_assoc]
  ir_sep_apply (show (ptsTo (e.ab 0 + 0x7b0#64) .full vnTail16 ∗ ptsTo (e.ab 0 + 0x7c0#64) .full chBs ∗
      ptsTo (e.ab 0 + 0x810#64) .full inBs) ⊢ ptsTo (e.ab 0 + 0x7b0#64) .full tail320 by rw [hjoin_src]; exact Entails.rfl)
  apply IRReaches.step (b := GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_19) rfl
  dsimp only [VDec.IR.wpBlock, GeneratedLean.VDec.SpqrTopRecvDecomp.spqrTopRecv_ir_19, List.reverse]
  ir_sep_apply (uninit_split (e.ab 0) 0x20 0x770 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x20 0x140 0x630 (by decide))
  ir_steps
  ir_call (memcpyUninitSpec .full tail320)
  swap
  · exact ⟨by rw [htail320]; rfl, e.ab0_off_bnd 0x20 320 (by decide), e.ab0_off_bnd 0x7b0 320 (by decide)⟩
  ir_pure_left _
  ir_sep_rw [hsplit_dst]
  ir_sep_apply (hchRepack (e.ab 0 + 0x30#64) (e.ab0_off_bnd 0x30 0x50 (by decide)))
  ir_sep_apply (hinRepack (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0 (by decide)))
  ir_open_inv (optPqInner_unpack_word0 m.Block (e.ab 0 + 0x80#64) (e.w.pre.inner.map PqRatchetState.Inner.v1)
    (e.ab0_off_bnd 0x80 0xe0 (by decide))) as [innerW0, inTail216, H_in2, _, hinnerW, hinRepack2]
  ir_sep_apply (uninit_split (e.ab 0) 0x8 0x18 (by decide))
  ir_sep_apply (uninit_split_off (e.ab 0) 0x8 0x10 0x8 (by decide))
  ir_steps
  let pa := e.physAvail - d.decodePhys e.stateBs
  let sa := e.slotsAvail - d.decodeSlots e.stateBs
  have hstVer_eq : (if ConditionHolds .EQ (AtomSep.addPState innerW0 3#64) = true then 0#32 else 0#32 + 1#32) = 1#32 := by
    have hcond : ConditionHolds .EQ (AtomSep.addPState innerW0 3#64) = false := by
      have h1 : ConditionHolds .EQ (AtomSep.addPState innerW0 3#64) = (innerW0 + 3#64 == 0#64) := by
        simp [ConditionHolds, AtomSep.addPState_z]
      rw [h1]
      cases hc : (innerW0 + 3#64 == 0#64) with
      | false => rfl
      | true =>
        have hnone := hinnerW.mp ((add3_beq_zero_iff innerW0).mp hc)
        rw [e.w.hinner] at hnone; cases hnone
    simp [hcond]
  have htr8 : ∀ v : BitVec 8, (BitVec.truncate 32 (BitVec.zeroExtend 64 v)).toNat = v.toNat := fun v => by
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 8 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 8 < 2 ^ 32))]
  ir_branch_bv hbr_vn
  · exfalso
    have hvn_none : e.w.pre.versionNegotiation = none := hvnW0_none.mp ((add1_beq_zero_iff vnW0).mp hbr_vn)
    rw [e.w.hvn] at hvn_none; cases hvn_none
  · simp only [word128OfBytesLE_leBytes128]
    ir_sep_apply (hvnRepack (e.ab 0) (by have h := e.ab0_bnd; dsimp only [GreaterEnv.ab0] at h; omega))
    ir_sep_apply (hinRepack2 (e.ab 0 + 0x80#64) (e.ab0_off_bnd 0x80 0xe0 (by decide)))
    ir_sep_apply (forget_u64 (e.ab 0 + 0x790#64) vnW0)
    ir_sep_apply (forget_q128 (e.ab 0 + 0x798#64) vnW16)
    ir_sep_apply (forget_u64 (e.ab 0 + 0x7a8#64) vnW8)
    ir_sep_apply (forget_ptsTo htail320 (p := e.ab 0 + 0x7b0#64))
    ir_sep_apply (forget_q128 (e.ab 0 + 0xb50#64) vnW16)
    ir_sep_apply (forget_u64 (e.ab 0 + 0xb60#64) vnW8)
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x20 0x140 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x160 0x260 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x790 0x3c0 0x7d0 (by decide))
    ir_sep_apply (uninit_merge_off (e.ab 0) 0x160 0x630 0xb90 (by decide))
    ir_sep_apply (m.Heap_mono hpa1 hsa1)
    rw [hstVer_eq, e.w.hvn]
    ir_sep_apply (optVnSome_unpack_fields m.Block (e.ab 0) vnW0 e.w.vn)
    ir_exists cap; ir_exists buf; ir_exists pad; ir_pure_left hvn_p
    ir_sep_rw [ptsToU32_split_b0 (e.ab 0 + 40#64) e.w.vn.minVersion]
    ir_enter; ir_steps; ir_branch_bv hbr_min
    · exfalso
      simp only [decide_eq_true_eq, htr8] at hbr_min
      exact e.w.hmin (by rw [BitVec.lt_def]; exact hbr_min)
    · ir_sep_rw [← ptsToU32_split_b0 (e.ab 0 + 40#64) e.w.vn.minVersion]
      ir_sep_apply (optVnSome_repack_fields m.Block (e.ab 0) vnW0 e.w.vn cap buf pad hvn_p)
      ir_enter; ir_branch_bv hbr_in
      · exfalso
        have hnone := hinnerW.mp ((add3_beq_zero_iff innerW0).mp hbr_in)
        rw [e.w.hinner] at hnone; cases hnone
      · rw [e.w.hinner]; dsimp only [Option.map, OptPqRatchetInnerPBOwn]
        have hgt1 : 1 < e.w.mp.version.toNat := by
          have h := e.w.hgt; change 1#8 < e.w.mp.version at h; rw [BitVec.lt_def] at h
          simp only [BitVec.toNat_ofNat] at h; omega
        have hcs : decide ((1#32).toNat ≤ (BitVec.truncate 32 (BitVec.zeroExtend 64 e.w.mp.version)).toNat) = true := by
          rw [htr8, decide_eq_true_eq]; simp only [BitVec.toNat_ofNat]; omega
        have hls : decide ((BitVec.truncate 32 (BitVec.zeroExtend 64 e.w.mp.version)).toNat ≤ (1#32).toNat) = false := by
          rw [htr8, decide_eq_false_iff_not]; simp only [BitVec.toNat_ofNat]; omega
        ir_enter; ir_branch_bv hbr22
        · exfalso; rw [hcs, hls] at hbr22; exact absurd hbr22 (by decide)
        · ir_enter; ir_branch_bv hbr23
          · exfalso; rw [hcs, hls] at hbr23; exact absurd hbr23 (by decide)
          · ir_sep_apply (show (ptsTo remPtr e.dqMsg e.w.mp.remaining ∗ (e.frameNoMsg ∗ msgRest)) ⊢ e.frame from hrepack_frame)
            exact IRReaches.conseq (by sep_frame)
              (greater_b24 e (preVnWord := vnW0) (pa := pa) (sa := sa) le_rfl le_rfl (Nat.sub_le _ _))

/-- Unconditional `AbiCallOk` for `spqr::recv` on any `Ordering::Greater` chain-present witness
(zero ML-KEM, zero `SampleNttExcuseCtx`). -/
theorem spqr_recv_greater_sym_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (d : SpqrGreaterDeps F K ctx m)
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (extraPre : SepProp) (physAvail slotsAvail : Nat)
    (w : SpqrRecvGreaterWitness F K stateBs msgBs)
    (hpl : SpqrTopApiPlacement pl) (hcode : ctx ⊢ SpqrTopApiCodeCtx pl)
    (hstate_lt : stateBs.length < 2 ^ 32) (hmax : physAvail ≤ MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvSpec F K m.Heap m.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs
        extraPre extraPre physAvail slotsAvail
        (greaterPhysNeed d w) (greaterSlotsNeed d w) (greaterStackNeed d)) := by
  have hcode_recv : ctx ⊢ CodeAtomLoaded spqrRecvAtom pl :=
    Entails.trans hcode (sepConj_elim_left _ _)
  rw [hpl.sym_recv]
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_ctx
    spqrRecvAtom spqrTopRecvMachCFG spqrTopRecvHints spqrTopRecvIR
    (greaterCallees F K pl m d) _ 2 0 (greaterMcs d)
    hcode_recv spqrTopRecv_decompiled spqrTopRecv_all64
    rfl rfl rfl (greaterStackNeed_eq d) {}
    (greaterCallees_ok F K m d hpl) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (greaterMcs_pos d))
  intro ab args hab
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩⟩
  · dsimp only [abiCallSpecSret, abiCallPreSret, VDec.Lift.packArgsSret, Option.elim]
    ir_pure_left h; exact h.elim
  · cases v0 <;>
      (dsimp only [abiCallSpecSret, abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim)
  · cases v0 <;> cases v1 <;>
      (dsimp only [abiCallSpecSret, abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim)
  · cases v0 with
    | i64 sret =>
      cases v1 with
      | i64 stVec =>
        cases v2 with
        | i64 msgVec =>
          dsimp only [abiCallSpecSret, abiCallPreSret]
          rw [VDec.Lift.packArgsSret_2]
          dsimp only [Option.elim, spqrRecvSpec]
          ir_pure_left ⟨hx0, hx1, hx8, hst_nz, hst_al, hst_bnd, hmsg_nz, hmsg_al, hmsg_bnd,
            hsret_nz, hsret_al, hsret_bnd, _, hmsg_lt61, _, hphys, hslots⟩
          subst stVec; subst msgVec; subst sret
          let e : GreaterEnv F K m d :=
            { ab := ab, hab := hab, stateVecPtr := stateVecPtr, msgVecPtr := msgVecPtr
              sretPtr := sretPtr, dqSt := dqSt, dqMsg := dqMsg, stateBs := stateBs, msgBs := msgBs
              extraPre := extraPre, physAvail := physAvail, slotsAvail := slotsAvail, w := w
              hst_nz := hst_nz, hst_al := hst_al, hst_bnd := hst_bnd
              hmsg_nz := hmsg_nz, hmsg_al := hmsg_al, hmsg_bnd := hmsg_bnd
              hsret_nz := hsret_nz, hsret_al := hsret_al, hsret_bnd := hsret_bnd
              hstate_lt32 := hstate_lt, hmsg_lt61 := hmsg_lt61
              hphys := hphys, hslots := hslots, hmax := hmax
              hrel := recvRelocFacts_ok F m.Block }
          dsimp only [spqrTopRecvIR, allocasUninit]
          have hpre := preamble_b0_gen (greaterCallees F K pl m d) ab e.retPost e.tailPost
            m.Block stateVecPtr msgVecPtr sretPtr dqMsg msgBs hmsg_lt61
            (e.frameNoMsg ∗ ptsToUninit sretPtr 0x30 ∗ m.Heap physAvail slotsAvail)
            (fun herr => by rw [w.hmp] at herr; cases herr)
            (fun mp' remPtr msgRest hmp' _ _ hrepack_msg => by
              have hmp_eq : mp' = w.mp := by
                have h := w.hmp.symm.trans hmp'; injection h with h; exact h.symm
              subst hmp_eq
              exact IRReaches.conseq (by sep_frame) (greater_b17 e hrepack_msg))
          exact IRReaches.conseq (by dsimp only [GreaterEnv.frameNoMsg]; sep_frame) hpre
        | _ => dsimp only [abiCallSpecSret, abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
      | _ => dsimp only [abiCallSpecSret, abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
    | _ => dsimp only [abiCallSpecSret, abiCallPreSret, VDec.Lift.packArgsSret, VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim
  · cases v0 <;> cases v1 <;> cases v2 <;>
      (dsimp only [abiCallSpecSret, abiCallPreSret, VDec.Lift.packArgsSret,
        VDec.Lift.packArgsAux, Option.elim]; ir_pure_left h; exact h.elim)

end GreaterVDec

/-! ## 5. Pooled `.gib2` Assembly (`spqr_recv_greater_cli_pool_ok`, Zero ML-KEM) -/

private theorem dup_ctx {ctx A B : SepProp} [SepPersistent ctx]
    (ha : ctx ⊢ A) (hb : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono ha hb)

private theorem to_topApi {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl) :
    ctx ⊢ SpqrTopApiCodeCtx pl :=
  Entails.trans (dup_ctx hctx hro) (by extract_loaded_ctx)

/-- Builds the 7-callee `SpqrGreaterDeps` bundle on `mSharedOnce env shaInv` using only
SHA-256 compress, `calloc`/`memset`/`memmove`, and `Spqr`/`Wire`/`Runtime` loaded contexts
(no ML-KEM, no `SampleNttExcuseCtx`, no `CliAllLoadedCtx`). -/
private noncomputable def mkSpqrGreaterDepsOnce (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl)
    (hplW : WirePlacement pl) (hwctx : ctx ⊢ WireLoadedCtx pl)
    (compressSN allocZeroedSN : Nat)
    (hcompress : ∀ stPtr blkPtr dq st bs,
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Spqr.Defs.extSha256CompressSym) ctx
        (sha256CompressSpec F shaInv stPtr blkPtr dq st bs compressSN))
    (hallocZeroed : ∀ gid0 ma0 m0 pf sf pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocZeroedSpec (env.mShared gid0 ma0 m0 pf sf).Heap (env.mShared gid0 ma0 m0 pf sf).Block
          CALLOC_ALLZEROP_ZERO_MAX pa sa allocZeroedSN))
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (gid0 ma0 m0 paFloor saFloor : Nat) :
    SpqrGreaterDeps F K ctx (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor) :=
  let m := mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor
  let mSha := mSharedSha env shaInv gid0 ma0 m0 paFloor saFloor
  let hchLoaded := chain_loaded_of_full hctx
  let dropCtx := spqrLoaded_to_protoDropCodeCtx hctx
  let hde := dealloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor
  let hkdfCtx := spqrLoaded_to_kdfAuthCodeCtx hctx hro
  let hm : ctx ⊢ mSha.Ctx := env.hmShared gid0 ma0 m0 paFloor saFloor
  let hal : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec mSha.Heap mSha.Block a s 4880) :=
    fun a s => by have h := rust_alloc_in_runtime_ctx mSha a s env.hplR env.hrt hm; rw [mSharedSha_mallocStackNeed] at h; exact h
  let hdeSha : ∀ p r a s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockBudgetSpec mSha.Heap mSha.Block p r a s 1680) :=
    fun p r a s => by have h := rust_dealloc_block_in_runtime_ctx mSha p r a s env.hplR env.hrt hm; rw [mSharedSha_freeStackNeed] at h; exact h
  let hreSha : ∀ p bs r a s, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec mSha.Heap mSha.Block p bs r a s 4960) :=
    fun p bs r a s => by have h := rust_realloc_in_runtime_ctx mSha p bs r a s env.hplR env.hrt hm; rw [mSharedSha_reallocStackNeed] at h; exact h
  let hazSha : ∀ a s, AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec mSha.Heap mSha.Block CALLOC_ALLZEROP_ZERO_MAX a s allocZeroedSN) :=
    fun a s => abiCallOk_frame_conseq shaInv (hallocZeroed gid0 ma0 m0 paFloor saFloor a s) (Nat.le_refl _)
      (fun _ => by dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap, mSharedSha_block]; sep_perm)
      (fun _ _ => by dsimp only [rdlAllocZeroedSpec, mSha, mSharedSha_heap, mSharedSha_block]; rw [SpqrPoolEnv.mShared_block]; sep_perm)
  let hkdfDeps : SpqrKdfAuthExtDeps F onExit pl ctx mSha 4880 allocZeroedSN 1680 compressSN :=
    { shim_ok := shim_once_ok env, alloc_ok := hal, alloc_zeroed_ok := hazSha
      dealloc_ok := hdeSha, memcpy_ok := memcpy_ctx_ok env, memset_ok := hmemset
      compress_ok := compress_mSharedSha_ok env shaInv hcompress gid0 ma0 m0 paFloor saFloor }
  let hchainDeps : ChainExtDeps onExit pl ctx F mSha 4976 (1232 + compressSN) 4880 4960 1680 :=
    { ro_cst32 := Entails.trans hro (by extract_loaded_ctx)
      ro_cst16_100 := Entails.trans hro (by extract_loaded_ctx)
      slice_concat_ok := slice_concat2_chain_ok (by omega) hpl.kdfAuth hkdfCtx hkdfDeps
      hkdf_ok := hkdf_to_slice_chain_ok (Nat.le_refl _) hpl.kdfAuth hkdfCtx hkdfDeps
      shim_ok := shim_once_ok env, alloc_ok := hal, realloc_ok := hreSha, dealloc_ok := hdeSha
      memcpy_ok := fun srcBs => memcpy_ctx_ok env .full srcBs, memmove_ok := hmemmove }
  let hhkdf_sha := hkdf_to_slice_sha_chain_ok (hkdfSN := 1232 + compressSN)
    shaInv (Nat.le_refl _) hpl.kdfAuth hkdfCtx (memcpy_ctx_ok env) hmemset hcompress
  { decodeSN := spqrDecodeStatePoolSN
    chainFromPbSN := 256 + 1680
    chainRecvKeySN := chainRecvKeyPoolSN (1232 + compressSN)
    chainIntoPbSN := 352 + 4880 + 1680
    encSN := pqRatchetEncodeStackNeed 4880
    dropPqSN := 96 + 1680
    decodePhys := spqrDecodeStatePoolPhys F K
    decodeSlots := spqrDecodeStatePoolSlots F K
    chainFromPbPhys := fun _ => 0
    chainFromPbSlots := fun _ => 0
    chainRecvKeyPhys := chainRecvKeyPoolPhys
    chainRecvKeySlots := chainRecvKeyPoolSlots
    chainIntoPbPhys := fun ch => optAllocPhysCost (112 * ch.links.length)
    chainIntoPbSlots := fun ch => optAllocSlotsCost (112 * ch.links.length)
    chainIntoPb_phys_ge := fun _ => Nat.le_refl _
    encPhys := pqRatchetEncodePhysNeed
    encSlots := pqRatchetEncodeSlotsNeed
    memcpy_ok := memcpy_ctx_ok env
    decode_state_ok := fun vP srP dq bs pa sa => by
      refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl ∗ shaInv)
        (spqr_decode_state_shared_sym_ok F K
          { env := env, hpl := hpl, hctx := hctx, hro := hro, hplW := hplW, hwctx := hwctx }
          gid0 ma0 m0 paFloor saFloor vP srP dq bs pa sa)
        (Nat.le_refl _)
        (fun _ => by unfold spqrDecodeStateSpec; dsimp only [m, mSharedOnce_heap, mSharedOnce_block]; sep_perm)
        (fun _ _ => by
          unfold spqrDecodeStateSpec; dsimp only [m, mSharedOnce_heap, mSharedOnce_block]
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
          refine Entails.trans ?_ (sepExists_intro _ pa')
          refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm)
    chain_from_pb_ok := chain_from_pb_top_ok m hpl hchLoaded 1680 hde
    chain_recv_key_ok := fun sretPtr selfPtr ch ep idx pa sa => by
      refine abiCallOk_frame_conseq (SpqrOnceStorageInv pl)
        (chain_recv_key_shared_ok F env shaInv gid0 ma0 m0 paFloor saFloor
          hpl.chain hpl.rawVec (Entails.trans hctx (by extract_loaded_ctx))
          (Entails.trans hctx (by extract_loaded_ctx)) (Entails.trans hctx (by extract_loaded_ctx))
          hpl.kdfAuth.ven_cat_shim hpl.kdfAuth.ven_cat_alloc hpl.kdfAuth.ven_cat_mc0 hpl.kdfAuth.ven_cat_mc1
          (memcpy_ctx_ok env) hchainDeps hhkdf_sha sretPtr selfPtr ch ep idx pa sa)
        (Nat.le_refl _)
        (fun _ => by unfold chainRecvKeySpec; dsimp only [m, mSharedOnce_heap, mSharedOnce_block, mSha, mSharedSha_heap]; sep_perm)
        (fun _ _ => by
          unfold chainRecvKeySpec; dsimp only [m, mSharedOnce_heap, mSharedOnce_block, mSha, mSharedSha_heap]
          rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
          refine Entails.trans ?_ (sepExists_intro _ pa')
          refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm)
    chain_into_pb_ok := chain_into_pb_top_ok m hpl hchLoaded 4880 1680
      (shim_once_ok env) (alloc_once_ok env shaInv gid0 ma0 m0 paFloor saFloor) hde
    encode_to_vec_ok := encode_to_vec_once_ok env shaInv hpl hctx gid0 ma0 m0 paFloor saFloor
    drop_pq_state_ok := fun p st pa sa =>
      drop_glue_pq_ratchet_state_pb_ok m p st pa sa 1680 hpl.protoDrop dropCtx hde }

/-- Closed physical/slot/stack budget check on a `SpqrRecvGreaterWitness` (independent of pool
ghost state `(gid0, ma0, m0, paFloor, saFloor)`). -/
@[expose] def greaterWitnessBudgetOk {F : ShaCompress} {K : MlKem}
    {stateBs msgBs : List (BitVec 8)} (compressSN stackNeed : Nat)
    (w : SpqrRecvGreaterWitness F K stateBs msgBs) : Prop :=
  spqrDecodeStatePoolPhys F K stateBs + chainRecvKeyPoolPhys w.ch0 0#64 w.mp.index +
    optAllocPhysCost (112 * w.ch1.links.length) + pqRatchetEncodePhysNeed w.stOut ≤
      SPQR_SHARED_MARGINAL_PHYS ∧
  spqrDecodeStatePoolSlots F K stateBs + chainRecvKeyPoolSlots w.ch0 0#64 w.mp.index +
    optAllocSlotsCost (112 * w.ch1.links.length) + pqRatchetEncodeSlotsNeed w.stOut ≤
      SPQR_SHARED_MARGINAL_SLOTS ∧
  0x1380 + max 16 (max spqrDecodeStatePoolSN (max (256 + 1680)
    (max (chainRecvKeyPoolSN (1232 + compressSN))
      (max (352 + 4880 + 1680) (max (pqRatchetEncodeStackNeed 4880) (96 + 1680)))))) ≤
      stackNeed

/-- Pooled `.gib2` `Cli.ExtDepsProtocol3.spqrRecvSpec` contract (`64 MiB` / `16,384` slots)
for any `recvTerminates` predicate guaranteeing `SpqrRecvGreaterChainOk` and
`greaterWitnessBudgetOk`, with **zero** ML-KEM-768 or `SampleNttExcuseCtx` dependencies. -/
theorem spqr_recv_greater_cli_pool_ok (F : ShaCompress) (K : MlKem)
    (stateValid : List (BitVec 8) → Prop) (recvTerminates : List (BitVec 8) → List (BitVec 8) → Prop)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {shaInv : SepProp}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl)
    (hplW : WirePlacement pl) (hwctx : ctx ⊢ WireLoadedCtx pl)
    (compressSN allocZeroedSN : Nat)
    (hcompress : ∀ stPtr blkPtr dq st bs,
      AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Spqr.Defs.extSha256CompressSym) ctx
        (sha256CompressSpec F shaInv stPtr blkPtr dq st bs compressSN))
    (hallocZeroed : ∀ gid0 ma0 m0 pf sf pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocZeroedSpec (env.mShared gid0 ma0 m0 pf sf).Heap (env.mShared gid0 ma0 m0 pf sf).Block
          CALLOC_ALLZEROP_ZERO_MAX pa sa allocZeroedSN))
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (pa sa stackNeed : Nat)
    (hwit : stateValid stateBs → stateBs.length ≤ 300000 → msgBs.length ≤ 2097152 →
      recvTerminates stateBs msgBs →
      ∃ w : SpqrRecvGreaterWitness F K stateBs msgBs, greaterWitnessBudgetOk compressSN stackNeed w) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec F K stateValid recvTerminates
        env.mGib2.Heap env.mGib2.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs
        (SpqrOnceStorageInv pl ∗ shaInv) (SpqrOnceStorageInv pl ∗ shaInv)
        pa sa SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS stackNeed) := by
  intro rb cap hsp hcap
  dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.spqrRecvSpec]
  have hvec : RustVecU8Own = SpqrByteVecOwn := rfl
  have hres : SpqrRecvResultOwn = RecvResultOwn := rfl
  rw [hvec, hres]
  let rest0 := ptsToUninit sretPtr 0x30 ∗ SpqrByteVecOwn env.mGib2.Block stateVecPtr dqSt stateBs ∗
    SpqrByteVecOwn env.mGib2.Block msgVecPtr dqMsg msgBs ∗ env.mGib2.Heap pa sa ∗
    (SpqrOnceStorageInv pl ∗ shaInv)
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = stateVecPtr ∧ rb.x1 = msgVecPtr ∧ rb.x8 = sretPtr ∧
        stateVecPtr ≠ 0#64 ∧ stateVecPtr.toNat % 8 = 0 ∧ stateVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        msgVecPtr ≠ 0#64 ∧ msgVecPtr.toNat % 8 = 0 ∧ msgVecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
        stateBs.length ≤ 300000 ∧ stateValid stateBs ∧ msgBs.length ≤ 2097152 ∧
        !(recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs).isPanic ∧
        recvTerminates stateBs msgBs ∧ SPQR_RECV_POOL_PHYS ≤ pa ∧ SPQR_RECV_POOL_SLOTS ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest0))
    (by dsimp only [rest0]; sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
    hsr_nz, hsr_al, hsr48, hst300k, hval, hmsg2m, hnoP, hterm, hpa, hsa⟩ => ?_
  obtain ⟨w, hbp, hbs, hbstk⟩ := hwit hval hst300k hmsg2m hterm
  have henter := enter_spqrSharedPool env (physAvail := pa) (slotsAvail := sa)
    (paFloor := pa - SPQR_RECV_POOL_PHYS) (saFloor := sa - SPQR_RECV_POOL_SLOTS)
    (pa := SPQR_SHARED_MARGINAL_PHYS) (sa := SPQR_SHARED_MARGINAL_SLOTS)
    (by unfold DESER_WARMUP_PHYS SPQR_RECV_POOL_PHYS SPQR_SHARED_MARGINAL_PHYS at *; omega)
    (by unfold SPQR_RECV_POOL_SLOTS SPQR_SHARED_MARGINAL_SLOTS at *; omega)
  refine Reaches.mono_pre
    (P' := (∃ₛ gid0 ma0 m0 : Nat,
        (env.mShared gid0 ma0 m0 (pa - SPQR_RECV_POOL_PHYS) (sa - SPQR_RECV_POOL_SLOTS)).Heap
          SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
        SpqrByteVecOwn (MallocngBlock γ) stateVecPtr dqSt stateBs ∗
        SpqrByteVecOwn (MallocngBlock γ) msgVecPtr dqMsg msgBs ∗
        (SpqrOnceStorageInv pl ∗ shaInv)))
    (by dsimp only [rest0, SpqrPoolEnv.mGib2_heap, SpqrPoolEnv.mGib2_block]; sep_rw [henter]; sep_frame) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ma0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun m0 => ?_
  let paFloor := pa - SPQR_RECV_POOL_PHYS
  let saFloor := sa - SPQR_RECV_POOL_SLOTS
  let d := mkSpqrGreaterDepsOnce F K env hpl hctx hro hplW hwctx compressSN allocZeroedSN
    hcompress hallocZeroed hmemset hmemmove gid0 ma0 m0 paFloor saFloor
  have hp_need : greaterPhysNeed d w ≤ SPQR_SHARED_MARGINAL_PHYS := by
    dsimp only [greaterPhysNeed, d, mkSpqrGreaterDepsOnce]; omega
  have hs_need : greaterSlotsNeed d w ≤ SPQR_SHARED_MARGINAL_SLOTS := by
    dsimp only [greaterSlotsNeed, d, mkSpqrGreaterDepsOnce]; omega
  have hstk_need : greaterStackNeed d ≤ stackNeed := by
    dsimp only [greaterStackNeed, greaterMcs, d, mkSpqrGreaterDepsOnce]; exact hbstk
  have hmax : SPQR_SHARED_MARGINAL_PHYS ≤ MAX_MALLOC_REQ := by
    unfold SPQR_SHARED_MARGINAL_PHYS MAX_MALLOC_REQ; omega
  have hcall := spqr_recv_greater_sym_ok F K (mSharedOnce env shaInv gid0 ma0 m0 paFloor saFloor) d
    stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs emp
    SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS w
    hpl.topApi (to_topApi hctx hro) (by omega) hmax rb cap hsp (Nat.le_trans hstk_need hcap)
  refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
  · dsimp only [spqrRecvSpec, mSharedOnce_heap, mSharedOnce_block,
      SpqrPoolEnv.mGib2_heap, SpqrPoolEnv.mGib2_block]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun pa0 => sepExists_elim fun sa0 => pure_sepConj_elim_left fun _ => ?_
    have hexit := exit_spqrSharedPool env gid0 ma0 m0 paFloor saFloor pa0 sa0
    refine Entails.trans ?_ (sepExists_intro _ (paFloor + pa0))
    refine Entails.trans ?_ (sepExists_intro _ (saFloor + sa0))
    refine pure_sepConj_intro_left ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ ?_
    rw [sepConj_emp]; sep_rw [hexit]; sep_perm
  · dsimp only [spqrRecvSpec, mSharedOnce_heap, mSharedOnce_block]; rw [sepConj_emp]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨hx0, hx1, hx8, hst_nz, hst_al, hst24, hmsg_nz, hmsg_al, hmsg24,
          hsr_nz, hsr_al, hsr48, by omega, by omega, hnoP, hp_need, hs_need⟩ Entails.rfl))))
    sep_perm

end BugInjection.Proofs.Computational.SynSkipKey.SpqrRecvNoDecaps
