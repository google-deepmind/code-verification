/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Top
import LibsignalBinary.Proofs.Crypto.MlKem.Incremental768
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.Spqr.PoolAlloc3g
import LibsignalBinary.Proofs.Spqr.PoolAlloc
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt
import LibsignalBinary.Proofs.Cli.LinkExtSpqrHwcapAes
import LibsignalBinary.Proofs.Cli.LinkSpqrPanics

/-!
# Concrete `.gib2` Pooled `decode_state` & `spqr::recv` Link Contracts (`Cli.LinkExtSpqrPool`)

Part of [LibsignalBinary](../../../README.md).

Re-exports `LinkExtSpqrPool3`, assembles the `.gib2` SPQR pool environment/dependencies and pure
budget bounds, and proves `cli_spqr_decode_state_pool_ok`, `cli_spqr_recv_pool_ok`,
`cli_spqr_recv_stuck_ok`, `cli_mlkem768_decapsulate_{stuck,reaches_stuck}_ok`, and
`cli_spqr_recv_panic_{ok,mainCtx_ok}`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrPool

export LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_decode_varint_slow_ok cli_decode_varint_slow_gib2_ok cliGib2_heap_le_max
  cliSpqrKdfAuthExtDeps cliSpqrPolyExtDeps
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  unpooledEncIntoPbPhys unpooledEncIntoPbSlots unpooledDecIntoPbPhys unpooledDecIntoPbSlots
  cli_poly_encoder_into_pb_gib2_ok
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_poly_decoder_into_pb_gib2_ok cliSpqrInitApiDeps
  cli_spqr_initial_state_b2a_bounded_of_nonProtocol cli_spqr_initial_state_b2a_bounded_ok
  cliProtocolExtSpqr_holds
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_spqr_initial_state_bounded_ok cli_spqr_initial_state_of_nonProtocol cli_spqr_initial_state_ok
  cliGib2_heap_le_max_onExit cli_decode_varint_slow_of_nonProtocolNoMlKem
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_decode_varint_slow_gib2_of_nonProtocolNoMlKem cli_sha256_compress_spqr_of_nonProtocolNoMlKem
  cliSpqrKdfAuthExtDeps_of_nonProtocolNoMlKem cliSpqrPolyExtDeps_of_nonProtocolNoMlKem
  cli_poly_encoder_into_pb_gib2_of_nonProtocolNoMlKem
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (
  cli_poly_decoder_into_pb_gib2_of_nonProtocolNoMlKem cliSpqrInitApiDeps_of_nonProtocolNoMlKem
  cli_spqr_initial_state_b2a_bounded_of_nonProtocolNoMlKem
  cli_spqr_initial_state_bounded_of_nonProtocolNoMlKem
  cli_spqr_initial_state_of_nonProtocolNoMlKem
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cliProtocolExtSpqr_of_nonProtocolNoMlKem)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac GName MachineRegs AbiCallOk Reaches StackBelow Entails
  regsOwn ptsTo ptsToU8 ptsToUninit pure_sepConj_intro_left sepConj_mono_right sepExists_elim sepExists_intro sepExists_mono)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface MallocngBlock CALLOC_ALLZEROP_ZERO_MAX callocNonOomSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost MMAP_THRESHOLD)
open CryptoVerification.LibsignalSpqrV1 (MlKem Version Direction Epoch EpochSecret Chain ChainPB ChainParamsPB
  VersionNegotiationPB V1State PqRatchetState States Message spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith recv stateVersion)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement LibsignalCliStaticLoaded)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtx SampleNttStuckPost)
open LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers (hmacPhysCost hmacSlotsCost libcruxHmacSha256VecSpec)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (abiCallOk_frame_conseq mallocngWithFrame)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.PoolAlloc (SpqrPoolEnv SPQR_DECODE_POOL_PHYS SPQR_DECODE_POOL_SLOTS SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS
  SpqrPooledSiblingDeps SpqrPoolExtDeps authUpdateLe32Phys authUpdateLe32Slots mkSpqrRecvDepsOnce mkSpqrStatesFromPbDepsOnce
  mkSpqrInitApiDepsOnce mkSpqrTopApiDepsOnce SpqrSiblingBudgetsOk topStateTight_recv_budget_le spqr_decode_state_pool_mono_sym_ok spqr_recv_cli_pool_mono_sym_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (mSharedSha mSharedSha_block mSharedSha_freeStackNeed mSharedSha_heap mSharedSha_mallocStackNeed calloc_mShared_ok)
open LibsignalBinary.Proofs.Cli.MainExecStartup (
  cliShaHwStorageInv cliMkMallocngGib2RawOnExit cliMkMallocngGib2OnExit
  cliMkMallocngGib2Raw cliMkMallocngGib2
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtPlacement CliRuntimeFmtCtx)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded cliStartupPlacement_of_full
  libsignalCliStaticLoaded_to_nonProtocol nonProtocol_to_noMlKem
  nonProtocol_to_calloc_allzerop nonProtocol_to_cryptoFull nonProtocol_to_panicHook
  nonProtocol_to_runtime nonProtocol_to_spqrExtRo nonProtocol_to_spqrFull nonProtocol_to_wire
  noMlKem_to_runtime noMlKem_to_spqrExtRo noMlKem_to_spqrFull noMlKem_to_wire
  cli_memcpy_uninit_of_nonProtocol cli_memmove_in_buf_of_nonProtocol cli_memmove_of_nonProtocol
  cli_memset_of_nonProtocol cli_memset_uninit_of_nonProtocol
  cli_memmove_in_buf_of_nonProtocolNoMlKem cli_memset_uninit_of_nonProtocolNoMlKem
)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsRecvPool (chainRecvKeyPanicPoolSN chainRecvKeySmallB_of_chainOk)

/-! ## 1. Pure Polymorphic `States::recv`, Stack, & Panic Budget Bounds -/

private theorem maxUpTo_le {f : Nat → Nat} {c : Nat} : ∀ n, (∀ k ≤ n, f k ≤ c) → Spqr.ChunkedRecvEkBase.maxUpTo f n ≤ c
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => Nat.max_le.mpr ⟨maxUpTo_le n (fun k hk => h k (Nat.le_succ_of_le hk)), h (n + 1) (Nat.le_refl _)⟩

section PureBounds
variable {F : CryptoGames.LibsignalSession.ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {γ : GName} {env : SpqrPoolEnv onExit pl ctx γ} {shaInv : SepProp}

private theorem spqrStatesRecv_cost_le (hpl : Spqr.BundleLoadedCtx.SpqrFullPlacement pl)
    (hctx : ctx ⊢ Spqr.BundleLoadedCtx.SpqrFullLoadedCtx pl) (hro : ctx ⊢ Spqr.BundleLoadedCtx.SpqrExtRoCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr Spqr.Defs.extMemsetSym) ctx (VerifiedLibraries.MuslRust.memsetSpec oldBs)) (g m1 m2 pf sf : Nat)
    (hc : sib.encodeBytesPhys = Spqr.PoolAlloc3b1.polyEncodeBytesPoolPhys ∧ sib.encodeBytesSlots = Spqr.PoolAlloc3b1.polyEncodeBytesPoolSlots ∧
      sib.addChunkPhys = Spqr.PoolAlloc3c1.polyAddChunkPoolPhys ∧ sib.addChunkSlots = Spqr.PoolAlloc3c1.polyAddChunkPoolSlots ∧
      sib.decodedMsgPhys = Spqr.PoolAlloc3g.polyDecodedMsgPoolPhys ∧ sib.decodedMsgSlots = Spqr.PoolAlloc3g.polyDecodedMsgPoolSlots ∧
      ext.authUpdatePhys = authUpdateLe32Phys ∧ ext.authUpdateSlots = (fun _ => authUpdateLe32Slots))
    {st : States spqrPolyApi (spqrAuthApi F)} (hbok : CryptoVerification.SpqrV1Sync.SendTotal.BOkTight st) :
    let rdeps := mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset g m1 m2 pf sf
    Spqr.StatesRecv.spqrStatesRecvPhysNeed hpl.recv (Spqr.BundleLoadedCtx.spqrLoaded_to_recvCodeCtx hctx hro) rdeps st ≤ 18000000 ∧
      Spqr.StatesRecv.spqrStatesRecvSlotsNeed hpl.recv (Spqr.BundleLoadedCtx.spqrLoaded_to_recvCodeCtx hctx hro) rdeps st ≤ 6000 := by
  intro rdeps; rcases hbok with ⟨hb, _⟩; rcases hc with ⟨heb_p, heb_s, hac_p, hac_s, hdm_p, hdm_s, hau_p, hau_s⟩
  cases st <;> dsimp only [Spqr.StatesRecv.spqrStatesRecvPhysNeed, Spqr.StatesRecv.spqrStatesRecvSlotsNeed,
    Spqr.StatesRecvArmHelpers.statesRecvPhysNeed, Spqr.StatesRecvArmHelpers.statesRecvSlotsNeed, Spqr.StatesRecv.spqrChunkedRecvContracts,
    Spqr.ChunkedRecvEkSimple.keysSampledPhysNeed, Spqr.ChunkedRecvEkSimple.keysSampledSlotsNeed, Spqr.ChunkedRecvEkHdrSent.hdrSentPhysNeed,
    Spqr.ChunkedRecvEkHdrSent.hdrSentSlotsNeed, Spqr.ChunkedRecvEkSimple.ct1RecvPhysNeed, Spqr.ChunkedRecvEkSimple.ct1RecvSlotsNeed,
    Spqr.ChunkedRecvEkCt2.ekSentCt1PhysNeed, Spqr.ChunkedRecvEkCt2.ekSentCt1SlotsNeed, Spqr.ChunkedRecvNoHdr.noHdrPhysNeed,
    Spqr.ChunkedRecvNoHdr.noHdrSlotsNeed, Spqr.ChunkedRecvSendCt2.sendCt2PhysNeed, Spqr.ChunkedRecvSendCt2.sendCt2SlotsNeed,
    Spqr.ChunkedRecvCtLeaf.sendCt2EncPhysNeed, Spqr.ChunkedRecvCtLeaf.sendCt2EncSlotsNeed, Spqr.ChunkedRecvCtBraid.ekRecvAckPhysNeed,
    Spqr.ChunkedRecvCtBraidAck.ekRecvAckPhysNeedOf, Spqr.ChunkedRecvCtBraid.ekRecvAckSlotsNeed, Spqr.ChunkedRecvCtBraidAck.ekRecvAckSlotsNeedOf,
    Spqr.ChunkedRecvCtBraid.ct1AckPhysNeed, Spqr.ChunkedRecvCtBraid.ct1AckPhysNeedOf, Spqr.ChunkedRecvCtBraid.ct1AckSlotsNeed,
    Spqr.ChunkedRecvCtBraid.ct1AckSlotsNeedOf, rdeps, mkSpqrRecvDepsOnce] <;> try exact ⟨by decide, by decide⟩
  · rw [hac_p, hac_s, heb_p, heb_s, hb.2.1.2]; exact ⟨by decide, by decide⟩
  · rw [hac_p, hac_s, hdm_p, hdm_s, hb.2.2.2.1]; exact ⟨by decide, by decide⟩
  · rw [hac_p, hac_s]; exact ⟨by decide, by decide⟩
  · rw [hac_p, hac_s, hdm_p, hdm_s, hau_p, hau_s, hb.2.2.1]; dsimp only [authUpdateLe32Phys]; rw [hb.1.1]
    have hrP : Spqr.ChunkedRecvEkBase.maxUpTo reallocPhysCost 2174 ≤ 235424 := maxUpTo_le 2174 fun k hk => by
      simp only [reallocPhysCost, mallocPhysCost, Nat.lt_of_le_of_lt hk (by decide : 2174 < MMAP_THRESHOLD), ↓reduceIte]; exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
    have hrS : Spqr.ChunkedRecvEkBase.maxUpTo reallocSlotsCost 2174 ≤ 36 := maxUpTo_le 2174 fun _ _ => by dsimp only [reallocSlotsCost, mallocSlotsCost]; split <;> omega
    exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hrP _) _) _) _) (by decide),
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hrS _) _) _) _) (by decide)⟩
  · rw [hac_p, hac_s, hdm_p, hdm_s, hb.2.1]; exact ⟨by decide, by decide⟩
  · rw [hac_p, hac_s, hdm_p, hdm_s, heb_p, heb_s, hb.2.2.2.1, hb.2.1.2.2]; exact ⟨by decide, by decide⟩
  · rw [heb_p, heb_s, hb.2.1.2.1]; exact ⟨by decide, by decide⟩
  · rw [hac_p, hac_s, hdm_p, hdm_s, heb_p, heb_s, hb.2.2.1, hb.2.1.2.2]; exact ⟨by decide, by decide⟩

private theorem recv_and_panic_stackNeed_le (hpl : Spqr.BundleLoadedCtx.SpqrFullPlacement pl)
    (hctx : ctx ⊢ Spqr.BundleLoadedCtx.SpqrFullLoadedCtx pl) (hro : ctx ⊢ Spqr.BundleLoadedCtx.SpqrExtRoCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr Spqr.Defs.extMemsetSym) ctx (VerifiedLibraries.MuslRust.memsetSpec oldBs))
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl) (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (VerifiedLibraries.MuslRust.memmoveSpec .full dstBs srcBs)) (g m1 m2 pf sf : Nat)
    (hsn : sib.decodeSN = Spqr.PoolAlloc4.spqrDecodeStatePoolSN ∧ sib.encodeBytesSN = Spqr.PoolAlloc3b1.polyEncodeBytesPoolSN ∧
      sib.addChunkSN = Spqr.PoolAlloc3c1.polyAddChunkPoolSN ∧ sib.decodedMsgSN = Spqr.PoolAlloc3g.polyDecodedMsgPoolSN 32 ∧
      sib.encFromPbSN = Spqr.PoolAlloc3e1a.polyEncFromPbPoolSN ∧ sib.decFromPbSN = Spqr.PoolAlloc3f1a.polyDecFromPbPoolSN ∧
      sib.encIntoPbSN = Spqr.PoolAlloc3d.polyEncIntoPbPoolSN ∧ sib.decIntoPbSN = Spqr.PoolAlloc3d.polyDecIntoPbPoolSN ∧
      ext.compressSN = 208 ∧ ext.validatePkSN = 5824 ∧ ext.encaps2SN = 6128 ∧ ext.decapsSN = 27088 ∧
      ext.fmtSN = 16384 ∧ ext.allocZeroedSN = 4928 ∧ ext.hmacSN = 5152 ∧ ext.authUpdateSN = 13088) :
    let d := mkSpqrTopApiDepsOnce F K env hpl hctx hro hlog sib ext hmemset hmemmove g m1 m2 pf sf
    let rdeps := mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset g m1 m2 pf sf
    Spqr.TopApiDefs.recvStackNeed d ≤ cliProtocolOps.callStack ∧
      LinkSpqrPanics1.spqrRecvPanicStackNeed d (LinkSpqrPanicsEkCt2.statesRecvPanicStackNeed rdeps)
        (chainRecvKeyPanicPoolSN (1232 + ext.compressSN)) ≤ cliProtocolOps.callStack := by
  intro d rdeps; rcases hsn with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  dsimp only [Spqr.TopApiDefs.recvStackNeed, LinkSpqrPanics1.spqrRecvPanicStackNeed, d, rdeps, mkSpqrTopApiDepsOnce, mkSpqrRecvDepsOnce,
    mkSpqrStatesFromPbDepsOnce, mkSpqrInitApiDepsOnce, Spqr.StatesRecv.spqrStatesRecvStackNeed, Spqr.StatesRecvArmHelpers.statesRecvStackNeed,
    Spqr.StatesRecvArmHelpers.statesRecvMaxCalleeSN, Spqr.StatesRecv.spqrChunkedRecvContracts, Spqr.ChunkedRecvCtLeaf.ct2NextStackNeed,
    Spqr.ChunkedRecvCtRecvEk.ct1RecvEkStackNeed, Spqr.ChunkedRecvSendCt2.sendCt2StackNeed, Spqr.ChunkedRecvCtLeaf.sendCt2EncStackNeed,
    Spqr.ChunkedRecvCtBraid.ekRecvAckStackNeed, Spqr.ChunkedRecvCtBraidAck.ekRecvAckStackNeedOf, Spqr.ChunkedRecvCtBraid.ct1AckStackNeed,
    Spqr.ChunkedRecvCtBraid.ct1AckStackNeedOf, Spqr.ChunkedRecvNoHdr.noHdrStackNeed, Spqr.ChunkedRecvEkSimple.keysSampledStackNeed,
    Spqr.ChunkedRecvEkHdrSent.hdrSentStackNeed, Spqr.ChunkedRecvEkSimple.ct1RecvStackNeed, Spqr.ChunkedRecvEkCt2.ekSentCt1StackNeed,
    Spqr.ChunkedRecvEkCt2.ekSentCt1MidSN, LinkSpqrPanicsEkCt2.statesRecvPanicStackNeed, LinkSpqrPanicsEkCt2.ekSentCt1PanicStackNeed,
    Spqr.StatesFromPbCommon.statesFromPbStackNeed, Spqr.StatesFromPbCommon.statesSubStackNeed, Spqr.StatesIntoPbBase.statesIntoPbStackNeed,
    Spqr.InitApiDefs.initInnerStackNeed, Spqr.ProtoEncodeStateBase.pqRatchetEncodeStackNeed, Spqr.PoolAlloc2c.chainRecvKeyPoolSN,
    chainRecvKeyPanicPoolSN, cliProtocolOps]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]; exact ⟨by decide, by decide⟩

end PureBounds

/-- Every reachable `spqrRecvPanicBranchCost` on a `TopStateTight` input is bounded by `recvBranchCost`. -/
private theorem spqrRecvPanicBranchCost_le_recvBranchCost {F : CryptoGames.LibsignalSession.ShaCompress} {K : MlKem}
    {decodeC : List (BitVec 8) → Nat} {encC : PqRatchetState → Nat} {initInnerC : Version → Direction → List (BitVec 8) → Nat}
    {msgDeserC : Epoch → List (BitVec 8) → Nat} {statesFromPbC : V1State → Nat}
    {statesRecvC statesRecvPanC : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat}
    {statesIntoPbC : States spqrPolyApi (spqrAuthApi F) → Nat} {chainFromPbC : ChainPB → Nat}
    {chainNewC : List (BitVec 8) → Direction → ChainParamsPB → Nat} {chainFromC : Option ChainPB → Option VersionNegotiationPB → Nat}
    {chainIntoPbC : Chain → Nat} {chainAddEpochC : Chain → EpochSecret → Nat} {chainRecvKeyC rkPanicC : Chain → Epoch → BitVec 32 → Nat}
    {stateBs msgBs : List (BitVec 8)} (htight : TopStateTight F K stateBs)
    (hpan : (recv (spqrDeps F K) (spqrHkdfWith F) stateBs msgBs).isPanic = true) (hstPan : ∀ st msg, statesRecvPanC st msg ≤ statesRecvC st msg)
    (hrkPan : ∀ {authKey dir secret sendCtr recvSet ch ep idx},
      CryptoVerification.SpqrV1Sync.ChainSync.ChainOk F authKey dir secret sendCtr recvSet ch →
      CryptoVerification.SpqrV1Sync.SendTotal.RecvSmallTight ch → rkPanicC ch ep idx ≤ chainRecvKeyC ch ep idx) :
    LinkSpqrPanics1.spqrRecvPanicBranchCost F K decodeC msgDeserC statesFromPbC statesRecvC statesRecvPanC
      chainFromPbC chainNewC chainFromC chainAddEpochC rkPanicC stateBs msgBs ≤
    Spqr.TopApiDefs.recvBranchCost F K decodeC encC initInnerC msgDeserC statesFromPbC statesRecvC statesIntoPbC
      chainFromPbC chainNewC chainFromC chainIntoPbC chainAddEpochC chainRecvKeyC stateBs msgBs := by
  obtain ⟨w, mp, _, _, _, hw, _, hmp, _, _, _, _, _, _, hdec_ok, hcase⟩ := LinkSpqrPanics1.topStateTight_recv_panic_cases htight hpan
  dsimp only [LinkSpqrPanics1.spqrRecvPanicBranchCost, Spqr.TopApiDefs.recvBranchCost, Spqr.TopApiDefs.recvV1CoreCost]; rw [hmp, hdec_ok]
  have h10 : (1#8 == 0#8) = false := rfl
  have hvn_min : (CryptoVerification.SpqrV1Sync.TopSync.vnOf w.dir w.authKey).minVersion.truncate 8 = 1#8 := rfl
  cases hcase with
  | greater hgt hvn hcf _ =>
    have hne1 : mp.version ≠ 1#8 := fun h => by rw [h] at hgt; exact absurd hgt (by decide)
    have hlt : ¬ (mp.version < 1#8) := fun h => by rw [BitVec.lt_def] at h hgt; omega
    have hgt' : mp.version > 1#8 := hgt
    rw [hvn] at hcf ⊢; dsimp only [CryptoVerification.SpqrV1Sync.TopSync.topPb, stateVersion, CryptoVerification.LibsignalSpqrV1.Version.toU8]
    simp only [hne1, hvn_min, hlt, Bool.not_true, Bool.and_false, Bool.false_eq_true, h10, hgt', ↓reduceIte, hcf]
    have hle := hrkPan (ep := 0#64) (idx := mp.index) hw.htop.hok hw.hsmall
    cases w.ch? <;> dsimp only [Option.map] <;> exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_trans hle (Nat.le_add_right _ _)) _) _
  | v1States sckaMsg hv1 hdes hfp hpan_st =>
    rcases hw.htop.hvn with hvn0 | hvn0 <;> rw [hvn0] <;> (
      dsimp only [CryptoVerification.SpqrV1Sync.TopSync.topPb, stateVersion, CryptoVerification.LibsignalSpqrV1.Version.toU8]
      simp only [hv1, hvn_min, show (1#8 != 1#8) = false from rfl, Bool.false_and, h10, show ¬(1#8 < (1#8 : BitVec 8)) by decide, show (1#8 == 1#8) = true from rfl, ↓reduceIte, Bool.false_eq_true]
      dsimp only [spqrDeps]; rw [hdes]; dsimp only []; rw [hfp]; dsimp only []
      cases hsr : w.st.recv K sckaMsg with
      | ok _ => rw [hsr] at hpan_st; cases hpan_st
      | error e => cases e with | err _ => rw [hsr] at hpan_st; cases hpan_st | panic _ => simp only [Nat.add_assoc, Nat.add_zero]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (hstPan w.st sckaMsg) _) _) _)
  | v1Chain sckaMsg rOut ch1 _ hv1 hdes hfp hsr hep_nz hcf hadd hok1 hsmall1 _ =>
    rcases hw.htop.hvn with hvn0 | hvn0 <;> rw [hvn0] at hcf ⊢ <;> (
      dsimp only [CryptoVerification.SpqrV1Sync.TopSync.topPb, stateVersion, CryptoVerification.LibsignalSpqrV1.Version.toU8]
      simp only [hv1, hvn_min, show (1#8 != 1#8) = false from rfl, Bool.false_and, h10, show ¬(1#8 < (1#8 : BitVec 8)) by decide, show (1#8 == 1#8) = true from rfl, ↓reduceIte, Bool.false_eq_true]
      dsimp only [spqrDeps]; rw [hdes]; dsimp only []; rw [hfp]; dsimp only []; rw [hsr]; dsimp only []; rw [beq_false_of_ne hep_nz]; simp only [Bool.false_eq_true, ↓reduceIte, hcf]
      cases hkey : rOut.key <;> rw [hkey] at hadd <;> (try cases hadd) <;> (try (dsimp only [] at hadd ⊢; rw [hadd]; dsimp only [])) <;>
        (have hle := hrkPan (ep := mp.epoch - 1#64) (idx := mp.index) hok1 hsmall1; simp only [Nat.add_assoc]
         exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_trans hle (Nat.le_add_right _ _)) _) _) _) _) _) _))

/-! ## 2. Concrete `.gib2` Pool Environment & External/Sibling Dependency Assembly -/

private theorem cli_decaps768_ctx {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} {ctx : SepProp}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) :
    ctx ⊢ Crypto.MlKem.Decaps768Defs.Decaps768LoadedCtx pl :=
  Entails.trans (Entails.trans (Entails.trans (nonProtocol_to_cryptoFull hstat) (Crypto.BundleSpec.cryptoFullLoadedCtx_mlkem pl))
    (Crypto.MlKem.Top.mlkemLoadedCtx_inc768 pl)) (Crypto.MlKem.Incremental768.incremental768LoadedCtx_decaps768 (Crypto.Top.crypto_full_satisfies hfull.cryptoFull).mlkem.inc768.placement)

section CliPoolInternal

variable {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
  {phdrBytes tdataBytes : List (BitVec 8)} (hfull : LibsignalCliFullPlacement pl entryAddr)
  (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)

private def cliSpqrPoolEnv : SpqrPoolEnv (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx γ where
  hplM := hfull.mallocng; muslDeps := MainExecStartup1.cliMuslAllocDepsGib2 _ hfull.cliAll hfull.extra.sym_errno
  auxvPtr := AtomSep.Process.execveAuxvPtr sp0 (MainExecStartup1.cliInputs0 i)
  pairs := Runtime.StartupCli.Defs.transparentAuxvEntries (MainExecStartup1.cliInputs0 i) phdrAddr 56 phnum entryAddr
  randPtr := Runtime.StartupCli.Defs.transparentRandomAddr (MainExecStartup1.cliInputs0 i)
  rand16 := (MainExecStartup1.cliInputs0 i).init.auxv.randomBytes; secureByte := 0#8
  hplR := hfull.runtime; hrt := nonProtocol_to_runtime hstat; hm := hm

private theorem reaches_open_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {φ : Prop} {Q : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) Q) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) Q :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left h)

private theorem cli_hmac_mShared_ok (gid0 ma0 m0 paFloor saFloor : Nat) (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac) (key data : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out; let env := cliSpqrPoolEnv hfull i Q sp0 γ hstat hm
    AbiCallOk onExit (pl.symAddr Spqr.Defs.extLibcruxHmacSym) ctx
      (Spqr.ChunkedRecvDeps.libcruxHmacSha256CallSpec realCrypto.F (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) sretPtr keyPtr dataPtr dqKey dqData key data pa sa hmacPhysCost hmacSlotsCost 5152) := by
  intro onExit env; let mS := env.mShared gid0 ma0 m0 paFloor saFloor; have ⟨hcalloc_c, hallzerop_c⟩ := nonProtocol_to_calloc_allzerop hstat
  have hvec := (Crypto.Top.crypto_full_satisfies hfull.cryptoFull).sym.libcrux_hmac_sha256_vec_ok mS sretPtr keyPtr dqKey key dataPtr dqData data
    (some 32#64) CALLOC_ALLZEROP_ZERO_MAX pa sa 4928 (by decide) env.hplR
    (Entails.trans (nonProtocol_to_cryptoFull hstat) (Crypto.BundleSpec.cryptoFullLoadedCtx_sym pl)) env.hrt (env.hmShared gid0 ma0 m0 paFloor saFloor)
    (calloc_mShared_ok env hfull.cliAll.mallocngExt hcalloc_c hallzerop_c (cli_memset_uninit_of_nonProtocol hfull hstat) gid0 ma0 m0 paFloor saFloor pa sa)
  change AbiCallOk onExit (pl.symAddr Crypto.Hmac.HmacHelpers.libcruxHmacSym) ctx _
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [Spqr.ChunkedRecvDeps.libcruxHmacSha256CallSpec]
  refine reaches_open_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx8, hk32, hd32, hkb, hdb, hsr_al, hsr24, hpa, hsa⟩ => ?_
  have hx5_1 : rb.x5.truncate 32 &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq (by
    have h8 : rb.x5.toNat % 256 = 1 := by simpa [BitVec.truncate, BitVec.toNat_setWidth] using congrArg BitVec.toNat hx5
    change (rb.x5.toNat % 2 ^ 32) &&& 1 = 1; rw [Nat.and_one_is_mod]; omega)
  refine Reaches.conseq ?_ (fun _ => ?_) (hvec rb 5152 hsp (by dsimp [libcruxHmacSha256VecSpec]; rw [SpqrPoolEnv.mShared_mallocStackNeed, SpqrPoolEnv.mShared_freeStackNeed]; decide))
  · dsimp only [libcruxHmacSha256VecSpec, Crypto.Hmac.HmacHelpers.libcruxHmacSha256Spec, Crypto.Hmac.HmacHelpers.EncodeTagOpt]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hx0, hx1,
      by rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk32 (by decide))], hk32, hkb, hx3,
      by rw [hx4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hd32 (by decide))], hd32, hdb, ⟨hx5_1, hx6⟩, hx8, hsr_al, hsr24, hpa, hsa⟩ Entails.rfl)))
  · refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [libcruxHmacSha256VecSpec, Crypto.Hmac.HmacHelpers.hmacTagOutLen, realCrypto]
    rw [SpqrPoolEnv.mShared_block, HookDischarge.CryptoSha256.SpqrBridge.sha256CompressState_eq_spqrSha256Compress]
    refine sepExists_elim fun outPtr => AtomSep.pure_sepConj_elim_left fun ⟨honz, _, _, hobnd⟩ => ?_
    let tagBs := (CryptoGames.HMAC.hmacWith CryptoVerification.LibsignalSpqrV1.sha256Compress key data).take 32
    have htag32 : tagBs.length = 32 := by rw [List.length_take, Crypto.Sha2.HaclPure.hmacWith_length]; decide
    refine Entails.trans ?_ (sepExists_intro _ (pa - hmacPhysCost)); refine Entails.trans ?_ (sepExists_intro _ (sa - hmacSlotsCost))
    have hpack : (AtomSep.ptsToU64 sretPtr .full 32#64 ∗ AtomSep.ptsToU64 (sretPtr + 8#64) .full outPtr ∗ AtomSep.ptsToU64 (sretPtr + 16#64) .full 32#64 ∗
        ptsTo outPtr .full tagBs ∗ ptsToUninit (outPtr + 32#64) 0 ∗ MallocngBlock γ outPtr 32) ⊢ Spqr.Defs.SpqrByteVecOwn (MallocngBlock γ) sretPtr .full tagBs := by
      unfold Spqr.Defs.SpqrByteVecOwn; refine Entails.trans ?_ (sepExists_intro _ 32); refine Entails.trans ?_ (sepExists_intro _ outPtr)
      simp only [htag32, show ¬(32 = 0) by decide, ↓reduceIte, Nat.sub_self]; exact pure_sepConj_intro_left ⟨hsr24, Nat.le_refl 32, by decide, honz, hobnd⟩ (by sep_perm)
    exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ (Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_mono_left _ hpack) (by sep_perm)))

private def cliSpqrPoolExtDeps (hrt : RuntimeSatisfiesModule pl) (hplRtFmt : CliRuntimeFmtPlacement pl)
    (hexc : ctx ⊢ SampleNttExcuseCtx (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl) (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl) :
    SpqrPoolExtDeps realCrypto.F realPqxdhPrims.K (cliSpqrPoolEnv hfull i Q sp0 γ hstat hm) (cliShaHwStorageInv pl) :=
  let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out; let env := cliSpqrPoolEnv hfull i Q sp0 γ hstat hm
  let cf := Crypto.Top.crypto_full_satisfies hfull.cryptoFull
  let hinc768 := Entails.trans (Entails.trans (nonProtocol_to_cryptoFull hstat) (Crypto.BundleSpec.cryptoFullLoadedCtx_mlkem pl)) (Crypto.MlKem.Top.mlkemLoadedCtx_inc768 pl)
  let hspqr := nonProtocol_to_spqrFull hstat; let ⟨hcalloc_c, hallzerop_c⟩ := nonProtocol_to_calloc_allzerop hstat
  let hmemsetU := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hstat; let hcomp := LinkExtSpqrPool3.cli_sha256_compress_spqr_ok hfull i Q sp0 γ hstat hm
  { compressSN := 208, validatePkSN := 5824, encaps2SN := 6128, decapsSN := 27088
    fmtPhys := LinkExtSpqrFmt.fmtInnerU8Phys, fmtSlots := LinkExtSpqrFmt.fmtInnerU8Slots, fmtSN := 16384
    allocZeroedSN := 4928, hmacSN := 5152, authUpdateSN := 13088, authUpdatePhys := authUpdateLe32Phys, authUpdateSlots := fun _ => authUpdateLe32Slots
    auth_update_phys_ge := Spqr.PoolAlloc5a1.authUpdateLe32Phys_ge_32, compress_ok := hcomp
    validate_pk_ok := fun hdrP ekP dqH dqE hdr ek => cf.mlkem.inc768.validate_pk_call_ok hinc768 5824 hdrP ekP dqH dqE hdr ek (Nat.le_refl _)
    encaps2_ok := fun esP ekP srP dqEs dqEk esV ekV => cf.mlkem.inc768.encaps2_call_ok hinc768 6128 esP ekP srP dqEs dqEk esV ekV (Nat.le_refl _)
    decaps_ok := fun dkP ct1P ct2P srP dqD dq1 dq2 dkV ct1V ct2V => Crypto.MlKem.SampleNttDivInc768.mlkem768_decapsulate_div_sym_ok
      cf.mlkem.inc768.placement.decaps768 (cli_decaps768_ctx hfull hstat) hexc 27088 dkP ct1P ct2P srP dqD dq1 dq2 dkV ct1V ct2V (Nat.le_refl _)
    fmt_u8_shared_ok := fun g m1 m2 pf sf argsP valP srP val pa sa => by
      have hms := SpqrPoolEnv.mShared_mallocStackNeed env g m1 m2 pf sf; have hrs := SpqrPoolEnv.mShared_reallocStackNeed env g m1 m2 pf sf
      exact LinkExtSpqrFmt.alloc_fmt_format_inner_u8_ok (env.mShared g m1 m2 pf sf) argsP valP srP .full val pa sa 16384
        (by dsimp only [LinkExtSpqrFmt.fmtInnerU8Stack, LinkExtSpqrFmt1.allocCliWriteStrStack]; rw [hms, hrs]; decide)
        ⟨by rw [hrs]; decide, by rw [hms, hrs]; decide⟩ hplRtFmt hrt hfull.panicHook (LinkExtSpqrEnv.panicHookExtraPlacement_of_full hfull)
        env.hrt hctxRtFmt (nonProtocol_to_panicHook hstat) (Entails.trans hspqr (by extract_loaded_ctx)) (env.hmShared g m1 m2 pf sf)
    alloc_zeroed_shared_ok := fun g m1 m2 pf sf => Spqr.PoolAlloc5a1.rust_alloc_zeroed_callout_mShared_ok env hfull.cliAll.mallocngExt hcalloc_c hallzerop_c hmemsetU g m1 m2 pf sf
    hmac_shared_ok := cli_hmac_mShared_ok hfull i Q sp0 γ hstat hm
    auth_update_shared_ok := fun g m1 m2 pf sf selfP kP dqK auth ep k pa sa hk32 =>
      let mSha := mSharedSha env (cliShaHwStorageInv pl) g m1 m2 pf sf; let hmS := env.hmShared g m1 m2 pf sf
      let hkdf : Spqr.KdfAuthDefs.SpqrKdfAuthExtDeps realCrypto.F onExit pl ctx mSha 4880 4928 1680 208 :=
        { shim_ok := Runtime.AllocShims.rust_no_alloc_shim_in_runtime_ctx env.hplR env.hrt
          alloc_ok := fun a s => mSharedSha_mallocStackNeed env (cliShaHwStorageInv pl) g m1 m2 pf sf ▸ Runtime.AllocShims.rust_alloc_in_runtime_ctx mSha a s env.hplR env.hrt hmS
          alloc_zeroed_ok := fun a s => Runtime.AllocShims.rust_alloc_zeroed_in_runtime_ctx mSha.Heap mSha.Block CALLOC_ALLZEROP_ZERO_MAX a s 4928 env.hplR env.hrt
            (abiCallOk_frame_conseq (cliShaHwStorageInv pl) (calloc_mShared_ok env hfull.cliAll.mallocngExt hcalloc_c hallzerop_c hmemsetU g m1 m2 pf sf a s) (Nat.le_refl _)
              (fun _ => by dsimp only [VerifiedLibraries.RustStd.callocNonOomSpec, callocNonOomSpec, mSha, mSharedSha_heap, mSharedSha_block]; sep_perm)
              (fun _ _ => by dsimp only [VerifiedLibraries.RustStd.callocNonOomSpec, callocNonOomSpec, mSha, mSharedSha_heap, mSharedSha_block]; sep_perm))
          dealloc_ok := fun p r a s => mSharedSha_freeStackNeed env (cliShaHwStorageInv pl) g m1 m2 pf sf ▸ Runtime.AllocShims.rust_dealloc_block_in_runtime_ctx mSha p r a s env.hplR env.hrt hmS
          memcpy_ok := cli_memcpy_uninit_of_nonProtocol hfull hstat, memset_ok := cli_memset_of_nonProtocol hfull hstat
          compress_ok := Spqr.PoolAlloc5a1.compress_mSharedSha_ok env (cliShaHwStorageInv pl) hcomp g m1 m2 pf sf }
      Spqr.PoolAlloc5a1.auth_update_le32_sym_ok hfull.spqrFull hspqr (nonProtocol_to_spqrExtRo hstat) hkdf selfP kP dqK auth ep k pa sa hk32 }

private noncomputable def cliSpqrPooledSiblingDeps (lseFlag : BitVec 8) (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) :
    SpqrPooledSiblingDeps (cliSpqrPoolEnv hfull i Q sp0 γ hstat hm) (cliShaHwStorageInv pl) :=
  let env := cliSpqrPoolEnv hfull i Q sp0 γ hstat hm; let hspqr := nonProtocol_to_spqrFull hstat
  let hmemsetU := cli_memset_uninit_of_nonProtocol hfull hstat; let hmemmoveB := cli_memmove_in_buf_of_nonProtocol hfull hstat
  { decodeSN := Spqr.PoolAlloc4.spqrDecodeStatePoolSN, decodePhys := Spqr.PoolAlloc4.spqrDecodeStatePoolPhys realCrypto.F realPqxdhPrims.K, decodeSlots := Spqr.PoolAlloc4.spqrDecodeStatePoolSlots realCrypto.F realPqxdhPrims.K
    encodeBytesSN := Spqr.PoolAlloc3b1.polyEncodeBytesPoolSN, encodeBytesPhys := Spqr.PoolAlloc3b1.polyEncodeBytesPoolPhys, encodeBytesSlots := Spqr.PoolAlloc3b1.polyEncodeBytesPoolSlots
    addChunkSN := Spqr.PoolAlloc3c1.polyAddChunkPoolSN, addChunkPhys := Spqr.PoolAlloc3c1.polyAddChunkPoolPhys, addChunkSlots := Spqr.PoolAlloc3c1.polyAddChunkPoolSlots
    decodedMsgSN := Spqr.PoolAlloc3g.polyDecodedMsgPoolSN 32, decodedMsgPhys := Spqr.PoolAlloc3g.polyDecodedMsgPoolPhys, decodedMsgSlots := Spqr.PoolAlloc3g.polyDecodedMsgPoolSlots
    encFromPbSN := Spqr.PoolAlloc3e1a.polyEncFromPbPoolSN, encFromPbPhys := Spqr.PoolAlloc3e1a.polyEncFromPbPoolPhys, encFromPbSlots := Spqr.PoolAlloc3e1a.polyEncFromPbPoolSlots
    decFromPbSN := Spqr.PoolAlloc3f1a.polyDecFromPbPoolSN, decFromPbPhys := Spqr.PoolAlloc3f1a.polyDecFromPbPoolPhys, decFromPbSlots := Spqr.PoolAlloc3f1a.polyDecFromPbPoolSlots
    encIntoPbSN := Spqr.PoolAlloc3d.polyEncIntoPbPoolSN, encIntoPbPhys := Spqr.PoolAlloc3d.polyEncIntoPbPoolPhys, encIntoPbSlots := Spqr.PoolAlloc3d.polyEncIntoPbPoolSlots
    decIntoPbSN := Spqr.PoolAlloc3d.polyDecIntoPbPoolSN, decIntoPbPhys := Spqr.PoolAlloc3d.polyDecIntoPbPoolPhys, decIntoPbSlots := Spqr.PoolAlloc3d.polyDecIntoPbPoolSlots
    decode_state_shared_ok := Spqr.PoolAlloc4.spqr_decode_state_shared_sym_ok realCrypto.F realPqxdhPrims.K
      { env := env, hpl := hfull.spqrFull, hctx := hspqr, hro := nonProtocol_to_spqrExtRo hstat, hplW := hfull.wire, hwctx := nonProtocol_to_wire hstat }
    poly_encode_bytes_shared_ok := fun g m1 m2 pf sf => Spqr.PoolAlloc3b.poly_encode_bytes_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr
    poly_add_chunk_shared_ok := fun g m1 m2 pf sf => Spqr.PoolAlloc3c.poly_add_chunk_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr hmemmoveB
    poly_decoded_msg_once_ok := fun g m1 m2 pf sf selfP srP dqD dec optMsg pa sa =>
      Spqr.PoolAlloc5a1.poly_decoded_msg_mSharedOnce_sha_ok env (cliShaHwStorageInv pl) g m1 m2 pf sf selfP srP dqD dec optMsg pa sa _ _ _
        (Spqr.PoolAlloc3g.poly_decoded_msg_mSharedOnce_ok env g m1 m2 pf sf hfull.spqrFull hspqr hmemsetU hmemmoveB (pl.symAddr "__aarch64_have_lse_atomics") lseFlag 32 hlse
          (LinkExtSpqrHwcapAes.cli_spqrCpuInitDeps_of_nonProtocol hfull i Q sp0 γ .discarded lseFlag hstat hm) selfP srP dqD dec optMsg pa sa)
    poly_enc_from_pb_shared_ok := fun g m1 m2 pf sf => Spqr.PoolAlloc3e.poly_encoder_from_pb_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr hmemsetU hmemmoveB
    poly_dec_from_pb_shared_ok := fun g m1 m2 pf sf => Spqr.PoolAlloc3f.poly_decoder_from_pb_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr hmemsetU hmemmoveB
    poly_enc_into_pb_shared_ok := fun g m1 m2 pf sf oP sP enc pa sa _ _ _ _ => Spqr.PoolAlloc3d.poly_encoder_into_pb_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr oP sP enc pa sa
    poly_dec_into_pb_shared_ok := fun g m1 m2 pf sf oP sP dec pa sa _ _ _ _ => Spqr.PoolAlloc3d.poly_decoder_into_pb_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr oP sP dec pa sa }

private theorem cliSpqrSiblingBudgetsOk (lseFlag : BitVec 8) (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) :
    SpqrSiblingBudgetsOk realCrypto.F realPqxdhPrims.K (cliSpqrPooledSiblingDeps hfull i Q sp0 γ hstat hm lseFlag hlse) where
  decode_phys_le := Spqr.PoolAlloc4.spqrDecodeStatePoolPhys_le realCrypto.F realPqxdhPrims.K
  decode_slots_le := Spqr.PoolAlloc4.spqrDecodeStatePoolSlots_le realCrypto.F realPqxdhPrims.K
  encFromPb_phys_le := Spqr.PoolAlloc3e1a.polyEncFromPbPoolPhys_le; encFromPb_slots_le := Spqr.PoolAlloc3e1a.polyEncFromPbPoolSlots_le
  decFromPb_phys_le pb h := Spqr.PoolAlloc3f1a.polyDecFromPbPoolPhys_le pb (Or.inr h); decFromPb_slots_le pb h := Spqr.PoolAlloc3f1a.polyDecFromPbPoolSlots_le pb (Or.inr h)
  encIntoPb_phys_le := Spqr.PoolAlloc3d.polyEncIntoPbPoolPhys_le; encIntoPb_slots_le := Spqr.PoolAlloc3d.polyEncIntoPbPoolSlots_le
  decIntoPb_phys_le := Spqr.PoolAlloc3d.polyDecIntoPbPoolPhys_le; decIntoPb_slots_le := Spqr.PoolAlloc3d.polyDecIntoPbPoolSlots_le

end CliPoolInternal

/-! ## 3. Pooled `spqr::decode_state`, `spqr::recv` (`ok` / `stuck` / `panic`), & `decapsulate` Stuck -/

section CliPoolNoMlKem

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
  {phdrBytes tdataBytes : List (BitVec 8)} (hfull : LibsignalCliFullPlacement pl entryAddr)
  (i : Inputs) (sp0 : BitVec 64) (γ : GName) {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx)

private def cliSpqrPoolEnvNoMlKem : SpqrPoolEnv onExit pl ctx γ where
  hplM := hfull.mallocng
  muslDeps := MainExecStartup1.cliMuslAllocDepsGib2 onExit hfull.cliAll hfull.extra.sym_errno
  auxvPtr := AtomSep.Process.execveAuxvPtr sp0 (MainExecStartup1.cliInputs0 i)
  pairs := Runtime.StartupCli.Defs.transparentAuxvEntries (MainExecStartup1.cliInputs0 i) phdrAddr 56 phnum entryAddr
  randPtr := Runtime.StartupCli.Defs.transparentRandomAddr (MainExecStartup1.cliInputs0 i)
  rand16 := (MainExecStartup1.cliInputs0 i).init.auxv.randomBytes; secureByte := 0#8
  hplR := hfull.runtime; hrt := noMlKem_to_runtime hstat; hm := hm

private noncomputable def cliSpqrPooledSiblingDepsNoMlKem (lseFlag : BitVec 8)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) :
    SpqrPooledSiblingDeps (cliSpqrPoolEnvNoMlKem hfull i sp0 γ hstat hm) (cliShaHwStorageInv pl) :=
  let env := cliSpqrPoolEnvNoMlKem hfull i sp0 γ hstat hm; let hspqr := noMlKem_to_spqrFull hstat
  let hmemsetU := cli_memset_uninit_of_nonProtocolNoMlKem hfull hstat
  let hmemmoveB := cli_memmove_in_buf_of_nonProtocolNoMlKem hfull hstat
  { decodeSN := Spqr.PoolAlloc4.spqrDecodeStatePoolSN
    decodePhys := Spqr.PoolAlloc4.spqrDecodeStatePoolPhys realCrypto.F realPqxdhPrims.K
    decodeSlots := Spqr.PoolAlloc4.spqrDecodeStatePoolSlots realCrypto.F realPqxdhPrims.K
    encodeBytesSN := Spqr.PoolAlloc3b1.polyEncodeBytesPoolSN
    encodeBytesPhys := Spqr.PoolAlloc3b1.polyEncodeBytesPoolPhys
    encodeBytesSlots := Spqr.PoolAlloc3b1.polyEncodeBytesPoolSlots
    addChunkSN := Spqr.PoolAlloc3c1.polyAddChunkPoolSN
    addChunkPhys := Spqr.PoolAlloc3c1.polyAddChunkPoolPhys
    addChunkSlots := Spqr.PoolAlloc3c1.polyAddChunkPoolSlots
    decodedMsgSN := Spqr.PoolAlloc3g.polyDecodedMsgPoolSN 32
    decodedMsgPhys := Spqr.PoolAlloc3g.polyDecodedMsgPoolPhys
    decodedMsgSlots := Spqr.PoolAlloc3g.polyDecodedMsgPoolSlots
    encFromPbSN := Spqr.PoolAlloc3e1a.polyEncFromPbPoolSN
    encFromPbPhys := Spqr.PoolAlloc3e1a.polyEncFromPbPoolPhys
    encFromPbSlots := Spqr.PoolAlloc3e1a.polyEncFromPbPoolSlots
    decFromPbSN := Spqr.PoolAlloc3f1a.polyDecFromPbPoolSN
    decFromPbPhys := Spqr.PoolAlloc3f1a.polyDecFromPbPoolPhys
    decFromPbSlots := Spqr.PoolAlloc3f1a.polyDecFromPbPoolSlots
    encIntoPbSN := Spqr.PoolAlloc3d.polyEncIntoPbPoolSN
    encIntoPbPhys := Spqr.PoolAlloc3d.polyEncIntoPbPoolPhys
    encIntoPbSlots := Spqr.PoolAlloc3d.polyEncIntoPbPoolSlots
    decIntoPbSN := Spqr.PoolAlloc3d.polyDecIntoPbPoolSN
    decIntoPbPhys := Spqr.PoolAlloc3d.polyDecIntoPbPoolPhys
    decIntoPbSlots := Spqr.PoolAlloc3d.polyDecIntoPbPoolSlots
    decode_state_shared_ok := Spqr.PoolAlloc4.spqr_decode_state_shared_sym_ok realCrypto.F realPqxdhPrims.K
      { env := env, hpl := hfull.spqrFull, hctx := hspqr, hro := noMlKem_to_spqrExtRo hstat,
        hplW := hfull.wire, hwctx := noMlKem_to_wire hstat }
    poly_encode_bytes_shared_ok := fun g m1 m2 pf sf =>
      Spqr.PoolAlloc3b.poly_encode_bytes_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr
    poly_add_chunk_shared_ok := fun g m1 m2 pf sf =>
      Spqr.PoolAlloc3c.poly_add_chunk_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr hmemmoveB
    poly_decoded_msg_once_ok := fun g m1 m2 pf sf selfP srP dqD dec optMsg pa sa =>
      Spqr.PoolAlloc5a1.poly_decoded_msg_mSharedOnce_sha_ok env (cliShaHwStorageInv pl) g m1 m2 pf sf
        selfP srP dqD dec optMsg pa sa _ _ _
        (Spqr.PoolAlloc3g.poly_decoded_msg_mSharedOnce_ok env g m1 m2 pf sf hfull.spqrFull hspqr
          hmemsetU hmemmoveB (pl.symAddr "__aarch64_have_lse_atomics") lseFlag 32 hlse
          (LinkExtSpqrHwcapAes.cli_spqrCpuInitDeps_of_nonProtocolNoMlKem hfull i sp0 γ .discarded lseFlag hstat hm)
          selfP srP dqD dec optMsg pa sa)
    poly_enc_from_pb_shared_ok := fun g m1 m2 pf sf =>
      Spqr.PoolAlloc3e.poly_encoder_from_pb_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr hmemsetU hmemmoveB
    poly_dec_from_pb_shared_ok := fun g m1 m2 pf sf =>
      Spqr.PoolAlloc3f.poly_decoder_from_pb_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr hmemsetU hmemmoveB
    poly_enc_into_pb_shared_ok := fun g m1 m2 pf sf oP sP enc pa sa _ _ _ _ =>
      Spqr.PoolAlloc3d.poly_encoder_into_pb_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr oP sP enc pa sa
    poly_dec_into_pb_shared_ok := fun g m1 m2 pf sf oP sP dec pa sa _ _ _ _ =>
      Spqr.PoolAlloc3d.poly_decoder_into_pb_shared_ok env g m1 m2 pf sf hfull.spqrFull hspqr oP sP dec pa sa }

private theorem cliSpqrSiblingBudgetsOkNoMlKem (lseFlag : BitVec 8)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag) :
    SpqrSiblingBudgetsOk realCrypto.F realPqxdhPrims.K
      (cliSpqrPooledSiblingDepsNoMlKem hfull i sp0 γ hstat hm lseFlag hlse) where
  decode_phys_le := Spqr.PoolAlloc4.spqrDecodeStatePoolPhys_le realCrypto.F realPqxdhPrims.K
  decode_slots_le := Spqr.PoolAlloc4.spqrDecodeStatePoolSlots_le realCrypto.F realPqxdhPrims.K
  encFromPb_phys_le := Spqr.PoolAlloc3e1a.polyEncFromPbPoolPhys_le
  encFromPb_slots_le := Spqr.PoolAlloc3e1a.polyEncFromPbPoolSlots_le
  decFromPb_phys_le pb h := Spqr.PoolAlloc3f1a.polyDecFromPbPoolPhys_le pb (Or.inr h)
  decFromPb_slots_le pb h := Spqr.PoolAlloc3f1a.polyDecFromPbPoolSlots_le pb (Or.inr h)
  encIntoPb_phys_le := Spqr.PoolAlloc3d.polyEncIntoPbPoolPhys_le
  encIntoPb_slots_le := Spqr.PoolAlloc3d.polyEncIntoPbPoolSlots_le
  decIntoPb_phys_le := Spqr.PoolAlloc3d.polyDecIntoPbPoolPhys_le
  decIntoPb_slots_le := Spqr.PoolAlloc3d.polyDecIntoPbPoolSlots_le

end CliPoolNoMlKem

/-- `onExit`-polymorphic pooled `.gib2` `spqr::decode_state` over `CliNonProtocolNoMlKemLoaded`. -/
theorem cli_spqr_decode_state_pool_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx)
    (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (stateBs : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat)
    (htight : TopStateTight realCrypto.F realPqxdhPrims.K stateBs) (hphys : SPQR_DECODE_POOL_PHYS ≤ physNeed)
    (hslots : SPQR_DECODE_POOL_SLOTS ≤ slotsNeed)
    (hstack : Spqr.PoolAlloc4.spqrDecodeStatePoolSN ≤ stackNeed := by decide) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr Spqr.Defs.spqrDecodeStateSym) ctx
      (Spqr.ProtoCodecDefs.spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq stateBs pa sa
        physNeed slotsNeed stackNeed) := by
  intro m
  refine abiCallOk_frame_conseq (cliShaHwStorageInv pl)
    (spqr_decode_state_pool_mono_sym_ok realCrypto.F realPqxdhPrims.K
      (cliSpqrPoolEnvNoMlKem hfull i sp0 γ hstat hm)
      (cliSpqrPooledSiblingDepsNoMlKem hfull i sp0 γ hstat hm lseFlag hlse)
      (cliSpqrSiblingBudgetsOkNoMlKem hfull i sp0 γ hstat hm lseFlag hlse)
      vecPtr sretPtr dq stateBs pa sa physNeed slotsNeed stackNeed htight hphys hslots hstack) (Nat.le_refl _)
    (fun _ => by
      dsimp only [Spqr.ProtoCodecDefs.spqrDecodeStateSpec, m, cliMkMallocngGib2OnExit,
        cliMkMallocngGib2RawOnExit, mallocngWithFrame, cliSpqrPoolEnvNoMlKem, SpqrPoolEnv.mGib2]
      sep_perm)
    (fun _ _ => by
      dsimp only [Spqr.ProtoCodecDefs.spqrDecodeStateSpec, m, cliMkMallocngGib2OnExit,
        cliMkMallocngGib2RawOnExit, mallocngWithFrame, cliSpqrPoolEnvNoMlKem, SpqrPoolEnv.mGib2]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm)

/-- Pooled `.gib2` `spqr::decode_state` (`32 MiB` / `4,096` slots) under `TopStateTight` (`CliNonProtocolLoaded`). -/
theorem cli_spqr_decode_state_pool_of_nonProtocol {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (stateBs : List (BitVec 8)) (pa sa physNeed slotsNeed stackNeed : Nat)
    (htight : TopStateTight realCrypto.F realPqxdhPrims.K stateBs) (hphys : SPQR_DECODE_POOL_PHYS ≤ physNeed)
    (hslots : SPQR_DECODE_POOL_SLOTS ≤ slotsNeed) (hstack : Spqr.PoolAlloc4.spqrDecodeStatePoolSN ≤ stackNeed := by decide) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr Spqr.Defs.spqrDecodeStateSym) ctx
      (Spqr.ProtoCodecDefs.spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq stateBs pa sa physNeed slotsNeed stackNeed) :=
  cli_spqr_decode_state_pool_of_nonProtocolNoMlKem hfull i sp0 γ lseFlag
    (nonProtocol_to_noMlKem hstat) hlse hm vecPtr sretPtr dq stateBs pa sa physNeed slotsNeed stackNeed
    htight hphys hslots hstack

/-- Pooled `.gib2` `spqr::decode_state` (`32 MiB` / `4,096` slots) under `TopStateTight`. -/
theorem cli_spqr_decode_state_pool_ok {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} (hfull : LibsignalCliFullPlacement pl entryAddr) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (vecPtr sretPtr : BitVec 64) (dq : Dfrac) (stateBs : List (BitVec 8)) (pa sa physNeed slotsNeed stackNeed : Nat)
    (htight : TopStateTight realCrypto.F realPqxdhPrims.K stateBs) (hphys : SPQR_DECODE_POOL_PHYS ≤ physNeed)
    (hslots : SPQR_DECODE_POOL_SLOTS ≤ slotsNeed) (hstack : Spqr.PoolAlloc4.spqrDecodeStatePoolSN ≤ stackNeed := by decide) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr Spqr.Defs.spqrDecodeStateSym) ctx
      (Spqr.ProtoCodecDefs.spqrDecodeStateSpec m.Heap m.Block vecPtr sretPtr dq stateBs pa sa physNeed slotsNeed stackNeed) :=
  cli_spqr_decode_state_pool_of_nonProtocol hfull i Q sp0 γ lseFlag
    (libsignalCliStaticLoaded_to_nonProtocol hstat) hlse hm vecPtr sretPtr dq stateBs pa sa physNeed slotsNeed stackNeed htight hphys hslots hstack

/-- `CliExtProtocol.spqr_recv_stuck` at `cliProtocolOps` (`spqrRecvTerminates = fun _ _ => True`). -/
theorem cli_spqr_recv_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (m : MallocngIface onExit pl) (rb : MachineRegs) (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa cap : Nat)
    (_hsp : rb.sp.toNat % 16 = 0) (_hcap : cliProtocolOps.callStack ≤ cap) (_hx0 : rb.x0 = stPtr) (_hx1 : rb.x1 = msgPtr) (_hx8 : rb.x8 = sretPtr)
    (_hst_nz : stPtr ≠ 0#64) (_hst_al : stPtr.toNat % 8 = 0) (_hst_bnd : stPtr.toNat + 24 ≤ 2 ^ 64)
    (_hmsg_nz : msgPtr ≠ 0#64) (_hmsg_al : msgPtr.toNat % 8 = 0) (_hmsg_bnd : msgPtr.toNat + 24 ≤ 2 ^ 64)
    (_hsret_nz : sretPtr ≠ 0#64) (_hsret_al : sretPtr.toNat % 8 = 0) (_hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (_hst_len : stBs.length ≤ 300000) (_hval : cliProtocolOps.trPqrValid stBs) (_hmsg_len : msgBs.length ≤ 2097152)
    (hdiv : ¬ cliProtocolOps.spqrRecvTerminates stBs msgBs) (_hpa : cliProtocolOps.spqrRecvPhys ≤ pa) (_hsa : cliProtocolOps.spqrRecvSlots ≤ sa) :
    Reaches onExit (pl.symAddr ExtDepsProtocolLayout.spqrRecvSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗ RustVecU8Own m.Block stPtr dqSt stBs ∗
        RustVecU8Own m.Block msgPtr dqMsg msgBs ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa) (SampleNttStuckPost pl) := False.elim (hdiv trivial)

section CliDecapsStuck
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}

/-- Lifts `SampleNttDivInc768.mlkem768_decapsulate_stuck_ok` to `LibsignalCliStaticLoaded`. -/
theorem cli_mlkem768_decapsulate_stuck_ok {ctx Frame : SepProp} (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt1 dqCt2 : Dfrac} {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed) (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ CryptoGames.MLKEM.Mlkem768DecapsTerminates dkVec) :
    Reaches onExit (pl.symAddr Crypto.Spec.mlkemDecapsSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs ∗ Frame) (SampleNttStuckPost pl) :=
  Crypto.MlKem.SampleNttDivInc768.mlkem768_decapsulate_stuck_ok
    (Crypto.Top.crypto_full_satisfies hfull.cryptoFull).mlkem.inc768.placement.decaps768 (cli_decaps768_ctx hfull (libsignalCliStaticLoaded_to_nonProtocol hstat)) hsp hstack hct1 hct2 hdiv

/-- Lifts `SampleNttDivInc768.mlkem768_decapsulate_reaches_stuck` under `SampleNttExcuseCtx`. -/
theorem cli_mlkem768_decapsulate_reaches_stuck_ok {ctx R : SepProp} [SepPersistent ctx]
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl) {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt1 dqCt2 : Dfrac} {dkVec : List.Vector (BitVec 8) 2400}
    {ct1Bs ct2Bs : List (BitVec 8)} {post : BitVec 64 → SepProp} (hsp : rb.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ CryptoGames.MLKEM.Mlkem768DecapsTerminates dkVec) :
    Reaches onExit (pl.symAddr Crypto.Spec.mlkemDecapsSym)
      (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs ∗ R)) post :=
  Crypto.MlKem.SampleNttDivInc768.mlkem768_decapsulate_reaches_stuck
    (Crypto.Top.crypto_full_satisfies hfull.cryptoFull).mlkem.inc768.placement.decaps768 (cli_decaps768_ctx hfull (libsignalCliStaticLoaded_to_nonProtocol hstat)) hexc hsp hstack hct1 hct2 hdiv
end CliDecapsStuck

section CliRecvPublic
variable {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl) (hplRtFmt : CliRuntimeFmtPlacement pl)
  (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
include hfull hrt hplRtFmt i Q sp0 γ lseFlag

/-- Pooled `.gib2` `spqr::recv` (`CliNonProtocolLoaded`). -/
theorem cli_spqr_recv_pool_of_nonProtocol {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hexc : ctx ⊢ SampleNttExcuseCtx (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl) (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl) (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr Spqr.Defs.spqrRecvSym) ctx
      (ExtDepsProtocol3.spqrRecvSpec realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid cliProtocolOps.spqrRecvTerminates
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack) := by
  intro onExit m
  have hok := spqr_recv_cli_pool_mono_sym_ok realCrypto.F realPqxdhPrims.K cliProtocolOps.spqrRecvTerminates
    (cliSpqrPoolEnv hfull i Q sp0 γ hstat hm) hfull.spqrFull (nonProtocol_to_spqrFull hstat) (nonProtocol_to_spqrExtRo hstat) hlog
    (cliSpqrPooledSiblingDeps hfull i Q sp0 γ hstat hm lseFlag hlse) (cliSpqrPoolExtDeps hfull i Q sp0 γ hstat hm hrt hplRtFmt hexc hctxRtFmt)
    (cli_memset_of_nonProtocol hfull hstat) (cli_memmove_of_nonProtocol hfull hstat .full) stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa
    cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack (cliSpqrSiblingBudgetsOk hfull i Q sp0 γ hstat hm lseFlag hlse)
    (Nat.le_refl _) (Nat.le_refl _) (by dsimp [cliSpqrPoolExtDeps, LinkExtSpqrFmt.fmtInnerU8Phys]; decide) (by dsimp [cliSpqrPoolExtDeps, LinkExtSpqrFmt.fmtInnerU8Slots]; decide)
    (fun g m1 m2 pf sf _ hb => (spqrStatesRecv_cost_le hfull.spqrFull _ _ _ _ (cli_memset_of_nonProtocol hfull hstat) g m1 m2 pf sf ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hb).1)
    (fun g m1 m2 pf sf _ hb => (spqrStatesRecv_cost_le hfull.spqrFull _ _ _ _ (cli_memset_of_nonProtocol hfull hstat) g m1 m2 pf sf ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hb).2)
    (fun g m1 m2 pf sf => (recv_and_panic_stackNeed_le hfull.spqrFull _ _ _ _ (cli_memset_of_nonProtocol hfull hstat) hlog (cli_memmove_of_nonProtocol hfull hstat .full) g m1 m2 pf sf ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).1)
  change AbiCallOk onExit (pl.symAddr Spqr.Defs.spqrRecvSym) ctx
    (ExtDepsProtocol3.spqrRecvSpec realCrypto.F realPqxdhPrims.K (TopStateTight realCrypto.F realPqxdhPrims.K) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  refine Protocol.PoolAlloc4d.abiCallOk_conseq hok (Nat.le_refl _)
    (fun _ => by dsimp only [ExtDepsProtocol3.spqrRecvSpec, m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame, cliSpqrPoolEnv, SpqrPoolEnv.mGib2]; sep_perm)
    (fun _ _ => by
      dsimp only [ExtDepsProtocol3.spqrRecvSpec, m, cliMkMallocngGib2, cliMkMallocngGib2Raw, mallocngWithFrame, cliSpqrPoolEnv, SpqrPoolEnv.mGib2]
      refine sepExists_elim fun pa' => sepExists_elim fun sa' => ?_; refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); sep_perm)

/-- Pooled `.gib2` `spqr::recv` (`64 MiB` / `16,384` slots) matching `CliExtProtocol.spqr_recv_ok`. -/
theorem cli_spqr_recv_pool_ok {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hexc : ctx ⊢ SampleNttExcuseCtx (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl) (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl) (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa : Nat) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr Spqr.Defs.spqrRecvSym) ctx
      (ExtDepsProtocol3.spqrRecvSpec realCrypto.F realPqxdhPrims.K cliProtocolOps.trPqrValid cliProtocolOps.spqrRecvTerminates
        m.Heap m.Block stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl)
        pa sa cliProtocolOps.spqrRecvPhys cliProtocolOps.spqrRecvSlots cliProtocolOps.callStack) :=
  cli_spqr_recv_pool_of_nonProtocol hfull hrt hplRtFmt i Q sp0 γ lseFlag
    (libsignalCliStaticLoaded_to_nonProtocol hstat) hexc hctxRtFmt hlse hlog hm stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa

/-- Pooled `.gib2` `spqr::recv` panic contract (`CliNonProtocolLoaded`). -/
theorem cli_spqr_recv_panic_of_nonProtocol {ctx abortPre : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hexc : ctx ⊢ SampleNttExcuseCtx (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl) (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl) (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (hp : Runtime.PanicHookSpec.CliPanicLocContracts (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Heap abortPre)
    (rb : MachineRegs) (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : cliProtocolOps.callStack ≤ cap) (hx0 : rb.x0 = stPtr) (hx1 : rb.x1 = msgPtr) (hx8 : rb.x8 = sretPtr)
    (hst_nz : stPtr ≠ 0#64) (hst_al : stPtr.toNat % 8 = 0) (hst_bnd : stPtr.toNat + 24 ≤ 2 ^ 64)
    (hmsg_nz : msgPtr ≠ 0#64) (hmsg_al : msgPtr.toNat % 8 = 0) (hmsg_bnd : msgPtr.toNat + 24 ≤ 2 ^ 64)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (_hst_len : stBs.length ≤ 300000) (htight : cliProtocolOps.trPqrValid stBs) (hmsg_len : msgBs.length ≤ 2097152)
    (hpan : (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic = true)
    (_hterm : cliProtocolOps.spqrRecvTerminates stBs msgBs) (hpa : cliProtocolOps.spqrRecvPhys ≤ pa) (hsa : cliProtocolOps.spqrRecvSlots ≤ sa) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    Reaches onExit (pl.symAddr ExtDepsProtocolLayout.spqrRecvSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗ RustVecU8Own m.Block stPtr dqSt stBs ∗
        RustVecU8Own m.Block msgPtr dqMsg msgBs ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ abortPre) (fun _ => ⌜False⌝) := by
  intro onExit m; let env := cliSpqrPoolEnv hfull i Q sp0 γ hstat hm
  let sib := cliSpqrPooledSiblingDeps hfull i Q sp0 γ hstat hm lseFlag hlse
  let ext := cliSpqrPoolExtDeps hfull i Q sp0 γ hstat hm hrt hplRtFmt hexc hctxRtFmt
  have hcall := LinkSpqrPanics.spqr_recv_panic_sharedOnce_ok realCrypto.F realPqxdhPrims.K env hfull.spqrFull
    (LinkExtSpqrEnv.cliSpqrPanicPlacement_of_full hfull) (nonProtocol_to_spqrFull hstat) (nonProtocol_to_spqrExtRo hstat)
    (LinkExtSpqrEnv.nonProtocol_to_cliSpqrPanicRo hstat) hlog sib ext (cli_memset_of_nonProtocol hfull hstat) (cli_memmove_of_nonProtocol hfull hstat .full)
    abortPre hp stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cliProtocolOps.callStack (fun g m1 m2 pf sf ht _ hp' => by
      have ⟨hbudP, hbudS⟩ := topStateTight_recv_budget_le realCrypto.F realPqxdhPrims.K env hfull.spqrFull (nonProtocol_to_spqrFull hstat)
        (nonProtocol_to_spqrExtRo hstat) hlog sib ext (cli_memset_of_nonProtocol hfull hstat) (cli_memmove_of_nonProtocol hfull hstat .full) g m1 m2 pf sf stBs msgBs ht
        (cliSpqrSiblingBudgetsOk hfull i Q sp0 γ hstat hm lseFlag hlse) (by dsimp [ext, cliSpqrPoolExtDeps, LinkExtSpqrFmt.fmtInnerU8Phys]; decide) (by dsimp [ext, cliSpqrPoolExtDeps, LinkExtSpqrFmt.fmtInnerU8Slots]; decide)
        (fun _ hb => (spqrStatesRecv_cost_le hfull.spqrFull _ _ sib ext (cli_memset_of_nonProtocol hfull hstat) g m1 m2 pf sf ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hb).1)
        (fun _ hb => (spqrStatesRecv_cost_le hfull.spqrFull _ _ sib ext (cli_memset_of_nonProtocol hfull hstat) g m1 m2 pf sf ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hb).2)
      refine ⟨Nat.le_trans (spqrRecvPanicBranchCost_le_recvBranchCost ht hp'
          (fun st _ => by cases st <;> dsimp only [mkSpqrTopApiDepsOnce, Spqr.StatesRecv.spqrStatesRecvPhysNeed, Spqr.StatesRecvArmHelpers.statesRecvPhysNeed, Spqr.StatesRecv.spqrChunkedRecvContracts] <;> first | exact Nat.le_refl _ | exact Nat.zero_le _)
          (fun hok hsm => Nat.le_of_eq (chainRecvKeySmallB_of_chainOk hok hsm _ _).2.1.symm)) hbudP,
        Nat.le_trans (spqrRecvPanicBranchCost_le_recvBranchCost ht hp'
          (fun st _ => by cases st <;> dsimp only [mkSpqrTopApiDepsOnce, Spqr.StatesRecv.spqrStatesRecvSlotsNeed, Spqr.StatesRecvArmHelpers.statesRecvSlotsNeed, Spqr.StatesRecv.spqrChunkedRecvContracts] <;> first | exact Nat.le_refl _ | exact Nat.zero_le _)
          (fun hok hsm => Nat.le_of_eq (chainRecvKeySmallB_of_chainOk hok hsm _ _).2.2.symm)) hbudS,
        (recv_and_panic_stackNeed_le hfull.spqrFull _ _ sib ext (cli_memset_of_nonProtocol hfull hstat) hlog (cli_memmove_of_nonProtocol hfull hstat .full) g m1 m2 pf sf ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).2⟩)
  exact LinkSpqrPanics.spqr_recv_panic_pool_reaches realCrypto.F realPqxdhPrims.K m rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs
    abortPre pa sa SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS cliProtocolOps.callStack cap hcall hsp hcap hx0 hx1 hx8
    hst_nz hst_al hst_bnd hmsg_nz hmsg_al hmsg_bnd hsret_nz hsret_al hsret_bnd htight (by omega) hpan hpa hsa

/-- Pooled `.gib2` `spqr::recv` panic contract (`64 MiB` / `16,384` slots) matching
`CliExternalSubsystemDeps.spqr_recv_panic` for any persistent `ctx` and `CliPanicLocContracts`. -/
theorem cli_spqr_recv_panic_ok {ctx abortPre : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hexc : ctx ⊢ SampleNttExcuseCtx (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl)
    (hctxRtFmt : ctx ⊢ CliRuntimeFmtCtx pl) (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl) (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (hp : Runtime.PanicHookSpec.CliPanicLocContracts (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Heap abortPre)
    (rb : MachineRegs) (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : cliProtocolOps.callStack ≤ cap) (hx0 : rb.x0 = stPtr) (hx1 : rb.x1 = msgPtr) (hx8 : rb.x8 = sretPtr)
    (hst_nz : stPtr ≠ 0#64) (hst_al : stPtr.toNat % 8 = 0) (hst_bnd : stPtr.toNat + 24 ≤ 2 ^ 64)
    (hmsg_nz : msgPtr ≠ 0#64) (hmsg_al : msgPtr.toNat % 8 = 0) (hmsg_bnd : msgPtr.toNat + 24 ≤ 2 ^ 64)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hst_len : stBs.length ≤ 300000) (htight : cliProtocolOps.trPqrValid stBs) (hmsg_len : msgBs.length ≤ 2097152)
    (hpan : (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic = true)
    (hterm : cliProtocolOps.spqrRecvTerminates stBs msgBs) (hpa : cliProtocolOps.spqrRecvPhys ≤ pa) (hsa : cliProtocolOps.spqrRecvSlots ≤ sa) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    Reaches onExit (pl.symAddr ExtDepsProtocolLayout.spqrRecvSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗ RustVecU8Own m.Block stPtr dqSt stBs ∗
        RustVecU8Own m.Block msgPtr dqMsg msgBs ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ abortPre) (fun _ => ⌜False⌝) :=
  cli_spqr_recv_panic_of_nonProtocol hfull hrt hplRtFmt i Q sp0 γ lseFlag
    (libsignalCliStaticLoaded_to_nonProtocol hstat) hexc hctxRtFmt hlse hlog hm hp
    rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap hsp hcap hx0 hx1 hx8
    hst_nz hst_al hst_bnd hmsg_nz hmsg_al hmsg_bnd hsret_nz hsret_al hsret_bnd
    hst_len htight hmsg_len hpan hterm hpa hsa
end CliRecvPublic

/-- Turnkey specialization of `cli_spqr_recv_panic_ok` to `CliMainStartupCtx` and `CliAbortPre`. -/
theorem cli_spqr_recv_panic_mainCtx_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (htls : VerifiedLibraries.MuslRust.MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hplRtFmt : CliRuntimeFmtPlacement pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
    (hctxRtFmt :
      let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
      let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
      MainExecStartup2.CliMainStartupCtx m (LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ∗ SampleNttExcuseCtx onExit pl)
        sp0 i phdrAddr entryAddr tp phnum lseFlag featWord ⊢ CliRuntimeFmtCtx pl)
    (rb : MachineRegs) (stPtr msgPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac) (stBs msgBs : List (BitVec 8)) (pa sa cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : cliProtocolOps.callStack ≤ cap) (hx0 : rb.x0 = stPtr) (hx1 : rb.x1 = msgPtr) (hx8 : rb.x8 = sretPtr)
    (hst_nz : stPtr ≠ 0#64) (hst_al : stPtr.toNat % 8 = 0) (hst_bnd : stPtr.toNat + 24 ≤ 2 ^ 64)
    (hmsg_nz : msgPtr ≠ 0#64) (hmsg_al : msgPtr.toNat % 8 = 0) (hmsg_bnd : msgPtr.toNat + 24 ≤ 2 ^ 64)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hst_len : stBs.length ≤ 300000) (htight : cliProtocolOps.trPqrValid stBs) (hmsg_len : msgBs.length ≤ 2097152)
    (hpan : (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic = true)
    (hterm : cliProtocolOps.spqrRecvTerminates stBs msgBs) (hpa : cliProtocolOps.spqrRecvPhys ≤ pa) (hsa : cliProtocolOps.spqrRecvSlots ≤ sa) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    let mainCtx := MainExecStartup2.CliMainStartupCtx m (LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ∗ SampleNttExcuseCtx onExit pl)
      sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    Reaches onExit (pl.symAddr ExtDepsProtocolLayout.spqrRecvSym)
      (mainCtx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗ RustVecU8Own m.Block stPtr dqSt stBs ∗
        RustVecU8Own m.Block msgPtr dqMsg msgBs ∗ SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗
        MainExecStartup2.CliAbortPre (MainExecStartup2.CliAbortTidEnv pl Q tp tdataBytes)) (fun _ => ⌜False⌝) :=
  cli_spqr_recv_panic_ok hfull hrt hplRtFmt i Q sp0 γ lseFlag LinkExtSpqrEnv.mainCtx_to_staticLoaded LinkExtSpqrEnv.mainCtx_to_excuseCtx
    hctxRtFmt (LinkExtSpqrEnv.mainCtx_to_lse hfull) LinkExtSpqrEnv.mainCtx_to_maxLogOff LinkExtSpqrEnv.mainCtx_to_mCtx
    (LinkExtSpqrEnv.cliPanicLocContracts_holds hfull htls i Q sp0 γ lseFlag featWord) rb stPtr msgPtr sretPtr dqSt dqMsg
    stBs msgBs pa sa cap hsp hcap hx0 hx1 hx8 hst_nz hst_al hst_bnd hmsg_nz hmsg_al hmsg_bnd hsret_nz hsret_al hsret_bnd
    hst_len htight hmsg_len hpan hterm hpa hsa

end LibsignalBinary.Proofs.Cli.LinkExtSpqrPool
