/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc4b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TightSize -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.PoolAlloc2c
import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure
import LibsignalBinary.Proofs.Spqr.InitApiDefs
import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon
import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
import LibsignalBinary.Proofs.Spqr.ChainNewCore
import LibsignalBinary.Proofs.Spqr.ChainNew
import LibsignalBinary.Proofs.Spqr.ChainFromVn
import LibsignalBinary.Proofs.Spqr.ChainAddEpochPure
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.StatesRecvDefs
import LibsignalBinary.Proofs.SpqrV1.Top.StateSizeBase
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSync
import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync
import LibsignalBinary.Proofs.SpqrV1Sync.ErasureDefs
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidCodec
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.StatesPb

/-!
# Pure `TopStateTight` Marginal Pool Budget Bounds for `spqr::recv` (`Spqr.PoolAlloc5b`)

Part of [LibsignalBinary](../../../README.md).

Proves that for any honest tight serialized state (`TopStateTight F K stateBs`), the branch-exact
`mkSpqrTopApiDepsOnce` budgets fit within `SPQR_SHARED_MARGINAL_PHYS` (`40 MiB`) and
`SPQR_SHARED_MARGINAL_SLOTS` (`15,872` slots), yielding turnkey `.gib2` `spqr::recv` entrypoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc5b

open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac GName)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memsetSpec memmoveSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator MlKem Direction Epoch EpochSecret Chain
  ChainEpoch ChainPB VersionNegotiationPB PqRatchetState States Message PolyEncoder PolyDecoder Pt
  ProtoPolynomialEncoder ProtoPolynomialDecoder CIPHERTEXT1_SIZE u16ToBeBytes spqrPolyApi
  spqrAuthApi spqrDeps spqrHkdfWith spqrDecodeState msgPreamble stateVersion decodeState
  chainFrom chainFromVersionNegotiation recv pbToPqRatchetState pbToProtoPolyEncoder
  pbToProtoPolyDecoder protoPolyEncoderToPb protoPolyDecoderToPb)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open CryptoVerification.SpqrV1.Top.StateSize (optRaw rawVN rawChain rawChainEpoch rawEpochDir
  rawPqState rawV1State encodeState_length_le_rawPqState)
open CryptoVerification.SpqrV1Sync.Erasure (needed msgPoints)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk addEpoch_ok chainOk_congr)
open CryptoVerification.SpqrV1Sync.TopSync (SendPrevNil topPb topBytes vnOf decodeState_topBytes
  chain_fromPb_intoPb addEpoch_sendPrevNil recvKey_sendPrevNil)
open CryptoVerification.SpqrV1Sync.SendTotal (AuthOk EncWF isEkSide chainCur_le_phiB st_bCodec
  RecvSmallTight DecWFTight BOkTight st_recvSmallAdd_tight st_chainRecv_tight tsz_link_tight_le
  st_bRecvEk_tight st_bRecvCt_tight st_bSize_tight)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight
  topStateTightW_length_le topStateTight_length_le)
open LibsignalBinary.Proofs.Spqr.Defs (extMemsetSym spqrRecvSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullPlacement SpqrFullLoadedCtx SpqrExtRoCtx
  spqrLoaded_to_recvCodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase (encIntoPbReqs)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure (mallocPhysCost_le_maxAllocPhysBound)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (inlineAuthPhysCost inlineAuthSlotsCost)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (optInlineAuthPhys optInlineAuthSlots
  optCallAuthPhys optCallAuthSlots optEncPhys optEncSlots optDecPhys optDecSlots
  statesFromPbPhysNeed statesFromPbSlotsNeed)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBase (statesIntoPbPhysNeed statesIntoPbSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (pqRatchetEncodePhysNeed
  pqRatchetEncodeSlotsNeed pqRatchetEncodeSlotsNeed_le_32)
open LibsignalBinary.Proofs.Spqr.ChainNewCore (chainNewPhysCost chainNewSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainNew (chainFromPhysCost chainFromSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainFromVn (chainFromVnPhysCost chainFromVnSlotsCost)
open LibsignalBinary.Proofs.Spqr.ChainAddEpochPure (chainAddEpochPhysCost chainAddEpochSlotsCost)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrRecvSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecv (spqrStatesRecvPhysNeed spqrStatesRecvSlotsNeed)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (recvStackNeed recvV1CoreCost recvBranchCost
  recvPhysNeed recvSlotsNeed)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (SpqrPoolEnv SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS
  SPQR_SHARED_MARGINAL_PHYS SPQR_SHARED_MARGINAL_SLOTS)
open LibsignalBinary.Proofs.Spqr.PoolAlloc2c (CHAIN_RECV_KEY_POOL_PHYS CHAIN_RECV_KEY_POOL_SLOTS
  chainRecvKeySmallB chainRecvKeyPoolPhys chainRecvKeyPoolSlots)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4b (PqStateCanonicalOk pqStatePoolPhys
  pqStatePoolSlots6400 topStateTight_canonical_and_budget)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a1 (SpqrPooledSiblingDeps SpqrPoolExtDeps)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a (mkSpqrRecvDepsOnce mkSpqrStatesFromPbDepsOnce
  mkSpqrTopApiDepsOnce spqr_recv_sharedOnce_ok spqr_recv_cli_sharedOnce_ok)

/-! ## 1. Pooled Sibling Cost Hypotheses (`SpqrSiblingBudgetsOk`) -/

/-- Pure budget bounds on the pooled sibling cost functions in `SpqrPooledSiblingDeps`. -/
structure SpqrSiblingBudgetsOk (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {shaInv : SepProp} {env : SpqrPoolEnv onExit pl ctx γ}
    (sib : SpqrPooledSiblingDeps env shaInv) : Prop where
  decode_phys_le : ∀ bs, TopStateTight F K bs → sib.decodePhys bs ≤ 4000000
  decode_slots_le : ∀ bs, TopStateTight F K bs → sib.decodeSlots bs ≤ 600
  encFromPb_phys_le : ∀ pb, (∀ c ∈ pb.pts, c.length ≤ 5200) → (∀ c ∈ pb.polys, c.length ≤ 10400) → sib.encFromPbPhys pb ≤ 500000
  encFromPb_slots_le : ∀ pb, (∀ c ∈ pb.pts, c.length ≤ 5200) → (∀ c ∈ pb.polys, c.length ≤ 10400) → sib.encFromPbSlots pb ≤ 64
  decFromPb_phys_le : ∀ pb, (∀ c ∈ pb.pts, c.length ≤ 10400) → sib.decFromPbPhys pb ≤ 500000
  decFromPb_slots_le : ∀ pb, (∀ c ∈ pb.pts, c.length ≤ 10400) → sib.decFromPbSlots pb ≤ 64
  encIntoPb_phys_le : ∀ enc, (∀ r ∈ encIntoPbReqs enc, r ≤ 12000) → sib.encIntoPbPhys enc ≤ 500000
  encIntoPb_slots_le : ∀ enc, (∀ r ∈ encIntoPbReqs enc, r ≤ 12000) → sib.encIntoPbSlots enc ≤ 64
  decIntoPb_phys_le : ∀ dec, (∀ b ∈ dec.pts, b.vec.length ≤ 3000) → sib.decIntoPbPhys dec ≤ 500000
  decIntoPb_slots_le : ∀ dec, (∀ b ∈ dec.pts, b.vec.length ≤ 3000) → sib.decIntoPbSlots dec ≤ 64

/-- Re-exports `PoolAlloc4b.topStateTight_canonical_and_budget` with `512`-slot ceiling. -/
theorem topStateTight_decode_pool_bounds (F : ShaCompress) (K : MlKem)
    {stateBs : List (BitVec 8)} (htight : TopStateTight F K stateBs) :
    ∃ s : PqRatchetState, stateBs = s.encodeRaw ∧ stateBs ≠ [] ∧ stateBs.length ≤ 286196 ∧
      spqrDecodeState stateBs = .ok s ∧ PqStateCanonicalOk s ∧
      pqStatePoolPhys s ≤ 3500000 ∧ (pqStatePoolSlots6400 s + 6399) / 6400 ≤ 512 := by
  obtain ⟨s, hraw, hne, hlen, hdec, hcan, hp, hs⟩ := topStateTight_canonical_and_budget F K htight
  exact ⟨s, hraw, hne, hlen, hdec, hcan, hp, by omega⟩

/-! ## 2. `EncWF` & `DecWFTight` Protobuf / IntoPb Slice Bounds -/

private theorem needed_le_37 {len : Nat} (hlen : len ≤ 1152) (j : Nat) : needed len j ≤ 37 := by
  unfold needed; split <;> omega

private theorem flatMap_u16_len {α : Type} (f : α → BitVec 16) :
    ∀ xs : List α, (xs.flatMap fun x => u16ToBeBytes (f x)).length = 2 * xs.length
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h2 : (u16ToBeBytes (f x)).length = 2 := rfl; have ih := flatMap_u16_len f xs; omega

private theorem flatMap_pt_serialize_len :
    ∀ xs : List Pt, (xs.flatMap Pt.serialize).length = 4 * xs.length
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h4 : (Pt.serialize x).length = 4 := rfl; have ih := flatMap_pt_serialize_len xs; omega

private theorem encWF_encIntoPbReqs_le {len : Nat} {enc : PolyEncoder}
    (henc : EncWF len enc) (hlen : len ≤ 1152) : ∀ r ∈ encIntoPbReqs enc, r ≤ 12000 := by
  obtain ⟨msg, hinv, rfl⟩ := henc; unfold encIntoPbReqs
  rcases hinv with hs | ⟨polys, hs, _, hpolys⟩
  · rw [hs]; intro r hr; rcases List.mem_map.mp hr with ⟨pt, hpt, rfl⟩
    unfold msgPoints at hpt; rcases List.mem_map.mp hpt with ⟨j, _, rfl⟩
    simp only [List.length_map, List.length_range]; have := needed_le_37 hlen j; omega
  · rw [hs]; intro r hr; rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have := (hpolys j hj).1; have := needed_le_37 hlen j; omega

private theorem encWF_protoIntoPb_bounds {len : Nat} {enc : PolyEncoder}
    (henc : EncWF len enc) (hlen : len ≤ 1152) :
    let pb := pbToProtoPolyEncoder (spqrPolyApi.encoder_into_pb enc)
    (∀ c ∈ pb.pts, c.length ≤ 5200) ∧ (∀ c ∈ pb.polys, c.length ≤ 10400) := by
  obtain ⟨msg, hinv, rfl⟩ := henc
  dsimp only [spqrPolyApi, pbToProtoPolyEncoder, protoPolyEncoderToPb, PolyEncoder.intoPb]
  rcases hinv with hs | ⟨polys, hs, _, hpolys⟩
  · simp only [hs]; refine ⟨fun c hc => ?_, fun _ hc => (nomatch hc)⟩
    rcases List.mem_map.mp hc with ⟨pt, hpt, rfl⟩
    rw [flatMap_u16_len]; unfold msgPoints at hpt; rcases List.mem_map.mp hpt with ⟨j, _, rfl⟩
    simp only [List.length_map, List.length_range]; have := needed_le_37 hlen j; omega
  · simp only [hs]; refine ⟨fun _ hc => (nomatch hc), fun c hc => ?_⟩
    rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
    unfold CryptoVerification.LibsignalSpqrV1.Poly.serialize; rw [flatMap_u16_len]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have := (hpolys j hj).1; have := needed_le_37 hlen j; omega

private theorem decWFTight_vec_len_le74 {n : Nat} {dec : PolyDecoder}
    (hdec : DecWFTight n dec) (hn : n ≤ 576) : ∀ b ∈ dec.pts, b.vec.length ≤ 74 := by
  intro b hb; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨⟨hptsNeeded, _, hsorted⟩, hcard_ge⟩ := hdec
  let ks := dec.pts[j].vec.map fun pt => pt.x.value.toNat
  have hnodup : ks.Nodup := (hsorted j hj).imp (fun hlt => Nat.ne_of_lt hlt)
  have hcard_eq : ks.toFinset.card = dec.pts[j].vec.length := by rw [List.toFinset_card_of_nodup hnodup, List.length_map]
  let nec := dec.necessaryPoints j
  have hnec_le : nec ≤ 37 := by dsimp only [nec, PolyDecoder.necessaryPoints]; rw [hptsNeeded]; split <;> omega
  have hsub : ks.toFinset ⊆ Finset.range nec ∪ ks.toFinset.filter (nec ≤ ·) := fun x hx =>
    if hlt : x < nec then Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
    else Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, Nat.le_of_not_lt hlt⟩)
  have hcard_u : ks.toFinset.card ≤ nec + (ks.toFinset.filter (nec ≤ ·)).card :=
    Nat.le_trans (Finset.card_le_card hsub) (by simpa using Finset.card_union_le (Finset.range nec) _)
  have hhi : (ks.toFinset.filter (nec ≤ ·)).card ≤ nec := hcard_ge j hj; omega

private theorem decWFTight_vec_len_le {n : Nat} {dec : PolyDecoder}
    (hdec : DecWFTight n dec) (hn : n ≤ 576) : ∀ b ∈ dec.pts, b.vec.length ≤ 3000 :=
  fun b hb => Nat.le_trans (decWFTight_vec_len_le74 hdec hn b hb) (by decide)

private theorem decWFTight_protoIntoPb_bounds {n : Nat} {dec : PolyDecoder}
    (hdec : DecWFTight n dec) (hn : n ≤ 576) :
    let pb := pbToProtoPolyDecoder (spqrPolyApi.decoder_into_pb dec)
    ∀ c ∈ pb.pts, c.length ≤ 10400 := by
  dsimp only [spqrPolyApi, pbToProtoPolyDecoder, protoPolyDecoderToPb, PolyDecoder.intoPb]
  intro c hc; rcases List.mem_map.mp hc with ⟨b, hb, rfl⟩
  rw [flatMap_pt_serialize_len]; have := decWFTight_vec_len_le74 hdec hn b hb; omega

/-! ## 3. Per-Stage `BOkTight` & `ChainOk` Cost Bounds -/

private theorem inlineAuth_cost_of_authOk {F : ShaCompress} {a : Authenticator} (ha : AuthOk a) :
    inlineAuthPhysCost ((spqrAuthApi F).into_pb a) ≤ 265216 ∧
      inlineAuthSlotsCost ((spqrAuthApi F).into_pb a) ≤ 64 := by
  rcases ha with ⟨hrk, hmk⟩
  dsimp only [spqrAuthApi, Authenticator.intoPb, inlineAuthPhysCost, inlineAuthSlotsCost,
    StatesFromPbBase.optAllocPhysCost, StatesFromPbBase.optAllocSlotsCost]
  rw [hrk, hmk]
  have hp32 : mallocPhysCost 32 = 132608 := by decide
  have hs32 : mallocSlotsCost 32 = 32 := by decide
  simp [hp32, hs32]

set_option hygiene false in
local macro "fpb_dsimp" : tactic => `(tactic| (
  dsimp only [States.into_pb, statesFromPbPhysNeed, statesFromPbSlotsNeed, optInlineAuthPhys, optInlineAuthSlots,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.into_pb,
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.into_pb,
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.into_pb]
  try rw [(hca _).1, (hca _).2]
  exact ⟨by omega, by omega⟩))

private theorem statesFromPb_cost_le_of_bokTight {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {shaInv : SepProp} {env : SpqrPoolEnv onExit pl ctx γ}
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl) (hro : ctx ⊢ SpqrExtRoCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (gid0 ma0 m0 paFloor saFloor : Nat) (hsib : SpqrSiblingBudgetsOk F K sib)
    {st : States spqrPolyApi (spqrAuthApi F)} (hbok : BOkTight st) :
    let deps := mkSpqrStatesFromPbDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor
    statesFromPbPhysNeed deps st.into_pb ≤ 1265216 ∧ statesFromPbSlotsNeed deps st.into_pb ≤ 192 := by
  intro deps
  have henc_le : ∀ {len} {enc : PolyEncoder}, EncWF len enc → len ≤ 1152 →
      optEncPhys deps (some (spqrPolyApi.encoder_into_pb enc)) ≤ 500000 ∧
      optEncSlots deps (some (spqrPolyApi.encoder_into_pb enc)) ≤ 64 := fun he hl =>
    let ⟨h1, h2⟩ := encWF_protoIntoPb_bounds he hl
    ⟨hsib.encFromPb_phys_le _ h1 h2, hsib.encFromPb_slots_le _ h1 h2⟩
  have hdec_le : ∀ {n} {dec : PolyDecoder}, DecWFTight n dec → n ≤ 576 →
      optDecPhys deps (some (spqrPolyApi.decoder_into_pb dec)) ≤ 500000 ∧
      optDecSlots deps (some (spqrPolyApi.decoder_into_pb dec)) ≤ 64 := fun hd hl =>
    let hpts := decWFTight_protoIntoPb_bounds hd hl
    ⟨hsib.decFromPb_phys_le _ hpts, hsib.decFromPb_slots_le _ hpts⟩
  have hca : ∀ a, optCallAuthPhys deps (some a) = inlineAuthPhysCost a ∧
      optCallAuthSlots deps (some a) = inlineAuthSlotsCost a := fun _ => ⟨rfl, rfl⟩
  rcases hbok with ⟨hb, hdt⟩
  cases st with
  | keysUnsampled _ => have ⟨_, _⟩ := inlineAuth_cost_of_authOk (F := F) hb; fpb_dsimp
  | keysSampled _ => have ⟨_, _⟩ := inlineAuth_cost_of_authOk (F := F) hb.1; have ⟨_, _⟩ := henc_le hb.2.2 (by decide); fpb_dsimp
  | headerSent _ =>
    have ⟨_, _⟩ := inlineAuth_cost_of_authOk (F := F) hb.1
    have ⟨_, _⟩ := henc_le hb.2.2.1 (by decide); have ⟨_, _⟩ := hdec_le hdt (by decide); fpb_dsimp
  | ct1Received _ => have ⟨_, _⟩ := inlineAuth_cost_of_authOk (F := F) hb.1; have ⟨_, _⟩ := henc_le hb.2.2 (by decide); fpb_dsimp
  | ekSentCt1Received _ => have ⟨_, _⟩ := inlineAuth_cost_of_authOk (F := F) hb.1; have ⟨_, _⟩ := hdec_le hdt (by decide); fpb_dsimp
  | noHeaderReceived _ => have ⟨_, _⟩ := inlineAuth_cost_of_authOk (F := F) hb.1; have ⟨_, _⟩ := hdec_le hdt (by decide); fpb_dsimp
  | headerReceived _ => have ⟨_, _⟩ := inlineAuth_cost_of_authOk (F := F) hb.1; have ⟨_, _⟩ := hdec_le hdt (by decide); fpb_dsimp
  | ct1Sampled _ =>
    have ⟨_, _⟩ := inlineAuth_cost_of_authOk (F := F) hb.1
    have ⟨_, _⟩ := henc_le hb.2.2.1 (by decide); have ⟨_, _⟩ := hdec_le hdt (by decide); fpb_dsimp
  | ekReceivedCt1Sampled _ => have ⟨_, _⟩ := inlineAuth_cost_of_authOk (F := F) hb.1; have ⟨_, _⟩ := henc_le hb.2.2 (by decide); fpb_dsimp
  | ct1Acknowledged _ => have ⟨_, _⟩ := inlineAuth_cost_of_authOk (F := F) hb.1; have ⟨_, _⟩ := hdec_le hdt (by decide); fpb_dsimp
  | ct2Sampled _ => have ⟨_, _⟩ := inlineAuth_cost_of_authOk (F := F) hb.1; have ⟨_, _⟩ := henc_le hb.2 (by decide); fpb_dsimp

set_option hygiene false in
local macro "ipb_dsimp" : tactic => `(tactic| (
  dsimp only [statesIntoPbPhysNeed, statesIntoPbSlotsNeed, spqrPolyApi]
  try rw [hb.2.1.2.2, hp_ct1, hs_ct1]
  try rw [hb.2.1.2.1, hp_ct1, hs_ct1]
  exact ⟨by omega, by omega⟩))

private theorem statesIntoPb_cost_le_of_bokTight {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {shaInv : SepProp} {env : SpqrPoolEnv onExit pl ctx γ}
    {sib : SpqrPooledSiblingDeps env shaInv} (hsib : SpqrSiblingBudgetsOk F K sib)
    {st : States spqrPolyApi (spqrAuthApi F)} (hbok : BOkTight st) :
    statesIntoPbPhysNeed sib.encIntoPbPhys sib.decIntoPbPhys st ≤ 1183296 ∧
      statesIntoPbSlotsNeed sib.encIntoPbSlots sib.decIntoPbSlots st ≤ 160 := by
  have hp_ct1 : StatesIntoPbBase.optAllocPhysCost CIPHERTEXT1_SIZE = 177152 := by decide
  have hs_ct1 : StatesIntoPbBase.optAllocSlotsCost CIPHERTEXT1_SIZE = 32 := by decide
  have henc_le : ∀ {len} {enc : PolyEncoder}, EncWF len enc → len ≤ 1152 →
      sib.encIntoPbPhys enc ≤ 500000 ∧ sib.encIntoPbSlots enc ≤ 64 := fun he hl =>
    ⟨hsib.encIntoPb_phys_le _ (encWF_encIntoPbReqs_le he hl), hsib.encIntoPb_slots_le _ (encWF_encIntoPbReqs_le he hl)⟩
  have hdec_le : ∀ {n} {dec : PolyDecoder}, DecWFTight n dec → n ≤ 576 →
      sib.decIntoPbPhys dec ≤ 500000 ∧ sib.decIntoPbSlots dec ≤ 64 := fun hd hl =>
    ⟨hsib.decIntoPb_phys_le _ (decWFTight_vec_len_le hd hl), hsib.decIntoPb_slots_le _ (decWFTight_vec_len_le hd hl)⟩
  rcases hbok with ⟨hb, hdt⟩
  cases st with
  | keysUnsampled _ => simp [statesIntoPbPhysNeed, statesIntoPbSlotsNeed]
  | keysSampled _ => have ⟨_, _⟩ := henc_le hb.2.2 (by decide); ipb_dsimp
  | headerSent _ => have ⟨_, _⟩ := henc_le hb.2.2.1 (by decide); have ⟨_, _⟩ := hdec_le hdt (by decide); ipb_dsimp
  | ct1Received _ => have ⟨_, _⟩ := henc_le hb.2.2 (by decide); ipb_dsimp
  | ekSentCt1Received _ => have ⟨_, _⟩ := hdec_le hdt (by decide); ipb_dsimp
  | noHeaderReceived _ => have ⟨_, _⟩ := hdec_le hdt (by decide); ipb_dsimp
  | headerReceived _ => have ⟨_, _⟩ := hdec_le hdt (by decide); ipb_dsimp
  | ct1Sampled _ => have ⟨_, _⟩ := henc_le hb.2.2.1 (by decide); have ⟨_, _⟩ := hdec_le hdt (by decide); ipb_dsimp
  | ekReceivedCt1Sampled _ => have ⟨_, _⟩ := henc_le hb.2.2 (by decide); ipb_dsimp
  | ct1Acknowledged _ => have ⟨_, _⟩ := hdec_le hdt (by decide); ipb_dsimp
  | ct2Sampled _ => have ⟨_, _⟩ := henc_le hb.2 (by decide); ipb_dsimp

private theorem chainRecvKeyPool_of_chainOk {F : ShaCompress} {authKey : List (BitVec 8)}
    {dir : Direction} {secret : Nat → List (BitVec 8)} {sendCtr : Nat → Nat}
    {recvSet : Nat → Finset Nat} {ch : Chain}
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch) (hsmall : RecvSmallTight ch)
    (ep : Epoch) (idx : BitVec 32) :
    chainRecvKeyPoolPhys ch ep idx = 12000000 ∧ chainRecvKeyPoolSlots ch ep idx = 1620 := by
  have hsm : chainRecvKeySmallB ch = true := by
    unfold chainRecvKeySmallB; rw [decide_eq_true_iff, hok.hparams]; exact ⟨by decide, by decide, hsmall⟩
  simp [chainRecvKeyPoolPhys, chainRecvKeyPoolSlots, hsm, CHAIN_RECV_KEY_POOL_PHYS, CHAIN_RECV_KEY_POOL_SLOTS]

private theorem chainFrom_cost_le (optPb : Option ChainPB) (optVn : Option VersionNegotiationPB) :
    chainFromPhysCost optPb optVn ≤ 819456 ∧ chainFromSlotsCost optPb optVn ≤ 192 := by
  have hnp : chainNewPhysCost = 819456 := by decide
  have hns : chainNewSlotsCost = 192 := by decide
  cases optPb with
  | some _ => simp [chainFromPhysCost, chainFromSlotsCost]
  | none =>
    cases optVn with
    | none => simp [chainFromPhysCost, chainFromSlotsCost]
    | some _ =>
      dsimp only [chainFromPhysCost, chainFromSlotsCost, chainFromVnPhysCost, chainFromVnSlotsCost]
      split <;> simp [hnp, hns]

private theorem chainAddEpoch_cost_le {linksLen : Nat} (hlen : linksLen ≤ 3) :
    chainAddEpochPhysCost linksLen ≤ 840960 ∧ chainAddEpochSlotsCost linksLen ≤ 196 := by
  rcases (by omega : linksLen = 0 ∨ linksLen = 1 ∨ linksLen = 2 ∨ linksLen = 3) with rfl | rfl | rfl | rfl <;> decide

private theorem chainIntoPb_cost_le {linksLen : Nat} (hlen : linksLen ≤ 4) :
    StatesFromPbBase.optAllocPhysCost (112 * linksLen) ≤ 152576 ∧
      StatesFromPbBase.optAllocSlotsCost (112 * linksLen) ≤ 32 := by
  rcases (by omega : linksLen = 0 ∨ linksLen = 1 ∨ linksLen = 2 ∨ linksLen = 3 ∨ linksLen = 4) with
    rfl | rfl | rfl | rfl | rfl <;> decide

private theorem sum_map_le {α : Type} (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := h x List.mem_cons_self; have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    calc f x + (xs.map f).sum ≤ c + xs.length * c := Nat.add_le_add hx hxs
      _ = (xs.length + 1) * c := by rw [Nat.succ_mul, Nat.add_comm]

private theorem pqRatchetEncode_cost_le {F : ShaCompress} {authKey : List (BitVec 8)}
    {dir : Direction} {secret : Nat → List (BitVec 8)} {sendCtr : Nat → Nat}
    {recvSet : Nat → Finset Nat} {ch : Chain} {vn? : Option VersionNegotiationPB}
    {st : States spqrPolyApi (spqrAuthApi F)} (hauth : authKey.length = 32)
    (hvn : vn? = none ∨ vn? = some (vnOf dir authKey))
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch)
    (hsp : SendPrevNil ch) (hsmall : RecvSmallTight ch) (hlinks : ch.links.length ≤ 4) (hbok : BOkTight st) :
    let m := pbToPqRatchetState { inner := some st.into_pb, versionNegotiation := vn?, chain := some ch.intoPb }
    pqRatchetEncodePhysNeed m ≤ 1081344 ∧ pqRatchetEncodeSlotsNeed m ≤ 32 := by
  intro m; refine ⟨?_, pqRatchetEncodeSlotsNeed_le_32 m⟩
  have hvn_le : optRaw rawVN vn? ≤ 32 := by rcases hvn with rfl | rfl <;> simp [optRaw, vnOf, rawVN, hauth]
  have hroot_le : ch.nextRoot.length ≤ 32 := by rw [hok.hroot]; exact List.length_take_le _ _
  have hsum_le :
      (ch.links.map ((fun ep => rawChainEpoch ep + 200) ∘
        fun link : ChainEpoch => { send := some link.send.intoPb, recv := some link.recv.intoPb })).sum ≤
      ch.links.length * 79500 := by
    apply sum_map_le; intro l hl; simp only [Function.comp_apply, rawChainEpoch, optRaw]
    exact tsz_link_tight_le F authKey dir secret sendCtr recvSet ch hok hsp hsmall l hl
  have hch_le : rawChain ch.intoPb ≤ 318032 := by
    simp only [rawChain, Chain.intoPb, List.map_map]; have := Nat.mul_le_mul_right 79500 hlinks; omega
  have hst_le : rawV1State st.into_pb ≤ 46880 := st_bSize_tight F st hbok
  have hraw_le : rawPqState m ≤ 364944 := by
    have hm : rawPqState m = optRaw rawVN vn? + rawChain ch.intoPb + rawV1State st.into_pb := rfl; rw [hm]; omega
  have hlen_le : (encodeState m).length ≤ 365696 := by have := encodeState_length_le_rawPqState m; omega
  unfold pqRatchetEncodePhysNeed; split
  · omega
  · exact Nat.le_trans (mallocPhysCost_le_maxAllocPhysBound hlen_le) (by decide)

private theorem addEpoch_preserves_chainOk {F : ShaCompress} {authKey : List (BitVec 8)}
    {dir : Direction} {secret : Nat → List (BitVec 8)} {sendCtr : Nat → Nat}
    {recvSet : Nat → Finset Nat} {ch ch1 : Chain} {es : EpochSecret}
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch)
    (hadd : ch.addEpoch (spqrHkdfWith F) es = .ok ch1) :
    ∃ secret1, ChainOk F authKey dir secret1 sendCtr recvSet ch1 ∧ ch1.links.length = ch.links.length + 1 := by
  unfold Chain.addEpoch at hadd
  by_cases hmax : (ch.currentEpoch == 0xffffffffffffffff#64) = true
  · simp [hmax] at hadd
  · simp only [hmax, Bool.false_eq_true, ↓reduceIte] at hadd
    by_cases hne : (es.epoch != ch.currentEpoch + 1#64) = true
    · simp [hne] at hadd
    · simp only [hne, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hadd
      have hep_eq : es.epoch = ch.currentEpoch + 1#64 := by simpa [bne_iff_ne] using hne
      have hcur_ne : ch.currentEpoch ≠ 0xffffffffffffffff#64 := by simpa [beq_iff_eq] using hmax
      have hep_nat : es.epoch.toNat = ch.currentEpoch.toNat + 1 := by
        have hlt : ch.currentEpoch.toNat < 2 ^ 64 - 1 := by
          have := ch.currentEpoch.isLt
          have hv : ch.currentEpoch.toNat ≠ 2 ^ 64 - 1 := fun h => hcur_ne (BitVec.eq_of_toNat_eq (by simpa using h))
          omega
        rw [hep_eq, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      let secret1 := Function.update secret (ch.currentEpoch.toNat + 1) es.secret
      have hok1 : ChainOk F authKey dir secret1 sendCtr recvSet ch :=
        chainOk_congr F authKey dir secret secret1 sendCtr recvSet ch hok (fun e _ hhi => by
          dsimp only [secret1]; exact Function.update_of_ne (by omega) _ _)
      obtain ⟨ch', hadd', _, _, hok'⟩ := addEpoch_ok F authKey dir secret1 sendCtr recvSet ch hok1 es hep_nat (by simp [secret1])
      unfold Chain.addEpoch at hadd'; simp only [hmax, hne, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hadd'
      have hch_eq : ch' = ch1 := hadd'.symm.trans hadd
      subst hch_eq; exact ⟨secret1, hok', by rw [← hadd]; simp⟩

private theorem chainFrom_topPb_eq {F : ShaCompress}
    {authKey : List (BitVec 8)} {dir : Direction} {secret : Nat → List (BitVec 8)}
    {sendCtr : Nat → Nat} {recvSet : Nat → Finset Nat}
    {vn? : Option VersionNegotiationPB} {ch? : Option Chain} {chE : Chain}
    (hch : ch? = some chE ∨ (ch? = none ∧ vn? = some (vnOf dir authKey) ∧
      chainFromVersionNegotiation (spqrHkdfWith F) (vnOf dir authKey) = .ok chE))
    (hok : ChainOk F authKey dir secret sendCtr recvSet chE) :
    chainFrom (spqrHkdfWith F) (ch?.map Chain.intoPb) vn? = .ok chE := by
  rcases hch with rfl | ⟨rfl, rfl, hvn_ok⟩
  · unfold chainFrom; simp only [Option.map_some, chain_fromPb_intoPb F authKey dir secret sendCtr recvSet chE hok]
  · unfold chainFrom; simpa using hvn_ok

/-! ## 4. Main `TopStateTight` Marginal Pool Budget Theorem & `.gib2` Entrypoints -/

set_option hygiene false in
local macro "fin_marginal" : tactic => `(tactic| (
  dsimp only [d, mkSpqrTopApiDepsOnce, SPQR_SHARED_MARGINAL_PHYS, SPQR_SHARED_MARGINAL_SLOTS] at *
  simp only [Option.map_some, Option.map_none, ← Nat.add_assoc, Nat.add_zero, Nat.zero_add]
  exact ⟨by omega, by omega⟩))

private theorem guard2_le {A B T1 T2 M1 M2 : Nat} {c1 c2 : Prop} [Decidable c1] [Decidable c2]
    (hAB : A ≤ M1 ∧ B ≤ M2) (hT : ¬ c1 → A + T1 ≤ M1 ∧ B + T2 ≤ M2) :
    (A + if c1 then 0 else if c2 then 0 else T1) ≤ M1 ∧
      (B + if c1 then 0 else if c2 then 0 else T2) ≤ M2 := by
  by_cases hc1 : c1 <;> simp only [hc1, ↓reduceIte]
  · exact ⟨by omega, by omega⟩
  · by_cases hc2 : c2 <;> simp only [hc2, ↓reduceIte]
    · exact ⟨by omega, by omega⟩
    · exact hT hc1

/-- Pure marginal pool budget theorem: for any `TopStateTight F K stateBs` state, `recvPhysNeed`
fits within `SPQR_SHARED_MARGINAL_PHYS` (`41,943,040` B = `40 MiB`) and `recvSlotsNeed` fits within
`SPQR_SHARED_MARGINAL_SLOTS` (`15,872` slots). -/
theorem topStateTight_recv_budget_le (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {shaInv : SepProp} (env : SpqrPoolEnv onExit pl ctx γ)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl) (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (gid0 ma0 m0 paFloor saFloor : Nat) (stateBs msgBs : List (BitVec 8))
    (htight : TopStateTight F K stateBs) (hsib : SpqrSiblingBudgetsOk F K sib)
    (hfmt_phys : ext.fmtPhys ≤ 1081344) (hfmt_slots : ext.fmtSlots ≤ 128)
    (hrecv_phys : ∀ st, BOkTight st →
      spqrStatesRecvPhysNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro)
        (mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor) st ≤ 18000000)
    (hrecv_slots : ∀ st, BOkTight st →
      spqrStatesRecvSlotsNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro)
        (mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor) st ≤ 6000) :
    let d := mkSpqrTopApiDepsOnce F K env hpl hctx hro hlog sib ext hmemset hmemmove gid0 ma0 m0 paFloor saFloor
    recvPhysNeed d stateBs msgBs ≤ SPQR_SHARED_MARGINAL_PHYS ∧
      recvSlotsNeed d stateBs msgBs ≤ SPQR_SHARED_MARGINAL_SLOTS := by
  intro d
  have hdecP := hsib.decode_phys_le stateBs htight; have hdecS := hsib.decode_slots_le stateBs htight
  obtain ⟨w, hw⟩ := htight
  have hlen64 : (topBytes F K w.st w.vn? w.ch?).length < 2 ^ 64 := by
    rw [← hw.htop.hbytes]; exact Nat.lt_of_le_of_lt (topStateTightW_length_le F K hw) (by decide)
  have hdec_ok : decodeState (spqrDeps F K) stateBs = .ok (topPb w.st w.vn? w.ch?) := by
    rw [hw.htop.hbytes]; exact decodeState_topBytes F K w.st w.vn? w.ch? hlen64
  have hchE_links : w.chE.links.length ≤ 3 := by
    have := hw.htop.hok.hlen; have := hw.htop.hcur; have := chainCur_le_phiB w.st
    have := hw.hphi; have := hw.htop.hsendEp; omega
  have hcf_eq := chainFrom_topPb_eq hw.htop.hch hw.htop.hok
  dsimp only [recvPhysNeed, recvSlotsNeed, recvBranchCost]
  cases hmp : msgPreamble msgBs with
  | error _ => simp [SPQR_SHARED_MARGINAL_PHYS, SPQR_SHARED_MARGINAL_SLOTS]
  | ok mp =>
    rw [hdec_ok]
    have hdp_eq : d.decodePhys stateBs = sib.decodePhys stateBs := rfl
    have hds_eq : d.decodeSlots stateBs = sib.decodeSlots stateBs := rfl
    rw [hdp_eq, hds_eq]
    dsimp only [spqrDeps, topPb, stateVersion, CryptoVerification.LibsignalSpqrV1.Version.toU8]
    refine guard2_le ⟨by dsimp [SPQR_SHARED_MARGINAL_PHYS]; omega,
      by dsimp [SPQR_SHARED_MARGINAL_SLOTS]; omega⟩ (fun hc1 => ?_)
    have hlt : ¬ (mp.version < 1#8) := by
      rcases hw.htop.hvn with h | h <;> rw [h] at hc1 <;> dsimp [vnOf] at hc1 <;> exact hc1
    have h10 : (1#8 == 0#8) = false := rfl
    simp only [h10, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : mp.version > 1#8
    · simp only [hgt, ↓reduceIte]
      have hnp : chainNewPhysCost = 819456 := by decide
      have hns : chainNewSlotsCost = 192 := by decide
      rw [hcf_eq]; dsimp only [id]
      have ⟨hrkP, hrkS⟩ := chainRecvKeyPool_of_chainOk hw.htop.hok hw.hsmall 0#64 mp.index
      have hd_rk : d.chainRecvKeyPhys w.chE 0#64 mp.index = 12000000 ∧
          d.chainRecvKeySlots w.chE 0#64 mp.index = 1620 := ⟨hrkP, hrkS⟩
      rw [hd_rk.1, hd_rk.2]
      cases hrecK : Chain.recvKey (spqrHkdfWith F) w.chE 0#64 mp.index with
      | error _ =>
        dsimp only; clear hcf_eq hc1
        cases w.ch? with
        | some _ => fin_marginal
        | none =>
          simp only [Option.map]
          cases w.vn? with
          | none => fin_marginal
          | some vn =>
            dsimp only
            cases Direction.fromI32? vn.direction <;> cases vn.chainParams <;> fin_marginal
      | ok ck =>
        rcases ck with ⟨ch1, _⟩; dsimp only
        obtain ⟨_, hok1, hsm1, hcur1, hsep1⟩ := st_chainRecv_tight F hw.htop.hok hw.hsmall hrecK
        have hsp1 : SendPrevNil ch1 := recvKey_sendPrevNil _ _ _ _ _ _ hw.htop.hsendPrev hrecK
        have hlinks1 : ch1.links.length ≤ 3 := by
          have hl1 := hok1.hlen; have := hw.htop.hok.hlen; rw [hcur1, hsep1] at hl1; omega
        have ⟨hcipP, hcipS⟩ := chainIntoPb_cost_le (Nat.le_trans hlinks1 (by decide))
        have ⟨hencP, hencS⟩ := pqRatchetEncode_cost_le hw.hauth hw.htop.hvn
          hok1 hsp1 hsm1 (Nat.le_trans hlinks1 (by decide)) hw.hbok
        dsimp only [d, mkSpqrTopApiDepsOnce]
        generalize pqRatchetEncodePhysNeed _ = encP at hencP ⊢
        generalize pqRatchetEncodeSlotsNeed _ = encS at hencS ⊢
        clear hcf_eq hc1
        cases w.ch? with
        | some _ => fin_marginal
        | none =>
          simp only [Option.map]
          cases w.vn? with
          | none => fin_marginal
          | some vn =>
            dsimp only
            cases Direction.fromI32? vn.direction <;> cases vn.chainParams <;> fin_marginal
    · simp only [hgt, ↓reduceIte]
      have heq1 : (mp.version == 1#8) = true := by
        have h1 : ¬ (mp.version.toNat < 1) := by simpa [BitVec.lt_def] using hlt
        have h2 : ¬ (1 < mp.version.toNat) := by change ¬ (1#8 < mp.version) at hgt; simpa [BitVec.lt_def] using hgt
        simp [BitVec.eq_of_toNat_eq (x := mp.version) (y := 1#8) (by change mp.version.toNat = 1; omega)]
      simp only [heq1, ↓reduceIte]; dsimp only [recvV1CoreCost, topPb, id]
      have hmd : d.msgDeserPhys mp.epoch mp.remaining = ext.fmtPhys ∧
          d.msgDeserSlots mp.epoch mp.remaining = ext.fmtSlots := ⟨rfl, rfl⟩
      rw [hmd.1, hmd.2]
      cases Message.deserialize spqrPolyApi mp.epoch mp.remaining with
      | error _ => dsimp only [id]; fin_marginal
      | ok sckaMsg =>
        dsimp only [id]
        have ⟨hfpbP, hfpbS⟩ := statesFromPb_cost_le_of_bokTight hpl hctx hro sib ext hmemset
          gid0 ma0 m0 paFloor saFloor hsib hw.hbok
        rw [st_bCodec F w.st hw.hbok.1]; dsimp only [id]
        have hsrP := hrecv_phys w.st hw.hbok; have hsrS := hrecv_slots w.st hw.hbok
        cases hst_recv : States.recv K w.st sckaMsg with
        | error _ => dsimp only [id]; fin_marginal
        | ok rOut =>
          dsimp only [id]
          by_cases hep0 : (mp.epoch == 0#64) = true
          · simp only [hep0, ↓reduceIte]; fin_marginal
          · simp only [hep0, Bool.false_eq_true, ↓reduceIte]
            have hbok_out : BOkTight rOut.state := by
              rcases rOut with ⟨_, _⟩
              cases hside : isEkSide w.st
              · exact st_bRecvCt_tight F K hside hw.hbok hst_recv
              · exact st_bRecvEk_tight F K hside hw.hbok hst_recv
            have ⟨hcfP, hcfS⟩ := chainFrom_cost_le (w.ch?.map Chain.intoPb) w.vn?
            rw [hcf_eq]; dsimp only [id]
            cases rOut.key with
            | none =>
              dsimp only
              have ⟨hrkP, hrkS⟩ := chainRecvKeyPool_of_chainOk hw.htop.hok hw.hsmall (mp.epoch - 1#64) mp.index
              cases hrecK : Chain.recvKey (spqrHkdfWith F) w.chE (mp.epoch - 1#64) mp.index with
              | error _ => fin_marginal
              | ok ck2 =>
                rcases ck2 with ⟨ch2, _⟩; dsimp only
                obtain ⟨_, hok2, hsm2, hcur2, hsep2⟩ := st_chainRecv_tight F hw.htop.hok hw.hsmall hrecK
                have hsp2 : SendPrevNil ch2 := recvKey_sendPrevNil _ _ _ _ _ _ hw.htop.hsendPrev hrecK
                have hlinks2 : ch2.links.length ≤ 4 := by
                  have hl2 := hok2.hlen; have := hw.htop.hok.hlen; rw [hcur2, hsep2] at hl2; omega
                have ⟨hipP, hipS⟩ := statesIntoPb_cost_le_of_bokTight hsib hbok_out
                have ⟨hcipP, hcipS⟩ := chainIntoPb_cost_le hlinks2
                have ⟨hencP, hencS⟩ := pqRatchetEncode_cost_le hw.hauth (Or.inl rfl) hok2 hsp2 hsm2 hlinks2 hbok_out
                fin_marginal
            | some es =>
              dsimp only
              have ⟨haP, haS⟩ := chainAddEpoch_cost_le hchE_links
              cases hadd : Chain.addEpoch (spqrHkdfWith F) w.chE es with
              | error _ => fin_marginal
              | ok ch1 =>
                dsimp only
                obtain ⟨_, hok1, _⟩ := addEpoch_preserves_chainOk hw.htop.hok hadd
                have hsm1 := st_recvSmallAdd_tight hw.hsmall hadd
                have hsp1 := addEpoch_sendPrevNil _ _ _ _ hw.htop.hsendPrev hadd
                have ⟨hrkP, hrkS⟩ := chainRecvKeyPool_of_chainOk hok1 hsm1 (mp.epoch - 1#64) mp.index
                cases hrecK : Chain.recvKey (spqrHkdfWith F) ch1 (mp.epoch - 1#64) mp.index with
                | error _ => fin_marginal
                | ok ck2 =>
                  rcases ck2 with ⟨ch2, _⟩; dsimp only
                  obtain ⟨_, hok2, hsm2, hcur2, hsep2⟩ := st_chainRecv_tight F hok1 hsm1 hrecK
                  have hsp2 : SendPrevNil ch2 := recvKey_sendPrevNil _ _ _ _ _ _ hsp1 hrecK
                  have hlinks2 : ch2.links.length ≤ 4 := by
                    have hl2 := hok2.hlen; have := hok1.hlen; rw [hcur2, hsep2] at hl2; omega
                  have ⟨hipP, hipS⟩ := statesIntoPb_cost_le_of_bokTight hsib hbok_out
                  have ⟨hcipP, hcipS⟩ := chainIntoPb_cost_le hlinks2
                  have ⟨hencP, hencS⟩ := pqRatchetEncode_cost_le hw.hauth (Or.inl rfl) hok2 hsp2 hsm2 hlinks2 hbok_out
                  fin_marginal

/-- Turnkey `.gib2` `spqrRecvSpec` contract (`64 MiB` / `16,384` slots) under `TopStateTight`. -/
theorem spqr_recv_topStateTight_sharedOnce_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {shaInv : SepProp} (env : SpqrPoolEnv onExit pl ctx γ)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl) (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (pa sa stackNeed : Nat)
    (htight : TopStateTight F K stateBs) (hsib : SpqrSiblingBudgetsOk F K sib)
    (hfmt_phys : ext.fmtPhys ≤ 1081344) (hfmt_slots : ext.fmtSlots ≤ 128)
    (hrecv_phys : ∀ gid0 ma0 m0 paFloor saFloor st, BOkTight st →
      spqrStatesRecvPhysNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro)
        (mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor) st ≤ 18000000)
    (hrecv_slots : ∀ gid0 ma0 m0 paFloor saFloor st, BOkTight st →
      spqrStatesRecvSlotsNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro)
        (mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor) st ≤ 6000)
    (hstack : ∀ gid0 ma0 m0 paFloor saFloor,
      recvStackNeed (mkSpqrTopApiDepsOnce F K env hpl hctx hro hlog sib ext hmemset hmemmove
        gid0 ma0 m0 paFloor saFloor) ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (spqrRecvSpec F K env.mGib2.Heap env.mGib2.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg
        stateBs msgBs (SpqrOnceStorageInv pl ∗ shaInv) (SpqrOnceStorageInv pl ∗ shaInv)
        pa sa SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS stackNeed) := by
  have hlen : stateBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt (topStateTight_length_le F K htight) (by decide)
  refine spqr_recv_sharedOnce_ok F K env hpl hctx hro hlog sib ext hmemset hmemmove
    stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs pa sa stackNeed hlen (fun g m1 m2 pf sf _ => ?_)
  have ⟨hp, hs⟩ := topStateTight_recv_budget_le F K env hpl hctx hro hlog sib ext hmemset hmemmove
    g m1 m2 pf sf stateBs msgBs htight hsib hfmt_phys hfmt_slots (hrecv_phys g m1 m2 pf sf) (hrecv_slots g m1 m2 pf sf)
  exact ⟨hp, hs, hstack g m1 m2 pf sf⟩

/-- Turnkey `.gib2` `Cli.ExtDepsProtocol3.spqrRecvSpec` contract (`64 MiB` / `16,384` slots)
instantiated on `stateValid := TopStateTight F K`. -/
theorem spqr_recv_cli_topStateTight_sharedOnce_ok (F : ShaCompress) (K : MlKem)
    (recvTerminates : List (BitVec 8) → List (BitVec 8) → Prop)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {shaInv : SepProp} (env : SpqrPoolEnv onExit pl ctx γ)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hro : ctx ⊢ SpqrExtRoCtx pl) (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (sib : SpqrPooledSiblingDeps env shaInv) (ext : SpqrPoolExtDeps F K env shaInv)
    (hmemset : ∀ oldBs, AbiCallOk onExit (pl.symAddr extMemsetSym) ctx (memsetSpec oldBs))
    (hmemmove : ∀ dstBs srcBs, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full dstBs srcBs))
    (stateVecPtr msgVecPtr sretPtr : BitVec 64) (dqSt dqMsg : Dfrac)
    (stateBs msgBs : List (BitVec 8)) (pa sa stackNeed : Nat) (hsib : SpqrSiblingBudgetsOk F K sib)
    (hfmt_phys : ext.fmtPhys ≤ 1081344) (hfmt_slots : ext.fmtSlots ≤ 128)
    (hrecv_phys : ∀ gid0 ma0 m0 paFloor saFloor st, BOkTight st →
      spqrStatesRecvPhysNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro)
        (mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor) st ≤ 18000000)
    (hrecv_slots : ∀ gid0 ma0 m0 paFloor saFloor st, BOkTight st →
      spqrStatesRecvSlotsNeed hpl.recv (spqrLoaded_to_recvCodeCtx hctx hro)
        (mkSpqrRecvDepsOnce F K env hpl hctx hro sib ext hmemset gid0 ma0 m0 paFloor saFloor) st ≤ 6000)
    (hstack : ∀ gid0 ma0 m0 paFloor saFloor,
      recvStackNeed (mkSpqrTopApiDepsOnce F K env hpl hctx hro hlog sib ext hmemset hmemmove
        gid0 ma0 m0 paFloor saFloor) ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrRecvSym) ctx
      (Cli.ExtDepsProtocol3.spqrRecvSpec F K (TopStateTight F K) recvTerminates
        env.mGib2.Heap env.mGib2.Block stateVecPtr msgVecPtr sretPtr dqSt dqMsg stateBs msgBs
        (SpqrOnceStorageInv pl ∗ shaInv) (SpqrOnceStorageInv pl ∗ shaInv)
        pa sa SPQR_RECV_POOL_PHYS SPQR_RECV_POOL_SLOTS stackNeed) := by
  refine spqr_recv_cli_sharedOnce_ok F K (TopStateTight F K) recvTerminates
    env hpl hctx hro hlog sib ext hmemset hmemmove stateVecPtr msgVecPtr sretPtr dqSt dqMsg
    stateBs msgBs pa sa stackNeed (fun g m1 m2 pf sf htight _ _ _ _ => ?_)
  have ⟨hp, hs⟩ := topStateTight_recv_budget_le F K env hpl hctx hro hlog sib ext hmemset hmemmove
    g m1 m2 pf sf stateBs msgBs htight hsib hfmt_phys hfmt_slots (hrecv_phys g m1 m2 pf sf) (hrecv_slots g m1 m2 pf sf)
  exact ⟨hp, hs, hstack g m1 m2 pf sf⟩

end LibsignalBinary.Proofs.Spqr.PoolAlloc5b
