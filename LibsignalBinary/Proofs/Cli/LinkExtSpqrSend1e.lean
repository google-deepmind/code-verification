/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.SizeDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1f -- proof-setup: allow-public-import
import Mathlib.Data.Finset.Card
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.SpqrV1Sync.ErasureDefs
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase
import LibsignalBinary.Proofs.Spqr.PolyCodec
import LibsignalBinary.Proofs.Spqr.KdfAuthDefs
import LibsignalBinary.Proofs.Spqr.ProtoDropStates
import LibsignalBinary.Proofs.Spqr.ProtoDropPb
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon
import LibsignalBinary.Proofs.Spqr.StatesIntoPbBase
import LibsignalBinary.Proofs.Spqr.PoolAlloc5a2
import LibsignalBinary.Proofs.Spqr.Top
import LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3

/-!
# `BOkTight` Cost Bounds & `.gib2` `States::{into_pb, from_pb}` (`Cli.LinkExtSpqrSend1e`)

Part of [LibsignalBinary](../../../README.md).

Re-exports `LinkExtSpqrSend1f` (`Spqr.*` ↔ `Cli.SpqrSend*` ownership equality bridges and
`cli_spqr_send_decode_state_ok`) and proves `.gib2` contracts `cli_spqr_states_into_pb_ok` and
`cli_spqr_states_from_pb_ok` under `BOkTight`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1e

export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1f (
  messageOwn_eq chainOwn_eq chainResultOwn_eq sendKeyResultOwn_eq chainPBOwn_eq
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1f (
  versionNegotiationPBOwn_eq v1StatePBOwn_eq pqRatchetStateResultOwn_eq statesOwn_eq
  statesResultOwn_eq
)
export LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1f (
  cli_spqr_send_decode_state_of_nonProtocolNoMlKem cli_spqr_send_decode_state_ok
)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac GName Entails Reaches
  pers_and_eq_sepConj sepAnd_intro sepConj_comm
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_mono)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Pt PolyEncoder ProtoPolynomialEncoder PolyDecoder
  ProtoPolynomialDecoder PolynomialError Authenticator V1State States CIPHERTEXT1_SIZE
  CHUNK_SIZE NUM_POLYS u16ToBeBytes spqrPolyApi spqrAuthApi pbToProtoPolyEncoder
  pbToProtoPolyDecoder protoPolyEncoderToPb protoPolyDecoderToPb)
open CryptoVerification.SpqrV1Sync.Erasure (needed msgPoints)
open CryptoVerification.SpqrV1Sync.SendTotal (AuthOk EncWF DecWFTight BOkTight)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess realCrypto)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Spqr.Defs (spqrStatesFromPbSym spqrStatesIntoPbSym)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (spqrLoaded_to_kdfAuthCodeCtx
  spqrLoaded_to_protoDropCodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderFromPbAtom polyDecoderFromPbAtom)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (optAllocPhys optAllocSlots)
open LibsignalBinary.Proofs.Spqr.PolyCodec (intoPbPhysCost intoPbSlotsCost encIntoPbReqs
  decIntoPbReqs encFromPbPhysCost encFromPbSlotsCost decFromPbPhysCost decFromPbSlotsCost
  polyEncoderFromPbStackNeed polyDecoderFromPbStackNeed polyEncoderFromPbTag64Spec
  polyDecoderFromPbSpec PolyEncoderResTag64Own)
open LibsignalBinary.Proofs.Spqr.KdfAuthDefs (auth_from_pb_call_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDropStates (drop_glue_poly16_ok drop_glue_poly_encoder_ok
  drop_glue_unchunked_ct1_sent_ok drop_glue_unchunked_ek_sent_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDropPb (drop_glue_proto_poly_encoder_ok
  drop_glue_pb_unchunked_ct1_sent_ek_received_ok)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderFromPbOutOwn PolyDecoderFromPbOutOwn
  polyEncoderFromPbCallSpec polyDecoderFromPbCallSpec)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (SpqrStatesFromPbDeps inlineAuthPhysCost
  inlineAuthSlotsCost)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (optInlineAuthPhys optInlineAuthSlots
  optCallAuthPhys optCallAuthSlots optEncPhys optEncSlots optDecPhys optDecSlots
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed statesFromPbStackNeed)
open LibsignalBinary.Proofs.Spqr.StatesIntoPbBase (statesIntoPbPhysNeed statesIntoPbSlotsNeed
  statesIntoPbStackNeed)
open LibsignalBinary.Proofs.Spqr.PoolAlloc5a2 (states_into_pb_heapMax_ok)
open LibsignalBinary.Proofs.Spqr.Top (spqr_full_satisfies states_from_pb_heapMax_ok)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2OnExit cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (statesFromPbSpec statesIntoPbSpec)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded
  cliStartupPlacement_of_full nonProtocol_to_noMlKem noMlKem_to_runtime noMlKem_to_spqrExtRo
  noMlKem_to_spqrFull cli_memcpy_uninit_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrPool3 (cliGib2_heap_le_max_onExit
  cliSpqrKdfAuthExtDeps_of_nonProtocolNoMlKem cliSpqrPolyExtDeps_of_nonProtocolNoMlKem
  unpooledEncIntoPbPhys unpooledEncIntoPbSlots unpooledDecIntoPbPhys unpooledDecIntoPbSlots
  cli_poly_encoder_into_pb_gib2_of_nonProtocolNoMlKem
  cli_poly_decoder_into_pb_gib2_of_nonProtocolNoMlKem)

/-! ## 1. `BOkTight` Pure Cost Bounds -/

private theorem keep_pure {P : SepProp} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ ⌜φ⌝ ∗ P := by
  rw [← pers_and_eq_sepConj]; exact sepAnd_intro h Entails.rfl

private theorem needed_le_37 {len : Nat} (h : len ≤ 1152) (j : Nat) : needed len j ≤ 37 := by
  unfold needed; split <;> omega

private theorem flatMap_const_len {α β : Type} (f : α → List β) (k : Nat) (hf : ∀ x, (f x).length = k) :
    ∀ xs : List α, (xs.flatMap f).length = k * xs.length
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hf, flatMap_const_len f k hf xs, Nat.mul_succ]
    omega

private theorem decWFTight_vec_len_le74 {n : Nat} {dec : PolyDecoder}
    (hdec : DecWFTight n dec) (hn : n ≤ 576) : dec.pts.length = 16 ∧ ∀ b ∈ dec.pts, b.vec.length ≤ 74 := by
  obtain ⟨⟨hptsNeeded, hlen16, hsorted⟩, hcard_ge⟩ := hdec
  refine ⟨hlen16, fun b hb => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  let ks := dec.pts[j].vec.map fun pt => pt.x.value.toNat
  have hcard_eq : ks.toFinset.card = dec.pts[j].vec.length := by
    rw [List.toFinset_card_of_nodup ((hsorted j hj).imp fun hlt => Nat.ne_of_lt hlt), List.length_map]
  let nec := dec.necessaryPoints j
  have hnec_le : nec ≤ 37 := by dsimp only [nec, PolyDecoder.necessaryPoints]; rw [hptsNeeded]; split <;> omega
  have hsub : ks.toFinset ⊆ Finset.range nec ∪ ks.toFinset.filter (nec ≤ ·) := fun x hx =>
    if hlt : x < nec then Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
    else Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, Nat.le_of_not_lt hlt⟩)
  have hcard_u : ks.toFinset.card ≤ nec + (ks.toFinset.filter (nec ≤ ·)).card :=
    Nat.le_trans (Finset.card_le_card hsub) (by simpa using Finset.card_union_le (Finset.range nec) _)
  have hhi : (ks.toFinset.filter (nec ≤ ·)).card ≤ nec := hcard_ge j hj; omega

private theorem optMalloc_le_300 {r : Nat} (h : r ≤ 300) :
    (if r = 0 then 0 else mallocPhysCost r) ≤ 145472 ∧
    (if r = 0 then 0 else mallocSlotsCost r) ≤ 32 := by
  split
  · exact ⟨by decide, by decide⟩
  · refine ⟨?_, ?_⟩
    · unfold mallocPhysCost MMAP_THRESHOLD; split
      · rw [show Nat.min = min from rfl]; omega
      · omega
    · unfold mallocSlotsCost MMAP_THRESHOLD; split <;> omega

private theorem intoPbCost_le_300 : ∀ {rs : List Nat}, (∀ r ∈ rs, r ≤ 300) →
    intoPbPhysCost rs ≤ rs.length * 145472 ∧ intoPbSlotsCost rs ≤ rs.length * 32
  | [], _ => ⟨by simp [intoPbPhysCost], by simp [intoPbSlotsCost]⟩
  | x :: xs, hall => by
    dsimp only [intoPbPhysCost, intoPbSlotsCost, List.length_cons]
    have ⟨_, _⟩ := optMalloc_le_300 (hall x (.head _))
    have ⟨_, _⟩ := intoPbCost_le_300 (fun r hr => hall r (.tail _ hr)); exact ⟨by omega, by omega⟩

private theorem sum_optAlloc_le : ∀ {xss : List (List (BitVec 8))} {k : Nat},
    (∀ bs ∈ xss, k * bs.length ≤ 300) →
    (xss.map fun bs => optAllocPhys (k * bs.length)).sum ≤ xss.length * 145472 ∧
    (xss.map fun bs => optAllocSlots (k * bs.length)).sum ≤ xss.length * 32
  | [], _, _ => ⟨by simp, by simp⟩
  | bs :: rest, k, hall => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h0 := optMalloc_le_300 (hall bs (.head _))
    have hp : optAllocPhys (k * bs.length) ≤ 145472 := h0.1
    have hs : optAllocSlots (k * bs.length) ≤ 32 := h0.2
    have ⟨_, _⟩ := sum_optAlloc_le (k := k) (fun x hx => hall x (.tail _ hx)); exact ⟨by omega, by omega⟩

private theorem encWF_unpooledIntoPb_le {len : Nat} {enc : PolyEncoder}
    (henc : EncWF len enc) (hlen : len ≤ 1152) :
    unpooledEncIntoPbPhys enc ≤ 2626560 ∧ unpooledEncIntoPbSlots enc ≤ 576 := by
  have hm384 : mallocPhysCost 384 = 149504 := by decide
  have hs384 : mallocSlotsCost 384 = 32 := by decide
  obtain ⟨msg, hinv, rfl⟩ := henc
  have ⟨hl16, hall⟩ : (encIntoPbReqs enc).length = 16 ∧ ∀ r ∈ encIntoPbReqs enc, r ≤ 300 := by
    unfold encIntoPbReqs
    rcases hinv with hs | ⟨polys, hs, h16, hpolys⟩
    · rw [hs]; refine ⟨by simp [msgPoints], fun r hr => ?_⟩
      rcases List.mem_map.mp hr with ⟨pt, hpt, rfl⟩
      rcases List.mem_map.mp (by unfold msgPoints at hpt; exact hpt) with ⟨j, _, rfl⟩
      simp only [List.length_map, List.length_range]; have := needed_le_37 hlen j; omega
    · rw [hs]; refine ⟨by simp [h16], fun r hr => ?_⟩
      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      have := (hpolys j hj).1; have := needed_le_37 hlen j; omega
  have ⟨hp, hs⟩ := intoPbCost_le_300 hall; rw [hl16] at hp hs
  unfold unpooledEncIntoPbPhys unpooledEncIntoPbSlots; omega

private theorem decWFTight_unpooledIntoPb_le {n : Nat} {dec : PolyDecoder}
    (hdec : DecWFTight n dec) (hn : n ≤ 576) :
    unpooledDecIntoPbPhys dec ≤ 2477056 ∧ unpooledDecIntoPbSlots dec ≤ 544 := by
  have hm384 : mallocPhysCost 384 = 149504 := by decide
  have hs384 : mallocSlotsCost 384 = 32 := by decide
  obtain ⟨h16, hb74⟩ := decWFTight_vec_len_le74 hdec hn
  have ⟨hp, hs⟩ := intoPbCost_le_300 (rs := decIntoPbReqs dec.pts) fun r hr => by
    rcases List.mem_map.mp (by unfold decIntoPbReqs at hr; exact hr) with ⟨b, hb, rfl⟩
    have := hb74 b hb; omega
  rw [show (decIntoPbReqs dec.pts).length = 16 by unfold decIntoPbReqs; simp [h16]] at hp hs
  unfold unpooledDecIntoPbPhys unpooledDecIntoPbSlots; omega

private theorem encWF_fromPb_cost_le {len : Nat} {enc : PolyEncoder}
    (henc : EncWF len enc) (hlen : len ≤ 1152) :
    encFromPbPhysCost (pbToProtoPolyEncoder (spqrPolyApi.encoder_into_pb enc)) ≤ 4426240 ∧
      encFromPbSlotsCost (pbToProtoPolyEncoder (spqrPolyApi.encoder_into_pb enc)) ≤ 1024 := by
  have hm2 : mallocPhysCost 2 = 131168 := by decide
  have hs2 : mallocSlotsCost 2 = 32 := by decide
  obtain ⟨msg, hinv, rfl⟩ := henc
  dsimp only [spqrPolyApi, pbToProtoPolyEncoder, protoPolyEncoderToPb, PolyEncoder.intoPb,
    encFromPbPhysCost, encFromPbSlotsCost]
  rcases hinv with hs | ⟨polys, hs, h16, hpolys⟩
  · simp only [hs, List.map_nil, List.sum_nil, Nat.add_zero]
    let ptSer : CryptoVerification.LibsignalSpqrV1.Point → List (BitVec 8) :=
      fun pt => pt.value.flatMap fun x => u16ToBeBytes x.value
    have ⟨hp, hs_c⟩ := sum_optAlloc_le (k := 2) (xss := List.map ptSer (msgPoints msg)) fun c hc => by
      rcases List.mem_map.mp hc with ⟨pt, hpt, rfl⟩
      dsimp only [ptSer]; rw [flatMap_const_len _ 2 (fun _ => rfl)]
      rcases List.mem_map.mp (by unfold msgPoints at hpt; exact hpt) with ⟨j, _, rfl⟩
      simp only [List.length_map, List.length_range]; have := needed_le_37 hlen j; omega
    rw [show (List.map ptSer (msgPoints msg)).length = 16 by simp [msgPoints]] at hp hs_c
    dsimp only [ptSer] at hp hs_c; exact ⟨by omega, by omega⟩
  · simp only [hs, List.map_nil, List.sum_nil]
    have ⟨hp, hs_c⟩ := sum_optAlloc_le (k := 1)
      (xss := polys.map CryptoVerification.LibsignalSpqrV1.Poly.serialize) fun c hc => by
        rcases List.mem_map.mp hc with ⟨p, hp_m, rfl⟩
        unfold CryptoVerification.LibsignalSpqrV1.Poly.serialize
        rw [flatMap_const_len _ 2 (fun _ => rfl)]
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp_m
        have := (hpolys j hj).1; have := needed_le_37 hlen j; omega
    simp only [Nat.one_mul, List.length_map, h16] at hp hs_c; exact ⟨by omega, by omega⟩

private theorem decWFTight_fromPb_cost_le {n : Nat} {dec : PolyDecoder}
    (hdec : DecWFTight n dec) (hn : n ≤ 576) :
    decFromPbPhysCost (pbToProtoPolyDecoder (spqrPolyApi.decoder_into_pb dec)) ≤ 2327552 ∧
      decFromPbSlotsCost (pbToProtoPolyDecoder (spqrPolyApi.decoder_into_pb dec)) ≤ 512 := by
  obtain ⟨h16, hb74⟩ := decWFTight_vec_len_le74 hdec hn
  dsimp only [spqrPolyApi, pbToProtoPolyDecoder, protoPolyDecoderToPb, PolyDecoder.intoPb,
    decFromPbPhysCost, decFromPbSlotsCost]
  have ⟨hp, hs⟩ := sum_optAlloc_le (k := 1)
    (xss := dec.pts.map fun b => b.vec.flatMap Pt.serialize) fun c hc => by
      rcases List.mem_map.mp hc with ⟨b, hb, rfl⟩
      rw [flatMap_const_len _ 4 (fun _ => rfl)]; have := hb74 b hb; omega
  simp only [Nat.one_mul, List.length_map, h16] at hp hs; exact ⟨by omega, by omega⟩

private theorem inlineAuth_cost_le {F : ShaCompress} {a : Authenticator} (ha : AuthOk a) :
    inlineAuthPhysCost ((spqrAuthApi F).into_pb a) ≤ 265216 ∧
      inlineAuthSlotsCost ((spqrAuthApi F).into_pb a) ≤ 64 := by
  rcases ha with ⟨hrk, hmk⟩
  dsimp only [spqrAuthApi, Authenticator.intoPb, inlineAuthPhysCost, inlineAuthSlotsCost,
    LibsignalBinary.Proofs.Spqr.StatesFromPbBase.optAllocPhysCost,
    LibsignalBinary.Proofs.Spqr.StatesFromPbBase.optAllocSlotsCost]
  rw [hrk, hmk]
  have hp32 : mallocPhysCost 32 = 132608 := by decide
  have hs32 : mallocSlotsCost 32 = 32 := by decide
  simp [hp32, hs32]

set_option hygiene false in
local macro "ipb_close" : tactic => `(tactic| (
  dsimp only [statesIntoPbPhysNeed, statesIntoPbSlotsNeed, spqrPolyApi]
  try rw [hb.2.1.2.2, hp_ct1, hs_ct1]
  try rw [hb.2.1.2.1, hp_ct1, hs_ct1]
  exact ⟨by omega, by omega⟩))

set_option hygiene false in
local macro "fpb_close" : tactic => `(tactic| (
  dsimp only [States.into_pb, statesFromPbPhysNeed, statesFromPbSlotsNeed,
    optInlineAuthPhys, optInlineAuthSlots, optCallAuthPhys, optCallAuthSlots,
    optEncPhys, optEncSlots, optDecPhys, optDecSlots, cliSpqrStatesFromPbDeps,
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
  exact ⟨by omega, by omega⟩))

/-! ## 2. `.gib2` `States::{into_pb, from_pb}` Contracts -/

section WithCliEnvNoMlKem
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (i : Inputs) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx)

include hrt hstat hm in
/-- `onExit`-polymorphic `.gib2` contract matching `CliSpqrSendExtDeps.states_into_pb_ok`. -/
theorem cli_spqr_states_into_pb_of_nonProtocolNoMlKem
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi realCrypto.F))
    (pa sa : Nat) (hbok : BOkTight st) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrStatesIntoPbSym) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st pa sa
        cliSpqrSendBudgets.statesIntoPbPhys cliSpqrSendBudgets.statesIntoPbSlots
        cliSpqrSendBudgets.statesIntoPbStack) := by
  intro m
  have hrt_ctx := noMlKem_to_runtime hstat
  have hms : m.mallocStackNeed = 4880 := rfl; have hfs : m.freeStackNeed = 1680 := rfl
  have ⟨hcP, hcS⟩ : statesIntoPbPhysNeed unpooledEncIntoPbPhys unpooledDecIntoPbPhys st ≤
        cliSpqrSendBudgets.statesIntoPbPhys ∧
      statesIntoPbSlotsNeed unpooledEncIntoPbSlots unpooledDecIntoPbSlots st ≤
        cliSpqrSendBudgets.statesIntoPbSlots := by
    dsimp only [cliSpqrSendBudgets]
    have hp_ct1 : LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.optAllocPhysCost CIPHERTEXT1_SIZE = 177152 := by decide
    have hs_ct1 : LibsignalBinary.Proofs.Spqr.StatesIntoPbBase.optAllocSlotsCost CIPHERTEXT1_SIZE = 32 := by decide
    rcases hbok with ⟨hb, hdt⟩
    cases st with
    | keysUnsampled _ => simp [statesIntoPbPhysNeed, statesIntoPbSlotsNeed]
    | keysSampled _ | ct1Received _ | ekReceivedCt1Sampled _ => have ⟨_, _⟩ := encWF_unpooledIntoPb_le hb.2.2 (by decide); ipb_close
    | headerSent _ | ct1Sampled _ =>
      have ⟨_, _⟩ := encWF_unpooledIntoPb_le hb.2.2.1 (by decide)
      have ⟨_, _⟩ := decWFTight_unpooledIntoPb_le hdt (by decide); ipb_close
    | ekSentCt1Received _ | noHeaderReceived _ | headerReceived _ | ct1Acknowledged _ =>
      have ⟨_, _⟩ := decWFTight_unpooledIntoPb_le hdt (by decide); ipb_close
    | ct2Sampled _ => have ⟨_, _⟩ := encWF_unpooledIntoPb_le hb.2 (by decide); ipb_close
  exact AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.StatesDefs.statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st pa sa
      (statesIntoPbPhysNeed unpooledEncIntoPbPhys unpooledDecIntoPbPhys st)
      (statesIntoPbSlotsNeed unpooledEncIntoPbSlots unpooledDecIntoPbSlots st)
      (statesIntoPbStackNeed (224 + max 4880 (32 + 1680)) (160 + max 4880 (32 + 1680)) 4880 1680))
    (by dsimp only [LibsignalBinary.Proofs.Spqr.StatesDefs.statesIntoPbSpec, statesIntoPbSpec,
          statesIntoPbStackNeed, cliSpqrSendBudgets]; decide)
    (fun _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.StatesDefs.statesIntoPbSpec, statesIntoPbSpec]
      rw [statesOwn_eq]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, by omega, by omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.StatesDefs.statesIntoPbSpec, statesIntoPbSpec]
      rw [v1StatePBOwn_eq]; refine sepExists_mono fun _ => sepExists_mono fun _ => ?_
      exact pure_sepConj_elim_left fun ⟨h1, h2⟩ => pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
    (states_into_pb_heapMax_ok (F := realCrypto.F) m hfull.spqrFull (noMlKem_to_spqrFull hstat)
      unpooledEncIntoPbPhys unpooledEncIntoPbSlots unpooledDecIntoPbPhys unpooledDecIntoPbSlots
      (224 + max 4880 (32 + 1680)) (160 + max 4880 (32 + 1680)) 4880 1680
      (cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat .full) (hrt.rust_no_alloc_shim_ok hrt_ctx)
      (fun a s => hms ▸ hrt.rust_alloc_ok m a s hrt_ctx hm)
      (fun p r a s => hfs ▸ hrt.rust_dealloc_block_ok m p r a s hrt_ctx hm)
      (fun oP sP enc a s _ _ _ _ =>
        cli_poly_encoder_into_pb_gib2_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm oP sP enc a s)
      (fun oP sP dec a s _ _ _ _ =>
        cli_poly_decoder_into_pb_gib2_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm oP sP dec a s)
      (cliGib2_heap_le_max_onExit hfull i sp0 γ) selfPtr sretPtr st pa sa)

include hrt hstat hm in
private theorem cli_poly_enc_from_pb_gib2_ok (outPtr pbPtr : BitVec 64)
    (epb : ProtoPolynomialEncoder) (res : Except PolynomialError PolyEncoder) (pa sa : Nat) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.atomAddr polyEncoderFromPbAtom.id) ctx
      (polyEncoderFromPbCallSpec m.Heap m.Block outPtr pbPtr epb res pa sa
        (encFromPbPhysCost epb) (encFromPbSlotsCost epb) (polyEncoderFromPbStackNeed 4880 1680)) := by
  intro m rb cap hsp hneed
  have hms : m.mallocStackNeed = 4880 := rfl; have hfs : m.freeStackNeed = 1680 := rfl
  refine Reaches.mono_pre (keep_pure (Entails.trans (by dsimp only [polyEncoderFromPbCallSpec]; sep_cancel)
    (cliGib2_heap_le_max_onExit (phdrAddr := phdrAddr) (phnum := phnum) hfull i sp0 γ pa sa)))
    (Reaches.pure_left fun hpa => ?_)
  exact (AbiCallOk.conseq
    (spec := polyEncoderFromPbTag64Spec m.Heap m.Block outPtr pbPtr epb res pa sa m.mallocStackNeed m.freeStackNeed)
    (by dsimp only [polyEncoderFromPbTag64Spec, polyEncoderFromPbCallSpec]; rw [hms, hfs])
    (fun _ => by
      dsimp only [polyEncoderFromPbCallSpec, polyEncoderFromPbTag64Spec]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, Or.inr hpa, h6, h7⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [polyEncoderFromPbTag64Spec, polyEncoderFromPbCallSpec]
      refine Entails.trans ?_ (sepExists_intro _ (pa - encFromPbPhysCost epb))
      refine Entails.trans ?_ (sepExists_intro _ (sa - encFromPbSlotsCost epb))
      refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
      have hout_eq : PolyEncoderResTag64Own m.Block outPtr res = PolyEncoderFromPbOutOwn m.Block outPtr res := by
        cases res with | ok _ => rfl | error e => cases e <;> rfl
      rw [hout_eq]; exact Entails.rfl)
    ((spqr_full_satisfies hfull.spqrFull).poly_encoder_from_pb_tag64_ok m outPtr pbPtr epb res pa sa
      m.mallocStackNeed m.freeStackNeed m.reallocStackNeed
      (noMlKem_to_spqrFull hstat) (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm)))
    rb cap hsp hneed

include hrt hstat hm in
private theorem cli_poly_dec_from_pb_gib2_ok (outPtr pbPtr : BitVec 64)
    (dpb : ProtoPolynomialDecoder) (res : Except PolynomialError PolyDecoder) (pa sa : Nat) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx
      (polyDecoderFromPbCallSpec m.Heap m.Block outPtr pbPtr dpb res pa sa
        (decFromPbPhysCost dpb) (decFromPbSlotsCost dpb) (polyDecoderFromPbStackNeed 4880 1680)) := by
  intro m rb cap hsp hneed
  have hms : m.mallocStackNeed = 4880 := rfl; have hfs : m.freeStackNeed = 1680 := rfl
  refine Reaches.mono_pre (keep_pure (Entails.trans (by dsimp only [polyDecoderFromPbCallSpec]; sep_cancel)
    (cliGib2_heap_le_max_onExit (phdrAddr := phdrAddr) (phnum := phnum) hfull i sp0 γ pa sa)))
    (Reaches.pure_left fun hpa => ?_)
  exact (AbiCallOk.conseq
    (spec := polyDecoderFromPbSpec m.Heap m.Block outPtr pbPtr dpb res pa sa m.mallocStackNeed m.freeStackNeed)
    (by dsimp only [polyDecoderFromPbSpec, polyDecoderFromPbCallSpec]; rw [hms, hfs])
    (fun _ => by
      dsimp only [polyDecoderFromPbCallSpec, polyDecoderFromPbSpec]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, Or.inr hpa, h6, h7⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [polyDecoderFromPbSpec, polyDecoderFromPbCallSpec]
      refine Entails.trans ?_ (sepExists_intro _ (pa - decFromPbPhysCost dpb))
      refine Entails.trans ?_ (sepExists_intro _ (sa - decFromPbSlotsCost dpb))
      refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ (AtomSep.sepConj_mono_left _ ?_)
      cases res with
      | ok _ =>
        dsimp only [LibsignalBinary.Proofs.Spqr.PolyBase.PolyDecoderResOwn, PolyDecoderFromPbOutOwn]
        exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun _ => Entails.rfl)
      | error e => cases e <;> exact Entails.rfl)
    ((spqr_full_satisfies hfull.spqrFull).poly_decoder_from_pb_ok m outPtr pbPtr dpb res pa sa
      m.mallocStackNeed m.freeStackNeed m.reallocStackNeed
      (noMlKem_to_spqrFull hstat) (cliSpqrPolyExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm)))
    rb cap hsp hneed

include hrt hstat hm in
private def cliSpqrStatesFromPbDeps :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    SpqrStatesFromPbDeps realCrypto.F onExit pl ctx m :=
  let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
  let hrt_ctx := noMlKem_to_runtime hstat
  let hms : m.mallocStackNeed = 4880 := rfl; let hfs : m.freeStackNeed = 1680 := rfl
  let hspqr := noMlKem_to_spqrFull hstat
  let kdfCtx := spqrLoaded_to_kdfAuthCodeCtx hspqr (noMlKem_to_spqrExtRo hstat)
  let kdfDeps : LibsignalBinary.Proofs.Spqr.KdfAuthDefs.SpqrKdfAuthExtDeps
      realCrypto.F onExit pl ctx m 4880 4928 1680 208 :=
    hms ▸ hfs ▸ cliSpqrKdfAuthExtDeps_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
  let dropCtx := spqrLoaded_to_protoDropCodeCtx hspqr
  let hde := fun p r pa sa => hfs ▸ hrt.rust_dealloc_block_ok m p r pa sa hrt_ctx hm
  { allocSN := 4880, deallocSN := 1680
    authPhysNeed := inlineAuthPhysCost, authSlotsNeed := inlineAuthSlotsCost
    authStackNeed := 64 + 4880, auth_phys_ge := fun _ => Nat.le_refl _
    encPhysNeed := encFromPbPhysCost, encSlotsNeed := encFromPbSlotsCost
    encStackNeed := polyEncoderFromPbStackNeed 4880 1680
    decPhysNeed := decFromPbPhysCost, decSlotsNeed := decFromPbSlotsCost
    decStackNeed := polyDecoderFromPbStackNeed 4880 1680
    dropPoly16SN := 32 + 1680, dropPolyEncSN := 32 + 1680, dropProtoEncSN := 48 + 1680
    dropCt1SentSN := 32 + 1680, dropEkSentSN := 32 + 1680, dropPbCt1EkSN := 32 + 1680
    shim_ok := hrt.rust_no_alloc_shim_ok hrt_ctx
    alloc_ok := fun pa sa => hms ▸ hrt.rust_alloc_ok m pa sa hrt_ctx hm
    dealloc_ok := hde, memcpy_ok := cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat
    auth_from_pb_ok := fun oP pP dq a pa sa hrk hmk =>
      auth_from_pb_call_ok hfull.spqrFull.kdfAuth kdfCtx kdfDeps
        oP pP dq a pa sa hrk hmk (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    poly_enc_from_pb_ok := cli_poly_enc_from_pb_gib2_ok hfull hrt i sp0 γ hstat hm
    poly_dec_from_pb_ok := cli_poly_dec_from_pb_gib2_ok hfull hrt i sp0 γ hstat hm
    drop_poly16_polys_ok := fun p ps pa sa h => drop_glue_poly16_ok m p ps pa sa 1680 h hfull.spqrFull.protoDrop dropCtx hde
    drop_poly_enc_ok := fun p e pa sa => drop_glue_poly_encoder_ok m p e pa sa 1680 hfull.spqrFull.protoDrop dropCtx hde
    drop_proto_poly_enc_ok := fun p e pa sa => drop_glue_proto_poly_encoder_ok m p e pa sa 1680 hfull.spqrFull.protoDrop dropCtx hde
    drop_ct1_sent_ok := fun p u pa sa => drop_glue_unchunked_ct1_sent_ok m p u pa sa 1680 hfull.spqrFull.protoDrop dropCtx hde
    drop_ek_sent_ok := fun p u pa sa => drop_glue_unchunked_ek_sent_ok m p u pa sa 1680 hfull.spqrFull.protoDrop dropCtx hde
    drop_pb_ct1_ek_ok := fun p u pa sa => drop_glue_pb_unchunked_ct1_sent_ek_received_ok m p u pa sa 1680 hfull.spqrFull.protoDrop dropCtx hde }

include hrt hstat hm in
/-- `onExit`-polymorphic `.gib2` contract matching `CliSpqrSendExtDeps.states_from_pb_ok`. -/
theorem cli_spqr_states_from_pb_of_nonProtocolNoMlKem
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa sa : Nat)
    (hpb : ∃ st0, BOkTight (F := realCrypto.F) st0 ∧ pb = st0.into_pb) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec realCrypto.F m.Heap m.Block pbPtr sretPtr pb pa sa
        cliSpqrSendBudgets.statesFromPbPhys cliSpqrSendBudgets.statesFromPbSlots
        cliSpqrSendBudgets.statesFromPbStack) := by
  intro m
  obtain ⟨st0, hbok, rfl⟩ := hpb
  let deps := cliSpqrStatesFromPbDeps hfull hrt i sp0 γ hstat hm
  have ⟨hcP, hcS⟩ : statesFromPbPhysNeed deps st0.into_pb ≤ cliSpqrSendBudgets.statesFromPbPhys ∧
      statesFromPbSlotsNeed deps st0.into_pb ≤ cliSpqrSendBudgets.statesFromPbSlots := by
    dsimp only [deps, cliSpqrSendBudgets]
    rcases hbok with ⟨hb, hdt⟩
    cases st0 with
    | keysUnsampled _ => have ⟨_, _⟩ := inlineAuth_cost_le (F := realCrypto.F) hb; fpb_close
    | keysSampled _ | ct1Received _ | ekReceivedCt1Sampled _ =>
      have ⟨_, _⟩ := inlineAuth_cost_le (F := realCrypto.F) hb.1
      have ⟨_, _⟩ := encWF_fromPb_cost_le hb.2.2 (by decide); fpb_close
    | headerSent _ | ct1Sampled _ =>
      have ⟨_, _⟩ := inlineAuth_cost_le (F := realCrypto.F) hb.1
      have ⟨_, _⟩ := encWF_fromPb_cost_le hb.2.2.1 (by decide)
      have ⟨_, _⟩ := decWFTight_fromPb_cost_le hdt (by decide); fpb_close
    | ekSentCt1Received _ | noHeaderReceived _ | headerReceived _ | ct1Acknowledged _ =>
      have ⟨_, _⟩ := inlineAuth_cost_le (F := realCrypto.F) hb.1
      have ⟨_, _⟩ := decWFTight_fromPb_cost_le hdt (by decide); fpb_close
    | ct2Sampled _ =>
      have ⟨_, _⟩ := inlineAuth_cost_le (F := realCrypto.F) hb.1
      have ⟨_, _⟩ := encWF_fromPb_cost_le hb.2 (by decide); fpb_close
  exact AbiCallOk.conseq
    (spec := LibsignalBinary.Proofs.Spqr.StatesDefs.statesFromPbSpec realCrypto.F m.Heap m.Block
      pbPtr sretPtr st0.into_pb pa sa (statesFromPbPhysNeed deps st0.into_pb)
      (statesFromPbSlotsNeed deps st0.into_pb) (statesFromPbStackNeed deps))
    (by dsimp only [LibsignalBinary.Proofs.Spqr.StatesDefs.statesFromPbSpec, statesFromPbSpec,
          deps, cliSpqrStatesFromPbDeps, statesFromPbStackNeed, statesSubStackNeed,
          polyEncoderFromPbStackNeed, polyDecoderFromPbStackNeed, cliSpqrSendBudgets]; decide)
    (fun _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.StatesDefs.statesFromPbSpec, statesFromPbSpec]
      rw [v1StatePBOwn_eq]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, by omega, by omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [LibsignalBinary.Proofs.Spqr.StatesDefs.statesFromPbSpec, statesFromPbSpec]
      rw [statesResultOwn_eq]; refine sepExists_mono fun _ => sepExists_mono fun _ => ?_
      exact pure_sepConj_elim_left fun ⟨h1, h2⟩ => pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
    (states_from_pb_heapMax_ok hfull.spqrFull deps (noMlKem_to_spqrFull hstat)
      (cliGib2_heap_le_max_onExit hfull i sp0 γ) pbPtr sretPtr st0.into_pb pa sa)

end WithCliEnvNoMlKem

section WithCliEnv
variable {pl : LinkPlacement}
  {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
  (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
  (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
  {ctx : SepProp} [SepPersistent ctx]
  (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
  (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)

include hrt hstat hm in
/-- `.gib2` contract matching `CliSpqrSendExtDeps.states_into_pb_ok`. -/
theorem cli_spqr_states_into_pb_ok
    (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi realCrypto.F))
    (pa sa : Nat) (hbok : BOkTight st) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrStatesIntoPbSym) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st pa sa
        cliSpqrSendBudgets.statesIntoPbPhys cliSpqrSendBudgets.statesIntoPbSlots
        cliSpqrSendBudgets.statesIntoPbStack) :=
  cli_spqr_states_into_pb_of_nonProtocolNoMlKem hfull hrt i sp0 γ
    (nonProtocol_to_noMlKem hstat) hm selfPtr sretPtr st pa sa hbok

include hrt hstat hm in
/-- `.gib2` contract matching `CliSpqrSendExtDeps.states_from_pb_ok`. -/
theorem cli_spqr_states_from_pb_ok
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa sa : Nat)
    (hpb : ∃ st0, BOkTight (F := realCrypto.F) st0 ∧ pb = st0.into_pb) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec realCrypto.F m.Heap m.Block pbPtr sretPtr pb pa sa
        cliSpqrSendBudgets.statesFromPbPhys cliSpqrSendBudgets.statesFromPbSlots
        cliSpqrSendBudgets.statesFromPbStack) :=
  cli_spqr_states_from_pb_of_nonProtocolNoMlKem hfull hrt i sp0 γ
    (nonProtocol_to_noMlKem hstat) hm pbPtr sretPtr pb pa sa hpb

end WithCliEnv

end LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1e
