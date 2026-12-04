/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1ABase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1A1

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` V1 Arms A (`ProtoEncodeStateV1A`)

CPS jump-table arm proofs for `ekSentCt1Received` (`+0x7b8`) and `ct1Acknowledged` (`+0x81c`),
plus top-level exports for `keysUnsampled` (`+0x768`), `ct1Sampled` (`+0xa3c`), and
`ct1Received` (`+0x9d8`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1A

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs Reaches StackBelow regsOwn)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeMessage encodeOptMessage)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptPolyDecoderPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedEkSentCt1ReceivedPBOwn ChunkedCt1AcknowledgedPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (pqRatchetEncodeToVecAtom veneer_none_of_all
  SpqrByteVecCapOwn encodeMessage_length)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (bv64_cap_ne_len)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (VecCapFacts)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (ubfm_lsr6 hw_clz_lsr6_eq_varintLen msg_wrap_eq
  ofNat_add_comm_eq enc_len_poly_decoder_ok enc_len_uc_ek_sent_ct1_recv_ok enc_len_uc_ct1_sent_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (prost_msg_encode_poly_decoder_ok
  prost_msg_encode_uc_ek_sent_ct1_recv_ok prost_msg_encode_uc_ct1_sent_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (StateEncEnv V1Word0Spec SavedRegs144
  encodeKey_5_lenDelim encodeKey_10_lenDelim)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1ABase (reaches_to_frame simd144_call saved144_mk
  pack_pure_3rd encodeOptMessage_none encodeOptMessage_some self_80_8 msg_wrap_hi_false
  adds_opt_hs_false stateVecCap_open_byte stateVecCap_close_byte reaches_open_v1_tagged
  msg_wrap_split reaches_peek_optPolyDecoder reaches_peek_optUcEkCt1 reaches_peek_optUcCt1
  v1_tail_poly_dec_tag2_1168_ok)

/-! ## 1. Re-exported Arms (`+0x768`, `+0xa3c`, `+0x9d8`) -/

/-- Jump-table arm `+0x768`: `V1State.InnerState.keysUnsampled`. -/
theorem v1_arm_keys_unsampled_768_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.KeysUnsampled) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.keysUnsampled c)⟩).length ≤ cap) (hcap62 : cap < 2 ^ 62)
    (hw0 : V1Word0Spec ⟨some (.keysUnsampled c)⟩ v1Word0) (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (hx21 : r0.x21 = selfPtr + 0x80#64) (hx27 : r0.x27 = outVecPtr) (hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ V1State.encodeRaw ⟨some (.keysUnsampled c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.keysUnsampled c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x768#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.keysUnsampled c)⟩ ∗ Frame) post :=
  ProtoEncodeStateV1ABase.v1_arm_keys_unsampled_768_ok env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack
    curBs rb r0 Frame hsp0_al hsp0_bnd hself_al hself_bnd hextra hvf hfit hcap62 hw0 hs0 hx20 hx21 hx27 hx28 hk

/-- Jump-table arm `+0xa3c`: `V1State.InnerState.ct1Sampled`. -/
theorem v1_arm_ct1_sampled_a3c_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.Ct1Sampled) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.ct1Sampled c)⟩).length ≤ cap) (hcap62 : cap < 2 ^ 62)
    (hw0 : V1Word0Spec ⟨some (.ct1Sampled c)⟩ v1Word0) (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (hx21 : r0.x21 = selfPtr + 0x80#64) (hx27 : r0.x27 = outVecPtr) (hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ V1State.encodeRaw ⟨some (.ct1Sampled c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct1Sampled c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xa3c#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct1Sampled c)⟩ ∗ Frame) post :=
  ProtoEncodeStateV1A1.v1_arm_ct1_sampled_a3c_ok env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack
    curBs rb r0 Frame hsp0_al hsp0_bnd hself_al hself_bnd hextra hvf hfit hcap62 hw0 hs0 hx20 hx21 hx27 hx28 hk

/-- Jump-table arm `+0x9d8`: `V1State.InnerState.ct1Received`. -/
theorem v1_arm_ct1_received_9d8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.Ct1Received) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.ct1Received c)⟩).length ≤ cap) (hcap62 : cap < 2 ^ 62)
    (hw0 : V1Word0Spec ⟨some (.ct1Received c)⟩ v1Word0) (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (hx21 : r0.x21 = selfPtr + 0x80#64) (hx27 : r0.x27 = outVecPtr) (hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ V1State.encodeRaw ⟨some (.ct1Received c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct1Received c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x9d8#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct1Received c)⟩ ∗ Frame) post :=
  ProtoEncodeStateV1A1.v1_arm_ct1_received_9d8_ok env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack
    curBs rb r0 Frame hsp0_al hsp0_bnd hself_al hself_bnd hextra hvf hfit hcap62 hw0 hs0 hx20 hx21 hx27 hx28 hk

/-! ## 2. Arm `+0x7b8`: `V1State.InnerState.ekSentCt1Received` (`v1_arm_ek_sent_ct1_recv_7b8_ok`) -/

section EkSentCt1RecvStages
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (env : StateEncEnv onExit pl ctx) (block : BitVec 64 → Nat → SepProp)
  (selfPtr : BitVec 64) {outVecPtr bufPtr : BitVec 64} (dq : Dfrac) {cap extraStack : Nat}
  {rb : MachineRegs} {post : BitVec 64 → SepProp}
include env

private theorem ek_ct1_recv_at_1120 {w22 : BitVec 64} (c : V1State.Chunked.EkSentCt1Received)
    (curBs outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x88#64).toNat + 0x90 ≤ 2 ^ 64) (hw22 : (w22 + 1#64 == 0#64) = c.receivingCt2.isNone)
    (hfit : curBs.length + (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingCt2).length ≤ cap)
    (hout : curBs ++ encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingCt2 = outBs)
    (hs : SavedRegs144 rb r) (hx21 : r.x21 = selfPtr + 0xf0#64) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1120#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 0xf0#64) dq c.receivingCt2 ∗ TailRest) post := by
  rcases c with ⟨uc, receivingCt2⟩
  have hcode := env.code_self; have hv1450 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1450)
  have haf0 : (selfPtr + 0x88#64) + 0x68#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x21 := selfPtr + 0xf0#64, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx21 hx22 hx27; subst hsp_r hx21 hx22 hx27; rfl]
  sym_steps; dsimp only at hw22 hfit hout; cases receivingCt2 with
  | none =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    rw [encodeOptMessage_none, List.append_nil] at hout; subst hout
    apply reaches_to_frame; refine ⟨_, hk _ (saved144_mk hs.2) rfl, ?_⟩
    dsimp only [ChunkedEkSentCt1ReceivedPBOwn]; rw [haf0]; exact pack_pure_3rd hcp (by sep_perm)
  | some pd =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    rw [encodeOptMessage_some] at hfit hout; subst hout; dsimp only [OptPolyDecoderPBOwn]; sym_steps
    sym_call (prost_msg_encode_poly_decoder_ok block 3#32 (selfPtr + 0xf0#64)
      (rb.sp - 144#64 + 0x18#64) bufPtr dq pd cap curBs env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
    sym_steps to 0x710; apply reaches_to_frame
    refine ⟨_, hk _ (saved144_mk (simd144_call hs.2 hcs)) rfl, ?_⟩
    dsimp only [ChunkedEkSentCt1ReceivedPBOwn, OptPolyDecoderPBOwn]; rw [haf0]
    exact pack_pure_3rd hcp (by sep_perm)

private theorem ek_ct1_recv_at_110c {w19 w22 : BitVec 64} (c : V1State.Chunked.EkSentCt1Received)
    (bs2 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x88#64).toNat + 0x90 ≤ 2 ^ 64)
    (hw19 : (w19 + 1#64 == 0#64) = c.uc.isNone) (hw22 : (w22 + 1#64 == 0#64) = c.receivingCt2.isNone)
    (hfit_inner : bs2.length + (V1State.Chunked.EkSentCt1Received.encodeRaw c).length ≤ cap)
    (hout2 : bs2 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingCt2 = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = selfPtr + 0xf0#64) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x110c#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
        OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 0xf0#64) dq c.receivingCt2 ∗ TailRest) post := by
  rcases c with ⟨uc, receivingCt2⟩
  have hcode := env.code_self; have hv111c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x111c)
  have hraw_len : (V1State.Chunked.EkSentCt1Received.encodeRaw ⟨uc, receivingCt2⟩).length =
      (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt2).length := List.length_append
  have hfit2 : bs2.length + (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt2).length ≤ cap := by omega
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xf0#64, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx22 hx27; subst hsp_r hx19 hx20 hx21 hx22 hx27; rfl]
  sym_steps; dsimp only at hw19 hw22 hout2; cases uc with
  | none =>
    dsimp only [Option.isNone] at hw19; sym_branch hbr_uc
    rw [encodeOptMessage_none, List.append_nil] at hout2; rw [encodeOptMessage_none, List.length_nil] at hfit2
    exact reaches_to_frame ⟨_, ek_ct1_recv_at_1120 env block selfPtr dq ⟨none, receivingCt2⟩ bs2 outBs _ TailRest
      hsp0_al hextra hcp hw22 (by dsimp only; omega) hout2 (saved144_mk hs.2) rfl rfl rfl hk, by sep_perm⟩
  | some u =>
    dsimp only [Option.isNone] at hw19; sym_branch hbr_uc
    rw [encodeOptMessage_some] at hfit2 hout2; dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]; sym_steps
    sym_call (prost_msg_encode_uc_ek_sent_ct1_recv_ok block (selfPtr + 0x88#64)
      (rb.sp - 144#64 + 0x18#64) bufPtr dq u cap bs2 env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
    refine reaches_to_frame ⟨_, ek_ct1_recv_at_1120 env block selfPtr dq ⟨some u, receivingCt2⟩
      (bs2 ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) outBs _ TailRest
      hsp0_al hextra hcp hw22 (by dsimp only; rw [List.length_append]; omega) hout2
      (saved144_mk (simd144_call hs.2 hcs)) rfl rfl rfl hk, by dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]; sep_perm⟩

private theorem ek_ct1_recv_at_10fc {w19 w22 : BitVec 64} (c : V1State.Chunked.EkSentCt1Received)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x90 ≤ 2 ^ 64)
    (hw19 : (w19 + 1#64 == 0#64) = c.uc.isNone) (hw22 : (w22 + 1#64 == 0#64) = c.receivingCt2.isNone)
    (hfit_var : bs1.length + (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw c).length)).length ≤ cap)
    (hfit_inner : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw c).length)).length +
      (V1State.Chunked.EkSentCt1Received.encodeRaw c).length ≤ cap)
    (hout : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw c).length)) ++
      V1State.Chunked.EkSentCt1Received.encodeRaw c = outBs)
    (hs : SavedRegs144 rb r)
    (hx8 : r.x8 = BitVec.ofNat 64 (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingCt2).length)
    (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx21 : r.x21 = selfPtr + 0xf0#64) (hx22 : r.x22 = w22)
    (hx23 : r.x23 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc).length)
    (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x10fc#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 0xf0#64) dq c.receivingCt2 ∗ TailRest) post := by
  have hcode := env.code_self; have hv1108 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1108)
  have hraw_def : V1State.Chunked.EkSentCt1Received.encodeRaw c =
      encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingCt2 := rfl
  have hraw_len : (V1State.Chunked.EkSentCt1Received.encodeRaw c).length =
      (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingCt2).length := by rw [hraw_def, List.length_append]
  have hsp_r := hs.1
  have hr_eq : r = { r with
      sp := rb.sp - 144#64, x8 := BitVec.ofNat 64 (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingCt2).length,
      x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xf0#64, x22 := w22,
      x23 := BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc).length, x27 := outVecPtr } := by
    cases r; dsimp at hsp_r hx8 hx19 hx20 hx21 hx22 hx23 hx27; subst hsp_r hx8 hx19 hx20 hx21 hx22 hx23 hx27; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  sym_steps; sym_branch hhs
  · exact False.elim (adds_opt_hs_false (by omega) hhs)
  · sym_steps; conv => arg 3; arg 2; arg 1; rw [ofNat_add_comm_eq, ← hraw_len]
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw c).length)
      (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1)
    have hout2 : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw c).length)) ++
        encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc ++
        encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingCt2 = outBs := by rw [List.append_assoc, ← hraw_def]; exact hout
    exact reaches_to_frame ⟨_, ek_ct1_recv_at_110c env block selfPtr dq c _ outBs _ TailRest
      hsp0_al hextra hcp hw19 hw22 hfit_inner hout2 (saved144_mk (simd144_call hs.2 hcs)) rfl rfl rfl rfl rfl hk, by sep_perm⟩

set_option maxHeartbeats 350000 in
private theorem ek_ct1_recv_at_dfc {w19 : BitVec 64} (c : V1State.Chunked.EkSentCt1Received)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x90 ≤ 2 ^ 64) (hw19 : (w19 + 1#64 == 0#64) = c.uc.isNone)
    (hfit_var : bs1.length + (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw c).length)).length ≤ cap)
    (hfit_inner : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw c).length)).length +
      (V1State.Chunked.EkSentCt1Received.encodeRaw c).length ≤ cap)
    (hout : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw c).length)) ++
      V1State.Chunked.EkSentCt1Received.encodeRaw c = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx23 : r.x23 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc).length)
    (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xdfc#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 0xf0#64) dq c.receivingCt2 ∗ TailRest) post := by
  rcases c with ⟨uc, receivingCt2⟩
  have hcode := env.code_self; have hve10 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xe10)
  have hrct2_bd : (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt2).length ≤ cap := by
    have : (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt2).length ≤
        (V1State.Chunked.EkSentCt1Received.encodeRaw ⟨uc, receivingCt2⟩).length := by
      unfold V1State.Chunked.EkSentCt1Received.encodeRaw; dsimp only; rw [List.length_append]; omega
    omega
  have hsp_r := hs.1
  have hr_eq : r = { r with
      sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr,
      x23 := BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 uc).length,
      x27 := outVecPtr } := by
    cases r; dsimp at hsp_r hx19 hx20 hx23 hx27; subst hsp_r hx19 hx20 hx23 hx27; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  refine reaches_peek_optPolyDecoder (selfPtr + 0xf0#64) dq receivingCt2
    (by sep_frame; exact Entails.rfl) fun w22 _rest hw22 hrep => ?_
  sym_steps; sep_rw [hrep]; cases receivingCt2 with
  | none =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    sym_steps to 0x10fc; apply reaches_to_frame
    refine ⟨_, ek_ct1_recv_at_10fc env block selfPtr dq ⟨uc, none⟩ bs1 outBs _ TailRest
      hsp0_al hextra hcap62 hcp hw19 hw22 hfit_var hfit_inner hout (saved144_mk hs.2)
      rfl rfl rfl rfl rfl rfl rfl hk, by sep_perm⟩
  | some pd =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    rw [encodeOptMessage_some] at hrct2_bd; dsimp only [OptPolyDecoderPBOwn]
    have hm_pd := encodeMessage_length PolynomialDecoder.encodeRaw 3#32 pd ⟨by decide, by decide⟩
    have hpd_len : PolynomialDecoder.encodedLen pd = (PolynomialDecoder.encodeRaw pd).length := rfl
    sym_steps; sym_call (enc_len_poly_decoder_ok block (selfPtr + 0xf0#64) dq pd env.ctx_len)
    have hd1 := simd144_call hs.2 hcs
    sym_open_inv as ⟨hx0_1⟩; sym_steps; sym_branch hhi
    · apply reaches_to_frame
      refine ⟨_, ek_ct1_recv_at_10fc env block selfPtr dq ⟨uc, some pd⟩ bs1 outBs _ TailRest
        hsp0_al hextra hcap62 hcp hw19 hw22 hfit_var hfit_inner hout (saved144_mk hd1)
        ?_ rfl rfl rfl rfl rfl rfl hk, ?_⟩
      · dsimp only [encodeOptMessage]; rw [hx0_1, hpd_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_pd]
      · dsimp only [OptPolyDecoderPBOwn]; sep_perm
    · rw [hx0_1, hpd_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hhi
      exact False.elim (msg_wrap_hi_false (by omega) hhi)

private theorem ek_ct1_recv_at_7e8 {w19 : BitVec 64} (u : V1State.Unchunked.EkSentCt1Received)
    (receivingCt2 : Option PolynomialDecoder) (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x90 ≤ 2 ^ 64) (hw19 : (w19 + 1#64 == 0#64) = false)
    (huc_bd : (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u).length ≤ cap)
    (hfit_var : bs1.length +
      (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw ⟨some u, receivingCt2⟩).length)).length ≤ cap)
    (hfit_inner : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw ⟨some u, receivingCt2⟩).length)).length +
      (V1State.Chunked.EkSentCt1Received.encodeRaw ⟨some u, receivingCt2⟩).length ≤ cap)
    (hout : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw ⟨some u, receivingCt2⟩).length)) ++
      V1State.Chunked.EkSentCt1Received.encodeRaw ⟨some u, receivingCt2⟩ = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq ⟨some u, receivingCt2⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x7e8#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        UnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗
        OptPolyDecoderPBOwn block (selfPtr + 0xf0#64) dq receivingCt2 ∗ TailRest) post := by
  have hcode := env.code_self; have hv7ec := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x7ec)
  have hm_u := encodeMessage_length V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u ⟨by decide, by decide⟩
  have hu_len : V1State.Unchunked.EkSentCt1Received.encodedLen u = (V1State.Unchunked.EkSentCt1Received.encodeRaw u).length := rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx27; subst hsp_r hx19 hx20 hx27; rfl]
  sym_steps; sym_call (enc_len_uc_ek_sent_ct1_recv_ok block (selfPtr + 0x88#64) dq u env.ctx_len)
  have hd1 := simd144_call hs.2 hcs
  sym_open_inv as ⟨hx0_1⟩; sym_steps; sym_branch hhi
  · apply reaches_to_frame
    refine ⟨_, ek_ct1_recv_at_dfc env block selfPtr dq ⟨some u, receivingCt2⟩ bs1 outBs _ TailRest
      hsp0_al hextra hcap62 hcp hw19 hfit_var hfit_inner hout (saved144_mk hd1) rfl rfl ?_ rfl hk, ?_⟩
    · dsimp only [encodeOptMessage]; rw [hx0_1, hu_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_u]
    · dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]; sep_perm
  · rw [hx0_1, hu_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hhi
    exact False.elim (msg_wrap_hi_false (by omega) hhi)

end EkSentCt1RecvStages

/-- Jump-table arm `+0x7b8`: `V1State.InnerState.ekSentCt1Received`. -/
theorem v1_arm_ek_sent_ct1_recv_7b8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.EkSentCt1Received) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (_hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (_hself_al : selfPtr.toNat % 8 = 0) (_hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.ekSentCt1Received c)⟩).length ≤ cap)
    (hcap62 : cap < 2 ^ 62) (_hw0 : V1Word0Spec ⟨some (.ekSentCt1Received c)⟩ v1Word0) (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (_hx21 : r0.x21 = selfPtr + 0x80#64)
    (hx27 : r0.x27 = outVecPtr) (_hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.ekSentCt1Received c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ekSentCt1Received c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x7b8#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ekSentCt1Received c)⟩ ∗ Frame) post := by
  rcases c with ⟨uc, receivingCt2⟩
  have hcode := env.code_self
  have haf0 : (selfPtr + 0x88#64) + 0x68#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  rcases msg_wrap_split V1State.Chunked.EkSentCt1Received.encodeRaw ⟨uc, receivingCt2⟩ curBs encodeKey_5_lenDelim hfit
    with ⟨hv1_eq, hfit1, hfit_var, hfit_inner⟩
  have hout : ((curBs ++ [0x2a#8]) ++
      encodeVarint (BitVec.ofNat 64 (V1State.Chunked.EkSentCt1Received.encodeRaw ⟨uc, receivingCt2⟩).length)) ++
      V1State.Chunked.EkSentCt1Received.encodeRaw ⟨uc, receivingCt2⟩ =
      curBs ++ V1State.encodeRaw ⟨some (.ekSentCt1Received ⟨uc, receivingCt2⟩)⟩ := by
    change _ = curBs ++ encodeMessage V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 ⟨uc, receivingCt2⟩
    rw [hv1_eq]; simp [List.append_assoc]
  have huc_bd : (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 uc).length ≤ cap := by
    have : (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 uc).length ≤
        (V1State.Chunked.EkSentCt1Received.encodeRaw ⟨uc, receivingCt2⟩).length := by
      unfold V1State.Chunked.EkSentCt1Received.encodeRaw; dsimp only; rw [List.length_append]; omega
    omega
  dsimp only [V1StatePBOwn]; refine reaches_open_v1_tagged fun v1Rest hv1Rep => ?_
  rw [self_80_8 selfPtr] at hv1Rep ⊢; sym_open_inv ChunkedEkSentCt1ReceivedPBOwn as ⟨hcp⟩; rw [haf0]
  have hsp_r0 := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 = { r0 with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r0; dsimp at hsp_r0 hx20 hx27; subst hsp_r0 hx20 hx27; rfl]
  have hk_ch : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.ekSentCt1Received ⟨uc, receivingCt2⟩)⟩) ∗
          ChunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq ⟨uc, receivingCt2⟩ ∗ (v1Rest ∗ Frame)) post := by
    intro rEnd hsEnd hx27End; apply reaches_to_frame; refine ⟨_, hk rEnd hsEnd hx27End, ?_⟩
    dsimp only [V1StatePBOwn]; rw [self_80_8 selfPtr]; sep_rw [hv1Rep]; sep_perm
  refine reaches_peek_optUcEkCt1 (selfPtr + 0x88#64) dq uc
    (by sep_frame; exact Entails.rfl) fun w19 _urest hw19 hurep => ?_
  sep_rw [stateVecCap_open_byte curBs hvf hfit1]; sym_steps; sym_branch hcap_eq
  · exact absurd (by simpa using hcap_eq) (bv64_cap_ne_len (by omega) (by omega))
  · sym_steps; sep_rw [hurep]; sep_rw [stateVecCap_close_byte curBs 0x2a#8 hvf hfit1]
    cases uc with
    | none =>
      dsimp only [Option.isNone] at hw19; sym_branch hbr_uc
      sym_steps to 0xdfc; apply reaches_to_frame
      refine ⟨_, ek_ct1_recv_at_dfc env block selfPtr dq ⟨none, receivingCt2⟩ (curBs ++ [0x2a#8]) _ _ (v1Rest ∗ Frame)
        hsp0_al hextra hcap62 hcp hw19 hfit_var hfit_inner hout (saved144_mk hs0.2)
        rfl rfl rfl rfl hk_ch, by sep_perm⟩
    | some u =>
      dsimp only [Option.isNone] at hw19; sym_branch hbr_uc
      rw [encodeOptMessage_some] at huc_bd; dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
      exact reaches_to_frame ⟨_, ek_ct1_recv_at_7e8 env block selfPtr dq u receivingCt2 (curBs ++ [0x2a#8]) _ _
        (v1Rest ∗ Frame) hsp0_al hextra hcap62 hcp hw19 huc_bd hfit_var hfit_inner hout
        (saved144_mk hs0.2) rfl rfl rfl hk_ch, by sep_perm⟩

/-! ## 3. Arm `+0x81c`: `V1State.InnerState.ct1Acknowledged` (`v1_arm_ct1_ack_81c_ok`) -/

section Ct1AckStages
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (env : StateEncEnv onExit pl ctx) (block : BitVec 64 → Nat → SepProp)
  (selfPtr : BitVec 64) {outVecPtr bufPtr : BitVec 64} (dq : Dfrac) {cap extraStack : Nat}
  {rb : MachineRegs} {post : BitVec 64 → SepProp}
include env

private theorem ct1_ack_at_115c {w21 : BitVec 64} (c : V1State.Chunked.Ct1Acknowledged)
    (curBs outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x88#64).toNat + 0xa8 ≤ 2 ^ 64) (hw21 : (w21 + 1#64 == 0#64) = c.receivingEk.isNone)
    (hfit : curBs.length + (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk).length ≤ cap)
    (hout : curBs ++ encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr) (hx21 : r.x21 = w21) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt1AcknowledgedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x115c#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptUnchunkedCt1SentPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x108#64) dq c.receivingEk ∗ TailRest) post := by
  rcases c with ⟨uc, receivingEk⟩
  have hcode := env.code_self; have ha108 : (selfPtr + 0x88#64) + 0x80#64 = selfPtr + 0x108#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x20 := selfPtr, x21 := w21, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx20 hx21 hx27; subst hsp_r hx20 hx21 hx27; rfl]
  sym_steps; dsimp only at hw21 hfit hout; cases receivingEk with
  | none =>
    dsimp only [Option.isNone] at hw21; sym_branch hbr
    rw [encodeOptMessage_none, List.append_nil] at hout; subst hout
    apply reaches_to_frame; refine ⟨_, hk _ (saved144_mk hs.2) rfl, ?_⟩
    dsimp only [ChunkedCt1AcknowledgedPBOwn]; rw [ha108]; exact pack_pure_3rd hcp (by sep_perm)
  | some pd =>
    dsimp only [Option.isNone] at hw21; sym_branch hbr
    rw [encodeOptMessage_some] at hfit hout; subst hout; dsimp only [OptPolyDecoderPBOwn]; sym_steps to 0x1168
    apply reaches_to_frame
    refine ⟨_, v1_tail_poly_dec_tag2_1168_ok env (block := block) (selfPtr + 0x108#64) outVecPtr bufPtr dq pd
      cap extraStack curBs rb _
      (OptUnchunkedCt1SentPBOwn block (selfPtr + 0x88#64) dq uc ∗ TailRest)
      hcode hsp0_al hextra hfit (saved144_mk hs.2) rfl rfl (fun rEnd hsEnd hx27End => ?_), by sep_perm⟩
    apply reaches_to_frame; refine ⟨_, hk rEnd hsEnd hx27End, ?_⟩
    dsimp only [ChunkedCt1AcknowledgedPBOwn, OptPolyDecoderPBOwn]; rw [ha108]
    exact pack_pure_3rd hcp (by sep_perm)

private theorem ct1_ack_at_1148 {w19 w21 : BitVec 64} (c : V1State.Chunked.Ct1Acknowledged)
    (bs2 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x88#64).toNat + 0xa8 ≤ 2 ^ 64)
    (hw19 : (w19 + 1#64 == 0#64) = c.uc.isNone) (hw21 : (w21 + 1#64 == 0#64) = c.receivingEk.isNone)
    (hfit_inner : bs2.length + (V1State.Chunked.Ct1Acknowledged.encodeRaw c).length ≤ cap)
    (hout2 : bs2 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = w21) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt1AcknowledgedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1148#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
        OptUnchunkedCt1SentPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x108#64) dq c.receivingEk ∗ TailRest) post := by
  rcases c with ⟨uc, receivingEk⟩
  have hcode := env.code_self; have hv1158 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1158)
  have hraw_len : (V1State.Chunked.Ct1Acknowledged.encodeRaw ⟨uc, receivingEk⟩).length =
      (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingEk).length := by
    unfold V1State.Chunked.Ct1Acknowledged.encodeRaw; exact List.length_append
  have hfit2 : bs2.length + (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingEk).length ≤ cap := by omega
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r =
      { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := w21, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx27; subst hsp_r hx19 hx20 hx21 hx27; rfl]
  sym_steps; dsimp only at hw19 hw21 hout2; cases uc with
  | none =>
    dsimp only [Option.isNone] at hw19; sym_branch hbr_uc
    rw [encodeOptMessage_none, List.append_nil] at hout2; rw [encodeOptMessage_none, List.length_nil] at hfit2
    exact reaches_to_frame ⟨_, ct1_ack_at_115c env block selfPtr dq ⟨none, receivingEk⟩ bs2 outBs _ TailRest
      hsp0_al hextra hcp hw21 (by dsimp only; omega) hout2 (saved144_mk hs.2) rfl rfl rfl hk, by sep_perm⟩
  | some u =>
    dsimp only [Option.isNone] at hw19; sym_branch hbr_uc
    rw [encodeOptMessage_some] at hfit2 hout2; dsimp only [OptUnchunkedCt1SentPBOwn]; sym_steps
    sym_call (prost_msg_encode_uc_ct1_sent_ok block (selfPtr + 0x88#64)
      (rb.sp - 144#64 + 0x18#64) bufPtr dq u cap bs2 env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
    apply reaches_to_frame
    refine ⟨_, ct1_ack_at_115c env block selfPtr dq ⟨some u, receivingEk⟩
      (bs2 ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) outBs _ TailRest
      hsp0_al hextra hcp hw21 (by dsimp only; rw [List.length_append]; omega) hout2
      (saved144_mk (simd144_call hs.2 hcs)) rfl rfl rfl hk, ?_⟩
    dsimp only [OptUnchunkedCt1SentPBOwn]; sep_perm

private theorem ct1_ack_at_1138 {w19 w21 : BitVec 64} (c : V1State.Chunked.Ct1Acknowledged)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0xa8 ≤ 2 ^ 64)
    (hw19 : (w19 + 1#64 == 0#64) = c.uc.isNone) (hw21 : (w21 + 1#64 == 0#64) = c.receivingEk.isNone)
    (hfit_var : bs1.length + (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw c).length)).length ≤ cap)
    (hfit_inner : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw c).length)).length +
      (V1State.Chunked.Ct1Acknowledged.encodeRaw c).length ≤ cap)
    (hout : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw c).length)) ++
      V1State.Chunked.Ct1Acknowledged.encodeRaw c = outBs)
    (hs : SavedRegs144 rb r)
    (hx8 : r.x8 = BitVec.ofNat 64 (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk).length)
    (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx21 : r.x21 = w21)
    (hx22 : r.x22 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 c.uc).length)
    (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt1AcknowledgedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1138#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        OptUnchunkedCt1SentPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x108#64) dq c.receivingEk ∗ TailRest) post := by
  have hcode := env.code_self; have hv1144 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1144)
  have hraw_def : V1State.Chunked.Ct1Acknowledged.encodeRaw c =
      encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk := rfl
  have hraw_len : (V1State.Chunked.Ct1Acknowledged.encodeRaw c).length =
      (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 c.uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk).length := by rw [hraw_def, List.length_append]
  have hsp_r := hs.1
  have hr_eq : r = { r with
      sp := rb.sp - 144#64, x8 := BitVec.ofNat 64 (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk).length,
      x19 := w19, x20 := selfPtr, x21 := w21,
      x22 := BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 c.uc).length,
      x27 := outVecPtr } := by
    cases r; dsimp at hsp_r hx8 hx19 hx20 hx21 hx22 hx27; subst hsp_r hx8 hx19 hx20 hx21 hx22 hx27; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  sym_steps; sym_branch hhs
  · exact False.elim (adds_opt_hs_false (by omega) hhs)
  · sym_steps; conv => arg 3; arg 2; arg 1; rw [ofNat_add_comm_eq, ← hraw_len]
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw c).length)
      (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1)
    have hd1 := simd144_call hs.2 hcs
    have hout2 : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw c).length)) ++
        encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 c.uc ++
        encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk = outBs := by
      rw [List.append_assoc, ← hraw_def]; exact hout
    exact reaches_to_frame ⟨_, ct1_ack_at_1148 env block selfPtr dq c _ outBs _ TailRest
      hsp0_al hextra hcp hw19 hw21 hfit_inner hout2 (saved144_mk hd1) rfl rfl rfl rfl hk, by sep_perm⟩

set_option maxHeartbeats 350000 in
private theorem ct1_ack_at_e44 {w19 : BitVec 64} (c : V1State.Chunked.Ct1Acknowledged)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0xa8 ≤ 2 ^ 64) (hw19 : (w19 + 1#64 == 0#64) = c.uc.isNone)
    (hfit_var : bs1.length + (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw c).length)).length ≤ cap)
    (hfit_inner : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw c).length)).length +
      (V1State.Chunked.Ct1Acknowledged.encodeRaw c).length ≤ cap)
    (hout : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw c).length)) ++
      V1State.Chunked.Ct1Acknowledged.encodeRaw c = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx22 : r.x22 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 c.uc).length)
    (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt1AcknowledgedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xe44#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        OptUnchunkedCt1SentPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x108#64) dq c.receivingEk ∗ TailRest) post := by
  rcases c with ⟨uc, receivingEk⟩
  have hcode := env.code_self; have hve54 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xe54)
  have hrek_bd : (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingEk).length ≤ cap := by
    have : (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingEk).length ≤
        (V1State.Chunked.Ct1Acknowledged.encodeRaw ⟨uc, receivingEk⟩).length := by
      unfold V1State.Chunked.Ct1Acknowledged.encodeRaw; dsimp only; rw [List.length_append]; omega
    omega
  have hsp_r := hs.1
  have hr_eq : r = { r with
      sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr,
      x22 := BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 uc).length,
      x27 := outVecPtr } := by
    cases r; dsimp at hsp_r hx19 hx20 hx22 hx27; subst hsp_r hx19 hx20 hx22 hx27; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  refine reaches_peek_optPolyDecoder (selfPtr + 0x108#64) dq receivingEk
    (by sep_frame; exact Entails.rfl) fun w21 _rest hw21 hrep => ?_
  sym_steps; sep_rw [hrep]; cases receivingEk with
  | none =>
    dsimp only [Option.isNone] at hw21; sym_branch hbr
    sym_steps to 0x1138; apply reaches_to_frame
    refine ⟨_, ct1_ack_at_1138 env block selfPtr dq ⟨uc, none⟩ bs1 outBs _ TailRest
      hsp0_al hextra hcap62 hcp hw19 hw21 hfit_var hfit_inner hout (saved144_mk hs.2)
      rfl rfl rfl rfl rfl rfl hk, by sep_perm⟩
  | some pd =>
    dsimp only [Option.isNone] at hw21; sym_branch hbr
    rw [encodeOptMessage_some] at hrek_bd; dsimp only [OptPolyDecoderPBOwn]
    have hm_pd := encodeMessage_length PolynomialDecoder.encodeRaw 2#32 pd ⟨by decide, by decide⟩
    have hpd_len : PolynomialDecoder.encodedLen pd = (PolynomialDecoder.encodeRaw pd).length := rfl
    sym_steps; sym_call (enc_len_poly_decoder_ok block (selfPtr + 0x108#64) dq pd env.ctx_len)
    have hd1 := simd144_call hs.2 hcs
    sym_open_inv as ⟨hx0_1⟩; sym_steps; sym_branch hhi
    · apply reaches_to_frame
      refine ⟨_, ct1_ack_at_1138 env block selfPtr dq ⟨uc, some pd⟩ bs1 outBs _ TailRest
        hsp0_al hextra hcap62 hcp hw19 hw21 hfit_var hfit_inner hout (saved144_mk hd1)
        ?_ rfl rfl rfl rfl rfl hk, ?_⟩
      · dsimp only [encodeOptMessage]; rw [hx0_1, hpd_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_pd]
      · dsimp only [OptPolyDecoderPBOwn]; sep_perm
    · rw [hx0_1, hpd_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hhi
      exact False.elim (msg_wrap_hi_false (by omega) hhi)

private theorem ct1_ack_at_84c {w19 : BitVec 64} (u : V1State.Unchunked.Ct1Sent)
    (receivingEk : Option PolynomialDecoder) (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0xa8 ≤ 2 ^ 64) (hw19 : (w19 + 1#64 == 0#64) = false)
    (huc_bd : (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u).length ≤ cap)
    (hfit_var : bs1.length +
      (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw ⟨some u, receivingEk⟩).length)).length ≤ cap)
    (hfit_inner : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw ⟨some u, receivingEk⟩).length)).length +
      (V1State.Chunked.Ct1Acknowledged.encodeRaw ⟨some u, receivingEk⟩).length ≤ cap)
    (hout : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw ⟨some u, receivingEk⟩).length)) ++
      V1State.Chunked.Ct1Acknowledged.encodeRaw ⟨some u, receivingEk⟩ = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt1AcknowledgedPBOwn block (selfPtr + 0x88#64) dq ⟨some u, receivingEk⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x84c#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        UnchunkedCt1SentPBOwn block (selfPtr + 0x88#64) dq u ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x108#64) dq receivingEk ∗ TailRest) post := by
  have hcode := env.code_self; have hv850 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x850)
  have hm_u := encodeMessage_length V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u ⟨by decide, by decide⟩
  have hu_len : V1State.Unchunked.Ct1Sent.encodedLen u = (V1State.Unchunked.Ct1Sent.encodeRaw u).length := rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx27; subst hsp_r hx19 hx20 hx27; rfl]
  sym_steps; sym_call (enc_len_uc_ct1_sent_ok block (selfPtr + 0x88#64) dq u env.ctx_len)
  have hd1 := simd144_call hs.2 hcs
  sym_open_inv as ⟨hx0_1⟩; sym_steps; sym_branch hhi
  · apply reaches_to_frame
    refine ⟨_, ct1_ack_at_e44 env block selfPtr dq ⟨some u, receivingEk⟩ bs1 outBs _ TailRest
      hsp0_al hextra hcap62 hcp hw19 hfit_var hfit_inner hout (saved144_mk hd1) rfl rfl ?_ rfl hk, ?_⟩
    · dsimp only [encodeOptMessage]; rw [hx0_1, hu_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_u]
    · dsimp only [OptUnchunkedCt1SentPBOwn]; sep_perm
  · rw [hx0_1, hu_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hhi
    exact False.elim (msg_wrap_hi_false (by omega) hhi)

end Ct1AckStages

/-- Jump-table arm `+0x81c`: `V1State.InnerState.ct1Acknowledged`. -/
theorem v1_arm_ct1_ack_81c_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.Ct1Acknowledged) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (_hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (_hself_al : selfPtr.toNat % 8 = 0) (_hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.ct1Acknowledged c)⟩).length ≤ cap)
    (hcap62 : cap < 2 ^ 62) (_hw0 : V1Word0Spec ⟨some (.ct1Acknowledged c)⟩ v1Word0) (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (_hx21 : r0.x21 = selfPtr + 0x80#64)
    (hx27 : r0.x27 = outVecPtr) (_hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.ct1Acknowledged c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct1Acknowledged c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x81c#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct1Acknowledged c)⟩ ∗ Frame) post := by
  rcases c with ⟨uc, receivingEk⟩
  have hcode := env.code_self
  have ha108 : (selfPtr + 0x88#64) + 0x80#64 = selfPtr + 0x108#64 := by rw [BitVec.add_assoc]; rfl
  rcases msg_wrap_split V1State.Chunked.Ct1Acknowledged.encodeRaw ⟨uc, receivingEk⟩ curBs encodeKey_10_lenDelim hfit
    with ⟨hv1_eq, hfit1, hfit_var, hfit_inner⟩
  have hout : ((curBs ++ [0x52#8]) ++
      encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Acknowledged.encodeRaw ⟨uc, receivingEk⟩).length)) ++
      V1State.Chunked.Ct1Acknowledged.encodeRaw ⟨uc, receivingEk⟩ =
      curBs ++ V1State.encodeRaw ⟨some (.ct1Acknowledged ⟨uc, receivingEk⟩)⟩ := by
    change _ = curBs ++ encodeMessage V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 ⟨uc, receivingEk⟩
    rw [hv1_eq]; simp [List.append_assoc]
  have huc_bd : (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 uc).length ≤ cap := by
    have : (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 uc).length ≤
        (V1State.Chunked.Ct1Acknowledged.encodeRaw ⟨uc, receivingEk⟩).length := by
      unfold V1State.Chunked.Ct1Acknowledged.encodeRaw; dsimp only; rw [List.length_append]; omega
    omega
  dsimp only [V1StatePBOwn]; refine reaches_open_v1_tagged fun v1Rest hv1Rep => ?_
  rw [self_80_8 selfPtr] at hv1Rep ⊢; sym_open_inv ChunkedCt1AcknowledgedPBOwn as ⟨hcp⟩; rw [ha108]
  have hsp_r0 := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 = { r0 with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r0; dsimp at hsp_r0 hx20 hx27; subst hsp_r0 hx20 hx27; rfl]
  have hk_ch : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.ct1Acknowledged ⟨uc, receivingEk⟩)⟩) ∗
          ChunkedCt1AcknowledgedPBOwn block (selfPtr + 0x88#64) dq ⟨uc, receivingEk⟩ ∗ (v1Rest ∗ Frame)) post := by
    intro rEnd hsEnd hx27End; apply reaches_to_frame; refine ⟨_, hk rEnd hsEnd hx27End, ?_⟩
    dsimp only [V1StatePBOwn]; rw [self_80_8 selfPtr]; sep_rw [hv1Rep]; sep_perm
  refine reaches_peek_optUcCt1 (selfPtr + 0x88#64) dq uc
    (by sep_frame; exact Entails.rfl) fun w19 _urest hw19 hurep => ?_
  sep_rw [stateVecCap_open_byte curBs hvf hfit1]; sym_steps; sym_branch hcap_eq
  · exact absurd (by simpa using hcap_eq) (bv64_cap_ne_len (by omega) (by omega))
  · sym_steps; sep_rw [hurep]; sep_rw [stateVecCap_close_byte curBs 0x52#8 hvf hfit1]
    cases uc with
    | none =>
      dsimp only [Option.isNone] at hw19; sym_branch hbr_uc
      sym_steps to 0xe44; apply reaches_to_frame
      refine ⟨_, ct1_ack_at_e44 env block selfPtr dq ⟨none, receivingEk⟩ (curBs ++ [0x52#8]) _ _ (v1Rest ∗ Frame)
        hsp0_al hextra hcap62 hcp hw19 hfit_var hfit_inner hout (saved144_mk hs0.2)
        rfl rfl rfl rfl hk_ch, by sep_perm⟩
    | some u =>
      dsimp only [Option.isNone] at hw19; sym_branch hbr_uc
      rw [encodeOptMessage_some] at huc_bd; dsimp only [OptUnchunkedCt1SentPBOwn]
      exact reaches_to_frame ⟨_, ct1_ack_at_84c env block selfPtr dq u receivingEk (curBs ++ [0x52#8]) _ _
        (v1Rest ∗ Frame) hsp0_al hextra hcap62 hcp hw19 huc_bd hfit_var hfit_inner hout
        (saved144_mk hs0.2) rfl rfl rfl hk_ch, by sep_perm⟩

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1A
