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
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1BBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1B1

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` V1 Arms B (`ProtoEncodeStateV1B`)

CPS jump-table arm proof for `headerSent` (`+0x880`) plus top-level exports for
`noHeaderReceived` (`+0xb20`) and `ct2Sampled` (`+0xbc0`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1B

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  ptsToU64 ptsToUninit Reaches StackBelow regsOwn)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeUint64Field encodeBytesField encodeMessage encodeOptMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  ChunkedHeaderSentPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (pqRatchetEncodeToVecAtom veneer_none_of_all
  SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (encodeVarint_len_pos bv64_cap_ne_len)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  list_nil_of_bv64_len_eq_zero list_ne_nil_of_bv64_len_ne_zero
  bv64_rem_lt_false bv64_dst_bound bv64_len_toNat
  encodeKey_1_varint encodeKey_1_lenDelim encodeKey_3_lenDelim
  encodeBytesField_nil bytesField_split
  VecCapFacts VecHdrFacts VecBody vecBody_of_pos spqrByteVecOwn_pack
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (enc_len_uc_ek_sent_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (
  prost_msg_encode_authenticator_ok prost_msg_encode_poly_encoder_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  StateEncEnv V1Word0Spec SavedRegs144 encodeUint64Field_zero u64Field_split
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1ABase (
  reaches_to_frame reaches_front_to_3rd simd144_call saved144_mk pack_pure_3rd
  encodeOptMessage_none encodeOptMessage_some self_80_8
  stateVecCap_open_byte stateVecCap_close_byte reaches_open_v1_tagged msg_wrap_split
  reaches_peek_optAuth_spec reaches_peek_optPolyEncoder reaches_peek_optPolyDecoder
  v1_tail_poly_dec_tag3_aac_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1BBase (
  stateVecCap_open_slice stateVecCap_close_slice reaches_peek_optUcEkSent
)

/-! ## 1. Re-exported Arms (`+0xb20`, `+0xbc0`) -/

/-- Jump-table arm `+0xb20`: `V1State.InnerState.noHeaderReceived`. -/
theorem v1_arm_no_header_recv_b20_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.NoHeaderReceived) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.noHeaderReceived c)⟩).length ≤ cap) (hcap62 : cap < 2 ^ 62)
    (hw0 : V1Word0Spec ⟨some (.noHeaderReceived c)⟩ v1Word0) (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (hx21 : r0.x21 = selfPtr + 0x80#64) (hx27 : r0.x27 = outVecPtr) (hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ V1State.encodeRaw ⟨some (.noHeaderReceived c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.noHeaderReceived c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xb20#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.noHeaderReceived c)⟩ ∗ Frame) post :=
  ProtoEncodeStateV1BBase.v1_arm_no_header_recv_b20_ok env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack
    curBs rb r0 Frame hsp0_al hsp0_bnd hself_al hself_bnd hextra hvf hfit hcap62 hw0 hs0 hx20 hx21 hx27 hx28 hk

/-- Jump-table arm `+0xbc0`: `V1State.InnerState.ct2Sampled`. -/
theorem v1_arm_ct2_sampled_bc0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.Ct2Sampled) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.ct2Sampled c)⟩).length ≤ cap) (hcap62 : cap < 2 ^ 62)
    (hw0 : V1Word0Spec ⟨some (.ct2Sampled c)⟩ v1Word0) (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (hx21 : r0.x21 = selfPtr + 0x80#64) (hx27 : r0.x27 = outVecPtr) (hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ V1State.encodeRaw ⟨some (.ct2Sampled c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct2Sampled c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xbc0#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct2Sampled c)⟩ ∗ Frame) post :=
  ProtoEncodeStateV1B1.v1_arm_ct2_sampled_bc0_ok env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack
    curBs rb r0 Frame hsp0_al hsp0_bnd hself_al hself_bnd hextra hvf hfit hcap62 hw0 hs0 hx20 hx21 hx27 hx28 hk

/-! ## 2. Arm `+0x880`: `V1State.InnerState.headerSent` (`v1_arm_header_sent_880_ok`) -/

private theorem uninit_len_toNat {p : BitVec 64} {fbs : List (BitVec 8)} {c : Nat}
    (hle : fbs.length ≤ c) (hc : c < 2 ^ 63) :
    ptsToUninit p fbs.length = ptsToUninit p (BitVec.ofNat 64 fbs.length).toNat := by
  rw [bv64_len_toNat hle hc]

private theorem reaches_front2_to_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ A ∗ B ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) h

private theorem reaches_unpack_oneVec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SpqrByteVecOwn block p dq bs ∗ Frame)
    (hk : ∀ (vcap : Nat) (vbuf : BitVec 64), VecHdrFacts p vbuf vcap bs →
      Reaches onExit pc
        (ptsToU64 p dq (BitVec.ofNat 64 vcap) ∗ ptsToU64 (p + 8#64) dq vbuf ∗
          ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
          VecBody block vbuf dq vcap bs ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; unfold SpqrByteVecOwn
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun vcap => ?_
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun vbuf => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
  exact Reaches.mono_pre (by dsimp only [VecBody]; sep_perm) (hk vcap vbuf hp)

section HeaderSentStages
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (env : StateEncEnv onExit pl ctx) (block : BitVec 64 → Nat → SepProp)
  (selfPtr : BitVec 64) {outVecPtr bufPtr : BitVec 64} (dq : Dfrac) {cap extraStack : Nat}
  {rb : MachineRegs} {post : BitVec 64 → SepProp}
include env

private theorem hdr_sent_at_9c4 (c : V1State.Chunked.HeaderSent)
    (curBs outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x88#64).toNat + 0xb0 ≤ 2 ^ 64)
    (hfit : curBs.length + (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingCt1).length ≤ cap)
    (hout : curBs ++ encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingCt1 = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedHeaderSentPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x9c4#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptUnchunkedEkSentPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xd8#64) dq c.sendingEk ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x110#64) dq c.receivingCt1 ∗ TailRest) post := by
  rcases c with ⟨uc, sendingEk, receivingCt1⟩
  have hcode := env.code_self
  have had8 : (selfPtr + 0x88#64) + 0x50#64 = selfPtr + 0xd8#64 := by rw [BitVec.add_assoc]; rfl
  have ha110 : (selfPtr + 0x88#64) + 0x88#64 = selfPtr + 0x110#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx20 hx27; subst hsp_r hx20 hx27; rfl]
  refine reaches_peek_optPolyDecoder (selfPtr + 0x110#64) dq receivingCt1
    (by sep_frame; exact Entails.rfl) fun w _rest hw hrep => ?_
  sym_steps; sep_rw [hrep]; dsimp only at hfit hout; cases receivingCt1 with
  | none =>
    dsimp only [Option.isNone] at hw; sym_branch hbr
    rw [encodeOptMessage_none, List.append_nil] at hout; subst hout
    apply reaches_to_frame; refine ⟨_, hk _ (saved144_mk hs.2) rfl, ?_⟩
    dsimp only [ChunkedHeaderSentPBOwn]; rw [had8, ha110]; exact pack_pure_3rd hcp (by sep_perm)
  | some pd =>
    dsimp only [Option.isNone] at hw; sym_branch hbr
    rw [encodeOptMessage_some] at hfit hout; subst hout; dsimp only [OptPolyDecoderPBOwn]; sym_steps to 0xaac
    apply reaches_to_frame
    refine ⟨_, v1_tail_poly_dec_tag3_aac_ok env (block := block) (selfPtr + 0x110#64) outVecPtr bufPtr dq pd
      cap extraStack curBs rb _
      (OptUnchunkedEkSentPBOwn block (selfPtr + 0x88#64) dq uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xd8#64) dq sendingEk ∗ TailRest)
      hcode hsp0_al hextra hfit (saved144_mk hs.2) rfl rfl (fun rEnd hsEnd hx27End => ?_), by sep_perm⟩
    apply reaches_to_frame; refine ⟨_, hk rEnd hsEnd hx27End, ?_⟩
    dsimp only [ChunkedHeaderSentPBOwn, OptPolyDecoderPBOwn]; rw [had8, ha110]
    exact pack_pure_3rd hcp (by sep_perm)

private theorem hdr_sent_at_9ac (c : V1State.Chunked.HeaderSent)
    (curBs outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x88#64).toNat + 0xb0 ≤ 2 ^ 64)
    (hfit : curBs.length + (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingEk).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingCt1).length ≤ cap)
    (hout : curBs ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingEk ++
      encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingCt1 = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedHeaderSentPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x9ac#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptUnchunkedEkSentPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xd8#64) dq c.sendingEk ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x110#64) dq c.receivingCt1 ∗ TailRest) post := by
  rcases c with ⟨uc, sendingEk, receivingCt1⟩
  have hcode := env.code_self; have hv9c0 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x9c0)
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx20 hx27; subst hsp_r hx20 hx27; rfl]
  refine reaches_peek_optPolyEncoder (selfPtr + 0xd8#64) dq sendingEk
    (by sep_frame; exact Entails.rfl) fun w _rest hw hrep => ?_
  sym_steps; sep_rw [hrep]; dsimp only at hfit hout; cases sendingEk with
  | none =>
    dsimp only [Option.isNone] at hw; sym_branch hbr
    rw [encodeOptMessage_none, List.append_nil] at hout; rw [encodeOptMessage_none, List.length_nil] at hfit
    exact reaches_to_frame ⟨_, hdr_sent_at_9c4 env block selfPtr dq ⟨uc, none, receivingCt1⟩ curBs outBs _ TailRest
      hsp0_al hextra hcp (by dsimp only; omega) hout (saved144_mk hs.2) rfl rfl hk, by sep_perm⟩
  | some pe =>
    dsimp only [Option.isNone] at hw; sym_branch hbr
    rw [encodeOptMessage_some] at hfit hout; dsimp only [OptPolyEncoderPBOwn]; sym_steps
    sym_call (prost_msg_encode_poly_encoder_ok block (selfPtr + 0xd8#64)
      (rb.sp - 144#64 + 0x18#64) bufPtr dq pe cap curBs env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
    apply reaches_to_frame
    refine ⟨_, hdr_sent_at_9c4 env block selfPtr dq ⟨uc, some pe, receivingCt1⟩
      (curBs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pe) outBs _ TailRest
      hsp0_al hextra hcp (by dsimp only; rw [List.length_append]; omega) hout
      (saved144_mk (simd144_call hs.2 hcs)) rfl rfl hk, ?_⟩
    dsimp only [OptPolyEncoderPBOwn]; sep_perm

set_option maxHeartbeats 350000 in
private theorem hdr_sent_at_97c {dkCap : Nat} {dkBuf : BitVec 64}
    (u : V1State.Unchunked.EkSent) (sendingEk : Option PolynomialEncoder)
    (receivingCt1 : Option PolynomialDecoder) (bs_k outBs : List (BitVec 8))
    (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hcp : (selfPtr + 0x88#64).toNat + 0xb0 ≤ 2 ^ 64)
    (hup : (selfPtr + 0x88#64).toNat + 0x50 ≤ 2 ^ 64)
    (hdk_pos : 0 < u.dk.length) (hdk_hp : VecHdrFacts (selfPtr + 0x88#64) dkBuf dkCap u.dk)
    (hfit_dk : bs_k.length + u.dk.length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1).length ≤ cap)
    (hout_dk : (bs_k ++ u.dk) ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk ++
      encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1 = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = BitVec.ofNat 64 u.dk.length) (hx22 : r.x22 = dkBuf) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedHeaderSentPBOwn block (selfPtr + 0x88#64) dq ⟨some u, sendingEk, receivingCt1⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x97c#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs_k ∗
        ptsToU64 (selfPtr + 0x88#64) dq (BitVec.ofNat 64 dkCap) ∗
        ptsToU64 (selfPtr + 0x90#64) dq dkBuf ∗
        ptsToU64 (selfPtr + 0x98#64) dq (BitVec.ofNat 64 u.dk.length) ∗
        VecBody block dkBuf dq dkCap u.dk ∗
        OptProtoAuthenticatorOwn block (selfPtr + 0xa0#64) dq u.auth ∗
        ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xd8#64) dq sendingEk ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x110#64) dq receivingCt1 ∗ TailRest) post := by
  have hcode := env.code_self; have hv9a0 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x9a0)
  have ha90 : (selfPtr + 0x88#64) + 8#64 = selfPtr + 0x90#64 := by rw [BitVec.add_assoc]; rfl
  have ha98 : (selfPtr + 0x88#64) + 16#64 = selfPtr + 0x98#64 := by rw [BitVec.add_assoc]; rfl
  have haa0 : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
  have had0 : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
  rcases id hvf with ⟨_, hc63, _, hbbd⟩
  rcases id hdk_hp with ⟨_, hdk_le, hdk_63, _, hdk_bd⟩
  have hsp_r := hs.1
  have hr_eq : r = { r with
      sp := rb.sp - 144#64, x20 := selfPtr, x21 := BitVec.ofNat 64 u.dk.length,
      x22 := dkBuf, x27 := outVecPtr } := by
    cases r; dsimp at hsp_r hx20 hx21 hx22 hx27; subst hsp_r hx20 hx21 hx22 hx27; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  sep_rw [stateVecCap_open_slice bs_k u.dk.length hvf (by omega) (by omega)]
  have hbody := vecBody_of_pos block dkBuf dq dkCap u.dk hdk_pos hdk_le
  rw [hbody]; sym_steps; sym_branch hhi
  · exact False.elim (bv64_rem_lt_false (used := bs_k.length) (n := u.dk.length) (by omega) hc63 (by simpa using hhi))
  · sym_steps
    have hlen_nat := bv64_len_toNat hdk_le hdk_63
    have _ := bv64_dst_bound (used := bs_k.length) hdk_pos (by omega) hc63 hbbd
    have _ : dkBuf.toNat + (BitVec.ofNat 64 u.dk.length).toNat ≤ 2 ^ 64 := by rw [hlen_nat]; omega
    rw [uninit_len_toNat hdk_le hdk_63]; sym_call (env.memcpy_ok dq u.dk)
    have hd1 := simd144_call hs.2 hcs
    sym_steps to 0x9ac
    sep_rw [stateVecCap_close_slice bs_k u.dk (by omega) hvf (by omega)]
    sep_rw [Entails.of_eq hbody.symm]
    rw [← ha90, ← ha98]
    sep_rw [spqrByteVecOwn_pack block (selfPtr + 0x88#64) dkBuf dq dkCap u.dk hdk_hp]
    apply reaches_front2_to_3rd; apply reaches_to_frame
    refine ⟨_, hdr_sent_at_9ac env block selfPtr dq ⟨some u, sendingEk, receivingCt1⟩
      (bs_k ++ u.dk) outBs _ TailRest hsp0_al hextra hcp
      (by dsimp only; rw [List.length_append]; omega) hout_dk
      (saved144_mk hd1) rfl rfl hk, ?_⟩
    dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]; rw [haa0, had0]
    exact pack_pure_3rd hup (by sep_perm)

set_option maxHeartbeats 350000 in
private theorem hdr_sent_at_940 (u : V1State.Unchunked.EkSent)
    (sendingEk : Option PolynomialEncoder) (receivingCt1 : Option PolynomialDecoder)
    (curBs outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0xb0 ≤ 2 ^ 64)
    (hup : (selfPtr + 0x88#64).toNat + 0x50 ≤ 2 ^ 64)
    (hfit : curBs.length + (encodeBytesField 3#32 u.dk).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1).length ≤ cap)
    (hout : curBs ++ encodeBytesField 3#32 u.dk ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk ++
      encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1 = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedHeaderSentPBOwn block (selfPtr + 0x88#64) dq ⟨some u, sendingEk, receivingCt1⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x940#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.dk ∗
        OptProtoAuthenticatorOwn block (selfPtr + 0xa0#64) dq u.auth ∗
        ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xd8#64) dq sendingEk ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x110#64) dq receivingCt1 ∗ TailRest) post := by
  have hcode := env.code_self; have hv978 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x978)
  have ha90 : (selfPtr + 0x88#64) + 8#64 = selfPtr + 0x90#64 := by rw [BitVec.add_assoc]; rfl
  have ha98 : (selfPtr + 0x88#64) + 16#64 = selfPtr + 0x98#64 := by rw [BitVec.add_assoc]; rfl
  have haa0 : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
  have had0 : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx20 hx27; subst hsp_r hx20 hx27; rfl]
  refine reaches_unpack_oneVec (selfPtr + 0x88#64) dq u.dk (by sep_frame; exact Entails.rfl)
    fun dkCap dkBuf hdk_hp => ?_
  have hdk_lt64 : u.dk.length < 2 ^ 64 := by have := hdk_hp.2.1; have := hdk_hp.2.2.1; omega
  rw [ha90, ha98]; sym_steps; sym_branch hcbz
  · have hnil : u.dk = [] := list_nil_of_bv64_len_eq_zero hdk_lt64 (by simpa using hcbz)
    rw [hnil, encodeBytesField_nil, List.append_nil] at hout
    rw [hnil, encodeBytesField_nil, List.length_nil] at hfit
    rw [← ha90, ← ha98]
    sep_rw [spqrByteVecOwn_pack block (selfPtr + 0x88#64) dkBuf dq dkCap u.dk hdk_hp]
    apply reaches_front_to_3rd; apply reaches_to_frame
    refine ⟨_, hdr_sent_at_9ac env block selfPtr dq ⟨some u, sendingEk, receivingCt1⟩
      curBs outBs _ TailRest hsp0_al hextra hcp (by dsimp only; omega) hout (saved144_mk hs.2) rfl rfl hk, ?_⟩
    dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]; rw [haa0, had0]
    exact pack_pure_3rd hup (by sep_perm)
  · have hne : u.dk ≠ [] := list_ne_nil_of_bv64_len_ne_zero hdk_lt64 (by simpa using hcbz)
    have hfit_assoc : curBs.length + (encodeBytesField 3#32 u.dk).length +
        ((encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk).length +
         (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1).length) ≤ cap := by omega
    rcases bytesField_split encodeKey_3_lenDelim hne hfit_assoc with ⟨hdk_pos, hdk_eq, hfit_sp⟩
    sep_rw [stateVecCap_open_byte curBs hvf (by omega)]; sym_steps; sym_branch hcap_eq
    · exact absurd (by simpa using hcap_eq) (bv64_cap_ne_len (by omega) (by omega))
    · sym_steps; sep_rw [stateVecCap_close_byte curBs 0x1a#8 hvf (by omega)]
      sym_call (env.enc_varint_ok (BitVec.ofNat 64 u.dk.length)
        (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ [0x1a#8]))
      have hd1 := simd144_call hs.2 hcs
      have hout_dk : (((curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 u.dk.length)) ++ u.dk) ++
          encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk ++
          encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1 = outBs := by
        rw [hdk_eq] at hout; simpa [List.append_assoc] using hout
      exact reaches_to_frame ⟨_, hdr_sent_at_97c env block selfPtr dq u sendingEk receivingCt1
        ((curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 u.dk.length)) outBs _ TailRest
        hsp0_al hextra hvf hcp hup hdk_pos hdk_hp
        (by rw [List.length_append, List.length_append, List.length_singleton]; omega)
        hout_dk (saved144_mk hd1) rfl rfl rfl rfl hk, by sep_perm⟩

private theorem hdr_sent_at_928 (u : V1State.Unchunked.EkSent)
    (sendingEk : Option PolynomialEncoder) (receivingCt1 : Option PolynomialDecoder)
    (curBs outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0xb0 ≤ 2 ^ 64)
    (hup : (selfPtr + 0x88#64).toNat + 0x50 ≤ 2 ^ 64)
    (hfit : curBs.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeBytesField 3#32 u.dk).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1).length ≤ cap)
    (hout : curBs ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeBytesField 3#32 u.dk ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk ++
      encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1 = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedHeaderSentPBOwn block (selfPtr + 0x88#64) dq ⟨some u, sendingEk, receivingCt1⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x928#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.dk ∗
        OptProtoAuthenticatorOwn block (selfPtr + 0xa0#64) dq u.auth ∗
        ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xd8#64) dq sendingEk ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x110#64) dq receivingCt1 ∗ TailRest) post := by
  rcases u with ⟨epoch, auth, dk⟩
  have hcode := env.code_self; have hv93c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x93c)
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx20 hx27; subst hsp_r hx20 hx27; rfl]
  refine reaches_peek_optAuth_spec (selfPtr + 0xa0#64) dq auth
    (by sep_frame; exact Entails.rfl) fun w _rest _hw2 hw hrep => ?_
  sym_steps; sep_rw [hrep]; dsimp only at hfit hout; cases auth with
  | none =>
    dsimp only [Option.isNone] at hw; sym_branch hbr
    rw [encodeOptMessage_none, List.append_nil] at hout; rw [encodeOptMessage_none, List.length_nil] at hfit
    exact reaches_to_frame ⟨_, hdr_sent_at_940 env block selfPtr dq ⟨epoch, none, dk⟩ sendingEk receivingCt1
      curBs outBs _ TailRest hsp0_al hextra hvf hcap62 hcp hup (by dsimp only; omega) hout
      (saved144_mk hs.2) rfl rfl hk, by sep_perm⟩
  | some a =>
    dsimp only [Option.isNone] at hw; sym_branch hbr
    rw [encodeOptMessage_some] at hfit hout; dsimp only [OptProtoAuthenticatorOwn]; sym_steps
    sym_call (prost_msg_encode_authenticator_ok block (selfPtr + 0xa0#64)
      (rb.sp - 144#64 + 0x18#64) bufPtr dq a cap curBs env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
    apply reaches_to_frame
    refine ⟨_, hdr_sent_at_940 env block selfPtr dq ⟨epoch, some a, dk⟩ sendingEk receivingCt1
      (curBs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) outBs _ TailRest
      hsp0_al hextra hvf hcap62 hcp hup (by dsimp only; rw [List.length_append]; omega) hout
      (saved144_mk (simd144_call hs.2 hcs)) rfl rfl hk, ?_⟩
    dsimp only [OptProtoAuthenticatorOwn]; sep_perm

set_option maxHeartbeats 350000 in
private theorem hdr_sent_at_8f4 (u : V1State.Unchunked.EkSent)
    (sendingEk : Option PolynomialEncoder) (receivingCt1 : Option PolynomialDecoder)
    (bs3 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0xb0 ≤ 2 ^ 64)
    (hfit3 : bs3.length + (encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeBytesField 3#32 u.dk).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1).length ≤ cap)
    (hout3 : bs3 ++ encodeUint64Field 1#32 u.epoch ++
      encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeBytesField 3#32 u.dk ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk ++
      encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1 = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedHeaderSentPBOwn block (selfPtr + 0x88#64) dq ⟨some u, sendingEk, receivingCt1⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x8f4#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs3 ∗
        UnchunkedEkSentPBOwn block (selfPtr + 0x88#64) dq u ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xd8#64) dq sendingEk ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x110#64) dq receivingCt1 ∗ TailRest) post := by
  have hcode := env.code_self; have hv924 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x924)
  have haa0 : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
  have had0 : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx20 hx27; subst hsp_r hx20 hx27; rfl]
  sym_open_inv UnchunkedEkSentPBOwn as ⟨hup⟩; rw [haa0, had0]; sym_steps; sym_branch hcbz
  · have hep0 : u.epoch = 0#64 := by simpa using hcbz
    rw [hep0, encodeUint64Field_zero, List.append_nil] at hout3; rw [hep0, encodeUint64Field_zero] at hfit3
    exact reaches_to_frame ⟨_, hdr_sent_at_928 env block selfPtr dq u sendingEk receivingCt1 bs3 outBs _ TailRest
      hsp0_al hextra hvf hcap62 hcp hup (by omega) hout3 (saved144_mk hs.2) rfl rfl hk, by sep_perm⟩
  · have hep_ne : u.epoch ≠ 0#64 := by simpa using hcbz
    have hfit_assoc : bs3.length + (encodeUint64Field 1#32 u.epoch).length +
        ((encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
         (encodeBytesField 3#32 u.dk).length +
         (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk).length +
         (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1).length) ≤ cap := by omega
    rcases u64Field_split encodeKey_1_varint hep_ne hfit_assoc with ⟨hep_eq, _⟩
    have _ := encodeVarint_len_pos u.epoch
    sep_rw [stateVecCap_open_byte bs3 hvf (by omega)]; sym_steps; sym_branch hcap_ep
    · exact absurd (by simpa using hcap_ep) (bv64_cap_ne_len (by omega) (by omega))
    · sym_steps; sep_rw [stateVecCap_close_byte bs3 0x08#8 hvf (by omega)]
      sym_call (env.enc_varint_ok u.epoch (rb.sp - 144#64 + 0x18#64) bufPtr cap (bs3 ++ [0x08#8]))
      have hd1 := simd144_call hs.2 hcs
      have hout4 : ((bs3 ++ [0x08#8]) ++ encodeVarint u.epoch) ++
          encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
          encodeBytesField 3#32 u.dk ++
          encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk ++
          encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1 = outBs := by
        rw [hep_eq] at hout3; simpa [List.append_assoc] using hout3
      exact reaches_to_frame ⟨_, hdr_sent_at_928 env block selfPtr dq u sendingEk receivingCt1 _ outBs _ TailRest
        hsp0_al hextra hvf hcap62 hcp hup
        (by rw [List.length_append, List.length_append, List.length_singleton]; omega)
        hout4 (saved144_mk hd1) rfl rfl hk, by sep_perm⟩

set_option maxHeartbeats 350000 in
private theorem hdr_sent_at_8c0 (u : V1State.Unchunked.EkSent)
    (sendingEk : Option PolynomialEncoder) (receivingCt1 : Option PolynomialDecoder)
    (bs2 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0xb0 ≤ 2 ^ 64)
    (hfit2 : bs2.length + (encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1).length ≤ cap)
    (hout2 : bs2 ++ encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk ++
      encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1 = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedHeaderSentPBOwn block (selfPtr + 0x88#64) dq ⟨some u, sendingEk, receivingCt1⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x8c0#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
        UnchunkedEkSentPBOwn block (selfPtr + 0x88#64) dq u ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xd8#64) dq sendingEk ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x110#64) dq receivingCt1 ∗ TailRest) post := by
  have hcode := env.code_self; have hv8e8 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x8e8)
  have hv8f0 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x8f0)
  have hm_fit : bs2.length + (encodeMessage V1State.Unchunked.EkSent.encodeRaw 1#32 u).length ≤ cap := by omega
  rcases msg_wrap_split V1State.Unchunked.EkSent.encodeRaw u bs2 encodeKey_1_lenDelim hm_fit
    with ⟨hum_eq, hbs2_1, hbs2_v, _⟩
  rw [List.length_append, List.length_singleton] at hbs2_v
  have hu_len : V1State.Unchunked.EkSent.encodedLen u = (V1State.Unchunked.EkSent.encodeRaw u).length := rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx20 hx27; subst hsp_r hx20 hx27; rfl]
  sep_rw [stateVecCap_open_byte bs2 hvf hbs2_1]; sym_steps; sym_branch hcap_eq
  · exact absurd (by simpa using hcap_eq) (bv64_cap_ne_len (by omega) (by omega))
  · sym_steps; sep_rw [stateVecCap_close_byte bs2 0x0a#8 hvf hbs2_1]
    sym_call (enc_len_uc_ek_sent_ok block (selfPtr + 0x88#64) dq u env.ctx_len)
    have hd1 := simd144_call hs.2 hcs
    sym_open_inv as ⟨hx0_1⟩; sym_steps
    conv => arg 3; arg 2; arg 1; rw [hx0_1, hu_len]
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodeRaw u).length)
      (rb.sp - 144#64 + 0x18#64) bufPtr cap (bs2 ++ [0x0a#8]))
    have hd2 := simd144_call hd1 hcs
    have hu_def : V1State.Unchunked.EkSent.encodeRaw u =
        encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.dk := rfl
    have hout3 : ((bs2 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodeRaw u).length)) ++
        encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.dk ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk ++
        encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1 = outBs := by
      rw [hum_eq] at hout2; nth_rw 2 [hu_def] at hout2; simpa [List.append_assoc] using hout2
    have hfit3 : ((bs2 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodeRaw u).length)).length +
        (encodeUint64Field 1#32 u.epoch).length +
        (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
        (encodeBytesField 3#32 u.dk).length +
        (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk).length +
        (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1).length ≤ cap := by
      rw [List.length_append, List.length_append, List.length_singleton]
      rw [hum_eq] at hfit2; nth_rw 2 [hu_def] at hfit2
      simp only [List.length_append, List.length_singleton] at hfit2; omega
    exact reaches_to_frame ⟨_, hdr_sent_at_8f4 env block selfPtr dq u sendingEk receivingCt1 _ outBs _ TailRest
      hsp0_al hextra hvf hcap62 hcp hfit3 hout3 (saved144_mk hd2) rfl rfl hk, by sep_perm⟩

private theorem hdr_sent_at_8b4 (c : V1State.Chunked.HeaderSent)
    (bs2 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0xb0 ≤ 2 ^ 64)
    (hfit_inner : bs2.length + (V1State.Chunked.HeaderSent.encodeRaw c).length ≤ cap)
    (hout2 : bs2 ++ V1State.Chunked.HeaderSent.encodeRaw c = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedHeaderSentPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x8b4#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
        OptUnchunkedEkSentPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xd8#64) dq c.sendingEk ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x110#64) dq c.receivingCt1 ∗ TailRest) post := by
  rcases c with ⟨uc, sendingEk, receivingCt1⟩
  have hcode := env.code_self
  have hraw_def : V1State.Chunked.HeaderSent.encodeRaw ⟨uc, sendingEk, receivingCt1⟩ =
      encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 uc ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk ++
      encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1 := rfl
  have hfit2 : bs2.length + (encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1).length ≤ cap := by
    rw [hraw_def, List.length_append, List.length_append] at hfit_inner; omega
  have hout3 : bs2 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 uc ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk ++
      encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingCt1 = outBs := by
    rw [hraw_def] at hout2; simpa [List.append_assoc] using hout2
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx20 hx27; subst hsp_r hx20 hx27; rfl]
  refine reaches_peek_optUcEkSent (selfPtr + 0x88#64) dq uc
    (by sep_frame; exact Entails.rfl) fun w _rest hw hrep => ?_
  sym_steps; sep_rw [hrep]; cases uc with
  | none =>
    dsimp only [Option.isNone] at hw; sym_branch hbr
    rw [encodeOptMessage_none, List.append_nil] at hout3; rw [encodeOptMessage_none, List.length_nil] at hfit2
    exact reaches_to_frame ⟨_, hdr_sent_at_9ac env block selfPtr dq ⟨none, sendingEk, receivingCt1⟩
      bs2 outBs _ TailRest hsp0_al hextra hcp (by dsimp only; omega) hout3 (saved144_mk hs.2) rfl rfl hk, by sep_perm⟩
  | some u =>
    dsimp only [Option.isNone] at hw; sym_branch hbr
    rw [encodeOptMessage_some] at hfit2 hout3; dsimp only [OptUnchunkedEkSentPBOwn]
    exact reaches_to_frame ⟨_, hdr_sent_at_8c0 env block selfPtr dq u sendingEk receivingCt1
      bs2 outBs _ TailRest hsp0_al hextra hvf hcap62 hcp hfit2 hout3 (saved144_mk hs.2) rfl rfl hk, by sep_perm⟩

end HeaderSentStages

/-- Jump-table arm `+0x880`: `V1State.InnerState.headerSent`. -/
theorem v1_arm_header_sent_880_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.HeaderSent) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (_hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (_hself_al : selfPtr.toNat % 8 = 0) (_hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.headerSent c)⟩).length ≤ cap)
    (hcap62 : cap < 2 ^ 62) (_hw0 : V1Word0Spec ⟨some (.headerSent c)⟩ v1Word0) (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (_hx21 : r0.x21 = selfPtr + 0x80#64)
    (hx27 : r0.x27 = outVecPtr) (_hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.headerSent c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.headerSent c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x880#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.headerSent c)⟩ ∗ Frame) post := by
  have hcode := env.code_self
  have hv8a8 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x8a8)
  have hv8b0 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x8b0)
  have had8 : (selfPtr + 0x88#64) + 0x50#64 = selfPtr + 0xd8#64 := by rw [BitVec.add_assoc]; rfl
  have ha110 : (selfPtr + 0x88#64) + 0x88#64 = selfPtr + 0x110#64 := by rw [BitVec.add_assoc]; rfl
  rcases msg_wrap_split V1State.Chunked.HeaderSent.encodeRaw c curBs encodeKey_3_lenDelim hfit
    with ⟨hv1_eq, hfit1, hfit_var, hfit_inner⟩
  rw [List.length_append, List.length_singleton] at hfit_var
  have hout : ((curBs ++ [0x1a#8]) ++
      encodeVarint (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodeRaw c).length)) ++
      V1State.Chunked.HeaderSent.encodeRaw c =
      curBs ++ V1State.encodeRaw ⟨some (.headerSent c)⟩ := by
    change _ = curBs ++ encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 c
    rw [hv1_eq]; simp [List.append_assoc]
  have hc_len : V1State.Chunked.HeaderSent.encodedLen c = (V1State.Chunked.HeaderSent.encodeRaw c).length := rfl
  dsimp only [V1StatePBOwn]; refine reaches_open_v1_tagged fun v1Rest hv1Rep => ?_
  rw [self_80_8 selfPtr] at hv1Rep ⊢
  have hsp_r0 := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 = { r0 with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r0; dsimp at hsp_r0 hx20 hx27; subst hsp_r0 hx20 hx27; rfl]
  have hk_ch : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.headerSent c)⟩) ∗
          ChunkedHeaderSentPBOwn block (selfPtr + 0x88#64) dq c ∗ (v1Rest ∗ Frame)) post := by
    intro rEnd hsEnd hx27End; apply reaches_to_frame; refine ⟨_, hk rEnd hsEnd hx27End, ?_⟩
    dsimp only [V1StatePBOwn]; rw [self_80_8 selfPtr]; sep_rw [hv1Rep]; sep_perm
  sep_rw [stateVecCap_open_byte curBs hvf hfit1]; sym_steps; sym_branch hcap_eq
  · exact absurd (by simpa using hcap_eq) (bv64_cap_ne_len (by omega) (by omega))
  · sym_steps; sep_rw [stateVecCap_close_byte curBs 0x1a#8 hvf hfit1]
    sym_call (env.comp.enc_len_ch_header_sent block (selfPtr + 0x88#64) dq c)
    have hd1 := simd144_call hs0.2 hcs
    sym_open_inv as ⟨hx0_1⟩; sym_steps
    conv => arg 3; arg 2; arg 1; rw [hx0_1, hc_len]
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodeRaw c).length)
      (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ [0x1a#8]))
    have hd2 := simd144_call hd1 hcs
    sym_open_inv ChunkedHeaderSentPBOwn as ⟨hcp⟩; rw [had8, ha110]
    exact reaches_to_frame ⟨_, hdr_sent_at_8b4 env block selfPtr dq c
      ((curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodeRaw c).length)) _
      _ (v1Rest ∗ Frame) hsp0_al hextra hvf hcap62 hcp hfit_inner hout (saved144_mk hd2) rfl rfl hk_ch, by sep_perm⟩

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1B
