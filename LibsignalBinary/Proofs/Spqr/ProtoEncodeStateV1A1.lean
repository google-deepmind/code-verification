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

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` V1 Arms A1 (`ProtoEncodeStateV1A1`)

CPS jump-table arm proofs for `ct1Sampled` (`+0xa3c`) and `ct1Received` (`+0x9d8`) in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1A1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs Reaches StackBelow regsOwn)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeMessage encodeOptMessage)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedCt1SampledPBOwn ChunkedCt1ReceivedPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (pqRatchetEncodeToVecAtom veneer_none_of_all
  SpqrByteVecCapOwn encodeMessage_length)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (bv64_cap_ne_len)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (VecCapFacts)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (ubfm_lsr6 hw_clz_lsr6_eq_varintLen msg_wrap_eq
  ofNat_add_comm_eq enc_len_poly_encoder_ok enc_len_uc_ek_sent_ct1_recv_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (prost_msg_encode_poly_encoder_ok
  prost_msg_encode_uc_ek_sent_ct1_recv_ok prost_msg_encode_uc_ct1_sent_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (StateEncEnv V1Word0Spec SavedRegs144
  encodeKey_4_lenDelim encodeKey_8_lenDelim)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1ABase (reaches_to_frame simd144_call saved144_mk
  pack_pure_3rd encodeOptMessage_none encodeOptMessage_some self_80_8 msg_wrap_hi_false
  adds_opt_hs_false stateVecCap_open_byte stateVecCap_close_byte reaches_open_v1_tagged
  msg_wrap_split reaches_peek_optPolyEncoder reaches_peek_optPolyDecoder reaches_peek_optUcEkCt1
  v1_tail_poly_dec_tag3_aac_ok v1_tail_poly_enc_1648_ok)

/-! ## 1. Arm `+0xa3c`: `V1State.InnerState.ct1Sampled` (`v1_arm_ct1_sampled_a3c_ok`) -/

section Ct1SampledStages
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (env : StateEncEnv onExit pl ctx) (block : BitVec 64 → Nat → SepProp)
  (selfPtr : BitVec 64) {outVecPtr bufPtr : BitVec 64} (dq : Dfrac) {cap extraStack : Nat}
  {rb : MachineRegs} {Frame : SepProp} {post : BitVec 64 → SepProp}
include env

private theorem ct1_sampled_at_a9c (c : V1State.Chunked.Ct1Sampled) (curBs outBs : List (BitVec 8)) (r : MachineRegs)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x80#64).toNat + 0xe0 ≤ 2 ^ 64)
    (hfit : curBs.length + (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingEk).length ≤ cap)
    (hout : curBs ++ encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingEk = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct1Sampled c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xa9c#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptUnchunkedCt1SentPBOwn block (selfPtr + 0x80#64) dq c.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x100#64) dq c.sendingCt1 ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x138#64) dq c.receivingEk ∗ Frame) post := by
  rcases c with ⟨uc, sendingCt1, receivingEk⟩
  have hcode := env.code_self
  have ha100 : (selfPtr + 0x80#64) + 0x80#64 = selfPtr + 0x100#64 := by rw [BitVec.add_assoc]; rfl
  have ha138 : (selfPtr + 0x80#64) + 0xb8#64 = selfPtr + 0x138#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx20 hx27; subst hsp_r hx20 hx27; rfl]
  refine reaches_peek_optPolyDecoder (selfPtr + 0x138#64) dq receivingEk
    (by sep_frame; exact Entails.rfl) fun w _rest hw hrep => ?_
  sym_steps; sep_rw [hrep]; cases receivingEk with
  | none =>
    dsimp only [Option.isNone] at hw; sym_branch hbr
    rw [encodeOptMessage_none, List.append_nil] at hout; subst hout
    apply reaches_to_frame; refine ⟨_, hk _ (saved144_mk hs.2) rfl, ?_⟩
    dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn]; rw [ha100, ha138]
    exact pack_pure_3rd hcp (by sep_perm)
  | some pd =>
    dsimp only [Option.isNone] at hw; sym_branch hbr
    dsimp only at hfit hout; rw [encodeOptMessage_some] at hfit hout; subst hout
    dsimp only [OptPolyDecoderPBOwn]; sym_steps to 0xaac
    apply reaches_to_frame
    refine ⟨_, v1_tail_poly_dec_tag3_aac_ok env (block := block) (selfPtr + 0x138#64) outVecPtr bufPtr dq pd
      cap extraStack curBs rb _
      (OptUnchunkedCt1SentPBOwn block (selfPtr + 0x80#64) dq uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x100#64) dq sendingCt1 ∗ Frame)
      hcode hsp0_al hextra hfit (saved144_mk hs.2) rfl rfl (fun rEnd hsEnd hx27End => ?_), by sep_perm⟩
    apply reaches_to_frame; refine ⟨_, hk rEnd hsEnd hx27End, ?_⟩
    dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn, OptPolyDecoderPBOwn]; rw [ha100, ha138]
    exact pack_pure_3rd hcp (by sep_perm)

private theorem ct1_sampled_at_a84 (c : V1State.Chunked.Ct1Sampled) (curBs outBs : List (BitVec 8)) (r : MachineRegs)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x80#64).toNat + 0xe0 ≤ 2 ^ 64)
    (hfit : curBs.length + (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingEk).length ≤ cap)
    (hout : curBs ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1 ++
      encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingEk = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct1Sampled c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xa84#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptUnchunkedCt1SentPBOwn block (selfPtr + 0x80#64) dq c.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x100#64) dq c.sendingCt1 ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x138#64) dq c.receivingEk ∗ Frame) post := by
  rcases c with ⟨uc, sendingCt1, receivingEk⟩
  have hcode := env.code_self; have hva98 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xa98)
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx20 hx27; subst hsp_r hx20 hx27; rfl]
  refine reaches_peek_optPolyEncoder (selfPtr + 0x100#64) dq sendingCt1
    (by sep_frame; exact Entails.rfl) fun w _rest hw hrep => ?_
  sym_steps; sep_rw [hrep]; cases sendingCt1 with
  | none =>
    dsimp only [Option.isNone] at hw; sym_branch hbr
    dsimp only at hout hfit; rw [encodeOptMessage_none, List.append_nil] at hout
    rw [encodeOptMessage_none, List.length_nil] at hfit
    exact reaches_to_frame ⟨_, ct1_sampled_at_a9c env block selfPtr dq ⟨uc, none, receivingEk⟩ curBs outBs _
      hsp0_al hextra hcp (by dsimp only; omega) hout (saved144_mk hs.2) rfl rfl hk, by sep_perm⟩
  | some pe =>
    dsimp only [Option.isNone] at hw; sym_branch hbr
    dsimp only at hfit hout; rw [encodeOptMessage_some] at hfit hout
    dsimp only [OptPolyEncoderPBOwn]; sym_steps
    sym_call (prost_msg_encode_poly_encoder_ok block (selfPtr + 0x100#64)
      (rb.sp - 144#64 + 0x18#64) bufPtr dq pe cap curBs env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
    apply reaches_to_frame
    refine ⟨_, ct1_sampled_at_a9c env block selfPtr dq ⟨uc, some pe, receivingEk⟩
      (curBs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pe) outBs _ hsp0_al hextra hcp
      (by dsimp only; rw [List.length_append]; omega) hout (saved144_mk (simd144_call hs.2 hcs)) rfl rfl hk, ?_⟩
    dsimp only [OptPolyEncoderPBOwn]; sep_perm

private theorem ct1_sampled_at_a70 {v1Word0 : BitVec 64} (c : V1State.Chunked.Ct1Sampled)
    (bs2 outBs : List (BitVec 8)) (r : MachineRegs)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hw0 : V1Word0Spec ⟨some (.ct1Sampled c)⟩ v1Word0)
    (hfit_inner : bs2.length + (V1State.Chunked.Ct1Sampled.encodeRaw c).length ≤ cap)
    (hout2 : bs2 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1 ++
      encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingEk = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr) (hx21 : r.x21 = selfPtr + 0x80#64)
    (hx27 : r.x27 = outVecPtr) (hx28 : r.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct1Sampled c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xa70#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
        ChunkedCt1SampledPBOwn block (selfPtr + 0x80#64) dq c ∗ Frame) post := by
  rcases c with ⟨uc, sendingCt1, receivingEk⟩
  have hcode := env.code_self; have hva80 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xa80)
  have ha100 : (selfPtr + 0x80#64) + 0x80#64 = selfPtr + 0x100#64 := by rw [BitVec.add_assoc]; rfl
  have ha138 : (selfPtr + 0x80#64) + 0xb8#64 = selfPtr + 0x138#64 := by rw [BitVec.add_assoc]; rfl
  have hlen_eq : (V1State.Chunked.Ct1Sampled.encodeRaw ⟨uc, sendingCt1, receivingEk⟩).length =
      (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt1).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingEk).length := by
    unfold V1State.Chunked.Ct1Sampled.encodeRaw; rw [List.length_append, List.length_append]
  have hfit2 : bs2.length + (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt1).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 receivingEk).length ≤ cap := by omega
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r =
      { r with sp := rb.sp - 144#64, x20 := selfPtr, x21 := selfPtr + 0x80#64, x27 := outVecPtr, x28 := v1Word0 } by
    cases r; dsimp at hsp_r hx20 hx21 hx27 hx28; subst hsp_r hx20 hx21 hx27 hx28; rfl]
  sym_open_inv ChunkedCt1SampledPBOwn as ⟨hcp⟩; rw [ha100, ha138]
  have hw0_uc := hw0.2.2.2; sym_steps; dsimp only at hout2
  cases uc with
  | none =>
    dsimp only [Option.isNone] at hw0_uc; sym_branch hbr_uc
    rw [encodeOptMessage_none, List.append_nil] at hout2; rw [encodeOptMessage_none, List.length_nil] at hfit2
    exact reaches_to_frame ⟨_, ct1_sampled_at_a84 env block selfPtr dq ⟨none, sendingCt1, receivingEk⟩ bs2 outBs _
      hsp0_al hextra hcp (by dsimp only; omega) hout2 (saved144_mk hs.2) rfl rfl hk, by sep_perm⟩
  | some u =>
    dsimp only [Option.isNone] at hw0_uc; sym_branch hbr_uc
    rw [encodeOptMessage_some] at hfit2 hout2; dsimp only [OptUnchunkedCt1SentPBOwn]; sym_steps
    sym_call (prost_msg_encode_uc_ct1_sent_ok block (selfPtr + 0x80#64)
      (rb.sp - 144#64 + 0x18#64) bufPtr dq u cap bs2 env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
    apply reaches_to_frame
    refine ⟨_, ct1_sampled_at_a84 env block selfPtr dq ⟨some u, sendingCt1, receivingEk⟩
      (bs2 ++ encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) outBs _ hsp0_al hextra hcp
      (by dsimp only; rw [List.length_append]; omega) hout2 (saved144_mk (simd144_call hs.2 hcs)) rfl rfl hk, ?_⟩
    dsimp only [OptUnchunkedCt1SentPBOwn]; sep_perm

end Ct1SampledStages

/-- Jump-table arm `+0xa3c`: `V1State.InnerState.ct1Sampled`. -/
theorem v1_arm_ct1_sampled_a3c_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.Ct1Sampled) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (_hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (_hself_al : selfPtr.toNat % 8 = 0) (_hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.ct1Sampled c)⟩).length ≤ cap)
    (_hcap62 : cap < 2 ^ 62) (hw0 : V1Word0Spec ⟨some (.ct1Sampled c)⟩ v1Word0)
    (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (hx21 : r0.x21 = selfPtr + 0x80#64)
    (hx27 : r0.x27 = outVecPtr) (hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.ct1Sampled c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct1Sampled c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xa3c#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct1Sampled c)⟩ ∗ Frame) post := by
  have hcode := env.code_self; have hva64 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xa64)
  have hva6c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xa6c)
  rcases msg_wrap_split V1State.Chunked.Ct1Sampled.encodeRaw c curBs encodeKey_8_lenDelim hfit
    with ⟨hv1_eq, hfit1, hfit_var, hfit_inner⟩
  rw [List.length_append, List.length_singleton] at hfit_var
  have hraw_len : V1State.Chunked.Ct1Sampled.encodedLen c = (V1State.Chunked.Ct1Sampled.encodeRaw c).length := rfl
  have hsp_r0 := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 =
      { r0 with sp := rb.sp - 144#64, x20 := selfPtr, x21 := selfPtr + 0x80#64, x27 := outVecPtr, x28 := v1Word0 } by
    cases r0; dsimp at hsp_r0 hx20 hx21 hx27 hx28; subst hsp_r0 hx20 hx21 hx27 hx28; rfl]
  dsimp only [V1StatePBOwn]; sep_rw [stateVecCap_open_byte curBs hvf hfit1]; sym_steps; sym_branch hcap_eq
  · exact absurd (by simpa using hcap_eq) (bv64_cap_ne_len (by omega) (by omega))
  · sym_steps; sep_rw [stateVecCap_close_byte curBs 0x42#8 hvf hfit1]
    sym_call (env.comp.enc_len_ch_ct1_sampled block (selfPtr + 0x80#64) dq c)
    have hd1 := simd144_call hs0.2 hcs
    sym_open_inv as ⟨hx0_1⟩; sym_steps; conv => arg 3; arg 2; arg 1; rw [hx0_1, hraw_len]
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodeRaw c).length)
      (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ [0x42#8]))
    have hd2 := simd144_call hd1 hcs
    have hraw_def : V1State.Chunked.Ct1Sampled.encodeRaw c =
        encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 c.uc ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1 ++
        encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingEk := rfl
    have hout2 : ((curBs ++ [0x42#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodeRaw c).length)) ++
        encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 c.uc ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1 ++
        encodeOptMessage PolynomialDecoder.encodeRaw 3#32 c.receivingEk =
        curBs ++ V1State.encodeRaw ⟨some (.ct1Sampled c)⟩ := by
      change _ = curBs ++ encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 c
      rw [hv1_eq, hraw_def]; simp [List.append_assoc]
    exact reaches_to_frame ⟨_, ct1_sampled_at_a70 env block selfPtr dq c _ _ _
      hsp0_al hextra hw0 hfit_inner hout2 (saved144_mk hd2) rfl rfl rfl rfl hk, by sep_perm⟩

/-! ## 2. Arm `+0x9d8`: `V1State.InnerState.ct1Received` (`v1_arm_ct1_received_9d8_ok`) -/

section Ct1ReceivedStages
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (env : StateEncEnv onExit pl ctx) (block : BitVec 64 → Nat → SepProp)
  (selfPtr : BitVec 64) {outVecPtr bufPtr : BitVec 64} (dq : Dfrac) {cap extraStack : Nat}
  {rb : MachineRegs} {post : BitVec 64 → SepProp}
include env

private theorem ct1_recv_at_11a0 {w22 : BitVec 64} (c : V1State.Chunked.Ct1Received)
    (curBs outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x88#64).toNat + 0xa0 ≤ 2 ^ 64) (hw22 : (w22 + 1#64 == 0#64) = c.sendingEk.isNone)
    (hfit : curBs.length + (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingEk).length ≤ cap)
    (hout : curBs ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingEk = outBs)
    (hs : SavedRegs144 rb r) (hx21 : r.x21 = selfPtr + 0xf0#64) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x11a0#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xf0#64) dq c.sendingEk ∗ TailRest) post := by
  rcases c with ⟨uc, sendingEk⟩
  have hcode := env.code_self; have haf0 : (selfPtr + 0x88#64) + 0x68#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x21 := selfPtr + 0xf0#64, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx21 hx22 hx27; subst hsp_r hx21 hx22 hx27; rfl]
  sym_steps; dsimp only at hw22 hfit hout; cases sendingEk with
  | none =>
    dsimp only [Option.isNone] at hw22; sym_branch hne
    · exact absurd (by simpa using hw22) (by simpa using hne)
    · rw [encodeOptMessage_none, List.append_nil] at hout; subst hout; sym_steps to 0x710
      apply reaches_to_frame; refine ⟨_, hk _ (saved144_mk hs.2) rfl, ?_⟩
      dsimp only [ChunkedCt1ReceivedPBOwn]; rw [haf0]; exact pack_pure_3rd hcp (by sep_perm)
  | some pe =>
    dsimp only [Option.isNone] at hw22; sym_branch hne
    · rw [encodeOptMessage_some] at hfit hout; subst hout; dsimp only [OptPolyEncoderPBOwn]; sym_steps
      apply reaches_to_frame
      refine ⟨_, v1_tail_poly_enc_1648_ok env (block := block) (selfPtr + 0xf0#64) outVecPtr bufPtr dq pe
        cap extraStack curBs rb _
        (OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq uc ∗ TailRest)
        hcode hsp0_al hextra hfit (saved144_mk hs.2) rfl rfl rfl (fun rEnd hsEnd hx27End => ?_), by sep_perm⟩
      apply reaches_to_frame; refine ⟨_, hk rEnd hsEnd hx27End, ?_⟩
      dsimp only [ChunkedCt1ReceivedPBOwn, OptPolyEncoderPBOwn]; rw [haf0]
      exact pack_pure_3rd hcp (by sep_perm)
    · exact absurd (by simpa using hne) (by simpa using hw22)

private theorem ct1_recv_at_118c {w19 w22 : BitVec 64} (c : V1State.Chunked.Ct1Received)
    (bs2 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x88#64).toNat + 0xa0 ≤ 2 ^ 64)
    (hw19 : (w19 + 1#64 == 0#64) = c.uc.isNone) (hw22 : (w22 + 1#64 == 0#64) = c.sendingEk.isNone)
    (hfit_inner : bs2.length + (V1State.Chunked.Ct1Received.encodeRaw c).length ≤ cap)
    (hout2 : bs2 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingEk = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = selfPtr + 0xf0#64) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x118c#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
        OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xf0#64) dq c.sendingEk ∗ TailRest) post := by
  rcases c with ⟨uc, sendingEk⟩
  have hcode := env.code_self; have hv119c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x119c)
  have hraw_len : (V1State.Chunked.Ct1Received.encodeRaw ⟨uc, sendingEk⟩).length =
      (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk).length := by
    unfold V1State.Chunked.Ct1Received.encodeRaw; exact List.length_append
  have hfit2 : bs2.length + (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk).length ≤ cap := by omega
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r =
      { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xf0#64, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx22 hx27; subst hsp_r hx19 hx20 hx21 hx22 hx27; rfl]
  sym_steps; dsimp only at hw19 hw22 hout2; cases uc with
  | none =>
    dsimp only [Option.isNone] at hw19; sym_branch hbr_uc
    rw [encodeOptMessage_none, List.append_nil] at hout2; rw [encodeOptMessage_none, List.length_nil] at hfit2
    exact reaches_to_frame ⟨_, ct1_recv_at_11a0 env block selfPtr dq ⟨none, sendingEk⟩ bs2 outBs _ TailRest
      hsp0_al hextra hcp hw22 (by dsimp only; omega) hout2 (saved144_mk hs.2) rfl rfl rfl hk, by sep_perm⟩
  | some u =>
    dsimp only [Option.isNone] at hw19; sym_branch hbr_uc
    rw [encodeOptMessage_some] at hfit2 hout2; dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]; sym_steps
    sym_call (prost_msg_encode_uc_ek_sent_ct1_recv_ok block (selfPtr + 0x88#64)
      (rb.sp - 144#64 + 0x18#64) bufPtr dq u cap bs2 env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
    apply reaches_to_frame
    refine ⟨_, ct1_recv_at_11a0 env block selfPtr dq ⟨some u, sendingEk⟩
      (bs2 ++ encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) outBs _ TailRest
      hsp0_al hextra hcp hw22 (by dsimp only; rw [List.length_append]; omega) hout2
      (saved144_mk (simd144_call hs.2 hcs)) rfl rfl rfl hk, ?_⟩
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]; sep_perm

private theorem ct1_recv_at_117c {w19 w22 : BitVec 64} (c : V1State.Chunked.Ct1Received)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0xa0 ≤ 2 ^ 64)
    (hw19 : (w19 + 1#64 == 0#64) = c.uc.isNone) (hw22 : (w22 + 1#64 == 0#64) = c.sendingEk.isNone)
    (hfit_var : bs1.length + (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw c).length)).length ≤ cap)
    (hfit_inner : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw c).length)).length +
      (V1State.Chunked.Ct1Received.encodeRaw c).length ≤ cap)
    (hout : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw c).length)) ++
      V1State.Chunked.Ct1Received.encodeRaw c = outBs)
    (hs : SavedRegs144 rb r)
    (hx8 : r.x8 = BitVec.ofNat 64 (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingEk).length)
    (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx21 : r.x21 = selfPtr + 0xf0#64) (hx22 : r.x22 = w22)
    (hx23 : r.x23 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc).length)
    (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x117c#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xf0#64) dq c.sendingEk ∗ TailRest) post := by
  have hcode := env.code_self; have hv1188 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1188)
  have hraw_def : V1State.Chunked.Ct1Received.encodeRaw c =
      encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingEk := rfl
  have hraw_len : (V1State.Chunked.Ct1Received.encodeRaw c).length =
      (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingEk).length := by rw [hraw_def, List.length_append]
  have hsp_r := hs.1
  have hr_eq : r = { r with
      sp := rb.sp - 144#64,
      x8 := BitVec.ofNat 64 (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingEk).length,
      x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xf0#64, x22 := w22,
      x23 := BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc).length,
      x27 := outVecPtr } := by
    cases r; dsimp at hsp_r hx8 hx19 hx20 hx21 hx22 hx23 hx27; subst hsp_r hx8 hx19 hx20 hx21 hx22 hx23 hx27; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  sym_steps; sym_branch hhs
  · exact False.elim (adds_opt_hs_false (by omega) hhs)
  · sym_steps; conv => arg 3; arg 2; arg 1; rw [ofNat_add_comm_eq, ← hraw_len]
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw c).length)
      (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1)
    have hd1 := simd144_call hs.2 hcs
    have hout2 : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw c).length)) ++
        encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingEk = outBs := by
      rw [List.append_assoc, ← hraw_def]; exact hout
    exact reaches_to_frame ⟨_, ct1_recv_at_118c env block selfPtr dq c _ outBs _ TailRest
      hsp0_al hextra hcp hw19 hw22 hfit_inner hout2 (saved144_mk hd1) rfl rfl rfl rfl rfl hk, by sep_perm⟩

set_option maxHeartbeats 350000 in
private theorem ct1_recv_at_e88 {w19 : BitVec 64} (c : V1State.Chunked.Ct1Received)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0xa0 ≤ 2 ^ 64) (hw19 : (w19 + 1#64 == 0#64) = c.uc.isNone)
    (hfit_var : bs1.length + (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw c).length)).length ≤ cap)
    (hfit_inner : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw c).length)).length +
      (V1State.Chunked.Ct1Received.encodeRaw c).length ≤ cap)
    (hout : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw c).length)) ++
      V1State.Chunked.Ct1Received.encodeRaw c = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx23 : r.x23 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 c.uc).length)
    (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xe88#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        OptUnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xf0#64) dq c.sendingEk ∗ TailRest) post := by
  rcases c with ⟨uc, sendingEk⟩
  have hcode := env.code_self; have hve9c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xe9c)
  have hsek_bd : (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk).length ≤ cap := by
    have : (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingEk).length ≤
        (V1State.Chunked.Ct1Received.encodeRaw ⟨uc, sendingEk⟩).length := by
      unfold V1State.Chunked.Ct1Received.encodeRaw; dsimp only; rw [List.length_append]; omega
    omega
  have hsp_r := hs.1
  have hr_eq : r = { r with
      sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr,
      x23 := BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 uc).length,
      x27 := outVecPtr } := by
    cases r; dsimp at hsp_r hx19 hx20 hx23 hx27; subst hsp_r hx19 hx20 hx23 hx27; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  refine reaches_peek_optPolyEncoder (selfPtr + 0xf0#64) dq sendingEk
    (by sep_frame; exact Entails.rfl) fun w22 _rest hw22 hrep => ?_
  sym_steps; sep_rw [hrep]; cases sendingEk with
  | none =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    sym_steps to 0x117c; apply reaches_to_frame
    refine ⟨_, ct1_recv_at_117c env block selfPtr dq ⟨uc, none⟩ bs1 outBs _ TailRest
      hsp0_al hextra hcap62 hcp hw19 hw22 hfit_var hfit_inner hout (saved144_mk hs.2)
      rfl rfl rfl rfl rfl rfl rfl hk, by sep_perm⟩
  | some pe =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    rw [encodeOptMessage_some] at hsek_bd; dsimp only [OptPolyEncoderPBOwn]
    have hm_pe := encodeMessage_length PolynomialEncoder.encodeRaw 2#32 pe ⟨by decide, by decide⟩
    have hpe_len : PolynomialEncoder.encodedLen pe = (PolynomialEncoder.encodeRaw pe).length := rfl
    sym_steps; sym_call (enc_len_poly_encoder_ok block (selfPtr + 0xf0#64) dq pe env.ctx_len)
    have hd1 := simd144_call hs.2 hcs
    sym_open_inv as ⟨hx0_1⟩; sym_steps; sym_branch hhi
    · apply reaches_to_frame
      refine ⟨_, ct1_recv_at_117c env block selfPtr dq ⟨uc, some pe⟩ bs1 outBs _ TailRest
        hsp0_al hextra hcap62 hcp hw19 hw22 hfit_var hfit_inner hout (saved144_mk hd1)
        ?_ rfl rfl rfl rfl rfl rfl hk, ?_⟩
      · dsimp only [encodeOptMessage]
        rw [hx0_1, hpe_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_pe]
      · dsimp only [OptPolyEncoderPBOwn]; sep_perm
    · rw [hx0_1, hpe_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hhi
      exact False.elim (msg_wrap_hi_false (by omega) hhi)

private theorem ct1_recv_at_a08 {w19 : BitVec 64}
    (u : V1State.Unchunked.EkSentCt1Received) (sendingEk : Option PolynomialEncoder)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0xa0 ≤ 2 ^ 64)
    (hw19 : (w19 + 1#64 == 0#64) = false)
    (huc_bd : (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u).length ≤ cap)
    (hfit_var : bs1.length +
      (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw ⟨some u, sendingEk⟩).length)).length ≤ cap)
    (hfit_inner : (bs1 ++
      encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw ⟨some u, sendingEk⟩).length)).length +
      (V1State.Chunked.Ct1Received.encodeRaw ⟨some u, sendingEk⟩).length ≤ cap)
    (hout : (bs1 ++
      encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw ⟨some u, sendingEk⟩).length)) ++
      V1State.Chunked.Ct1Received.encodeRaw ⟨some u, sendingEk⟩ = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq ⟨some u, sendingEk⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xa08#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        UnchunkedEkSentCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗
        OptPolyEncoderPBOwn block (selfPtr + 0xf0#64) dq sendingEk ∗ TailRest) post := by
  have hcode := env.code_self; have hva0c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xa0c)
  have hm_u := encodeMessage_length V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u ⟨by decide, by decide⟩
  have hu_len : V1State.Unchunked.EkSentCt1Received.encodedLen u =
      (V1State.Unchunked.EkSentCt1Received.encodeRaw u).length := rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx27; subst hsp_r hx19 hx20 hx27; rfl]
  sym_steps; sym_call (enc_len_uc_ek_sent_ct1_recv_ok block (selfPtr + 0x88#64) dq u env.ctx_len)
  have hd1 := simd144_call hs.2 hcs
  sym_open_inv as ⟨hx0_1⟩; sym_steps; sym_branch hhi
  · apply reaches_to_frame
    refine ⟨_, ct1_recv_at_e88 env block selfPtr dq ⟨some u, sendingEk⟩ bs1 outBs _ TailRest
      hsp0_al hextra hcap62 hcp hw19 hfit_var hfit_inner hout (saved144_mk hd1)
      rfl rfl ?_ rfl hk, ?_⟩
    · dsimp only [encodeOptMessage]
      rw [hx0_1, hu_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_u]
    · dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]; sep_perm
  · rw [hx0_1, hu_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hhi
    exact False.elim (msg_wrap_hi_false (by omega) hhi)

end Ct1ReceivedStages

/-- Jump-table arm `+0x9d8`: `V1State.InnerState.ct1Received`. -/
theorem v1_arm_ct1_received_9d8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.Ct1Received) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (_hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (_hself_al : selfPtr.toNat % 8 = 0) (_hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.ct1Received c)⟩).length ≤ cap)
    (hcap62 : cap < 2 ^ 62) (_hw0 : V1Word0Spec ⟨some (.ct1Received c)⟩ v1Word0)
    (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (_hx21 : r0.x21 = selfPtr + 0x80#64)
    (hx27 : r0.x27 = outVecPtr) (_hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.ct1Received c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct1Received c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x9d8#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct1Received c)⟩ ∗ Frame) post := by
  rcases c with ⟨uc, sendingEk⟩
  have hcode := env.code_self
  have haf0 : (selfPtr + 0x88#64) + 0x68#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  rcases msg_wrap_split V1State.Chunked.Ct1Received.encodeRaw ⟨uc, sendingEk⟩ curBs encodeKey_4_lenDelim hfit
    with ⟨hv1_eq, hfit1, hfit_var, hfit_inner⟩
  have hout : ((curBs ++ [0x22#8]) ++
      encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Received.encodeRaw ⟨uc, sendingEk⟩).length)) ++
      V1State.Chunked.Ct1Received.encodeRaw ⟨uc, sendingEk⟩ =
      curBs ++ V1State.encodeRaw ⟨some (.ct1Received ⟨uc, sendingEk⟩)⟩ := by
    change _ = curBs ++ encodeMessage V1State.Chunked.Ct1Received.encodeRaw 4#32 ⟨uc, sendingEk⟩
    rw [hv1_eq]; simp [List.append_assoc]
  have huc_bd : (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 uc).length ≤ cap := by
    have : (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 uc).length ≤
        (V1State.Chunked.Ct1Received.encodeRaw ⟨uc, sendingEk⟩).length := by
      unfold V1State.Chunked.Ct1Received.encodeRaw; dsimp only; rw [List.length_append]; omega
    omega
  dsimp only [V1StatePBOwn]; refine reaches_open_v1_tagged fun v1Rest hv1Rep => ?_
  rw [self_80_8 selfPtr] at hv1Rep ⊢; sym_open_inv ChunkedCt1ReceivedPBOwn as ⟨hcp⟩; rw [haf0]
  have hsp_r0 := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 = { r0 with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r0; dsimp at hsp_r0 hx20 hx27; subst hsp_r0 hx20 hx27; rfl]
  have hk_ch : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.ct1Received ⟨uc, sendingEk⟩)⟩) ∗
          ChunkedCt1ReceivedPBOwn block (selfPtr + 0x88#64) dq ⟨uc, sendingEk⟩ ∗ (v1Rest ∗ Frame)) post := by
    intro rEnd hsEnd hx27End; apply reaches_to_frame; refine ⟨_, hk rEnd hsEnd hx27End, ?_⟩
    dsimp only [V1StatePBOwn]; rw [self_80_8 selfPtr]; sep_rw [hv1Rep]; sep_perm
  refine reaches_peek_optUcEkCt1 (selfPtr + 0x88#64) dq uc
    (by sep_frame; exact Entails.rfl) fun w19 _urest hw19 hurep => ?_
  sep_rw [stateVecCap_open_byte curBs hvf hfit1]; sym_steps; sym_branch hcap_eq
  · exact absurd (by simpa using hcap_eq) (bv64_cap_ne_len (by omega) (by omega))
  · sym_steps; sep_rw [hurep]; sep_rw [stateVecCap_close_byte curBs 0x22#8 hvf hfit1]
    cases uc with
    | none =>
      dsimp only [Option.isNone] at hw19; sym_branch hbr_uc
      sym_steps to 0xe88; apply reaches_to_frame
      refine ⟨_, ct1_recv_at_e88 env block selfPtr dq ⟨none, sendingEk⟩ (curBs ++ [0x22#8]) _ _ (v1Rest ∗ Frame)
        hsp0_al hextra hcap62 hcp hw19 hfit_var hfit_inner hout (saved144_mk hs0.2)
        rfl rfl rfl rfl hk_ch, by sep_perm⟩
    | some u =>
      dsimp only [Option.isNone] at hw19; sym_branch hbr_uc
      rw [encodeOptMessage_some] at huc_bd; dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
      exact reaches_to_frame ⟨_, ct1_recv_at_a08 env block selfPtr dq u sendingEk (curBs ++ [0x22#8]) _ _
        (v1Rest ∗ Frame) hsp0_al hextra hcap62 hcp hw19 huc_bd hfit_var hfit_inner hout
        (saved144_mk hs0.2) rfl rfl rfl hk_ch, by sep_perm⟩

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1A1
