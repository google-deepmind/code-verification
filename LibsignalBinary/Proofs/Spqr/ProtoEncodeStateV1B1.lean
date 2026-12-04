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

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` V1 Arms B1 (`ProtoEncodeStateV1B1`)

CPS jump-table arm proof for `ct2Sampled` (`+0xbc0`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1B1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs ptsToU64 Reaches StackBelow regsOwn)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialEncoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeUint64Field encodeMessage encodeOptMessage)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn OptPolyEncoderPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (pqRatchetEncodeToVecAtom veneer_none_of_all
  SpqrByteVecCapOwn encodeMessage_length)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (encodeVarint_len_pos bv64_cap_ne_len)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (encodeKey_1_varint encodeKey_1_lenDelim VecCapFacts)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (ubfm_lsr6 hw_clz_lsr6_eq_varintLen msg_wrap_eq
  msg_wrap_ls_false ofNat_add_comm_eq enc_len_poly_encoder_ok enc_len_uc_ct2_sent_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (prost_msg_encode_authenticator_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (StateEncEnv V1Word0Spec SavedRegs144
  encodeKey_11_lenDelim encodeUint64Field_zero u64Field_split)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1ABase (reaches_to_frame simd144_call saved144_mk
  pack_pure_3rd encodeOptMessage_none encodeOptMessage_some self_80_8
  msg_wrap_hi_false adds_opt_hs_false stateVecCap_open_byte stateVecCap_close_byte
  reaches_open_v1_tagged msg_wrap_split reaches_peek_optPolyEncoder v1_tail_poly_enc_1648_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1BBase (pack_pure_4th reaches_peek_optUcCt2Sent)

/-! ## 1. Arm `+0xbc0`: `V1State.InnerState.ct2Sampled` (`v1_arm_ct2_sampled_bc0_ok`) -/

section Ct2SampledStages
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (env : StateEncEnv onExit pl ctx) (block : BitVec 64 → Nat → SepProp)
  (selfPtr : BitVec 64) {outVecPtr bufPtr : BitVec 64} (dq : Dfrac) {cap extraStack : Nat}
  {rb : MachineRegs} {post : BitVec 64 → SepProp}
include env

private theorem ct2_sampled_at_10e8 {w22 : BitVec 64} (c : V1State.Chunked.Ct2Sampled)
    (curBs outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x88#64).toNat + 0x70 ≤ 2 ^ 64) (hw22 : (w22 + 1#64 == 0#64) = c.sendingCt2.isNone)
    (hfit : curBs.length + (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt2).length ≤ cap)
    (hout : curBs ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt2 = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt2SampledPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x10e8#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x88#64) dq c.sendingCt2 ∗
        OptUnchunkedCt2SentPBOwn block (selfPtr + 0xc0#64) dq c.uc ∗ TailRest) post := by
  rcases c with ⟨uc, sendingCt2⟩
  have hcode := env.code_self; have hac0 : (selfPtr + 0x88#64) + 0x38#64 = selfPtr + 0xc0#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x20 := selfPtr, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx20 hx22 hx27; subst hsp_r hx20 hx22 hx27; rfl]
  sym_steps; dsimp only at hw22 hfit hout; cases sendingCt2 with
  | none =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    rw [encodeOptMessage_none, List.append_nil] at hout; subst hout
    apply reaches_to_frame; refine ⟨_, hk _ (saved144_mk hs.2) rfl, ?_⟩
    dsimp only [ChunkedCt2SampledPBOwn]; rw [hac0]; exact pack_pure_3rd hcp (by sep_perm)
  | some pe =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    rw [encodeOptMessage_some] at hfit hout; subst hout; dsimp only [OptPolyEncoderPBOwn]; sym_steps
    apply reaches_to_frame
    refine ⟨_, v1_tail_poly_enc_1648_ok env (block := block) (selfPtr + 0x88#64) outVecPtr bufPtr dq pe
      cap extraStack curBs rb _
      (OptUnchunkedCt2SentPBOwn block (selfPtr + 0xc0#64) dq uc ∗ TailRest)
      hcode hsp0_al hextra hfit (saved144_mk hs.2) rfl rfl rfl (fun rEnd hsEnd hx27End => ?_), by sep_perm⟩
    apply reaches_to_frame; refine ⟨_, hk rEnd hsEnd hx27End, ?_⟩
    dsimp only [ChunkedCt2SampledPBOwn, OptPolyEncoderPBOwn]; rw [hac0]
    exact pack_pure_3rd hcp (by sep_perm)

private theorem ct2_sampled_at_10d4 {w19 w22 : BitVec 64}
    (u : V1State.Unchunked.Ct2Sent) (sendingCt2 : Option PolynomialEncoder)
    (curBs outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x88#64).toNat + 0x70 ≤ 2 ^ 64)
    (hup : (selfPtr + 0xc0#64).toNat + 0x38 ≤ 2 ^ 64)
    (hw19_1 : (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hw22 : (w22 + 1#64 == 0#64) = sendingCt2.isNone)
    (hfit : curBs.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2).length ≤ cap)
    (hout : curBs ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2 = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = selfPtr + 0xc0#64) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt2SampledPBOwn block (selfPtr + 0x88#64) dq ⟨some u, sendingCt2⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x10d4#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x88#64) dq sendingCt2 ∗
        OptProtoAuthenticatorOwn block (selfPtr + 0xc0#64) dq u.auth ∗
        ptsToU64 (selfPtr + 0xf0#64) dq u.epoch ∗ TailRest) post := by
  rcases u with ⟨epoch, auth⟩
  have hcode := env.code_self; have hv10e4 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x10e4)
  have haf0 : (selfPtr + 0xc0#64) + 0x30#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r =
      { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xc0#64, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx22 hx27; subst hsp_r hx19 hx20 hx21 hx22 hx27; rfl]
  sym_steps; dsimp only at hw19_1 hfit hout; cases auth with
  | none =>
    dsimp only [Option.isNone] at hw19_1; sym_branch hbr
    rw [encodeOptMessage_none, List.append_nil] at hout; rw [encodeOptMessage_none, List.length_nil] at hfit
    apply reaches_to_frame
    refine ⟨_, ct2_sampled_at_10e8 env block selfPtr dq ⟨some ⟨epoch, none⟩, sendingCt2⟩ curBs outBs _ TailRest
      hsp0_al hextra hcp hw22 (by dsimp only; omega) hout (saved144_mk hs.2) rfl rfl rfl hk, ?_⟩
    dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]; rw [haf0]
    exact pack_pure_4th hup (by sep_perm)
  | some a =>
    dsimp only [Option.isNone] at hw19_1; sym_branch hbr
    rw [encodeOptMessage_some] at hfit hout; dsimp only [OptProtoAuthenticatorOwn]; sym_steps
    sym_call (prost_msg_encode_authenticator_ok block (selfPtr + 0xc0#64)
      (rb.sp - 144#64 + 0x18#64) bufPtr dq a cap curBs env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
    apply reaches_to_frame
    refine ⟨_, ct2_sampled_at_10e8 env block selfPtr dq ⟨some ⟨epoch, some a⟩, sendingCt2⟩
      (curBs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) outBs _ TailRest
      hsp0_al hextra hcp hw22 (by dsimp only; rw [List.length_append]; omega) hout
      (saved144_mk (simd144_call hs.2 hcs)) rfl rfl rfl hk, ?_⟩
    dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn, OptProtoAuthenticatorOwn]
    rw [haf0]; exact pack_pure_4th hup (by sep_perm)

set_option maxHeartbeats 350000 in
private theorem ct2_sampled_at_10a0 {w19 w22 : BitVec 64}
    (u : V1State.Unchunked.Ct2Sent) (sendingCt2 : Option PolynomialEncoder)
    (bs3 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x70 ≤ 2 ^ 64)
    (hw19_1 : (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hw22 : (w22 + 1#64 == 0#64) = sendingCt2.isNone)
    (hfit3 : bs3.length + (encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2).length ≤ cap)
    (hout3 : bs3 ++ encodeUint64Field 1#32 u.epoch ++
      encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2 = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = selfPtr + 0xc0#64) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt2SampledPBOwn block (selfPtr + 0x88#64) dq ⟨some u, sendingCt2⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x10a0#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs3 ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x88#64) dq sendingCt2 ∗
        UnchunkedCt2SentPBOwn block (selfPtr + 0xc0#64) dq u ∗ TailRest) post := by
  have hcode := env.code_self; have hv10d0 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x10d0)
  have haf0 : (selfPtr + 0xc0#64) + 0x30#64 = selfPtr + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r =
      { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xc0#64, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx22 hx27; subst hsp_r hx19 hx20 hx21 hx22 hx27; rfl]
  sym_open_inv UnchunkedCt2SentPBOwn as ⟨hup⟩; rw [haf0]; sym_steps; sym_branch hcbz
  · have hep0 : u.epoch = 0#64 := by simpa using hcbz
    rw [hep0, encodeUint64Field_zero, List.append_nil] at hout3; rw [hep0, encodeUint64Field_zero] at hfit3
    exact reaches_to_frame ⟨_, ct2_sampled_at_10d4 env block selfPtr dq u sendingCt2 bs3 outBs _ TailRest
      hsp0_al hextra hcp hup hw19_1 hw22 (by omega) hout3 (saved144_mk hs.2) rfl rfl rfl rfl rfl hk, by sep_perm⟩
  · have hep_ne : u.epoch ≠ 0#64 := by simpa using hcbz
    have hfit3_assoc : bs3.length + (encodeUint64Field 1#32 u.epoch).length +
        ((encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
         (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2).length) ≤ cap := by omega
    rcases u64Field_split encodeKey_1_varint hep_ne hfit3_assoc with ⟨hep_eq, hfit_ep⟩
    have _ := encodeVarint_len_pos u.epoch
    sep_rw [stateVecCap_open_byte bs3 hvf (by omega)]; sym_steps; sym_branch hcap_ep
    · exact absurd (by simpa using hcap_ep) (bv64_cap_ne_len (by omega) (by omega))
    · sym_steps; sep_rw [stateVecCap_close_byte bs3 0x08#8 hvf (by omega)]
      sym_call (env.enc_varint_ok u.epoch (rb.sp - 144#64 + 0x18#64) bufPtr cap (bs3 ++ [0x08#8]))
      have hd1 := simd144_call hs.2 hcs
      have hout4 : ((bs3 ++ [0x08#8]) ++ encodeVarint u.epoch) ++
          encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
          encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2 = outBs := by
        rw [hep_eq] at hout3; simpa [List.append_assoc] using hout3
      exact reaches_to_frame ⟨_, ct2_sampled_at_10d4 env block selfPtr dq u sendingCt2 _ outBs _ TailRest
        hsp0_al hextra hcp hup hw19_1 hw22
        (by rw [List.length_append, List.length_append, List.length_singleton]; omega)
        hout4 (saved144_mk hd1) rfl rfl rfl rfl rfl hk, by sep_perm⟩

set_option maxHeartbeats 350000 in
private theorem ct2_sampled_at_106c {w19 w22 : BitVec 64}
    (u : V1State.Unchunked.Ct2Sent) (sendingCt2 : Option PolynomialEncoder)
    (bs2 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x70 ≤ 2 ^ 64)
    (hw1_u : (w19 + 1#64 == 0#64) = u.auth.isNone) (hw22 : (w22 + 1#64 == 0#64) = sendingCt2.isNone)
    (hfit2 : bs2.length + (encodeMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2).length ≤ cap)
    (hout2 : bs2 ++ encodeMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2 = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = selfPtr + 0xc0#64) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt2SampledPBOwn block (selfPtr + 0x88#64) dq ⟨some u, sendingCt2⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x106c#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x88#64) dq sendingCt2 ∗
        UnchunkedCt2SentPBOwn block (selfPtr + 0xc0#64) dq u ∗ TailRest) post := by
  have hcode := env.code_self; have hv1094 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1094)
  have hv109c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x109c)
  have hm_fit : bs2.length + (encodeMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u).length ≤ cap := by omega
  rcases msg_wrap_split V1State.Unchunked.Ct2Sent.encodeRaw u bs2 encodeKey_1_lenDelim hm_fit
    with ⟨hum_eq, hbs2_1, hbs2_v, _hbs3_raw⟩
  rw [List.length_append, List.length_singleton] at hbs2_v
  have hu_len : V1State.Unchunked.Ct2Sent.encodedLen u = (V1State.Unchunked.Ct2Sent.encodeRaw u).length := rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r =
      { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xc0#64, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx22 hx27; subst hsp_r hx19 hx20 hx21 hx22 hx27; rfl]
  sep_rw [stateVecCap_open_byte bs2 hvf hbs2_1]; sym_steps; sym_branch hcap_eq
  · exact absurd (by simpa using hcap_eq) (bv64_cap_ne_len (by omega) (by omega))
  · sym_steps; sep_rw [stateVecCap_close_byte bs2 0x0a#8 hvf hbs2_1]
    sym_call (enc_len_uc_ct2_sent_ok block (selfPtr + 0xc0#64) dq u env.ctx_len)
    have hd1 := simd144_call hs.2 hcs
    sym_open_inv as ⟨hx0_1⟩; sym_steps
    conv => arg 3; arg 2; arg 1; rw [hx0_1, hu_len]
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodeRaw u).length)
      (rb.sp - 144#64 + 0x18#64) bufPtr cap (bs2 ++ [0x0a#8]))
    have hd2 := simd144_call hd1 hcs
    have hu_def : V1State.Unchunked.Ct2Sent.encodeRaw u =
        encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := rfl
    have hout3 : ((bs2 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodeRaw u).length)) ++
        encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2 = outBs := by
      rw [hum_eq] at hout2; nth_rw 2 [hu_def] at hout2; simpa [List.append_assoc] using hout2
    have hfit3 : ((bs2 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct2Sent.encodeRaw u).length)).length +
        (encodeUint64Field 1#32 u.epoch).length +
        (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
        (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2).length ≤ cap := by
      rw [List.length_append, List.length_append, List.length_singleton]
      rw [hum_eq] at hfit2; nth_rw 2 [hu_def] at hfit2
      simp only [List.length_append, List.length_singleton] at hfit2; omega
    exact reaches_to_frame ⟨_, ct2_sampled_at_10a0 env block selfPtr dq u sendingCt2 _ outBs _ TailRest
      hsp0_al hextra hvf hcap62 hcp hw1_u hw22 hfit3 hout3 (saved144_mk hd2) rfl rfl rfl rfl rfl hk, by sep_perm⟩

private theorem ct2_sampled_at_1064 {w19 w22 : BitVec 64} (c : V1State.Chunked.Ct2Sampled)
    (bs2 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x70 ≤ 2 ^ 64)
    (hw19_2 : (w19 + 2#64 == 0#64) = c.uc.isNone)
    (hw19_1 : ∀ u, c.uc = some u → (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hw22 : (w22 + 1#64 == 0#64) = c.sendingCt2.isNone)
    (hfit_inner : bs2.length + (V1State.Chunked.Ct2Sampled.encodeRaw c).length ≤ cap)
    (hout2 : bs2 ++ encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt2 = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = selfPtr + 0xc0#64) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt2SampledPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1064#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x88#64) dq c.sendingCt2 ∗
        OptUnchunkedCt2SentPBOwn block (selfPtr + 0xc0#64) dq c.uc ∗ TailRest) post := by
  rcases c with ⟨uc, sendingCt2⟩
  have hcode := env.code_self
  have hraw_len : (V1State.Chunked.Ct2Sampled.encodeRaw ⟨uc, sendingCt2⟩).length =
      (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2).length := by
    unfold V1State.Chunked.Ct2Sampled.encodeRaw; exact List.length_append
  have hfit2 : bs2.length + (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2).length ≤ cap := by omega
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r =
      { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xc0#64, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx22 hx27; subst hsp_r hx19 hx20 hx21 hx22 hx27; rfl]
  sym_steps; dsimp only at hw19_2 hw19_1 hw22 hout2; cases uc with
  | none =>
    dsimp only [Option.isNone] at hw19_2; sym_branch hbr_uc
    rw [encodeOptMessage_none, List.append_nil] at hout2; rw [encodeOptMessage_none, List.length_nil] at hfit2
    exact reaches_to_frame ⟨_, ct2_sampled_at_10e8 env block selfPtr dq ⟨none, sendingCt2⟩ bs2 outBs _ TailRest
      hsp0_al hextra hcp hw22 (by dsimp only; omega) hout2 (saved144_mk hs.2) rfl rfl rfl hk, by sep_perm⟩
  | some u =>
    dsimp only [Option.isNone] at hw19_2; have hw1_u := hw19_1 u rfl
    sym_branch hbr_uc; rw [encodeOptMessage_some] at hfit2 hout2; dsimp only [OptUnchunkedCt2SentPBOwn]
    exact reaches_to_frame ⟨_, ct2_sampled_at_106c env block selfPtr dq u sendingCt2 bs2 outBs _ TailRest
      hsp0_al hextra hvf hcap62 hcp hw1_u hw22 hfit2 hout2
      (saved144_mk hs.2) rfl rfl rfl rfl rfl hk, by sep_perm⟩

private theorem ct2_sampled_at_1054 {w19 w22 : BitVec 64} (c : V1State.Chunked.Ct2Sampled)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x70 ≤ 2 ^ 64)
    (hw19_2 : (w19 + 2#64 == 0#64) = c.uc.isNone)
    (hw19_1 : ∀ u, c.uc = some u → (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hw22 : (w22 + 1#64 == 0#64) = c.sendingCt2.isNone)
    (hfit_var : bs1.length + (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw c).length)).length ≤ cap)
    (hfit_inner : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw c).length)).length +
      (V1State.Chunked.Ct2Sampled.encodeRaw c).length ≤ cap)
    (hout : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw c).length)) ++
      V1State.Chunked.Ct2Sampled.encodeRaw c = outBs)
    (hs : SavedRegs144 rb r)
    (hx8 : r.x8 = BitVec.ofNat 64 (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt2).length)
    (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx21 : r.x21 = selfPtr + 0xc0#64) (hx22 : r.x22 = w22)
    (hx23 : r.x23 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 c.uc).length)
    (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt2SampledPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1054#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x88#64) dq c.sendingCt2 ∗
        OptUnchunkedCt2SentPBOwn block (selfPtr + 0xc0#64) dq c.uc ∗ TailRest) post := by
  have hcode := env.code_self; have hv1060 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1060)
  have hraw_def : V1State.Chunked.Ct2Sampled.encodeRaw c =
      encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt2 := rfl
  have hraw_len : (V1State.Chunked.Ct2Sampled.encodeRaw c).length =
      (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 c.uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt2).length := by rw [hraw_def, List.length_append]
  have hsp_r := hs.1
  have hr_eq : r = { r with
      sp := rb.sp - 144#64, x8 := BitVec.ofNat 64 (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt2).length,
      x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xc0#64, x22 := w22,
      x23 := BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 c.uc).length,
      x27 := outVecPtr } := by
    cases r; dsimp at hsp_r hx8 hx19 hx20 hx21 hx22 hx23 hx27; subst hsp_r hx8 hx19 hx20 hx21 hx22 hx23 hx27; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  sym_steps; sym_branch hhs
  · exact False.elim (adds_opt_hs_false (by omega) hhs)
  · sym_steps; conv => arg 3; arg 2; arg 1; rw [ofNat_add_comm_eq, ← hraw_len]
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw c).length)
      (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1)
    have hd1 := simd144_call hs.2 hcs
    have hout2 : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw c).length)) ++
        encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 c.uc ++
        encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt2 = outBs := by
      rw [List.append_assoc, ← hraw_def]; exact hout
    exact reaches_to_frame ⟨_, ct2_sampled_at_1064 env block selfPtr dq c _ outBs _ TailRest
      hsp0_al hextra hvf hcap62 hcp hw19_2 hw19_1 hw22 hfit_inner hout2 (saved144_mk hd1)
      rfl rfl rfl rfl rfl hk, by sep_perm⟩

set_option maxHeartbeats 350000 in
private theorem ct2_sampled_at_db8 {w19 : BitVec 64} (c : V1State.Chunked.Ct2Sampled)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x70 ≤ 2 ^ 64)
    (hw19_2 : (w19 + 2#64 == 0#64) = c.uc.isNone)
    (hw19_1 : ∀ u, c.uc = some u → (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hfit_var : bs1.length + (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw c).length)).length ≤ cap)
    (hfit_inner : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw c).length)).length +
      (V1State.Chunked.Ct2Sampled.encodeRaw c).length ≤ cap)
    (hout : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw c).length)) ++
      V1State.Chunked.Ct2Sampled.encodeRaw c = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx21 : r.x21 = selfPtr + 0xc0#64)
    (hx23 : r.x23 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 c.uc).length)
    (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt2SampledPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xdb8#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x88#64) dq c.sendingCt2 ∗
        OptUnchunkedCt2SentPBOwn block (selfPtr + 0xc0#64) dq c.uc ∗ TailRest) post := by
  rcases c with ⟨uc, sendingCt2⟩
  have hcode := env.code_self; have hvdc8 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xdc8)
  have hsc_bd : (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2).length ≤ cap := by
    have : (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 sendingCt2).length ≤
        (V1State.Chunked.Ct2Sampled.encodeRaw ⟨uc, sendingCt2⟩).length := by
      unfold V1State.Chunked.Ct2Sampled.encodeRaw; dsimp only; rw [List.length_append]; omega
    omega
  have hsp_r := hs.1
  have hr_eq : r = { r with
      sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xc0#64,
      x23 := BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 uc).length,
      x27 := outVecPtr } := by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx23 hx27; subst hsp_r hx19 hx20 hx21 hx23 hx27; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  refine reaches_peek_optPolyEncoder (selfPtr + 0x88#64) dq sendingCt2
    (by sep_frame; exact Entails.rfl) fun w22 _rest hw22 hrep => ?_
  sym_steps; sep_rw [hrep]; cases sendingCt2 with
  | none =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    sym_steps to 0x1054; apply reaches_to_frame
    refine ⟨_, ct2_sampled_at_1054 env block selfPtr dq ⟨uc, none⟩ bs1 outBs _ TailRest
      hsp0_al hextra hvf hcap62 hcp hw19_2 hw19_1 hw22 hfit_var hfit_inner hout (saved144_mk hs.2)
      rfl rfl rfl rfl rfl rfl rfl hk, by sep_perm⟩
  | some pe =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    rw [encodeOptMessage_some] at hsc_bd; dsimp only [OptPolyEncoderPBOwn]
    have hm_pe := encodeMessage_length PolynomialEncoder.encodeRaw 2#32 pe ⟨by decide, by decide⟩
    have hpe_len : PolynomialEncoder.encodedLen pe = (PolynomialEncoder.encodeRaw pe).length := rfl
    sym_steps; sym_call (enc_len_poly_encoder_ok block (selfPtr + 0x88#64) dq pe env.ctx_len)
    have hd1 := simd144_call hs.2 hcs
    sym_open_inv as ⟨hx0_1⟩; sym_steps; sym_branch hhi
    · apply reaches_to_frame
      refine ⟨_, ct2_sampled_at_1054 env block selfPtr dq ⟨uc, some pe⟩ bs1 outBs _ TailRest
        hsp0_al hextra hvf hcap62 hcp hw19_2 hw19_1 hw22 hfit_var hfit_inner hout (saved144_mk hd1)
        ?_ rfl rfl rfl rfl rfl rfl hk, ?_⟩
      · dsimp only [encodeOptMessage]; rw [hx0_1, hpe_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_pe]
      · dsimp only [OptPolyEncoderPBOwn]; sep_perm
    · rw [hx0_1, hpe_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hhi
      exact False.elim (msg_wrap_hi_false (by omega) hhi)

private theorem ct2_sampled_at_d88 {w19 : BitVec 64}
    (u : V1State.Unchunked.Ct2Sent) (sendingCt2 : Option PolynomialEncoder)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x70 ≤ 2 ^ 64)
    (hw19_2 : (w19 + 2#64 == 0#64) = false)
    (hw19_1 : ∀ u', (some u : Option _) = some u' → (w19 + 1#64 == 0#64) = u'.auth.isNone)
    (huc_bd : (encodeMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u).length ≤ cap)
    (hfit_var : bs1.length +
      (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw ⟨some u, sendingCt2⟩).length)).length ≤ cap)
    (hfit_inner : (bs1 ++
      encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw ⟨some u, sendingCt2⟩).length)).length +
      (V1State.Chunked.Ct2Sampled.encodeRaw ⟨some u, sendingCt2⟩).length ≤ cap)
    (hout : (bs1 ++
      encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw ⟨some u, sendingCt2⟩).length)) ++
      V1State.Chunked.Ct2Sampled.encodeRaw ⟨some u, sendingCt2⟩ = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = selfPtr + 0xc0#64) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedCt2SampledPBOwn block (selfPtr + 0x88#64) dq ⟨some u, sendingCt2⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xd88#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x88#64) dq sendingCt2 ∗
        UnchunkedCt2SentPBOwn block (selfPtr + 0xc0#64) dq u ∗ TailRest) post := by
  have hcode := env.code_self; have hvd8c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xd8c)
  have hm_u := encodeMessage_length V1State.Unchunked.Ct2Sent.encodeRaw 1#32 u ⟨by decide, by decide⟩
  have hu_len : V1State.Unchunked.Ct2Sent.encodedLen u = (V1State.Unchunked.Ct2Sent.encodeRaw u).length := rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r =
      { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xc0#64, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx27; subst hsp_r hx19 hx20 hx21 hx27; rfl]
  sym_steps; sym_call (enc_len_uc_ct2_sent_ok block (selfPtr + 0xc0#64) dq u env.ctx_len)
  have hd1 := simd144_call hs.2 hcs
  sym_open_inv as ⟨hx0_1⟩; sym_steps; sym_branch hls
  · rw [hx0_1, hu_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hls
    exact False.elim (msg_wrap_ls_false (by omega) hls)
  · apply reaches_to_frame
    refine ⟨_, ct2_sampled_at_db8 env block selfPtr dq ⟨some u, sendingCt2⟩ bs1 outBs _ TailRest
      hsp0_al hextra hvf hcap62 hcp hw19_2 hw19_1 hfit_var hfit_inner hout (saved144_mk hd1)
      rfl rfl rfl ?_ rfl hk, ?_⟩
    · dsimp only [encodeOptMessage]; rw [hx0_1, hu_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_u]
    · dsimp only [OptUnchunkedCt2SentPBOwn]; sep_perm

end Ct2SampledStages

/-- Jump-table arm `+0xbc0`: `V1State.InnerState.ct2Sampled`. -/
theorem v1_arm_ct2_sampled_bc0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.Ct2Sampled) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (_hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (_hself_al : selfPtr.toNat % 8 = 0) (_hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.ct2Sampled c)⟩).length ≤ cap)
    (hcap62 : cap < 2 ^ 62) (_hw0 : V1Word0Spec ⟨some (.ct2Sampled c)⟩ v1Word0) (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (_hx21 : r0.x21 = selfPtr + 0x80#64)
    (hx27 : r0.x27 = outVecPtr) (_hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.ct2Sampled c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct2Sampled c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xbc0#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ct2Sampled c)⟩ ∗ Frame) post := by
  rcases c with ⟨uc, sendingCt2⟩
  have hcode := env.code_self
  have hac0 : (selfPtr + 0x88#64) + 0x38#64 = selfPtr + 0xc0#64 := by rw [BitVec.add_assoc]; rfl
  rcases msg_wrap_split V1State.Chunked.Ct2Sampled.encodeRaw ⟨uc, sendingCt2⟩ curBs encodeKey_11_lenDelim hfit
    with ⟨hv1_eq, hfit1, hfit_var, hfit_inner⟩
  have hout : ((curBs ++ [0x5a#8]) ++
      encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct2Sampled.encodeRaw ⟨uc, sendingCt2⟩).length)) ++
      V1State.Chunked.Ct2Sampled.encodeRaw ⟨uc, sendingCt2⟩ =
      curBs ++ V1State.encodeRaw ⟨some (.ct2Sampled ⟨uc, sendingCt2⟩)⟩ := by
    change _ = curBs ++ encodeMessage V1State.Chunked.Ct2Sampled.encodeRaw 11#32 ⟨uc, sendingCt2⟩
    rw [hv1_eq]; simp [List.append_assoc]
  have huc_bd : (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 uc).length ≤ cap := by
    have : (encodeOptMessage V1State.Unchunked.Ct2Sent.encodeRaw 1#32 uc).length ≤
        (V1State.Chunked.Ct2Sampled.encodeRaw ⟨uc, sendingCt2⟩).length := by
      unfold V1State.Chunked.Ct2Sampled.encodeRaw; dsimp only; rw [List.length_append]; omega
    omega
  dsimp only [V1StatePBOwn]; refine reaches_open_v1_tagged fun v1Rest hv1Rep => ?_
  rw [self_80_8 selfPtr] at hv1Rep ⊢; sym_open_inv ChunkedCt2SampledPBOwn as ⟨hcp⟩; rw [hac0]
  have hsp_r0 := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 = { r0 with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r0; dsimp at hsp_r0 hx20 hx27; subst hsp_r0 hx20 hx27; rfl]
  have hk_ch : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.ct2Sampled ⟨uc, sendingCt2⟩)⟩) ∗
          ChunkedCt2SampledPBOwn block (selfPtr + 0x88#64) dq ⟨uc, sendingCt2⟩ ∗ (v1Rest ∗ Frame)) post := by
    intro rEnd hsEnd hx27End; apply reaches_to_frame; refine ⟨_, hk rEnd hsEnd hx27End, ?_⟩
    dsimp only [V1StatePBOwn]; rw [self_80_8 selfPtr]; sep_rw [hv1Rep]; sep_perm
  refine reaches_peek_optUcCt2Sent (selfPtr + 0xc0#64) dq uc
    (by sep_frame; exact Entails.rfl) fun w19 _urest hw19_2 hw19_1 hurep => ?_
  sep_rw [stateVecCap_open_byte curBs hvf hfit1]; sym_steps; sym_branch hcap_eq
  · exact absurd (by simpa using hcap_eq) (bv64_cap_ne_len (by omega) (by omega))
  · sym_steps; sep_rw [hurep]; sep_rw [stateVecCap_close_byte curBs 0x5a#8 hvf hfit1]
    cases uc with
    | none =>
      dsimp only [Option.isNone] at hw19_2; sym_branch hne2
      · exact absurd (by simpa using hw19_2) (by simpa using hne2)
      · sym_steps to 0xdb8; apply reaches_to_frame
        refine ⟨_, ct2_sampled_at_db8 env block selfPtr dq ⟨none, sendingCt2⟩ (curBs ++ [0x5a#8]) _ _ (v1Rest ∗ Frame)
          hsp0_al hextra hvf hcap62 hcp hw19_2 hw19_1 hfit_var hfit_inner hout (saved144_mk hs0.2)
          rfl rfl rfl rfl rfl hk_ch, by sep_perm⟩
    | some u =>
      dsimp only [Option.isNone] at hw19_2; sym_branch hne2
      · rw [encodeOptMessage_some] at huc_bd; dsimp only [OptUnchunkedCt2SentPBOwn]
        exact reaches_to_frame ⟨_, ct2_sampled_at_d88 env block selfPtr dq u sendingCt2 (curBs ++ [0x5a#8]) _ _
          (v1Rest ∗ Frame) hsp0_al hextra hvf hcap62 hcp hw19_2 hw19_1 huc_bd hfit_var hfit_inner hout
          (saved144_mk hs0.2) rfl rfl rfl rfl hk_ch, by sep_perm⟩
      · exact absurd (by simpa using hne2) (by simpa using hw19_2)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1B1
