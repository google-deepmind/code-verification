/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CHr

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` `HeaderReceived` Arm (`ProtoEncodeStateV1C`)

Proves `v1_arm_header_recv_b5c_ok` (`idx = 6`, `+0xb5c`, `V1State.InnerState.headerReceived`) for
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1C

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 StackBelow regsOwn Reaches
  sepConj_mono_left sepConj_mono_right sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeMessage encodeOptMessage)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptPolyDecoderPBOwn OptUnchunkedHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecAtom veneer_none_of_all SpqrByteVecCapOwn encodeMessage_length
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeDynTagCapSpec_frameX16 prostMsgEncodeDynTagCapSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (
  ubfm_lsr6 hw_clz_lsr6_eq_varintLen msg_wrap_eq
  enc_len_poly_decoder_ok enc_len_uc_header_recv_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop (msg_wrap_hi_false)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  bv64_ofNat_add adds_hs_false VecCapFacts
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (prost_msg_encode_poly_decoder_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  StateEncEnv V1Word0Spec SavedRegs144 encodeKey_7_lenDelim
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CBase (
  savedRegs144_upd savedRegs144_after reaches_to_frame
  reaches_restore_head reaches_restore_head2 reaches_unpeek_at_head reaches_rw_in_ctx
  reaches_open_exists_any reaches_open_pure_in_ctx bv64_cap_ne_len
  stateVecCap_open_byte stateVecCap_close_byte
  reaches_peek_optPolyDec_cmn1 reaches_peek_optUcHeaderRecv_cmn1
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CHr (hr_uc_1350)

attribute [local simp]
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeDynTagCapSpec_frameX16 prostMsgEncodeDynTagCapSpec_frameX30

private theorem hr_tail_143c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wDec0 : BitVec 64) (dq : Dfrac)
    (optDec : Option PolynomialDecoder) (cap extraStack : Nat)
    (curBs outBs : List (BitVec 8)) (rb r3 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hwDec0 : (wDec0 + 1#64 == 0#64) = optDec.isNone)
    (hfit : curBs.length + (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 optDec).length ≤ cap)
    (hout : curBs ++ encodeOptMessage PolynomialDecoder.encodeRaw 2#32 optDec = outBs)
    (hs3 : SavedRegs144 rb r3)
    (hx19 : r3.x19 = wDec0) (hx21 : r3.x21 = selfPtr + 0xd8#64) (hx27 : r3.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          OptPolyDecoderPBOwn block (selfPtr + 0xd8#64) dq optDec ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x143c#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptPolyDecoderPBOwn block (selfPtr + 0xd8#64) dq optDec ∗ Rest) post := by
  have hcode := env.code_self
  have hv1450 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1450)
  have hsp := hs3.1
  conv => arg 3; arg 2; arg 1; rw [show r3 =
    { r3 with sp := rb.sp - 144#64, x19 := wDec0, x21 := selfPtr + 0xd8#64, x27 := outVecPtr } by
    cases r3; dsimp at hsp hx19 hx21 hx27; subst hsp hx19 hx21 hx27; rfl]
  sym_steps; sym_branch hcmn_end
  · cases hdec : optDec with
    | none =>
      rw [hdec] at hout; dsimp only [encodeOptMessage] at hout; rw [List.append_nil] at hout; subst hout
      exact reaches_to_frame ⟨_, hk _ (savedRegs144_upd hs3) rfl, by rw [hdec]; sep_perm⟩
    | some _ =>
      exfalso; simp [hdec] at hcmn_end
  · cases hdec : optDec with
    | none =>
      exfalso; simp [hdec] at hcmn_end
    | some dec =>
      rw [hdec] at hfit hout; dsimp only [encodeOptMessage, OptPolyDecoderPBOwn] at hfit hout ⊢
      sym_steps
      sym_call (prost_msg_encode_poly_decoder_ok block 2#32 (selfPtr + 0xd8#64)
        (rb.sp - 144#64 + 0x18#64) bufPtr dq dec cap curBs
        env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
      have hcs_end := hcs; have hs_end := savedRegs144_after hs3 hcs_end
      sym_steps to 0x710; subst hout
      exact reaches_to_frame ⟨_, hk _ (savedRegs144_upd hs_end) rfl,
        by rw [hdec]; dsimp only [OptPolyDecoderPBOwn]; sep_perm⟩

private theorem hr_outer_1338 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wUc0 wDec0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.HeaderReceived) (cap extraStack : Nat)
    (tagBs outBs : List (BitVec 8)) (rb r2 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hwUc0 : (wUc0 + 1#64 == 0#64) = c.uc.isNone)
    (hwDec0 : (wDec0 + 1#64 == 0#64) = c.receivingEk.isNone)
    (hfit : tagBs.length +
      (encodeVarint (BitVec.ofNat 64
        ((encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc).length +
          (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk).length))).length +
      (encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk).length ≤ cap)
    (hout : tagBs ++
      encodeVarint (BitVec.ofNat 64
        ((encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc).length +
          (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk).length)) ++
      encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk = outBs)
    (hs2 : SavedRegs144 rb r2)
    (hx8 : r2.x8 = BitVec.ofNat 64 (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk).length)
    (hx19 : r2.x19 = wDec0) (hx20 : r2.x20 = selfPtr) (hx21 : r2.x21 = selfPtr + 0xd8#64)
    (hx22 : r2.x22 = wUc0)
    (hx23 : r2.x23 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc).length)
    (hx27 : r2.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
          OptPolyDecoderPBOwn block (selfPtr + 0xd8#64) dq c.receivingEk ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1338#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap tagBs ∗
        OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 0xd8#64) dq c.receivingEk ∗ Rest) post := by
  have hcode := env.code_self
  have hv1344 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1344)
  let f1Len := (encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc).length
  let f2Len := (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk).length
  have hcap63 := hvf.2.1
  have hsp := hs2.1
  conv => arg 3; arg 2; arg 1; rw [show r2 =
    { r2 with sp := rb.sp - 144#64, x8 := BitVec.ofNat 64 f2Len, x19 := wDec0,
              x20 := selfPtr, x21 := selfPtr + 0xd8#64, x22 := wUc0,
              x23 := BitVec.ofNat 64 f1Len, x27 := outVecPtr } by
    cases r2; dsimp [f1Len, f2Len] at hsp hx8 hx19 hx20 hx21 hx22 hx23 hx27 ⊢
    subst hsp hx8 hx19 hx20 hx21 hx22 hx23 hx27; rfl]
  sym_steps; sym_branch hhs_sum
  · exact False.elim (adds_hs_false (a := f2Len) (b := f1Len) (by dsimp [f1Len, f2Len]; omega)
      (by simpa using hhs_sum))
  · sym_steps
    have hsum_eq : BitVec.ofNat 64 f2Len + BitVec.ofNat 64 f1Len = BitVec.ofNat 64 (f1Len + f2Len) := by
      rw [bv64_ofNat_add (by dsimp [f1Len, f2Len]; omega), Nat.add_comm]
    have _ : tagBs.length + (encodeVarint (BitVec.ofNat 64 (f1Len + f2Len))).length ≤ cap := by
      dsimp only [f1Len, f2Len]; omega
    conv => arg 3; arg 2; arg 1; rw [hsum_eq]
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (f1Len + f2Len))
      (rb.sp - 144#64 + 0x18#64) bufPtr cap tagBs)
    have hcs_ov := hcs; have hs_ov := savedRegs144_after hs2 hcs_ov
    let preBs := tagBs ++ encodeVarint (BitVec.ofNat 64 (f1Len + f2Len))
    sym_steps; sym_branch hcmn_uc2
    · cases huc : c.uc with
      | none =>
        have hf1_nil : encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc = [] := by
          rw [huc]; rfl
        exact reaches_to_frame ⟨_, hr_tail_143c (block := block) env selfPtr outVecPtr bufPtr wDec0
          dq c.receivingEk cap extraStack preBs outBs rb _
          (OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗ Rest)
          hsp0_al hextra hwDec0
          (by dsimp only [preBs, f1Len, f2Len]; rw [List.length_append]; omega)
          (by dsimp only [preBs, f1Len, f2Len]; rw [hf1_nil, List.append_nil] at hout; rw [hf1_nil]; exact hout)
          (savedRegs144_upd hs_ov) rfl rfl rfl
          (fun rEnd hsEnd h27E => reaches_to_frame ⟨_, hk rEnd hsEnd h27E, by sep_perm⟩), by rw [huc]; sep_perm⟩
      | some _ =>
        exfalso; simp [huc] at hcmn_uc2
    · cases huc : c.uc with
      | none =>
        exfalso; simp [huc] at hcmn_uc2
      | some u =>
        have hf1_some : encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc =
            encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u := by rw [huc]; rfl
        dsimp only [OptUnchunkedHeaderReceivedPBOwn]
        exact reaches_to_frame ⟨_, hr_uc_1350 (block := block) env selfPtr outVecPtr bufPtr wDec0
          dq u cap extraStack f2Len preBs rb _
          (OptPolyDecoderPBOwn block (selfPtr + 0xd8#64) dq c.receivingEk ∗ Rest)
          hsp0_al hextra hvf
          (by dsimp only [preBs, f1Len, f2Len]; rw [List.length_append, ← hf1_some]; omega)
          (savedRegs144_upd hs_ov) rfl rfl rfl rfl
          (fun r3 hs3 h19_3 h21_3 h27_3 => reaches_to_frame
            ⟨_, hr_tail_143c (block := block) env selfPtr outVecPtr bufPtr wDec0 dq c.receivingEk
              cap extraStack (preBs ++ encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u)
              outBs rb r3 (OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq (some u) ∗ Rest)
              hsp0_al hextra hwDec0
              (by dsimp only [preBs, f1Len, f2Len]; rw [List.length_append, List.length_append, ← hf1_some]; omega)
              (by dsimp only [preBs, f1Len, f2Len]; rw [← hf1_some]; exact hout)
              hs3 h19_3 h21_3 h27_3
              (fun rEnd hsEnd h27E => reaches_to_frame
                ⟨_, hk rEnd hsEnd h27E, by rw [huc]; sep_perm⟩),
              by dsimp only [OptUnchunkedHeaderReceivedPBOwn]; sep_perm⟩), by sep_perm⟩

private theorem hr_dec_f18 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wUc0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.HeaderReceived) (cap extraStack : Nat)
    (tagBs outBs : List (BitVec 8)) (rb r1 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hwUc0 : (wUc0 + 1#64 == 0#64) = c.uc.isNone)
    (hfit : tagBs.length +
      (encodeVarint (BitVec.ofNat 64
        ((encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc).length +
          (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk).length))).length +
      (encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk).length ≤ cap)
    (hout : tagBs ++
      encodeVarint (BitVec.ofNat 64
        ((encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc).length +
          (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk).length)) ++
      encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk = outBs)
    (hs1 : SavedRegs144 rb r1)
    (hx20 : r1.x20 = selfPtr) (hx22 : r1.x22 = wUc0)
    (hx23 : r1.x23 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc).length)
    (hx27 : r1.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
          OptPolyDecoderPBOwn block (selfPtr + 0xd8#64) dq c.receivingEk ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xf18#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap tagBs ∗
        OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 0xd8#64) dq c.receivingEk ∗ Rest) post := by
  have hcode := env.code_self
  have hvf2c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xf2c)
  have hsp := hs1.1
  conv => arg 3; arg 2; arg 1; rw [show r1 =
    { r1 with sp := rb.sp - 144#64, x20 := selfPtr, x22 := wUc0,
              x23 := BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc).length,
              x27 := outVecPtr } by
    cases r1; dsimp at hsp hx20 hx22 hx23 hx27; subst hsp hx20 hx22 hx23 hx27; rfl]
  refine reaches_peek_optPolyDec_cmn1 (selfPtr + 0xd8#64) dq c.receivingEk
    (by sep_frame; exact Entails.rfl) fun wDec0 decRest hwDec0 hrepDec => ?_
  apply reaches_restore_head2
  sym_steps
  refine reaches_unpeek_at_head hrepDec (by sep_frame; exact Entails.rfl) ?_
  sym_branch hcmn_dec
  · cases hdec : c.receivingEk with
    | none =>
      sym_steps to 0x1338
      exact reaches_to_frame ⟨_, hr_outer_1338 (block := block) env selfPtr outVecPtr bufPtr
        wUc0 wDec0 dq c cap extraStack tagBs outBs rb _ Rest
        hsp0_al hextra hvf hwUc0 hwDec0 hfit hout (savedRegs144_upd hs1)
        (by rw [hdec]; rfl) rfl rfl rfl rfl rfl rfl hk, by rw [hdec]; sep_perm⟩
    | some _ =>
      exfalso; simp [hdec] at hcmn_dec
  · cases hdec : c.receivingEk with
    | none =>
      exfalso; simp [hdec] at hcmn_dec
    | some dec =>
      have hm_dec := encodeMessage_length PolynomialDecoder.encodeRaw 2#32 dec ⟨by decide, by decide⟩
      have _ : dec.encodedLen < 2 ^ 63 := by
        have := hvf.2.1; rw [hdec] at hfit
        dsimp only [encodeOptMessage, PolynomialDecoder.encodedLen] at hfit ⊢; omega
      dsimp only [OptPolyDecoderPBOwn]
      sym_steps
      sym_call (enc_len_poly_decoder_ok block (selfPtr + 0xd8#64) dq dec env.ctx_len)
      have hcs_dl := hcs; have hs_dl := savedRegs144_after hs1 hcs_dl
      sym_open_inv as ⟨hx0_dl⟩; (conv => arg 3; arg 2; arg 1; rw [hx0_dl]); sym_steps; sym_branch hhi_dec
      · exact reaches_to_frame ⟨_, hr_outer_1338 (block := block) env selfPtr outVecPtr bufPtr
          wUc0 wDec0 dq c cap extraStack tagBs outBs rb _ Rest
          hsp0_al hextra hvf hwUc0 hwDec0 hfit hout (savedRegs144_upd hs_dl)
          (by rw [hdec]; dsimp only [encodeOptMessage, PolynomialDecoder.encodedLen]; rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_dec])
          rfl rfl rfl rfl rfl rfl hk,
          by rw [hdec]; dsimp only [OptPolyDecoderPBOwn]; sep_perm⟩
      · rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hhi_dec
        have hlen_def : dec.encodedLen = (PolynomialDecoder.encodeRaw dec).length := rfl
        rw [hlen_def] at hhi_dec
        exact False.elim (msg_wrap_hi_false (by
          have := hvf.2.1; rw [hdec] at hfit; dsimp only [encodeOptMessage] at hfit; omega) hhi_dec)

/-- Jump-table arm `idx = 6` (`+0xb5c`): `V1State.InnerState.headerReceived`. -/
theorem v1_arm_header_recv_b5c_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.HeaderReceived) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (_hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (_hself_al : selfPtr.toNat % 8 = 0) (_hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.headerReceived c)⟩).length ≤ cap)
    (_hcap62 : cap < 2 ^ 62)
    (_hw0 : V1Word0Spec ⟨some (.headerReceived c)⟩ v1Word0)
    (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (hx21 : r0.x21 = selfPtr + 0x80#64)
    (hx27 : r0.x27 = outVecPtr) (hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.headerReceived c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.headerReceived c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xb5c#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.headerReceived c)⟩ ∗ Frame) post := by
  have hcode := env.code_self
  have hvb90 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xb90)
  have ha88 : (selfPtr + 0x80#64) + 8#64 = selfPtr + 0x88#64 := by rw [BitVec.add_assoc]; rfl
  have had8 : (selfPtr + 0x88#64) + 0x50#64 = selfPtr + 0xd8#64 := by rw [BitVec.add_assoc]; rfl
  have ha100 : (selfPtr + 0x80#64) + 0x80#64 = selfPtr + 0x100#64 := by rw [BitVec.add_assoc]; rfl
  let f1Bytes := encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 c.uc
  let f2Bytes := encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingEk
  have hout_eq : curBs ++ V1State.encodeRaw ⟨some (.headerReceived c)⟩ =
      (curBs ++ [0x3a#8]) ++ encodeVarint (BitVec.ofNat 64 (f1Bytes.length + f2Bytes.length)) ++
      f1Bytes ++ f2Bytes := by
    dsimp only [V1State.encodeRaw, V1State.InnerState.encode, encodeMessage,
      V1State.Chunked.HeaderReceived.encodeRaw, f1Bytes, f2Bytes]
    rw [encodeKey_7_lenDelim, List.length_append]; simp [List.append_assoc]
  have hfit' : (curBs ++ [0x3a#8]).length +
      (encodeVarint (BitVec.ofNat 64 (f1Bytes.length + f2Bytes.length))).length +
      f1Bytes.length + f2Bytes.length ≤ cap := by
    have h := hfit; rw [← List.length_append, hout_eq] at h
    simp only [List.length_append, List.length_singleton] at h ⊢; omega
  have hsp := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 =
    { r0 with sp := rb.sp - 144#64, x20 := selfPtr, x21 := selfPtr + 0x80#64,
              x27 := outVecPtr, x28 := v1Word0 } by
    cases r0; dsimp at hsp hx20 hx21 hx27 hx28; subst hsp hx20 hx21 hx27 hx28; rfl]
  dsimp only [V1StatePBOwn]
  refine reaches_open_exists_any (by sep_frame; exact Entails.rfl) fun v1Tail => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hv1_pure => ?_
  apply reaches_restore_head
  have hch_open : ChunkedHeaderReceivedPBOwn block ((selfPtr + 0x80#64) + 8#64) dq c ⊢
      ⌜(selfPtr + 0x88#64).toNat + 0x78 ≤ 2 ^ 64⌝ ∗
      OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
      OptPolyDecoderPBOwn block (selfPtr + 0xd8#64) dq c.receivingEk := by
    rw [ha88]; dsimp only [ChunkedHeaderReceivedPBOwn]; rw [had8]; exact Entails.rfl
  refine reaches_rw_in_ctx hch_open (by sep_frame; exact Entails.rfl) ?_
  refine reaches_open_pure_in_ctx ((selfPtr + 0x88#64).toNat + 0x78 ≤ 2 ^ 64)
    (by sep_frame; exact Entails.rfl) fun hch_bnd => ?_
  let v1Fixed := ptsToU64 (selfPtr + 0x80#64) dq 0x8000000000000006#64 ∗
    ptsTo ((selfPtr + 0x80#64) + 0x80#64) dq v1Tail ∗ Frame
  have hpack_v1 :
      (OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyDecoderPBOwn block (selfPtr + 0xd8#64) dq c.receivingEk ∗ v1Fixed) ⊢
      V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.headerReceived c)⟩ ∗ Frame := by
    dsimp only [V1StatePBOwn, ChunkedHeaderReceivedPBOwn, v1Fixed]
    rw [ha88, had8, ha100]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (selfPtr + 0x80#64) dq 0x8000000000000006#64 ∗
        (OptUnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
          OptPolyDecoderPBOwn block (selfPtr + 0xd8#64) dq c.receivingEk) ∗
        ptsTo (selfPtr + 0x100#64) dq v1Tail) ∗ Frame) ?_
    refine sepConj_mono_left Frame (Entails.trans ?_ (sepExists_intro _ v1Tail))
    exact pure_sepConj_intro_left hv1_pure
      (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hch_bnd Entails.rfl)))
  refine reaches_peek_optUcHeaderRecv_cmn1 (selfPtr + 0x88#64) dq c.uc
    (by sep_frame; exact Entails.rfl) fun wUc0 ucRest hwUc0 hrepUc => ?_
  apply reaches_restore_head2
  refine reaches_rw_in_ctx (stateVecCap_open_byte curBs hvf (by simp at hfit'; omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_branch hcap0
  · exact False.elim (Bool.false_ne_true ((bv64_cap_ne_len (by simp at hfit'; omega) hvf.2.1).symm.trans hcap0))
  · sym_steps
    sep_rw [stateVecCap_close_byte curBs 0x3a#8 hvf (by simp at hfit'; omega)]
    apply reaches_restore_head
    refine reaches_unpeek_at_head hrepUc (by sep_frame; exact Entails.rfl) ?_
    sym_branch hcmn_uc
    · cases huc : c.uc with
      | none =>
        sym_steps to 0xf18
        exact reaches_to_frame ⟨_, hr_dec_f18 (block := block) env selfPtr outVecPtr bufPtr wUc0
          dq c cap extraStack (curBs ++ [0x3a#8])
          (curBs ++ V1State.encodeRaw ⟨some (.headerReceived c)⟩) rb _ v1Fixed
          hsp0_al hextra hvf hwUc0 hfit' hout_eq.symm (savedRegs144_upd hs0) rfl rfl
          (by rw [huc]; rfl) rfl
          (fun rEnd hsEnd h27E => reaches_to_frame
            ⟨_, hk rEnd hsEnd h27E, Entails.trans (by sep_perm)
              (sepConj_mono_right _ (sepConj_mono_right _ hpack_v1))⟩),
          by dsimp only [v1Fixed]; rw [huc]; sep_perm⟩
      | some _ =>
        exfalso; simp [huc] at hcmn_uc
    · cases huc : c.uc with
      | none =>
        exfalso; simp [huc] at hcmn_uc
      | some u =>
        have hm_uc := encodeMessage_length V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
        have _ : u.encodedLen < 2 ^ 63 := by
          have := hvf.2.1; dsimp only [f1Bytes] at hfit'; rw [huc] at hfit'
          dsimp only [encodeOptMessage, V1State.Unchunked.HeaderReceived.encodedLen] at hfit' ⊢; omega
        dsimp only [OptUnchunkedHeaderReceivedPBOwn]
        sym_steps
        sym_call (enc_len_uc_header_recv_ok block (selfPtr + 0x88#64) dq u env.ctx_len)
        have hcs_ul := hcs; have hs_ul := savedRegs144_after hs0 hcs_ul
        sym_open_inv as ⟨hx0_ul⟩; (conv => arg 3; arg 2; arg 1; rw [hx0_ul]); sym_steps; sym_branch hhi_uc
        · exact reaches_to_frame ⟨_, hr_dec_f18 (block := block) env selfPtr outVecPtr bufPtr wUc0
            dq c cap extraStack (curBs ++ [0x3a#8])
            (curBs ++ V1State.encodeRaw ⟨some (.headerReceived c)⟩) rb _ v1Fixed
            hsp0_al hextra hvf hwUc0 hfit' hout_eq.symm (savedRegs144_upd hs_ul) rfl rfl
            (by rw [huc]; dsimp only [encodeOptMessage, V1State.Unchunked.HeaderReceived.encodedLen]; rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_uc])
            rfl
            (fun rEnd hsEnd h27E => reaches_to_frame
              ⟨_, hk rEnd hsEnd h27E, Entails.trans (by sep_perm)
                (sepConj_mono_right _ (sepConj_mono_right _ hpack_v1))⟩),
            by dsimp only [v1Fixed]; rw [huc]; dsimp only [OptUnchunkedHeaderReceivedPBOwn]; sep_perm⟩
        · rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hhi_uc
          have hlen_def : u.encodedLen = (V1State.Unchunked.HeaderReceived.encodeRaw u).length := rfl
          rw [hlen_def] at hhi_uc
          exact False.elim (msg_wrap_hi_false (by
            have := hvf.2.1; dsimp only [f1Bytes] at hfit'; rw [huc] at hfit'
            dsimp only [encodeOptMessage] at hfit'; omega) hhi_uc)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1C
