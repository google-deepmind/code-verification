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
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1EBase

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` `EkReceivedCt1Sampled` Arm (`ProtoEncodeStateV1E`)

Proves `v1_arm_ek_recv_ct1_sampled_bfc_ok` (`idx = 8`, `+0xbfc`,
`V1State.InnerState.ekReceivedCt1Sampled`) for `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1E

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 StackBelow regsOwn Reaches
  sepConj_mono_left sepConj_mono_right sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeMessage encodeOptMessage)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptPolyEncoderPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  ChunkedEkReceivedCt1SampledPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecAtom veneer_none_of_all SpqrByteVecCapOwn encodeMessage_length
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeFixedTagCapSpec_frameX16 prostMsgEncodeFixedTagCapSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (
  ubfm_lsr6 hw_clz_lsr6_eq_varintLen msg_wrap_eq
  enc_len_poly_encoder_ok enc_len_uc_ct1_sent_ek_recv_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop (msg_wrap_hi_false)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  bv64_ofNat_add adds_hs_false VecCapFacts
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (prost_msg_encode_poly_encoder_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  StateEncEnv V1Word0Spec SavedRegs144 encodeKey_9_lenDelim
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CBase (
  savedRegs144_upd savedRegs144_after reaches_to_frame
  reaches_restore_head reaches_restore_head2 reaches_unpeek_at_head reaches_rw_in_ctx
  reaches_open_exists_any reaches_open_pure_in_ctx bv64_cap_ne_len
  stateVecCap_open_byte stateVecCap_close_byte
  reaches_peek_optPolyEnc_cmn1 reaches_peek_optUcCt1SentEkRecv_cmn1
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1EBase (ekr_uc_1474)

attribute [local simp]
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeFixedTagCapSpec_frameX16 prostMsgEncodeFixedTagCapSpec_frameX30

private theorem ekr_tail_1638 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wEnc0 : BitVec 64) (dq : Dfrac)
    (optEnc : Option PolynomialEncoder) (cap extraStack : Nat)
    (curBs outBs : List (BitVec 8)) (rb r3 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hwEnc0 : (wEnc0 + 1#64 == 0#64) = optEnc.isNone)
    (hfit : curBs.length + (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 optEnc).length ≤ cap)
    (hout : curBs ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 optEnc = outBs)
    (hs3 : SavedRegs144 rb r3)
    (hx19 : r3.x19 = wEnc0) (hx20 : r3.x20 = selfPtr) (hx27 : r3.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          OptPolyEncoderPBOwn block (selfPtr + 0x108#64) dq optEnc ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1638#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x108#64) dq optEnc ∗ Rest) post := by
  have hcode := env.code_self
  have hv1648 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1648)
  have hsp := hs3.1
  conv => arg 3; arg 2; arg 1; rw [show r3 =
    { r3 with sp := rb.sp - 144#64, x19 := wEnc0, x20 := selfPtr, x27 := outVecPtr } by
    cases r3; dsimp at hsp hx19 hx20 hx27; subst hsp hx19 hx20 hx27; rfl]
  sym_steps; sym_branch hcmn_end
  · cases henc : optEnc with
    | none =>
      rw [henc] at hout; dsimp only [encodeOptMessage] at hout; rw [List.append_nil] at hout; subst hout
      exact reaches_to_frame ⟨_, hk _ (savedRegs144_upd hs3) rfl, by rw [henc]; sep_perm⟩
    | some _ =>
      exfalso; simp [henc] at hcmn_end
  · cases henc : optEnc with
    | none =>
      exfalso; simp [henc] at hcmn_end
    | some enc =>
      rw [henc] at hfit hout; dsimp only [encodeOptMessage, OptPolyEncoderPBOwn] at hfit hout ⊢
      sym_steps
      sym_call (prost_msg_encode_poly_encoder_ok block (selfPtr + 0x108#64)
        (rb.sp - 144#64 + 0x18#64) bufPtr dq enc cap curBs
        env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
      have hcs_end := hcs; have hs_end := savedRegs144_after hs3 hcs_end
      sym_steps to 0x710; subst hout
      exact reaches_to_frame ⟨_, hk _ (savedRegs144_upd hs_end) rfl,
        by rw [henc]; dsimp only [OptPolyEncoderPBOwn]; sep_perm⟩

private theorem ekr_outer_145c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wUc0 wEnc0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.EkReceivedCt1Sampled) (cap extraStack : Nat)
    (tagBs outBs : List (BitVec 8)) (rb r2 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hwUc0 : (wUc0 + 1#64 == 0#64) = c.uc.isNone)
    (hwEnc0 : (wEnc0 + 1#64 == 0#64) = c.sendingCt1.isNone)
    (hfit : tagBs.length +
      (encodeVarint (BitVec.ofNat 64
        ((encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc).length +
          (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1).length))).length +
      (encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1).length ≤ cap)
    (hout : tagBs ++
      encodeVarint (BitVec.ofNat 64
        ((encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc).length +
          (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1).length)) ++
      encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1 = outBs)
    (hs2 : SavedRegs144 rb r2)
    (hx8 : r2.x8 = BitVec.ofNat 64 (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1).length)
    (hx19 : r2.x19 = wEnc0) (hx20 : r2.x20 = selfPtr)
    (hx21 : r2.x21 = wUc0)
    (hx22 : r2.x22 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc).length)
    (hx27 : r2.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
          OptPolyEncoderPBOwn block (selfPtr + 0x108#64) dq c.sendingCt1 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x145c#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap tagBs ∗
        OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x108#64) dq c.sendingCt1 ∗ Rest) post := by
  have hcode := env.code_self
  have hv1468 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1468)
  let f1Len := (encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc).length
  let f2Len := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1).length
  have hcap63 := hvf.2.1
  have hsp := hs2.1
  conv => arg 3; arg 2; arg 1; rw [show r2 =
    { r2 with sp := rb.sp - 144#64, x8 := BitVec.ofNat 64 f2Len, x19 := wEnc0,
              x20 := selfPtr, x21 := wUc0, x22 := BitVec.ofNat 64 f1Len, x27 := outVecPtr } by
    cases r2; dsimp [f1Len, f2Len] at hsp hx8 hx19 hx20 hx21 hx22 hx27 ⊢
    subst hsp hx8 hx19 hx20 hx21 hx22 hx27; rfl]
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
        have hf1_nil : encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc = [] := by
          rw [huc]; rfl
        exact reaches_to_frame ⟨_, ekr_tail_1638 (block := block) env selfPtr outVecPtr bufPtr wEnc0
          dq c.sendingCt1 cap extraStack preBs outBs rb _
          (OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗ Rest)
          hsp0_al hextra hwEnc0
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
        have hf1_some : encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc =
            encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u := by rw [huc]; rfl
        dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
        exact reaches_to_frame ⟨_, ekr_uc_1474 (block := block) env selfPtr outVecPtr bufPtr wEnc0
          dq u cap extraStack f2Len preBs rb _
          (OptPolyEncoderPBOwn block (selfPtr + 0x108#64) dq c.sendingCt1 ∗ Rest)
          hsp0_al hextra hvf
          (by dsimp only [preBs, f1Len, f2Len]; rw [List.length_append, ← hf1_some]; omega)
          (savedRegs144_upd hs_ov) rfl rfl rfl
          (fun r3 hs3 h19_3 h20_3 h27_3 => reaches_to_frame
            ⟨_, ekr_tail_1638 (block := block) env selfPtr outVecPtr bufPtr wEnc0 dq c.sendingCt1
              cap extraStack
              (preBs ++ encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u)
              outBs rb r3
              (OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq (some u) ∗ Rest)
              hsp0_al hextra hwEnc0
              (by dsimp only [preBs, f1Len, f2Len]; rw [List.length_append, List.length_append, ← hf1_some]; omega)
              (by dsimp only [preBs, f1Len, f2Len]; rw [← hf1_some]; exact hout)
              hs3 h19_3 h20_3 h27_3
              (fun rEnd hsEnd h27E => reaches_to_frame
                ⟨_, hk rEnd hsEnd h27E, by rw [huc]; sep_perm⟩),
              by dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]; sep_perm⟩), by sep_perm⟩

private theorem ekr_enc_f60 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wUc0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.EkReceivedCt1Sampled) (cap extraStack : Nat)
    (tagBs outBs : List (BitVec 8)) (rb r1 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hwUc0 : (wUc0 + 1#64 == 0#64) = c.uc.isNone)
    (hfit : tagBs.length +
      (encodeVarint (BitVec.ofNat 64
        ((encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc).length +
          (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1).length))).length +
      (encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1).length ≤ cap)
    (hout : tagBs ++
      encodeVarint (BitVec.ofNat 64
        ((encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc).length +
          (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1).length)) ++
      encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1 = outBs)
    (hs1 : SavedRegs144 rb r1)
    (hx20 : r1.x20 = selfPtr) (hx21 : r1.x21 = wUc0)
    (hx22 : r1.x22 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc).length)
    (hx27 : r1.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
          OptPolyEncoderPBOwn block (selfPtr + 0x108#64) dq c.sendingCt1 ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xf60#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap tagBs ∗
        OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x108#64) dq c.sendingCt1 ∗ Rest) post := by
  have hcode := env.code_self
  have hvf70 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xf70)
  have hsp := hs1.1
  conv => arg 3; arg 2; arg 1; rw [show r1 =
    { r1 with sp := rb.sp - 144#64, x20 := selfPtr, x21 := wUc0,
              x22 := BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc).length,
              x27 := outVecPtr } by
    cases r1; dsimp at hsp hx20 hx21 hx22 hx27; subst hsp hx20 hx21 hx22 hx27; rfl]
  refine reaches_peek_optPolyEnc_cmn1 (selfPtr + 0x108#64) dq c.sendingCt1
    (by sep_frame; exact Entails.rfl) fun wEnc0 encRest hwEnc0 hrepEnc => ?_
  apply reaches_restore_head2
  sym_steps
  refine reaches_unpeek_at_head hrepEnc (by sep_frame; exact Entails.rfl) ?_
  sym_branch hcmn_enc
  · cases henc : c.sendingCt1 with
    | none =>
      sym_steps to 0x145c
      exact reaches_to_frame ⟨_, ekr_outer_145c (block := block) env selfPtr outVecPtr bufPtr
        wUc0 wEnc0 dq c cap extraStack tagBs outBs rb _ Rest
        hsp0_al hextra hvf hwUc0 hwEnc0 hfit hout (savedRegs144_upd hs1)
        (by rw [henc]; rfl) rfl rfl rfl rfl rfl hk, by rw [henc]; sep_perm⟩
    | some _ =>
      exfalso; simp [henc] at hcmn_enc
  · cases henc : c.sendingCt1 with
    | none =>
      exfalso; simp [henc] at hcmn_enc
    | some enc =>
      have hm_enc := encodeMessage_length PolynomialEncoder.encodeRaw 2#32 enc ⟨by decide, by decide⟩
      have _ : enc.encodedLen < 2 ^ 63 := by
        have := hvf.2.1; rw [henc] at hfit
        dsimp only [encodeOptMessage, PolynomialEncoder.encodedLen] at hfit ⊢; omega
      dsimp only [OptPolyEncoderPBOwn]
      sym_steps
      sym_call (enc_len_poly_encoder_ok block (selfPtr + 0x108#64) dq enc env.ctx_len)
      have hcs_el := hcs; have hs_el := savedRegs144_after hs1 hcs_el
      sym_open_inv as ⟨hx0_el⟩; (conv => arg 3; arg 2; arg 1; rw [hx0_el]); sym_steps; sym_branch hhi_enc
      · exact reaches_to_frame ⟨_, ekr_outer_145c (block := block) env selfPtr outVecPtr bufPtr
          wUc0 wEnc0 dq c cap extraStack tagBs outBs rb _ Rest
          hsp0_al hextra hvf hwUc0 hwEnc0 hfit hout (savedRegs144_upd hs_el)
          (by rw [henc]; dsimp only [encodeOptMessage, PolynomialEncoder.encodedLen]; rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_enc])
          rfl rfl rfl rfl rfl hk,
          by rw [henc]; dsimp only [OptPolyEncoderPBOwn]; sep_perm⟩
      · rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hhi_enc
        have hlen_def : enc.encodedLen = (PolynomialEncoder.encodeRaw enc).length := rfl
        rw [hlen_def] at hhi_enc
        exact False.elim (msg_wrap_hi_false (by
          have := hvf.2.1; rw [henc] at hfit; dsimp only [encodeOptMessage] at hfit; omega) hhi_enc)

/-- Jump-table arm `idx = 8` (`+0xbfc`): `V1State.InnerState.ekReceivedCt1Sampled`. -/
theorem v1_arm_ek_recv_ct1_sampled_bfc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.EkReceivedCt1Sampled) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (_hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (_hself_al : selfPtr.toNat % 8 = 0) (_hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.ekReceivedCt1Sampled c)⟩).length ≤ cap)
    (_hcap62 : cap < 2 ^ 62)
    (_hw0 : V1Word0Spec ⟨some (.ekReceivedCt1Sampled c)⟩ v1Word0)
    (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (hx21 : r0.x21 = selfPtr + 0x80#64)
    (hx27 : r0.x27 = outVecPtr) (hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.ekReceivedCt1Sampled c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ekReceivedCt1Sampled c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xbfc#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ekReceivedCt1Sampled c)⟩ ∗ Frame) post := by
  have hcode := env.code_self
  have hvc30 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xc30)
  have ha88 : (selfPtr + 0x80#64) + 8#64 = selfPtr + 0x88#64 := by rw [BitVec.add_assoc]; rfl
  have ha108 : (selfPtr + 0x88#64) + 0x80#64 = selfPtr + 0x108#64 := by rw [BitVec.add_assoc]; rfl
  have ha140 : (selfPtr + 0x80#64) + 0xc0#64 = selfPtr + 0x140#64 := by rw [BitVec.add_assoc]; rfl
  let f1Bytes := encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 c.uc
  let f2Bytes := encodeOptMessage PolynomialEncoder.encodeRaw 2#32 c.sendingCt1
  have hout_eq : curBs ++ V1State.encodeRaw ⟨some (.ekReceivedCt1Sampled c)⟩ =
      (curBs ++ [0x4a#8]) ++ encodeVarint (BitVec.ofNat 64 (f1Bytes.length + f2Bytes.length)) ++
      f1Bytes ++ f2Bytes := by
    dsimp only [V1State.encodeRaw, V1State.InnerState.encode, encodeMessage,
      V1State.Chunked.EkReceivedCt1Sampled.encodeRaw, f1Bytes, f2Bytes]
    rw [encodeKey_9_lenDelim, List.length_append]; simp [List.append_assoc]
  have hfit' : (curBs ++ [0x4a#8]).length +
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
  have hch_open : ChunkedEkReceivedCt1SampledPBOwn block ((selfPtr + 0x80#64) + 8#64) dq c ⊢
      ⌜(selfPtr + 0x88#64).toNat + 0xb8 ≤ 2 ^ 64⌝ ∗
      OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
      OptPolyEncoderPBOwn block (selfPtr + 0x108#64) dq c.sendingCt1 := by
    rw [ha88]; dsimp only [ChunkedEkReceivedCt1SampledPBOwn]; rw [ha108]; exact Entails.rfl
  refine reaches_rw_in_ctx hch_open (by sep_frame; exact Entails.rfl) ?_
  refine reaches_open_pure_in_ctx ((selfPtr + 0x88#64).toNat + 0xb8 ≤ 2 ^ 64)
    (by sep_frame; exact Entails.rfl) fun hch_bnd => ?_
  let v1Fixed := ptsToU64 (selfPtr + 0x80#64) dq 0x8000000000000008#64 ∗
    ptsTo ((selfPtr + 0x80#64) + 0xc0#64) dq v1Tail ∗ Frame
  have hpack_v1 :
      (OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
        OptPolyEncoderPBOwn block (selfPtr + 0x108#64) dq c.sendingCt1 ∗ v1Fixed) ⊢
      V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.ekReceivedCt1Sampled c)⟩ ∗ Frame := by
    dsimp only [V1StatePBOwn, ChunkedEkReceivedCt1SampledPBOwn, v1Fixed]
    rw [ha88, ha108, ha140]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (selfPtr + 0x80#64) dq 0x8000000000000008#64 ∗
        (OptUnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq c.uc ∗
          OptPolyEncoderPBOwn block (selfPtr + 0x108#64) dq c.sendingCt1) ∗
        ptsTo (selfPtr + 0x140#64) dq v1Tail) ∗ Frame) ?_
    refine sepConj_mono_left Frame (Entails.trans ?_ (sepExists_intro _ v1Tail))
    exact pure_sepConj_intro_left hv1_pure
      (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hch_bnd Entails.rfl)))
  refine reaches_peek_optUcCt1SentEkRecv_cmn1 (selfPtr + 0x88#64) dq c.uc
    (by sep_frame; exact Entails.rfl) fun wUc0 ucRest hwUc0 hrepUc => ?_
  apply reaches_restore_head2
  refine reaches_rw_in_ctx (stateVecCap_open_byte curBs hvf (by simp at hfit'; omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_branch hcap0
  · exact False.elim (Bool.false_ne_true ((bv64_cap_ne_len (by simp at hfit'; omega) hvf.2.1).symm.trans hcap0))
  · sym_steps
    sep_rw [stateVecCap_close_byte curBs 0x4a#8 hvf (by simp at hfit'; omega)]
    apply reaches_restore_head
    refine reaches_unpeek_at_head hrepUc (by sep_frame; exact Entails.rfl) ?_
    sym_branch hcmn_uc
    · cases huc : c.uc with
      | none =>
        sym_steps to 0xf60
        exact reaches_to_frame ⟨_, ekr_enc_f60 (block := block) env selfPtr outVecPtr bufPtr wUc0
          dq c cap extraStack (curBs ++ [0x4a#8])
          (curBs ++ V1State.encodeRaw ⟨some (.ekReceivedCt1Sampled c)⟩) rb _ v1Fixed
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
        have hm_uc := encodeMessage_length V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
        have _ : u.encodedLen < 2 ^ 63 := by
          have := hvf.2.1; dsimp only [f1Bytes] at hfit'; rw [huc] at hfit'
          dsimp only [encodeOptMessage, V1State.Unchunked.Ct1SentEkReceived.encodedLen] at hfit' ⊢; omega
        dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
        sym_steps
        sym_call (enc_len_uc_ct1_sent_ek_recv_ok block (selfPtr + 0x88#64) dq u env.ctx_len)
        have hcs_ul := hcs; have hs_ul := savedRegs144_after hs0 hcs_ul
        sym_open_inv as ⟨hx0_ul⟩; (conv => arg 3; arg 2; arg 1; rw [hx0_ul]); sym_steps; sym_branch hhi_uc
        · exact reaches_to_frame ⟨_, ekr_enc_f60 (block := block) env selfPtr outVecPtr bufPtr wUc0
            dq c cap extraStack (curBs ++ [0x4a#8])
            (curBs ++ V1State.encodeRaw ⟨some (.ekReceivedCt1Sampled c)⟩) rb _ v1Fixed
            hsp0_al hextra hvf hwUc0 hfit' hout_eq.symm (savedRegs144_upd hs_ul) rfl rfl
            (by rw [huc]; dsimp only [encodeOptMessage, V1State.Unchunked.Ct1SentEkReceived.encodedLen]; rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_uc])
            rfl
            (fun rEnd hsEnd h27E => reaches_to_frame
              ⟨_, hk rEnd hsEnd h27E, Entails.trans (by sep_perm)
                (sepConj_mono_right _ (sepConj_mono_right _ hpack_v1))⟩),
            by dsimp only [v1Fixed]; rw [huc]; dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]; sep_perm⟩
        · rw [ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hhi_uc
          have hlen_def : u.encodedLen = (V1State.Unchunked.Ct1SentEkReceived.encodeRaw u).length := rfl
          rw [hlen_def] at hhi_uc
          exact False.elim (msg_wrap_hi_false (by
            have := hvf.2.1; dsimp only [f1Bytes] at hfit'; rw [huc] at hfit'
            dsimp only [encodeOptMessage] at hfit'; omega) hhi_uc)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1E
