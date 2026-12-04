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
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1EBytes

/-!
# SPQR v1.6.0 `EkReceivedCt1Sampled` Unchunked Body (`ProtoEncodeStateV1EBase`)

Proves the inlined `unchunked::Ct1SentEkReceived` field encoder (`ekr_uc_1474`, `+0x1474..+0x1638`)
inside `PqRatchetState::encode_to_vec` for `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1EBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsToU64 StackBelow regsOwn Reaches
  sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeUint64Field encodeBytesField encodeMessage encodeOptMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedCt1SentEkReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecAtom veneer_none_of_all SpqrByteVecCapOwn encodeMessage_length
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeFixedTagCapSpec_frameX16 prostMsgEncodeFixedTagCapSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (enc_len_uc_ct1_sent_ek_recv_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  ubfm_eq_true countLeadingZeros64_bitvec_eq_clz
  encodeKey_1_varint encodeKey_1_lenDelim VecCapFacts
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (prost_msg_encode_authenticator_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  StateEncEnv SavedRegs144 encodeUint64Field_zero u64Field_split
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CBase (
  savedRegs144_upd savedRegs144_after reaches_to_frame
  reaches_restore_head reaches_restore_head2 reaches_unpeek_at_head reaches_rw_in_ctx
  bv64_cap_ne_len stateVecCap_open_byte stateVecCap_close_byte reaches_peek_optAuth_cmn1
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1EBytes (
  ekr_es_14f4 ekr_ek_1560 ekr_ct1_15cc
)

attribute [local simp]
  ubfm_eq_true countLeadingZeros64_bitvec_eq_clz
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeFixedTagCapSpec_frameX16 prostMsgEncodeFixedTagCapSpec_frameX30

private theorem reaches_open_ucCt1SentEkRecv {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {P Rest : SepProp}
    {block : BitVec 64 → Nat → SepProp} (selfPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1SentEkReceived) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ UnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗ Rest)
    (hk : ((selfPtr + 0x88#64).toNat + 0x80 ≤ 2 ^ 64) →
      Reaches onExit pc (ctx ∗ regsOwn r ∗
        (SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.es ∗
          SpqrByteVecOwn block (selfPtr + 0xa0#64) dq u.ek ∗
          SpqrByteVecOwn block (selfPtr + 0xb8#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (selfPtr + 0xd0#64) dq u.auth ∗
          ptsToU64 (selfPtr + 0x100#64) dq u.epoch ∗ Rest)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ P) post := by
  have ha0 : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
  have hb8 : (selfPtr + 0x88#64) + 0x30#64 = selfPtr + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
  have hd0 : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
  have h100 : (selfPtr + 0x88#64) + 0x78#64 = selfPtr + 0x100#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r) hextract)) ?_
  dsimp only [UnchunkedCt1SentEkReceivedPBOwn]; rw [ha0, hb8, hd0, h100]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜(selfPtr + 0x88#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn r ∗
        (SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.es ∗
          SpqrByteVecOwn block (selfPtr + 0xa0#64) dq u.ek ∗
          SpqrByteVecOwn block (selfPtr + 0xb8#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (selfPtr + 0xd0#64) dq u.auth ∗
          ptsToU64 (selfPtr + 0x100#64) dq u.epoch ∗ Rest))) ?_
  exact Reaches.pure_left hk

private theorem ucCt1SentEkRecv_pack {block : BitVec 64 → Nat → SepProp}
    (selfPtr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.Ct1SentEkReceived)
    (hbnd : (selfPtr + 0x88#64).toNat + 0x80 ≤ 2 ^ 64) :
    (SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.es ∗
      SpqrByteVecOwn block (selfPtr + 0xa0#64) dq u.ek ∗
      SpqrByteVecOwn block (selfPtr + 0xb8#64) dq u.ct1 ∗
      OptProtoAuthenticatorOwn block (selfPtr + 0xd0#64) dq u.auth ∗
      ptsToU64 (selfPtr + 0x100#64) dq u.epoch) ⊢
      UnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq u := by
  have ha0 : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
  have hb8 : (selfPtr + 0x88#64) + 0x30#64 = selfPtr + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
  have hd0 : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
  have h100 : (selfPtr + 0x88#64) + 0x78#64 = selfPtr + 0x100#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [UnchunkedCt1SentEkReceivedPBOwn]; rw [ha0, hb8, hd0, h100]
  exact pure_sepConj_intro_left hbnd Entails.rfl

private theorem ekr_vecs_14f4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wEnc0 : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1SentEkReceived) (optAuth : Option ProtoAuthenticator)
    (cap extraStack rem : Nat) (curBs outBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (huc_bnd : (selfPtr + 0x88#64).toNat + 0x80 ≤ 2 ^ 64)
    (ha_eq : u.auth = optAuth)
    (hfit : curBs.length + (encodeBytesField 3#32 u.es).length +
      (encodeBytesField 4#32 u.ek).length + (encodeBytesField 5#32 u.ct1).length + rem ≤ cap)
    (hout : curBs ++ encodeBytesField 3#32 u.es ++
      encodeBytesField 4#32 u.ek ++ encodeBytesField 5#32 u.ct1 = outBs)
    (hs0 : SavedRegs144 rb r0)
    (hx19 : r0.x19 = wEnc0) (hx20 : r0.x20 = selfPtr) (hx27 : r0.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wEnc0 → rEnd.x20 = selfPtr → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1638#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          UnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x14f4#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.es ∗
        SpqrByteVecOwn block (selfPtr + 0xa0#64) dq u.ek ∗
        SpqrByteVecOwn block (selfPtr + 0xb8#64) dq u.ct1 ∗
        OptProtoAuthenticatorOwn block (selfPtr + 0xd0#64) dq optAuth ∗
        ptsToU64 (selfPtr + 0x100#64) dq u.epoch ∗ Rest) post := by
  exact reaches_to_frame ⟨_, ekr_es_14f4 (block := block) env selfPtr outVecPtr bufPtr wEnc0
    dq u.es cap extraStack ((encodeBytesField 4#32 u.ek).length + (encodeBytesField 5#32 u.ct1).length + rem)
    curBs rb r0
    (SpqrByteVecOwn block (selfPtr + 0xa0#64) dq u.ek ∗
      SpqrByteVecOwn block (selfPtr + 0xb8#64) dq u.ct1 ∗
      OptProtoAuthenticatorOwn block (selfPtr + 0xd0#64) dq optAuth ∗
      ptsToU64 (selfPtr + 0x100#64) dq u.epoch ∗ Rest)
    hsp0_al hextra hvf (by omega) hs0 hx19 hx20 hx27
    (fun r1 hs1 h19_1 h20_1 h27_1 => reaches_to_frame
      ⟨_, ekr_ek_1560 (block := block) env selfPtr outVecPtr bufPtr wEnc0 dq u.ek cap extraStack
        ((encodeBytesField 5#32 u.ct1).length + rem) (curBs ++ encodeBytesField 3#32 u.es) rb r1
        (SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.es ∗
          SpqrByteVecOwn block (selfPtr + 0xb8#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (selfPtr + 0xd0#64) dq optAuth ∗
          ptsToU64 (selfPtr + 0x100#64) dq u.epoch ∗ Rest)
        hsp0_al hextra hvf (by rw [List.length_append]; omega) hs1 h19_1 h20_1 h27_1
        (fun r2 hs2 h19_2 h20_2 h27_2 => reaches_to_frame
          ⟨_, ekr_ct1_15cc (block := block) env selfPtr outVecPtr bufPtr wEnc0 dq u.ct1 cap extraStack
            rem ((curBs ++ encodeBytesField 3#32 u.es) ++ encodeBytesField 4#32 u.ek) rb r2
            (SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.es ∗
              SpqrByteVecOwn block (selfPtr + 0xa0#64) dq u.ek ∗
              OptProtoAuthenticatorOwn block (selfPtr + 0xd0#64) dq optAuth ∗
              ptsToU64 (selfPtr + 0x100#64) dq u.epoch ∗ Rest)
            hsp0_al hextra hvf (by rw [List.length_append, List.length_append]; omega)
            hs2 h19_2 h20_2 h27_2
            (fun rEnd hsEnd h19E h20E h27E => reaches_to_frame
              ⟨_, by subst hout; exact hk rEnd hsEnd h19E h20E h27E, by
                have hp := ucCt1SentEkRecv_pack (block := block) selfPtr dq u huc_bnd
                rw [ha_eq] at hp
                exact Entails.trans (by sep_perm : _ ⊢
                  (SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.es ∗
                    SpqrByteVecOwn block (selfPtr + 0xa0#64) dq u.ek ∗
                    SpqrByteVecOwn block (selfPtr + 0xb8#64) dq u.ct1 ∗
                    OptProtoAuthenticatorOwn block (selfPtr + 0xd0#64) dq optAuth ∗
                    ptsToU64 (selfPtr + 0x100#64) dq u.epoch) ∗
                  (StackBelow (rb.sp - 144#64) extraStack ∗
                    SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
                      (((curBs ++ encodeBytesField 3#32 u.es) ++ encodeBytesField 4#32 u.ek) ++
                        encodeBytesField 5#32 u.ct1) ∗ Rest))
                  (Entails.trans (sepConj_mono_left _ hp) (by sep_perm))⟩), by sep_perm⟩),
      by sep_perm⟩), by sep_perm⟩

private theorem ekr_auth_14dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wEnc0 : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1SentEkReceived) (cap extraStack rem : Nat)
    (bs1 outBs : List (BitVec 8)) (rb r1 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (huc_bnd : (selfPtr + 0x88#64).toNat + 0x80 ≤ 2 ^ 64)
    (hfit : bs1.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeBytesField 3#32 u.es).length + (encodeBytesField 4#32 u.ek).length +
      (encodeBytesField 5#32 u.ct1).length + rem ≤ cap)
    (hout : bs1 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek ++
      encodeBytesField 5#32 u.ct1 = outBs)
    (hs1 : SavedRegs144 rb r1)
    (hx19 : r1.x19 = wEnc0) (hx20 : r1.x20 = selfPtr) (hx27 : r1.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wEnc0 → rEnd.x20 = selfPtr → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1638#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          UnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x14dc#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.es ∗
        SpqrByteVecOwn block (selfPtr + 0xa0#64) dq u.ek ∗
        SpqrByteVecOwn block (selfPtr + 0xb8#64) dq u.ct1 ∗
        OptProtoAuthenticatorOwn block (selfPtr + 0xd0#64) dq u.auth ∗
        ptsToU64 (selfPtr + 0x100#64) dq u.epoch ∗ Rest) post := by
  have hcode := env.code_self
  have hv14f0 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x14f0)
  have hsp := hs1.1
  conv => arg 3; arg 2; arg 1; rw [show r1 =
    { r1 with sp := rb.sp - 144#64, x19 := wEnc0, x20 := selfPtr, x27 := outVecPtr } by
    cases r1; dsimp at hsp hx19 hx20 hx27; subst hsp hx19 hx20 hx27; rfl]
  refine reaches_peek_optAuth_cmn1 (selfPtr + 0xd0#64) dq u.auth
    (by sep_frame; exact Entails.rfl) fun wAuth authRest hwAuth hrepAuth => ?_
  apply reaches_restore_head2
  sym_steps; sym_branch hcmn_a
  · cases ha_opt : u.auth with
    | none =>
      refine reaches_unpeek_at_head hrepAuth (by sep_frame; exact Entails.rfl) ?_
      rw [ha_opt] at hfit hout ⊢; dsimp only [encodeOptMessage] at hfit hout
      rw [List.append_nil] at hout
      exact reaches_to_frame ⟨_, ekr_vecs_14f4 (block := block) env selfPtr outVecPtr bufPtr wEnc0
        dq u none cap extraStack rem bs1 outBs rb _ Rest hsp0_al hextra hvf huc_bnd ha_opt
        (by omega) hout (savedRegs144_upd hs1) rfl rfl rfl hk, by sep_perm⟩
    | some _ =>
      exfalso; simp [ha_opt] at hcmn_a
  · cases ha_opt : u.auth with
    | none =>
      exfalso; simp [ha_opt] at hcmn_a
    | some a =>
      rw [ha_opt] at hrepAuth hfit hout; dsimp only [encodeOptMessage] at hfit hout
      refine reaches_unpeek_at_head hrepAuth (by sep_frame; exact Entails.rfl) ?_
      dsimp only [OptProtoAuthenticatorOwn]
      sym_steps
      sym_call (prost_msg_encode_authenticator_ok block (selfPtr + 0xd0#64) (rb.sp - 144#64 + 0x18#64) bufPtr
        dq a cap bs1 env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
      have hcs_a := hcs; have hs_a := savedRegs144_after hs1 hcs_a
      exact reaches_to_frame ⟨_, ekr_vecs_14f4 (block := block) env selfPtr outVecPtr bufPtr wEnc0
        dq u (some a) cap extraStack rem (bs1 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a)
        outBs rb _ Rest hsp0_al hextra hvf huc_bnd ha_opt
        (by rw [List.length_append]; omega) hout (savedRegs144_upd hs_a) rfl rfl rfl hk,
        by dsimp only [OptProtoAuthenticatorOwn]; sep_perm⟩

private theorem ekr_ep_14a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wEnc0 : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1SentEkReceived) (cap extraStack rem : Nat)
    (hdrBs outBs : List (BitVec 8)) (rb r2 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : hdrBs.length + (encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeBytesField 3#32 u.es).length + (encodeBytesField 4#32 u.ek).length +
      (encodeBytesField 5#32 u.ct1).length + rem ≤ cap)
    (hout : hdrBs ++ (encodeUint64Field 1#32 u.epoch ++
      encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek ++
      encodeBytesField 5#32 u.ct1) = outBs)
    (hs2 : SavedRegs144 rb r2)
    (hx19 : r2.x19 = wEnc0) (hx20 : r2.x20 = selfPtr) (hx27 : r2.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wEnc0 → rEnd.x20 = selfPtr → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1638#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          UnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x14a8#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap hdrBs ∗
        UnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗ Rest) post := by
  have hcode := env.code_self
  have hv14d8 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x14d8)
  have hsp := hs2.1
  conv => arg 3; arg 2; arg 1; rw [show r2 =
    { r2 with sp := rb.sp - 144#64, x19 := wEnc0, x20 := selfPtr, x27 := outVecPtr } by
    cases r2; dsimp at hsp hx19 hx20 hx27; subst hsp hx19 hx20 hx27; rfl]
  refine reaches_open_ucCt1SentEkRecv selfPtr dq u (by sep_frame; exact Entails.rfl) fun huc_bnd => ?_
  sym_steps; sym_branch hep0
  · have hep_z : u.epoch = 0#64 := by simpa using hep0
    rw [hep_z, encodeUint64Field_zero] at hfit hout
    exact reaches_to_frame ⟨_, ekr_auth_14dc (block := block) env selfPtr outVecPtr bufPtr wEnc0
      dq u cap extraStack rem hdrBs outBs rb _ Rest hsp0_al hextra hvf huc_bnd
      (by simp only [List.length_nil] at hfit; omega)
      (by simpa [List.append_assoc] using hout)
      (savedRegs144_upd hs2) rfl rfl rfl hk, by sep_perm⟩
  · have hep_ne : u.epoch ≠ 0#64 := by simpa using hep0
    rcases u64Field_split encodeKey_1_varint hep_ne
      (curBs := hdrBs) (rem := (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
        (encodeBytesField 3#32 u.es).length + (encodeBytesField 4#32 u.ek).length +
        (encodeBytesField 5#32 u.ct1).length + rem)
      (cap := cap) (by omega) with ⟨henc_ep, _hfit_ep⟩
    refine reaches_rw_in_ctx (stateVecCap_open_byte hdrBs hvf (by omega))
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_branch hcap_ep
    · exact False.elim (Bool.false_ne_true ((bv64_cap_ne_len (by omega) hvf.2.1).symm.trans hcap_ep))
    · sym_steps
      sep_rw [stateVecCap_close_byte hdrBs 0x08#8 hvf (by omega)]
      apply reaches_restore_head
      sym_call (env.enc_varint_ok u.epoch (rb.sp - 144#64 + 0x18#64) bufPtr cap (hdrBs ++ [0x08#8]))
      have hcs3 := hcs; have hs3 := savedRegs144_after hs2 hcs3
      exact reaches_to_frame ⟨_, ekr_auth_14dc (block := block) env selfPtr outVecPtr bufPtr wEnc0
        dq u cap extraStack rem ((hdrBs ++ [0x08#8]) ++ encodeVarint u.epoch) outBs
        rb _ Rest hsp0_al hextra hvf huc_bnd
        (by simp only [List.length_append, List.length_singleton] at henc_ep ⊢; omega)
        (by rw [← hout, henc_ep]; simp [List.append_assoc])
        (savedRegs144_upd hs3) rfl rfl rfl hk, by sep_perm⟩

theorem ekr_uc_1474 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wEnc0 : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.Ct1SentEkReceived) (cap extraStack rem : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length +
      (encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u).length + rem ≤ cap)
    (hs0 : SavedRegs144 rb r0)
    (hx19 : r0.x19 = wEnc0) (hx20 : r0.x20 = selfPtr) (hx27 : r0.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wEnc0 → rEnd.x20 = selfPtr → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1638#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u) ∗
          UnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1474#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        UnchunkedCt1SentEkReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗ Rest) post := by
  have hcode := env.code_self
  have hv149c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x149c)
  have hv14a4 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x14a4)
  have hu_fit : V1State.Unchunked.Ct1SentEkReceived.encodedLen u < 2 ^ 63 := by
    have := hvf.2.1
    have hml := encodeMessage_length V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
    dsimp only [V1State.Unchunked.Ct1SentEkReceived.encodedLen]; omega
  have hmsg_eq : encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u =
      [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)) ++
      (encodeUint64Field 1#32 u.epoch ++
        encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.es ++
        encodeBytesField 4#32 u.ek ++
        encodeBytesField 5#32 u.ct1) := by
    unfold encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw
      V1State.Unchunked.Ct1SentEkReceived.encodedLen
    rw [encodeKey_1_lenDelim]; rfl
  have hsp := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 =
    { r0 with sp := rb.sp - 144#64, x19 := wEnc0, x20 := selfPtr, x27 := outVecPtr } by
    cases r0; dsimp at hsp hx19 hx20 hx27; subst hsp hx19 hx20 hx27; rfl]
  rw [hmsg_eq] at hfit
  simp only [List.length_append, List.length_singleton] at hfit
  refine reaches_rw_in_ctx (stateVecCap_open_byte curBs hvf (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_branch hcap_eq
  · exact False.elim (Bool.false_ne_true ((bv64_cap_ne_len (by omega) hvf.2.1).symm.trans hcap_eq))
  · sym_steps
    sep_rw [stateVecCap_close_byte curBs 0x0a#8 hvf (by omega)]
    apply reaches_restore_head
    sym_call (enc_len_uc_ct1_sent_ek_recv_ok block (selfPtr + 0x88#64) dq u env.ctx_len)
    have hcs1 := hcs; have hs1 := savedRegs144_after hs0 hcs1
    sym_open_inv as ⟨hx0_len⟩; (conv => arg 3; arg 2; arg 1; rw [hx0_len]); sym_steps
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u))
      (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ [0x0a#8]))
    have hcs2 := hcs; have hs2 := savedRegs144_after hs1 hcs2
    exact reaches_to_frame ⟨_, ekr_ep_14a8 (block := block) env selfPtr outVecPtr bufPtr wEnc0
      dq u cap extraStack rem
      ((curBs ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)))
      (curBs ++ encodeMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 u)
      rb _ Rest hsp0_al hextra hvf
      (by simp only [List.length_append, List.length_singleton]; omega)
      (by rw [hmsg_eq]; simp [List.append_assoc])
      (savedRegs144_upd hs2) rfl rfl rfl hk, by sep_perm⟩

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1EBase
