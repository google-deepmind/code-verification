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
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CBase

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` `HeaderReceived` Unchunked Body (`ProtoEncodeStateV1CHr`)

Proves the inlined `unchunked::HeaderReceived` field encoder (`hr_uc_1350`, `+0x1350..+0x143c`)
inside `PqRatchetState::encode_to_vec` for `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CHr

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 StackBelow regsOwn Reaches
  sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeUint64Field encodeBytesField encodeMessage encodeOptMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedHeaderReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecAtom veneer_none_of_all SpqrByteVecCapOwn encodeMessage_length
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeFixedTagCapSpec_frameX16 prostMsgEncodeFixedTagCapSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (enc_len_uc_header_recv_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  ubfm_eq_true countLeadingZeros64_bitvec_eq_clz
  list_nil_of_bv64_len_eq_zero bv64_rem_lt_false bv64_dst_bound bv64_len_toNat
  encodeKey_1_varint encodeKey_1_lenDelim encodeKey_3_lenDelim
  encodeBytesField_nil bytesField_split VecCapFacts VecBody vecBody_of_pos
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (prost_msg_encode_authenticator_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  StateEncEnv SavedRegs144 encodeUint64Field_zero u64Field_split
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CBase (
  savedRegs144_upd savedRegs144_after reaches_to_frame
  reaches_restore_head reaches_restore_head2 reaches_unpeek_at_head reaches_rw_in_ctx
  bv64_cap_ne_len uninit_len_toNat
  stateVecCap_open_byte stateVecCap_close_byte stateVecCap_open_slice stateVecCap_close_slice
  reaches_open_byteVec_at byteVec_pack_at reaches_peek_optAuth_cmn1
)

attribute [local simp]
  ubfm_eq_true countLeadingZeros64_bitvec_eq_clz
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeFixedTagCapSpec_frameX16 prostMsgEncodeFixedTagCapSpec_frameX30

private theorem reaches_open_ucHeaderRecv {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {P Rest : SepProp}
    {block : BitVec 64 → Nat → SepProp} (selfPtr : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.HeaderReceived) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ UnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗ Rest)
    (hk : ((selfPtr + 0x88#64).toNat + 0x50 ≤ 2 ^ 64) →
      Reaches onExit pc (ctx ∗ regsOwn r ∗
        (SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.hdr ∗
          OptProtoAuthenticatorOwn block (selfPtr + 0xa0#64) dq u.auth ∗
          ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗ Rest)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ P) post := by
  have ha0 : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
  have hd0 : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r) hextract)) ?_
  dsimp only [UnchunkedHeaderReceivedPBOwn]; rw [ha0, hd0]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜(selfPtr + 0x88#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn r ∗
        (SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.hdr ∗
          OptProtoAuthenticatorOwn block (selfPtr + 0xa0#64) dq u.auth ∗
          ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗ Rest))) ?_
  exact Reaches.pure_left hk

private theorem ucHeaderRecv_pack {block : BitVec 64 → Nat → SepProp}
    (selfPtr : BitVec 64) (dq : Dfrac) (u : V1State.Unchunked.HeaderReceived)
    (hbnd : (selfPtr + 0x88#64).toNat + 0x50 ≤ 2 ^ 64) :
    (SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.hdr ∗
      OptProtoAuthenticatorOwn block (selfPtr + 0xa0#64) dq u.auth ∗
      ptsToU64 (selfPtr + 0xd0#64) dq u.epoch) ⊢
      UnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq u := by
  have ha0 : (selfPtr + 0x88#64) + 0x18#64 = selfPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
  have hd0 : (selfPtr + 0x88#64) + 0x48#64 = selfPtr + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [UnchunkedHeaderReceivedPBOwn]; rw [ha0, hd0]
  exact pure_sepConj_intro_left hbnd Entails.rfl

private theorem hr_hdr_copy_140c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wDec0 hdrBuf : BitVec 64) (dq : Dfrac)
    (hdrCap : Nat) (hdrBs midBs outBs : List (BitVec 8)) (cap extraStack : Nat)
    (rb r1 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hhdr_pos : 0 < hdrBs.length) (hhdr_le : hdrBs.length ≤ hdrCap)
    (hhdr_63 : hdrCap < 2 ^ 63) (hhdr_bd : hdrBuf.toNat + hdrCap ≤ 2 ^ 64)
    (hfit_m : midBs.length + hdrBs.length ≤ cap)
    (hout : midBs ++ hdrBs = outBs)
    (hs1 : SavedRegs144 rb r1)
    (hx19 : r1.x19 = wDec0) (hx20 : r1.x20 = hdrBuf)
    (hx21 : r1.x21 = selfPtr + 0xd8#64) (hx22 : r1.x22 = BitVec.ofNat 64 hdrBs.length)
    (hx27 : r1.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wDec0 → rEnd.x21 = selfPtr + 0xd8#64 → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x143c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          VecBody block hdrBuf dq hdrCap hdrBs ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x140c#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap midBs ∗
        VecBody block hdrBuf dq hdrCap hdrBs ∗ Rest) post := by
  have hcode := env.code_self
  have hv1430 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1430)
  have hsp := hs1.1
  conv => arg 3; arg 2; arg 1; rw [show r1 =
    { r1 with sp := rb.sp - 144#64, x19 := wDec0, x20 := hdrBuf,
              x21 := selfPtr + 0xd8#64, x22 := BitVec.ofNat 64 hdrBs.length, x27 := outVecPtr } by
    cases r1; dsimp at hsp hx19 hx20 hx21 hx22 hx27; subst hsp hx19 hx20 hx21 hx22 hx27; rfl]
  refine reaches_rw_in_ctx (stateVecCap_open_slice midBs hdrBs.length hvf hfit_m (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  have hbody := vecBody_of_pos block hdrBuf dq hdrCap hdrBs hhdr_pos hhdr_le
  refine reaches_rw_in_ctx (Entails.of_eq hbody) (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_branch hhi
  · exact False.elim (bv64_rem_lt_false (used := midBs.length) (n := hdrBs.length)
      hfit_m hvf.2.1 (by simpa using hhi))
  · sym_steps
    have hlen_nat := bv64_len_toNat hhdr_le hhdr_63
    have _ := bv64_dst_bound (used := midBs.length) hhdr_pos hfit_m hvf.2.1 hvf.2.2.2
    have _ : hdrBuf.toNat + (BitVec.ofNat 64 hdrBs.length).toNat ≤ 2 ^ 64 := by rw [hlen_nat]; omega
    refine reaches_rw_in_ctx
      (Entails.of_eq (uninit_len_toNat (dst := bufPtr + BitVec.ofNat 64 midBs.length) hhdr_le hhdr_63))
      (by sep_frame; exact Entails.rfl) ?_
    sym_call (env.memcpy_ok dq hdrBs)
    have hcs2 := hcs; have hs2 := savedRegs144_after hs1 hcs2
    sym_steps to 0x143c
    sep_rw [stateVecCap_close_slice midBs hdrBs (by omega) hvf hfit_m]
    apply reaches_restore_head
    refine reaches_rw_in_ctx (Entails.of_eq hbody.symm) (by sep_frame; exact Entails.rfl) ?_
    subst hout
    exact reaches_to_frame ⟨_, hk _ (savedRegs144_upd hs2) rfl rfl rfl, by sep_perm⟩

private theorem hr_hdr_13d0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wDec0 : BitVec 64) (dq : Dfrac)
    (hdrBs : List (BitVec 8)) (cap extraStack rem : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (encodeBytesField 3#32 hdrBs).length + rem ≤ cap)
    (hs0 : SavedRegs144 rb r0)
    (hx19 : r0.x19 = wDec0) (hx20 : r0.x20 = selfPtr)
    (hx21 : r0.x21 = selfPtr + 0xd8#64) (hx27 : r0.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wDec0 → rEnd.x21 = selfPtr + 0xd8#64 → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x143c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ encodeBytesField 3#32 hdrBs) ∗
          SpqrByteVecOwn block (selfPtr + 0x88#64) dq hdrBs ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x13d0#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        SpqrByteVecOwn block (selfPtr + 0x88#64) dq hdrBs ∗ Rest) post := by
  have hcode := env.code_self
  have hv1408 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1408)
  have ha90 : (selfPtr + 0x88#64) + 8#64 = selfPtr + 0x90#64 := by rw [BitVec.add_assoc]; rfl
  have ha98 : (selfPtr + 0x88#64) + 16#64 = selfPtr + 0x98#64 := by rw [BitVec.add_assoc]; rfl
  have hsp := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 =
    { r0 with sp := rb.sp - 144#64, x19 := wDec0, x20 := selfPtr,
              x21 := selfPtr + 0xd8#64, x27 := outVecPtr } by
    cases r0; dsimp at hsp hx19 hx20 hx21 hx27; subst hsp hx19 hx20 hx21 hx27; rfl]
  refine reaches_open_byteVec_at (selfPtr + 0x88#64) (selfPtr + 0x90#64) (selfPtr + 0x98#64)
    dq hdrBs ha90 ha98 (by sep_frame; exact Entails.rfl) fun hdrCap hdrBuf hhdr => ?_
  rcases hhdr with ⟨hhdr24, hhdr_le, hhdr_63, hhdr_ne, hhdr_bd⟩
  sym_steps; sym_branch hcbz
  · have hnil : hdrBs = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hcbz)
    subst hnil
    rw [encodeBytesField_nil, List.append_nil] at hk
    sep_rw [byteVec_pack_at block (selfPtr + 0x88#64) (selfPtr + 0x90#64) (selfPtr + 0x98#64)
      hdrBuf dq hdrCap [] ha90 ha98 ⟨hhdr24, hhdr_le, hhdr_63, hhdr_ne, hhdr_bd⟩]
    apply reaches_restore_head
    exact reaches_to_frame ⟨_, hk _ (savedRegs144_upd hs0) rfl rfl rfl, by sep_perm⟩
  · have hnil : hdrBs ≠ [] := by intro h; simp [h] at hcbz
    rcases bytesField_split encodeKey_3_lenDelim hnil (curBs := curBs) (rem := rem) (cap := cap) hfit
      with ⟨hhdr_pos, henc_h, hfit_h⟩
    refine reaches_rw_in_ctx (stateVecCap_open_byte curBs hvf (by omega))
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_branch hcap_eq
    · exact False.elim (Bool.false_ne_true ((bv64_cap_ne_len (by omega) hvf.2.1).symm.trans hcap_eq))
    · sym_steps
      sep_rw [stateVecCap_close_byte curBs 0x1a#8 hvf (by omega)]
      apply reaches_restore_head
      sym_call (env.enc_varint_ok (BitVec.ofNat 64 hdrBs.length) (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ [0x1a#8]))
      have hcs1 := hcs; have hs1 := savedRegs144_after hs0 hcs1
      exact reaches_to_frame ⟨_, hr_hdr_copy_140c (block := block) env selfPtr outVecPtr bufPtr wDec0
        hdrBuf dq hdrCap hdrBs ((curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 hdrBs.length))
        (curBs ++ encodeBytesField 3#32 hdrBs) cap extraStack rb _
        (ptsToU64 (selfPtr + 0x88#64) dq (BitVec.ofNat 64 hdrCap) ∗
          ptsToU64 (selfPtr + 0x90#64) dq hdrBuf ∗
          ptsToU64 (selfPtr + 0x98#64) dq (BitVec.ofNat 64 hdrBs.length) ∗ Rest)
        hsp0_al hextra hvf hhdr_pos hhdr_le hhdr_63 hhdr_bd
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by rw [henc_h]; simp [List.append_assoc])
        (savedRegs144_upd hs1) rfl rfl rfl rfl rfl
        (fun rEnd hsEnd h19E h21E h27E => reaches_to_frame
          ⟨_, hk rEnd hsEnd h19E h21E h27E, by
            have hp := byteVec_pack_at block (selfPtr + 0x88#64) (selfPtr + 0x90#64) (selfPtr + 0x98#64)
              hdrBuf dq hdrCap hdrBs ha90 ha98 ⟨hhdr24, hhdr_le, hhdr_63, hhdr_ne, hhdr_bd⟩
            exact Entails.trans (by sep_perm : _ ⊢
              (ptsToU64 (selfPtr + 0x88#64) dq (BitVec.ofNat 64 hdrCap) ∗
                ptsToU64 (selfPtr + 0x90#64) dq hdrBuf ∗
                ptsToU64 (selfPtr + 0x98#64) dq (BitVec.ofNat 64 hdrBs.length) ∗
                VecBody block hdrBuf dq hdrCap hdrBs) ∗
              (StackBelow (rb.sp - 144#64) extraStack ∗
                SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
                  (curBs ++ encodeBytesField 3#32 hdrBs) ∗ Rest))
              (Entails.trans (sepConj_mono_left _ hp) (by sep_perm))⟩), by sep_perm⟩

private theorem hr_auth_13b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wDec0 : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.HeaderReceived) (cap extraStack rem : Nat)
    (bs1 outBs : List (BitVec 8)) (rb r1 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (huc_bnd : (selfPtr + 0x88#64).toNat + 0x50 ≤ 2 ^ 64)
    (hfit : bs1.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeBytesField 3#32 u.hdr).length + rem ≤ cap)
    (hout : bs1 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeBytesField 3#32 u.hdr = outBs)
    (hs1 : SavedRegs144 rb r1)
    (hx19 : r1.x19 = wDec0) (hx20 : r1.x20 = selfPtr)
    (hx21 : r1.x21 = selfPtr + 0xd8#64) (hx27 : r1.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wDec0 → rEnd.x21 = selfPtr + 0xd8#64 → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x143c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          UnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x13b8#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.hdr ∗
        OptProtoAuthenticatorOwn block (selfPtr + 0xa0#64) dq u.auth ∗
        ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗ Rest) post := by
  have hcode := env.code_self
  have hv13cc := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x13cc)
  have hsp := hs1.1
  conv => arg 3; arg 2; arg 1; rw [show r1 =
    { r1 with sp := rb.sp - 144#64, x19 := wDec0, x20 := selfPtr,
              x21 := selfPtr + 0xd8#64, x27 := outVecPtr } by
    cases r1; dsimp at hsp hx19 hx20 hx21 hx27; subst hsp hx19 hx20 hx21 hx27; rfl]
  refine reaches_peek_optAuth_cmn1 (selfPtr + 0xa0#64) dq u.auth
    (by sep_frame; exact Entails.rfl) fun wAuth authRest hwAuth hrepAuth => ?_
  apply reaches_restore_head2
  sym_steps; sym_branch hcmn_a
  · cases ha_opt : u.auth with
    | none =>
      refine reaches_unpeek_at_head hrepAuth (by sep_frame; exact Entails.rfl) ?_
      rw [ha_opt] at hfit hout ⊢; dsimp only [encodeOptMessage] at hfit hout
      rw [List.append_nil] at hout
      exact reaches_to_frame ⟨_, hr_hdr_13d0 (block := block) env selfPtr outVecPtr bufPtr wDec0
        dq u.hdr cap extraStack rem bs1 rb _
        (OptProtoAuthenticatorOwn block (selfPtr + 0xa0#64) dq none ∗
          ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗ Rest)
        hsp0_al hextra hvf (by omega) (savedRegs144_upd hs1) rfl rfl rfl rfl
        (fun rEnd hsEnd h19E h21E h27E => reaches_to_frame
          ⟨_, by subst hout; exact hk rEnd hsEnd h19E h21E h27E, by
            have hp := ucHeaderRecv_pack (block := block) selfPtr dq u huc_bnd
            rw [ha_opt] at hp
            exact Entails.trans (by sep_perm : _ ⊢
              (SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.hdr ∗
                OptProtoAuthenticatorOwn block (selfPtr + 0xa0#64) dq none ∗
                ptsToU64 (selfPtr + 0xd0#64) dq u.epoch) ∗
              (StackBelow (rb.sp - 144#64) extraStack ∗
                SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
                  (bs1 ++ encodeBytesField 3#32 u.hdr) ∗ Rest))
              (Entails.trans (sepConj_mono_left _ hp) (by sep_perm))⟩), by sep_perm⟩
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
      sym_call (prost_msg_encode_authenticator_ok block (selfPtr + 0xa0#64) (rb.sp - 144#64 + 0x18#64) bufPtr
        dq a cap bs1 env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
      have hcs_a := hcs; have hs_a := savedRegs144_after hs1 hcs_a
      exact reaches_to_frame ⟨_, hr_hdr_13d0 (block := block) env selfPtr outVecPtr bufPtr wDec0
        dq u.hdr cap extraStack rem (bs1 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) rb _
        (OptProtoAuthenticatorOwn block (selfPtr + 0xa0#64) dq (some a) ∗
          ptsToU64 (selfPtr + 0xd0#64) dq u.epoch ∗ Rest)
        hsp0_al hextra hvf (by rw [List.length_append]; omega) (savedRegs144_upd hs_a)
        rfl rfl rfl rfl
        (fun rEnd hsEnd h19E h21E h27E => reaches_to_frame
          ⟨_, by subst hout; exact hk rEnd hsEnd h19E h21E h27E, by
            have hp := ucHeaderRecv_pack (block := block) selfPtr dq u huc_bnd
            rw [ha_opt] at hp
            exact Entails.trans (by sep_perm : _ ⊢
              (SpqrByteVecOwn block (selfPtr + 0x88#64) dq u.hdr ∗
                OptProtoAuthenticatorOwn block (selfPtr + 0xa0#64) dq (some a) ∗
                ptsToU64 (selfPtr + 0xd0#64) dq u.epoch) ∗
              (StackBelow (rb.sp - 144#64) extraStack ∗
                SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
                  ((bs1 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) ++
                    encodeBytesField 3#32 u.hdr) ∗ Rest))
              (Entails.trans (sepConj_mono_left _ hp) (by sep_perm))⟩),
        by dsimp only [OptProtoAuthenticatorOwn]; sep_perm⟩

private theorem hr_ep_1384 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wDec0 : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.HeaderReceived) (cap extraStack rem : Nat)
    (hdrBs outBs : List (BitVec 8)) (rb r2 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : hdrBs.length + (encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeBytesField 3#32 u.hdr).length + rem ≤ cap)
    (hout : hdrBs ++ (encodeUint64Field 1#32 u.epoch ++
      encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeBytesField 3#32 u.hdr) = outBs)
    (hs2 : SavedRegs144 rb r2)
    (hx19 : r2.x19 = wDec0) (hx20 : r2.x20 = selfPtr)
    (hx21 : r2.x21 = selfPtr + 0xd8#64) (hx27 : r2.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wDec0 → rEnd.x21 = selfPtr + 0xd8#64 → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x143c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          UnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1384#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap hdrBs ∗
        UnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗ Rest) post := by
  have hcode := env.code_self
  have hv13b4 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x13b4)
  have hsp := hs2.1
  conv => arg 3; arg 2; arg 1; rw [show r2 =
    { r2 with sp := rb.sp - 144#64, x19 := wDec0, x20 := selfPtr,
              x21 := selfPtr + 0xd8#64, x27 := outVecPtr } by
    cases r2; dsimp at hsp hx19 hx20 hx21 hx27; subst hsp hx19 hx20 hx21 hx27; rfl]
  refine reaches_open_ucHeaderRecv selfPtr dq u (by sep_frame; exact Entails.rfl) fun huc_bnd => ?_
  sym_steps; sym_branch hep0
  · have hep_z : u.epoch = 0#64 := by simpa using hep0
    rw [hep_z, encodeUint64Field_zero] at hfit hout
    exact reaches_to_frame ⟨_, hr_auth_13b8 (block := block) env selfPtr outVecPtr bufPtr wDec0
      dq u cap extraStack rem hdrBs outBs rb _ Rest hsp0_al hextra hvf huc_bnd
      (by simp only [List.length_nil] at hfit; omega)
      (by simpa [List.append_assoc] using hout)
      (savedRegs144_upd hs2) rfl rfl rfl rfl hk, by sep_perm⟩
  · have hep_ne : u.epoch ≠ 0#64 := by simpa using hep0
    rcases u64Field_split encodeKey_1_varint hep_ne
      (curBs := hdrBs) (rem := (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
        (encodeBytesField 3#32 u.hdr).length + rem) (cap := cap) (by omega) with ⟨henc_ep, _hfit_ep⟩
    refine reaches_rw_in_ctx (stateVecCap_open_byte hdrBs hvf (by omega))
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_branch hcap_ep
    · exact False.elim (Bool.false_ne_true ((bv64_cap_ne_len (by omega) hvf.2.1).symm.trans hcap_ep))
    · sym_steps
      sep_rw [stateVecCap_close_byte hdrBs 0x08#8 hvf (by omega)]
      apply reaches_restore_head
      sym_call (env.enc_varint_ok u.epoch (rb.sp - 144#64 + 0x18#64) bufPtr cap (hdrBs ++ [0x08#8]))
      have hcs3 := hcs; have hs3 := savedRegs144_after hs2 hcs3
      exact reaches_to_frame ⟨_, hr_auth_13b8 (block := block) env selfPtr outVecPtr bufPtr wDec0
        dq u cap extraStack rem ((hdrBs ++ [0x08#8]) ++ encodeVarint u.epoch) outBs
        rb _ Rest hsp0_al hextra hvf huc_bnd
        (by simp only [List.length_append, List.length_singleton] at henc_ep ⊢; omega)
        (by rw [← hout, henc_ep]; simp [List.append_assoc])
        (savedRegs144_upd hs3) rfl rfl rfl rfl hk, by sep_perm⟩

theorem hr_uc_1350 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr wDec0 : BitVec 64) (dq : Dfrac)
    (u : V1State.Unchunked.HeaderReceived) (cap extraStack rem : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length +
      (encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u).length + rem ≤ cap)
    (hs0 : SavedRegs144 rb r0)
    (hx19 : r0.x19 = wDec0) (hx20 : r0.x20 = selfPtr)
    (hx21 : r0.x21 = selfPtr + 0xd8#64) (hx27 : r0.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = wDec0 → rEnd.x21 = selfPtr + 0xd8#64 → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x143c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u) ∗
          UnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗ Rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1350#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        UnchunkedHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq u ∗ Rest) post := by
  have hcode := env.code_self
  have hv1378 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1378)
  have hv1380 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1380)
  have hu_fit : V1State.Unchunked.HeaderReceived.encodedLen u < 2 ^ 63 := by
    have := hvf.2.1
    have hml := encodeMessage_length V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
    dsimp only [V1State.Unchunked.HeaderReceived.encodedLen]; omega
  have hmsg_eq : encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u =
      [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u)) ++
      (encodeUint64Field 1#32 u.epoch ++
        encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.hdr) := by
    unfold encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw
      V1State.Unchunked.HeaderReceived.encodedLen
    rw [encodeKey_1_lenDelim]; rfl
  have hsp := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 =
    { r0 with sp := rb.sp - 144#64, x19 := wDec0, x20 := selfPtr,
              x21 := selfPtr + 0xd8#64, x27 := outVecPtr } by
    cases r0; dsimp at hsp hx19 hx20 hx21 hx27; subst hsp hx19 hx20 hx21 hx27; rfl]
  rw [hmsg_eq] at hfit
  simp only [List.length_append, List.length_singleton] at hfit
  refine reaches_rw_in_ctx (stateVecCap_open_byte curBs hvf (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_branch hcap_eq
  · exact False.elim (Bool.false_ne_true ((bv64_cap_ne_len (by omega) hvf.2.1).symm.trans hcap_eq))
  · sym_steps
    sep_rw [stateVecCap_close_byte curBs 0x0a#8 hvf (by omega)]
    apply reaches_restore_head
    sym_call (enc_len_uc_header_recv_ok block (selfPtr + 0x88#64) dq u env.ctx_len)
    have hcs1 := hcs; have hs1 := savedRegs144_after hs0 hcs1
    sym_open_inv as ⟨hx0_len⟩; (conv => arg 3; arg 2; arg 1; rw [hx0_len]); sym_steps
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u))
      (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ [0x0a#8]))
    have hcs2 := hcs; have hs2 := savedRegs144_after hs1 hcs2
    exact reaches_to_frame ⟨_, hr_ep_1384 (block := block) env selfPtr outVecPtr bufPtr wDec0
      dq u cap extraStack rem
      ((curBs ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u)))
      (curBs ++ encodeMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 u)
      rb _ Rest hsp0_al hextra hvf
      (by simp only [List.length_append, List.length_singleton]; omega)
      (by rw [hmsg_eq]; simp [List.append_assoc])
      (savedRegs144_upd hs2) rfl rfl rfl rfl hk, by sep_perm⟩

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CHr
