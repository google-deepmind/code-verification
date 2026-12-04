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
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` V1 Arms B Base (`ProtoEncodeStateV1BBase`)

Shared `-2`-niche / slice helpers for `V1B` arms and CPS jump-table arm proof for
`noHeaderReceived` (`+0xb20`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1BBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
  pure_sepConj_intro_left sepConj_mono_left)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeUint64Field encodeMessage encodeOptMessage)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word OptProtoAuthenticatorOwn
  OptPolyDecoderPBOwn UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedNoHeaderReceivedPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (pqRatchetEncodeToVecAtom veneer_none_of_all
  SpqrByteVecCapOwn encodeMessage_length)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (encodeVarint_len_pos bv64_cap_ne_len)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (encodeKey_1_varint encodeKey_1_lenDelim
  VecCapFacts spqrByteVecCapOwn_close_slice)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (ubfm_lsr6 hw_clz_lsr6_eq_varintLen msg_wrap_eq
  msg_wrap_ls_false ofNat_add_comm_eq enc_len_poly_decoder_ok enc_len_uc_no_header_recv_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (prost_msg_encode_authenticator_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (StateEncEnv V1Word0Spec SavedRegs144
  encodeKey_6_lenDelim encodeUint64Field_zero u64Field_split cmn_one_cap_eq_false
  spqrByteVecCapOwn_open_slice reaches_peek_byteVec)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1ABase (reaches_to_frame simd144_call saved144_mk
  pack_pure_3rd encodeOptMessage_none encodeOptMessage_some sp0_add_20 sp0_add_28 self_80_8
  msg_wrap_hi_false adds_opt_hs_false stateVecCap_open_byte stateVecCap_close_byte
  reaches_open_v1_tagged msg_wrap_split reaches_peek_niche_none reaches_peek_optAuth_spec
  reaches_peek_optPolyDecoder v1_tail_poly_dec_tag2_1168_ok)

/-! ## 1. Shared Slice & Niche Peek Helpers for `V1B` -/

theorem pack_pure_4th {A B C X Rest : SepProp} {P : Prop} (hp : P) {LHS : SepProp}
    (hperm : LHS ⊢ X ∗ A ∗ B ∗ C ∗ Rest) : LHS ⊢ A ∗ B ∗ C ∗ (⌜P⌝ ∗ X) ∗ Rest :=
  Entails.trans hperm
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hp Entails.rfl)) (by sep_perm))

theorem pack_pure_5th {A B C D X Rest : SepProp} {P : Prop} (hp : P) {LHS : SepProp}
    (hperm : LHS ⊢ X ∗ A ∗ B ∗ C ∗ D ∗ Rest) : LHS ⊢ A ∗ B ∗ C ∗ D ∗ (⌜P⌝ ∗ X) ∗ Rest :=
  Entails.trans hperm
    (Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hp Entails.rfl)) (by sep_perm))

theorem stateVecCap_open_slice {sp0 bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (n : Nat)
    (hvf : VecCapFacts (sp0 + 0x18#64) bufPtr cap) (hle : curBs.length + n ≤ cap) (hpos : 0 < cap) :
    SpqrByteVecCapOwn (sp0 + 0x18#64) bufPtr cap curBs ⊢
      ptsToU64 (sp0 + 0x18#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sp0 + 0x20#64) .full bufPtr ∗
      ptsToU64 (sp0 + 0x28#64) .full (BitVec.ofNat 64 curBs.length) ∗ ptsTo bufPtr .full curBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) n ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + n)) (cap - (curBs.length + n)) := by
  have h := spqrByteVecCapOwn_open_slice curBs n hvf hle hpos
  rwa [sp0_add_20 sp0, sp0_add_28 sp0] at h

theorem stateVecCap_close_slice {sp0 bufPtr : BitVec 64} {cap : Nat}
    (curBs fbs : List (BitVec 8)) (hpos : 0 < cap)
    (hvf : VecCapFacts (sp0 + 0x18#64) bufPtr cap) (hle : curBs.length + fbs.length ≤ cap) :
    (ptsToU64 (sp0 + 0x18#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sp0 + 0x20#64) .full bufPtr ∗
      ptsToU64 (sp0 + 0x28#64) .full (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full fbs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + fbs.length)) (cap - (curBs.length + fbs.length))) ⊢
      SpqrByteVecCapOwn (sp0 + 0x18#64) bufPtr cap (curBs ++ fbs) := by
  have h := spqrByteVecCapOwn_close_slice curBs fbs hpos hvf hle
  rwa [sp0_add_20 sp0, sp0_add_28 sp0] at h

theorem reaches_peek_optUcNoHeaderRecv {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.NoHeaderReceived)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptUnchunkedNoHeaderReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 2#64 == 0#64) = opt.isNone →
      (∀ u, opt = some u → (w + 1#64 == 0#64) = u.auth.isNone) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedNoHeaderReceivedPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none =>
    exact reaches_peek_niche_none p nicheMinus2Word dq fun r hr =>
      hk _ r (by decide) (by intro _ h; cases h) hr
  | some u =>
    dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn]; rw [Carbon.sepConj_assoc]
    refine Reaches.pure_left fun hp => reaches_peek_optAuth_spec p dq u.auth (by sep_frame; exact Entails.rfl)
      fun w arest hw2 hw1 harep => ?_
    let rest := arest ∗ ptsToU64 (p + 0x30#64) dq u.epoch
    have hrep : (ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedNoHeaderReceivedPBOwn block p dq (some u) := by
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn, rest]
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq w ∗ arest) ∗ _) (sepConj_mono_left _ harep)
    exact Reaches.mono_pre (by dsimp only [rest]; sep_perm)
      (hk w rest hw2 (by intro _ hu; cases hu; exact hw1) hrep)

theorem reaches_peek_optUcCt2Sent {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct2Sent)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptUnchunkedCt2SentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 2#64 == 0#64) = opt.isNone →
      (∀ u, opt = some u → (w + 1#64 == 0#64) = u.auth.isNone) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt2SentPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none =>
    exact reaches_peek_niche_none p nicheMinus2Word dq fun r hr =>
      hk _ r (by decide) (by intro _ h; cases h) hr
  | some u =>
    dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn]; rw [Carbon.sepConj_assoc]
    refine Reaches.pure_left fun hp => reaches_peek_optAuth_spec p dq u.auth (by sep_frame; exact Entails.rfl)
      fun w arest hw2 hw1 harep => ?_
    let rest := arest ∗ ptsToU64 (p + 0x30#64) dq u.epoch
    have hrep : (ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt2SentPBOwn block p dq (some u) := by
      dsimp only [OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn, rest]
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq w ∗ arest) ∗ _) (sepConj_mono_left _ harep)
    exact Reaches.mono_pre (by dsimp only [rest]; sep_perm)
      (hk w rest hw2 (by intro _ hu; cases hu; exact hw1) hrep)

theorem reaches_peek_optUcEkSent {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.EkSent)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptUnchunkedEkSentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedEkSentPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none => exact reaches_peek_niche_none p vecNoneNicheWord dq fun r hr => hk _ r (by decide) hr
  | some u =>
    dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]; rw [Carbon.sepConj_assoc]
    refine Reaches.pure_left fun hp => reaches_peek_byteVec p dq u.dk (by sep_frame; exact Entails.rfl)
      fun cap vrest hcap hvrep => ?_
    let rest := vrest ∗ OptProtoAuthenticatorOwn block (p + 0x18#64) dq u.auth ∗
      ptsToU64 (p + 0x48#64) dq u.epoch
    have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ OptUnchunkedEkSentPBOwn block p dq (some u) := by
      dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn, rest]
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep)
    exact Reaches.mono_pre (by dsimp only [rest]; sep_perm) (hk _ rest (cmn_one_cap_eq_false hcap) hrep)

/-! ## 2. Arm `+0xb20`: `V1State.InnerState.noHeaderReceived` (`v1_arm_no_header_recv_b20_ok`) -/

section NoHeaderRecvStages
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (env : StateEncEnv onExit pl ctx) (block : BitVec 64 → Nat → SepProp)
  (selfPtr : BitVec 64) {outVecPtr bufPtr : BitVec 64} (dq : Dfrac) {cap extraStack : Nat}
  {rb : MachineRegs} {post : BitVec 64 → SepProp}
include env

private theorem no_hdr_recv_at_1040 {w22 : BitVec 64} (c : V1State.Chunked.NoHeaderReceived)
    (curBs outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x88#64).toNat + 0x60 ≤ 2 ^ 64) (hw22 : (w22 + 1#64 == 0#64) = c.receivingHdr.isNone)
    (hfit : curBs.length + (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingHdr).length ≤ cap)
    (hout : curBs ++ encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingHdr = outBs)
    (hs : SavedRegs144 rb r) (hx20 : r.x20 = selfPtr) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedNoHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x1040#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x88#64) dq c.receivingHdr ∗
        OptUnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0xb0#64) dq c.uc ∗ TailRest) post := by
  rcases c with ⟨uc, receivingHdr⟩
  have hcode := env.code_self; have hab0 : (selfPtr + 0x88#64) + 0x28#64 = selfPtr + 0xb0#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x20 := selfPtr, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx20 hx22 hx27; subst hsp_r hx20 hx22 hx27; rfl]
  sym_steps; dsimp only at hw22 hfit hout; cases receivingHdr with
  | none =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    rw [encodeOptMessage_none, List.append_nil] at hout; subst hout
    apply reaches_to_frame; refine ⟨_, hk _ (saved144_mk hs.2) rfl, ?_⟩
    dsimp only [ChunkedNoHeaderReceivedPBOwn]; rw [hab0]; exact pack_pure_3rd hcp (by sep_perm)
  | some pd =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    rw [encodeOptMessage_some] at hfit hout; subst hout; dsimp only [OptPolyDecoderPBOwn]; sym_steps to 0x1168
    apply reaches_to_frame
    refine ⟨_, v1_tail_poly_dec_tag2_1168_ok env (block := block) (selfPtr + 0x88#64) outVecPtr bufPtr dq pd
      cap extraStack curBs rb _
      (OptUnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0xb0#64) dq uc ∗ TailRest)
      hcode hsp0_al hextra hfit (saved144_mk hs.2) rfl rfl (fun rEnd hsEnd hx27End => ?_), by sep_perm⟩
    apply reaches_to_frame; refine ⟨_, hk rEnd hsEnd hx27End, ?_⟩
    dsimp only [ChunkedNoHeaderReceivedPBOwn, OptPolyDecoderPBOwn]; rw [hab0]
    exact pack_pure_3rd hcp (by sep_perm)

private theorem no_hdr_recv_at_102c {w19 w22 : BitVec 64}
    (u : V1State.Unchunked.NoHeaderReceived) (receivingHdr : Option PolynomialDecoder)
    (curBs outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hcp : (selfPtr + 0x88#64).toNat + 0x60 ≤ 2 ^ 64)
    (hup : (selfPtr + 0xb0#64).toNat + 0x38 ≤ 2 ^ 64)
    (hw19_1 : (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hw22 : (w22 + 1#64 == 0#64) = receivingHdr.isNone)
    (hfit : curBs.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr).length ≤ cap)
    (hout : curBs ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = selfPtr + 0xb0#64) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedNoHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq ⟨some u, receivingHdr⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x102c#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x88#64) dq receivingHdr ∗
        OptProtoAuthenticatorOwn block (selfPtr + 0xb0#64) dq u.auth ∗
        ptsToU64 (selfPtr + 0xe0#64) dq u.epoch ∗ TailRest) post := by
  rcases u with ⟨epoch, auth⟩
  have hcode := env.code_self; have hv103c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x103c)
  have hae0 : (selfPtr + 0xb0#64) + 0x30#64 = selfPtr + 0xe0#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r =
      { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xb0#64, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx22 hx27; subst hsp_r hx19 hx20 hx21 hx22 hx27; rfl]
  sym_steps; dsimp only at hw19_1 hfit hout; cases auth with
  | none =>
    dsimp only [Option.isNone] at hw19_1; sym_branch hbr
    rw [encodeOptMessage_none, List.append_nil] at hout; rw [encodeOptMessage_none, List.length_nil] at hfit
    apply reaches_to_frame
    refine ⟨_, no_hdr_recv_at_1040 env block selfPtr dq ⟨some ⟨epoch, none⟩, receivingHdr⟩ curBs outBs _ TailRest
      hsp0_al hextra hcp hw22 (by dsimp only; omega) hout (saved144_mk hs.2) rfl rfl rfl hk, ?_⟩
    dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn]; rw [hae0]
    exact pack_pure_4th hup (by sep_perm)
  | some a =>
    dsimp only [Option.isNone] at hw19_1; sym_branch hbr
    rw [encodeOptMessage_some] at hfit hout; dsimp only [OptProtoAuthenticatorOwn]; sym_steps
    sym_call (prost_msg_encode_authenticator_ok block (selfPtr + 0xb0#64)
      (rb.sp - 144#64 + 0x18#64) bufPtr dq a cap curBs env.hpl env.hsym_memcpy env.hctx env.hmemcpy)
    apply reaches_to_frame
    refine ⟨_, no_hdr_recv_at_1040 env block selfPtr dq ⟨some ⟨epoch, some a⟩, receivingHdr⟩
      (curBs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) outBs _ TailRest
      hsp0_al hextra hcp hw22 (by dsimp only; rw [List.length_append]; omega) hout
      (saved144_mk (simd144_call hs.2 hcs)) rfl rfl rfl hk, ?_⟩
    dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn, OptProtoAuthenticatorOwn]
    rw [hae0]; exact pack_pure_4th hup (by sep_perm)

set_option maxHeartbeats 350000 in
private theorem no_hdr_recv_at_ff8 {w19 w22 : BitVec 64}
    (u : V1State.Unchunked.NoHeaderReceived) (receivingHdr : Option PolynomialDecoder)
    (bs3 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x60 ≤ 2 ^ 64)
    (hw19_1 : (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hw22 : (w22 + 1#64 == 0#64) = receivingHdr.isNone)
    (hfit3 : bs3.length + (encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr).length ≤ cap)
    (hout3 : bs3 ++ encodeUint64Field 1#32 u.epoch ++
      encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = selfPtr + 0xb0#64) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedNoHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq ⟨some u, receivingHdr⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xff8#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs3 ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x88#64) dq receivingHdr ∗
        UnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0xb0#64) dq u ∗ TailRest) post := by
  have hcode := env.code_self; have hv1028 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x1028)
  have hae0 : (selfPtr + 0xb0#64) + 0x30#64 = selfPtr + 0xe0#64 := by rw [BitVec.add_assoc]; rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r =
      { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xb0#64, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx22 hx27; subst hsp_r hx19 hx20 hx21 hx22 hx27; rfl]
  sym_open_inv UnchunkedNoHeaderReceivedPBOwn as ⟨hup⟩; rw [hae0]; sym_steps; sym_branch hcbz
  · have hep0 : u.epoch = 0#64 := by simpa using hcbz
    rw [hep0, encodeUint64Field_zero, List.append_nil] at hout3; rw [hep0, encodeUint64Field_zero] at hfit3
    exact reaches_to_frame ⟨_, no_hdr_recv_at_102c env block selfPtr dq u receivingHdr bs3 outBs _ TailRest
      hsp0_al hextra hcp hup hw19_1 hw22 (by omega) hout3 (saved144_mk hs.2) rfl rfl rfl rfl rfl hk, by sep_perm⟩
  · have hep_ne : u.epoch ≠ 0#64 := by simpa using hcbz
    have hfit3_assoc : bs3.length + (encodeUint64Field 1#32 u.epoch).length +
        ((encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
         (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr).length) ≤ cap := by omega
    rcases u64Field_split encodeKey_1_varint hep_ne hfit3_assoc with ⟨hep_eq, hfit_ep⟩
    have _ := encodeVarint_len_pos u.epoch
    sep_rw [stateVecCap_open_byte bs3 hvf (by omega)]; sym_steps; sym_branch hcap_ep
    · exact absurd (by simpa using hcap_ep) (bv64_cap_ne_len (by omega) (by omega))
    · sym_steps; sep_rw [stateVecCap_close_byte bs3 0x08#8 hvf (by omega)]
      sym_call (env.enc_varint_ok u.epoch (rb.sp - 144#64 + 0x18#64) bufPtr cap (bs3 ++ [0x08#8]))
      have hd1 := simd144_call hs.2 hcs
      have hout4 : ((bs3 ++ [0x08#8]) ++ encodeVarint u.epoch) ++
          encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
          encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr = outBs := by
        rw [hep_eq] at hout3; simpa [List.append_assoc] using hout3
      exact reaches_to_frame ⟨_, no_hdr_recv_at_102c env block selfPtr dq u receivingHdr _ outBs _ TailRest
        hsp0_al hextra hcp hup hw19_1 hw22
        (by rw [List.length_append, List.length_append, List.length_singleton]; omega)
        hout4 (saved144_mk hd1) rfl rfl rfl rfl rfl hk, by sep_perm⟩

set_option maxHeartbeats 350000 in
private theorem no_hdr_recv_at_fc4 {w19 w22 : BitVec 64}
    (u : V1State.Unchunked.NoHeaderReceived) (receivingHdr : Option PolynomialDecoder)
    (bs2 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x60 ≤ 2 ^ 64)
    (hw1_u : (w19 + 1#64 == 0#64) = u.auth.isNone) (hw22 : (w22 + 1#64 == 0#64) = receivingHdr.isNone)
    (hfit2 : bs2.length + (encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr).length ≤ cap)
    (hout2 : bs2 ++ encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u ++
      encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = selfPtr + 0xb0#64) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedNoHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq ⟨some u, receivingHdr⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xfc4#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x88#64) dq receivingHdr ∗
        UnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0xb0#64) dq u ∗ TailRest) post := by
  have hcode := env.code_self; have hvfec := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xfec)
  have hvff4 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xff4)
  have hm_fit : bs2.length + (encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u).length ≤ cap := by omega
  rcases msg_wrap_split V1State.Unchunked.NoHeaderReceived.encodeRaw u bs2 encodeKey_1_lenDelim hm_fit
    with ⟨hum_eq, hbs2_1, hbs2_v, _hbs3_raw⟩
  rw [List.length_append, List.length_singleton] at hbs2_v
  have hu_len : V1State.Unchunked.NoHeaderReceived.encodedLen u =
      (V1State.Unchunked.NoHeaderReceived.encodeRaw u).length := rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r =
      { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xb0#64, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx22 hx27; subst hsp_r hx19 hx20 hx21 hx22 hx27; rfl]
  sep_rw [stateVecCap_open_byte bs2 hvf hbs2_1]; sym_steps; sym_branch hcap_eq
  · exact absurd (by simpa using hcap_eq) (bv64_cap_ne_len (by omega) (by omega))
  · sym_steps; sep_rw [stateVecCap_close_byte bs2 0x0a#8 hvf hbs2_1]
    sym_call (enc_len_uc_no_header_recv_ok block (selfPtr + 0xb0#64) dq u env.ctx_len)
    have hd1 := simd144_call hs.2 hcs
    sym_open_inv as ⟨hx0_1⟩; sym_steps
    conv => arg 3; arg 2; arg 1; rw [hx0_1, hu_len]
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodeRaw u).length)
      (rb.sp - 144#64 + 0x18#64) bufPtr cap (bs2 ++ [0x0a#8]))
    have hd2 := simd144_call hd1 hcs
    have hu_def : V1State.Unchunked.NoHeaderReceived.encodeRaw u =
        encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := rfl
    have hout3 : ((bs2 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodeRaw u).length)) ++
        encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr = outBs := by
      rw [hum_eq] at hout2; nth_rw 2 [hu_def] at hout2; simpa [List.append_assoc] using hout2
    have hfit3 : ((bs2 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.NoHeaderReceived.encodeRaw u).length)).length +
        (encodeUint64Field 1#32 u.epoch).length +
        (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length +
        (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr).length ≤ cap := by
      rw [List.length_append, List.length_append, List.length_singleton]
      rw [hum_eq] at hfit2; nth_rw 2 [hu_def] at hfit2
      simp only [List.length_append, List.length_singleton] at hfit2; omega
    exact reaches_to_frame ⟨_, no_hdr_recv_at_ff8 env block selfPtr dq u receivingHdr _ outBs _ TailRest
      hsp0_al hextra hvf hcap62 hcp hw1_u hw22 hfit3 hout3 (saved144_mk hd2) rfl rfl rfl rfl rfl hk, by sep_perm⟩

private theorem no_hdr_recv_at_fbc {w19 w22 : BitVec 64} (c : V1State.Chunked.NoHeaderReceived)
    (bs2 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x60 ≤ 2 ^ 64)
    (hw19_2 : (w19 + 2#64 == 0#64) = c.uc.isNone)
    (hw19_1 : ∀ u, c.uc = some u → (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hw22 : (w22 + 1#64 == 0#64) = c.receivingHdr.isNone)
    (hfit_inner : bs2.length + (V1State.Chunked.NoHeaderReceived.encodeRaw c).length ≤ cap)
    (hout2 : bs2 ++ encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingHdr = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = selfPtr + 0xb0#64) (hx22 : r.x22 = w22) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedNoHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xfbc#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x88#64) dq c.receivingHdr ∗
        OptUnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0xb0#64) dq c.uc ∗ TailRest) post := by
  rcases c with ⟨uc, receivingHdr⟩
  have hcode := env.code_self
  have hraw_len : (V1State.Chunked.NoHeaderReceived.encodeRaw ⟨uc, receivingHdr⟩).length =
      (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr).length := by
    unfold V1State.Chunked.NoHeaderReceived.encodeRaw; exact List.length_append
  have hfit2 : bs2.length + (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr).length ≤ cap := by omega
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r =
      { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xb0#64, x22 := w22, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx22 hx27; subst hsp_r hx19 hx20 hx21 hx22 hx27; rfl]
  sym_steps; dsimp only at hw19_2 hw19_1 hw22 hout2; cases uc with
  | none =>
    dsimp only [Option.isNone] at hw19_2; sym_branch hbr_uc
    rw [encodeOptMessage_none, List.append_nil] at hout2; rw [encodeOptMessage_none, List.length_nil] at hfit2
    exact reaches_to_frame ⟨_, no_hdr_recv_at_1040 env block selfPtr dq ⟨none, receivingHdr⟩ bs2 outBs _ TailRest
      hsp0_al hextra hcp hw22 (by dsimp only; omega) hout2 (saved144_mk hs.2) rfl rfl rfl hk, by sep_perm⟩
  | some u =>
    dsimp only [Option.isNone] at hw19_2; have hw1_u := hw19_1 u rfl
    sym_branch hbr_uc; rw [encodeOptMessage_some] at hfit2 hout2; dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]
    exact reaches_to_frame ⟨_, no_hdr_recv_at_fc4 env block selfPtr dq u receivingHdr bs2 outBs _ TailRest
      hsp0_al hextra hvf hcap62 hcp hw1_u hw22 hfit2 hout2
      (saved144_mk hs.2) rfl rfl rfl rfl rfl hk, by sep_perm⟩

private theorem no_hdr_recv_at_fac {w19 w22 : BitVec 64} (c : V1State.Chunked.NoHeaderReceived)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x60 ≤ 2 ^ 64)
    (hw19_2 : (w19 + 2#64 == 0#64) = c.uc.isNone)
    (hw19_1 : ∀ u, c.uc = some u → (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hw22 : (w22 + 1#64 == 0#64) = c.receivingHdr.isNone)
    (hfit_var : bs1.length + (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw c).length)).length ≤ cap)
    (hfit_inner : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw c).length)).length +
      (V1State.Chunked.NoHeaderReceived.encodeRaw c).length ≤ cap)
    (hout : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw c).length)) ++
      V1State.Chunked.NoHeaderReceived.encodeRaw c = outBs)
    (hs : SavedRegs144 rb r)
    (hx8 : r.x8 = BitVec.ofNat 64 (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingHdr).length)
    (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx21 : r.x21 = selfPtr + 0xb0#64) (hx22 : r.x22 = w22)
    (hx23 : r.x23 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 c.uc).length)
    (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedNoHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xfac#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x88#64) dq c.receivingHdr ∗
        OptUnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0xb0#64) dq c.uc ∗ TailRest) post := by
  have hcode := env.code_self; have hvfb8 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xfb8)
  have hraw_def : V1State.Chunked.NoHeaderReceived.encodeRaw c =
      encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 c.uc ++
      encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingHdr := rfl
  have hraw_len : (V1State.Chunked.NoHeaderReceived.encodeRaw c).length =
      (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 c.uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingHdr).length := by rw [hraw_def, List.length_append]
  have hsp_r := hs.1
  have hr_eq : r = { r with
      sp := rb.sp - 144#64, x8 := BitVec.ofNat 64 (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingHdr).length,
      x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xb0#64, x22 := w22,
      x23 := BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 c.uc).length,
      x27 := outVecPtr } := by
    cases r; dsimp at hsp_r hx8 hx19 hx20 hx21 hx22 hx23 hx27; subst hsp_r hx8 hx19 hx20 hx21 hx22 hx23 hx27; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  sym_steps; sym_branch hhs
  · exact False.elim (adds_opt_hs_false (by omega) hhs)
  · sym_steps; conv => arg 3; arg 2; arg 1; rw [ofNat_add_comm_eq, ← hraw_len]
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw c).length)
      (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1)
    have hd1 := simd144_call hs.2 hcs
    have hout2 : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw c).length)) ++
        encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 c.uc ++
        encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingHdr = outBs := by
      rw [List.append_assoc, ← hraw_def]; exact hout
    exact reaches_to_frame ⟨_, no_hdr_recv_at_fbc env block selfPtr dq c _ outBs _ TailRest
      hsp0_al hextra hvf hcap62 hcp hw19_2 hw19_1 hw22 hfit_inner hout2 (saved144_mk hd1)
      rfl rfl rfl rfl rfl hk, by sep_perm⟩

set_option maxHeartbeats 350000 in
private theorem no_hdr_recv_at_d48 {w19 : BitVec 64} (c : V1State.Chunked.NoHeaderReceived)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x60 ≤ 2 ^ 64)
    (hw19_2 : (w19 + 2#64 == 0#64) = c.uc.isNone)
    (hw19_1 : ∀ u, c.uc = some u → (w19 + 1#64 == 0#64) = u.auth.isNone)
    (hfit_var : bs1.length + (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw c).length)).length ≤ cap)
    (hfit_inner : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw c).length)).length +
      (V1State.Chunked.NoHeaderReceived.encodeRaw c).length ≤ cap)
    (hout : (bs1 ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw c).length)) ++
      V1State.Chunked.NoHeaderReceived.encodeRaw c = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr) (hx21 : r.x21 = selfPtr + 0xb0#64)
    (hx23 : r.x23 = BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 c.uc).length)
    (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedNoHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq c ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xd48#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x88#64) dq c.receivingHdr ∗
        OptUnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0xb0#64) dq c.uc ∗ TailRest) post := by
  rcases c with ⟨uc, receivingHdr⟩
  have hcode := env.code_self; have hvd58 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xd58)
  have hrh_bd : (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr).length ≤ cap := by
    have : (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 receivingHdr).length ≤
        (V1State.Chunked.NoHeaderReceived.encodeRaw ⟨uc, receivingHdr⟩).length := by
      unfold V1State.Chunked.NoHeaderReceived.encodeRaw; dsimp only; rw [List.length_append]; omega
    omega
  have hsp_r := hs.1
  have hr_eq : r = { r with
      sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xb0#64,
      x23 := BitVec.ofNat 64 (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 uc).length,
      x27 := outVecPtr } := by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx23 hx27; subst hsp_r hx19 hx20 hx21 hx23 hx27; rfl
  conv => arg 3; arg 2; arg 1; rw [hr_eq]
  refine reaches_peek_optPolyDecoder (selfPtr + 0x88#64) dq receivingHdr
    (by sep_frame; exact Entails.rfl) fun w22 _rest hw22 hrep => ?_
  sym_steps; sep_rw [hrep]; cases receivingHdr with
  | none =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    sym_steps to 0xfac; apply reaches_to_frame
    refine ⟨_, no_hdr_recv_at_fac env block selfPtr dq ⟨uc, none⟩ bs1 outBs _ TailRest
      hsp0_al hextra hvf hcap62 hcp hw19_2 hw19_1 hw22 hfit_var hfit_inner hout (saved144_mk hs.2)
      rfl rfl rfl rfl rfl rfl rfl hk, by sep_perm⟩
  | some pd =>
    dsimp only [Option.isNone] at hw22; sym_branch hbr
    rw [encodeOptMessage_some] at hrh_bd; dsimp only [OptPolyDecoderPBOwn]
    have hm_pd := encodeMessage_length PolynomialDecoder.encodeRaw 2#32 pd ⟨by decide, by decide⟩
    have hpd_len : PolynomialDecoder.encodedLen pd = (PolynomialDecoder.encodeRaw pd).length := rfl
    sym_steps; sym_call (enc_len_poly_decoder_ok block (selfPtr + 0x88#64) dq pd env.ctx_len)
    have hd1 := simd144_call hs.2 hcs
    sym_open_inv as ⟨hx0_1⟩; sym_steps; sym_branch hhi
    · apply reaches_to_frame
      refine ⟨_, no_hdr_recv_at_fac env block selfPtr dq ⟨uc, some pd⟩ bs1 outBs _ TailRest
        hsp0_al hextra hvf hcap62 hcp hw19_2 hw19_1 hw22 hfit_var hfit_inner hout (saved144_mk hd1)
        ?_ rfl rfl rfl rfl rfl rfl hk, ?_⟩
      · dsimp only [encodeOptMessage]; rw [hx0_1, hpd_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_pd]
      · dsimp only [OptPolyDecoderPBOwn]; sep_perm
    · rw [hx0_1, hpd_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hhi
      exact False.elim (msg_wrap_hi_false (by omega) hhi)

private theorem no_hdr_recv_at_d18 {w19 : BitVec 64}
    (u : V1State.Unchunked.NoHeaderReceived) (receivingHdr : Option PolynomialDecoder)
    (bs1 outBs : List (BitVec 8)) (r : MachineRegs) (TailRest : SepProp)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hextra : 176 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap) (hcap62 : cap < 2 ^ 62)
    (hcp : (selfPtr + 0x88#64).toNat + 0x60 ≤ 2 ^ 64)
    (hw19_2 : (w19 + 2#64 == 0#64) = false)
    (hw19_1 : ∀ u', (some u : Option _) = some u' → (w19 + 1#64 == 0#64) = u'.auth.isNone)
    (huc_bd : (encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u).length ≤ cap)
    (hfit_var : bs1.length +
      (encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw ⟨some u, receivingHdr⟩).length)).length ≤ cap)
    (hfit_inner : (bs1 ++
      encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw ⟨some u, receivingHdr⟩).length)).length +
      (V1State.Chunked.NoHeaderReceived.encodeRaw ⟨some u, receivingHdr⟩).length ≤ cap)
    (hout : (bs1 ++
      encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw ⟨some u, receivingHdr⟩).length)) ++
      V1State.Chunked.NoHeaderReceived.encodeRaw ⟨some u, receivingHdr⟩ = outBs)
    (hs : SavedRegs144 rb r) (hx19 : r.x19 = w19) (hx20 : r.x20 = selfPtr)
    (hx21 : r.x21 = selfPtr + 0xb0#64) (hx27 : r.x27 = outVecPtr)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap outBs ∗
          ChunkedNoHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq ⟨some u, receivingHdr⟩ ∗ TailRest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xd18#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
        OptPolyDecoderPBOwn block (selfPtr + 0x88#64) dq receivingHdr ∗
        UnchunkedNoHeaderReceivedPBOwn block (selfPtr + 0xb0#64) dq u ∗ TailRest) post := by
  have hcode := env.code_self; have hvd1c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0xd1c)
  have hm_u := encodeMessage_length V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 u ⟨by decide, by decide⟩
  have hu_len : V1State.Unchunked.NoHeaderReceived.encodedLen u =
      (V1State.Unchunked.NoHeaderReceived.encodeRaw u).length := rfl
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r =
      { r with sp := rb.sp - 144#64, x19 := w19, x20 := selfPtr, x21 := selfPtr + 0xb0#64, x27 := outVecPtr } by
    cases r; dsimp at hsp_r hx19 hx20 hx21 hx27; subst hsp_r hx19 hx20 hx21 hx27; rfl]
  sym_steps; sym_call (enc_len_uc_no_header_recv_ok block (selfPtr + 0xb0#64) dq u env.ctx_len)
  have hd1 := simd144_call hs.2 hcs
  sym_open_inv as ⟨hx0_1⟩; sym_steps; sym_branch hls
  · rw [hx0_1, hu_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen] at hls
    exact False.elim (msg_wrap_ls_false (by omega) hls)
  · apply reaches_to_frame
    refine ⟨_, no_hdr_recv_at_d48 env block selfPtr dq ⟨some u, receivingHdr⟩ bs1 outBs _ TailRest
      hsp0_al hextra hvf hcap62 hcp hw19_2 hw19_1 hfit_var hfit_inner hout (saved144_mk hd1)
      rfl rfl rfl ?_ rfl hk, ?_⟩
    · dsimp only [encodeOptMessage]; rw [hx0_1, hu_len, ubfm_lsr6, hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hm_u]
    · dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]; sep_perm

end NoHeaderRecvStages

/-- Jump-table arm `+0xb20`: `V1State.InnerState.noHeaderReceived`. -/
theorem v1_arm_no_header_recv_b20_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (c : V1State.Chunked.NoHeaderReceived) (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (_hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (_hself_al : selfPtr.toNat % 8 = 0) (_hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 176 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (V1State.encodeRaw ⟨some (.noHeaderReceived c)⟩).length ≤ cap)
    (hcap62 : cap < 2 ^ 62) (_hw0 : V1Word0Spec ⟨some (.noHeaderReceived c)⟩ v1Word0) (hs0 : SavedRegs144 rb r0)
    (hx20 : r0.x20 = selfPtr) (_hx21 : r0.x21 = selfPtr + 0x80#64)
    (hx27 : r0.x27 = outVecPtr) (_hx28 : r0.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.noHeaderReceived c)⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.noHeaderReceived c)⟩ ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0xb20#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some (.noHeaderReceived c)⟩ ∗ Frame) post := by
  rcases c with ⟨uc, receivingHdr⟩
  have hcode := env.code_self
  have hab0 : (selfPtr + 0x88#64) + 0x28#64 = selfPtr + 0xb0#64 := by rw [BitVec.add_assoc]; rfl
  rcases msg_wrap_split V1State.Chunked.NoHeaderReceived.encodeRaw ⟨uc, receivingHdr⟩ curBs encodeKey_6_lenDelim hfit
    with ⟨hv1_eq, hfit1, hfit_var, hfit_inner⟩
  have hout : ((curBs ++ [0x32#8]) ++
      encodeVarint (BitVec.ofNat 64 (V1State.Chunked.NoHeaderReceived.encodeRaw ⟨uc, receivingHdr⟩).length)) ++
      V1State.Chunked.NoHeaderReceived.encodeRaw ⟨uc, receivingHdr⟩ =
      curBs ++ V1State.encodeRaw ⟨some (.noHeaderReceived ⟨uc, receivingHdr⟩)⟩ := by
    change _ = curBs ++ encodeMessage V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 ⟨uc, receivingHdr⟩
    rw [hv1_eq]; simp [List.append_assoc]
  have huc_bd : (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 uc).length ≤ cap := by
    have : (encodeOptMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 uc).length ≤
        (V1State.Chunked.NoHeaderReceived.encodeRaw ⟨uc, receivingHdr⟩).length := by
      unfold V1State.Chunked.NoHeaderReceived.encodeRaw; dsimp only; rw [List.length_append]; omega
    omega
  dsimp only [V1StatePBOwn]; refine reaches_open_v1_tagged fun v1Rest hv1Rep => ?_
  rw [self_80_8 selfPtr] at hv1Rep ⊢; sym_open_inv ChunkedNoHeaderReceivedPBOwn as ⟨hcp⟩; rw [hab0]
  have hsp_r0 := hs0.1
  conv => arg 3; arg 2; arg 1; rw [show r0 = { r0 with sp := rb.sp - 144#64, x20 := selfPtr, x27 := outVecPtr } by
    cases r0; dsimp at hsp_r0 hx20 hx27; subst hsp_r0 hx20 hx27; rfl]
  have hk_ch : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some (.noHeaderReceived ⟨uc, receivingHdr⟩)⟩) ∗
          ChunkedNoHeaderReceivedPBOwn block (selfPtr + 0x88#64) dq ⟨uc, receivingHdr⟩ ∗ (v1Rest ∗ Frame)) post := by
    intro rEnd hsEnd hx27End; apply reaches_to_frame; refine ⟨_, hk rEnd hsEnd hx27End, ?_⟩
    dsimp only [V1StatePBOwn]; rw [self_80_8 selfPtr]; sep_rw [hv1Rep]; sep_perm
  refine reaches_peek_optUcNoHeaderRecv (selfPtr + 0xb0#64) dq uc
    (by sep_frame; exact Entails.rfl) fun w19 _urest hw19_2 hw19_1 hurep => ?_
  sep_rw [stateVecCap_open_byte curBs hvf hfit1]; sym_steps; sym_branch hcap_eq
  · exact absurd (by simpa using hcap_eq) (bv64_cap_ne_len (by omega) (by omega))
  · sym_steps; sep_rw [hurep]; sep_rw [stateVecCap_close_byte curBs 0x32#8 hvf hfit1]
    cases uc with
    | none =>
      dsimp only [Option.isNone] at hw19_2; sym_branch hne2
      · exact absurd (by simpa using hw19_2) (by simpa using hne2)
      · sym_steps to 0xd48; apply reaches_to_frame
        refine ⟨_, no_hdr_recv_at_d48 env block selfPtr dq ⟨none, receivingHdr⟩ (curBs ++ [0x32#8]) _ _ (v1Rest ∗ Frame)
          hsp0_al hextra hvf hcap62 hcp hw19_2 hw19_1 hfit_var hfit_inner hout (saved144_mk hs0.2)
          rfl rfl rfl rfl rfl hk_ch, by sep_perm⟩
    | some u =>
      dsimp only [Option.isNone] at hw19_2; sym_branch hne2
      · rw [encodeOptMessage_some] at huc_bd; dsimp only [OptUnchunkedNoHeaderReceivedPBOwn]
        exact reaches_to_frame ⟨_, no_hdr_recv_at_d18 env block selfPtr dq u receivingHdr (curBs ++ [0x32#8]) _ _
          (v1Rest ∗ Frame) hsp0_al hextra hvf hcap62 hcp hw19_2 hw19_1 huc_bd hfit_var hfit_inner hout
          (saved144_mk hs0.2) rfl rfl rfl rfl hk_ch, by sep_perm⟩
      · exact absurd (by simpa using hne2) (by simpa using hw19_2)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1BBase
