/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePoly
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeUc
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode2

/-! # SPQR State Encoding Part 4: 4 Inline-Unchunked `InnerState` Arms (`Cli.SpqrSendStateEncode4`)
Proves the 4 `V1State.InnerState` arms with inlined unchunked byte-slice encoders (`headerSent`,
`headerReceived`, `keysSampled`, `ekReceivedCt1Sampled`) in [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateEncode4

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open Carbon (MachineRegs SepProp SepPersistent Dfrac Entails ptsTo ptsToU64 StackBelow regsOwn Reaches
  sepConj_elim_left sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State PolynomialEncoder PolynomialDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeKey encodeUint64Field encodeBytesField encodeMessage encodeOptMessage)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen varintLen_bounds)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx spqrSendCoinsAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn reaches_pull_pure_4 reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (OptProtoAuthenticatorOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn UnchunkedHeaderReceivedPBOwn
  OptUnchunkedHeaderReceivedPBOwn UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn ChunkedHeaderReceivedPBOwn ChunkedEkReceivedCt1SampledPBOwn V1StatePBOwn SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30 encodeOptMessage_length)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs (ubfm_lsr6 hw_clz_lsr6_eq_varintLen ofNat_add_comm_eq msg_wrap_eq adds_ofNat_hs_false msg_wrap_hi_false)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf (enc_len_poly_encoder_ok enc_len_poly_decoder_ok
  enc_len_uc_ek_sent_ok enc_len_uc_header_recv_ok enc_len_uc_header_sent_ok enc_len_uc_ct1_sent_ek_recv_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  bv64_cap_ne_len encodeVarint_len_pos uninit_split_at ratchet_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (ctx_memcpy_uninit_ok bv64_ofNat_eq_zero_iff bv64_ofNat_ne_zero_iff bv64_sub_lt_iff unpack_vec_elem vecElemTail_pos pack_vec_elem)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (VecCapFacts prostMsgEncodeFixedTagCapSpec_frameX16 prostMsgEncodeFixedTagCapSpec_frameX30
  prostMsgEncodeDynTagCapSpec_frameX16 prostMsgEncodeDynTagCapSpec_frameX30 spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice encodeBytesField_nil)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir (msg_enc_authenticator_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePoly (msg_enc_poly_encoder_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeUc (encodeUint64Field_zero encodeBytesField_pos)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers
  liftSymOk liftAtomOk reaches_with_subAtom exit_subAtom encSub1e6cAtom encSub1e6cAtom_ok encSub2434Atom encSub2434Atom_ok encSub283cAtom encSub283cAtom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase (SpqrSendEncodeMidLenDeps EncodeSavedRegs encodeSavedRegs_step ctx_spqr_send_code)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode2 (encodeSavedRegs_post_call encodeSavedRegs_post_call2 mov_strb_byte memcpy_bounds encodeUint64Field_ne)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode3 (V1ArmEncodeOk reaches_extract_pure reaches_peek_optPolyDec_in_ctx reaches_peek_optPolyEnc_in_ctx
  reaches_peek_optAuth_in_ctx reaches_peek_niche1_vec0 reaches_peek_optPolyDec_word0 reaches_peek_optPolyEnc_word0
  step_tail_polyDec3_2874 step_tail_polyDec2_2bcc step_tail_polyEnc_2de8)

attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000
attribute [local simp] prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30 prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeFixedTagCapSpec_frameX16 prostMsgEncodeFixedTagCapSpec_frameX30 prostMsgEncodeDynTagCapSpec_frameX16 prostMsgEncodeDynTagCapSpec_frameX30

/-! ## 1. Option-Peek Combinators & Sub-Atom Field Macros -/
private theorem reaches_peek_optUcEkSent_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp}
    {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.EkSent) {post : BitVec 64 → SepProp} (hperm : P ⊢ OptUnchunkedEkSentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedEkSentPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post :=
  reaches_peek_niche1_vec0 (OptUnchunkedEkSentPBOwn block p dq) 0x50 72 (·.dk) (fun u => OptProtoAuthenticatorOwn block (p + 0x18#64) dq u.auth ∗ ptsToU64 (p + 0x48#64) dq u.epoch) p dq opt hperm hk
private theorem reaches_peek_optUcEkSent_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C Regs R Frame : SepProp}
    {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.EkSent) {post : BitVec 64 → SepProp} (hperm : R ⊢ OptUnchunkedEkSentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedEkSentPBOwn block p dq opt) →
      Reaches onExit pc (C ∗ Regs ∗ ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc (C ∗ Regs ∗ R) post :=
  reaches_peek_optUcEkSent_word0 (Frame := C ∗ Regs ∗ Frame) p dq opt (Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs hperm)) (by sep_perm))
    fun w rest hiff hrep => Reaches.mono_pre (by sep_perm) (hk w rest hiff hrep)
private theorem reaches_peek_optUcHdrRecv_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderReceived) {post : BitVec 64 → SepProp} (hperm : P ⊢ OptUnchunkedHeaderReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedHeaderReceivedPBOwn block p dq opt) → Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post :=
  reaches_peek_niche1_vec0 (OptUnchunkedHeaderReceivedPBOwn block p dq) 0x50 72 (·.hdr) (fun u => OptProtoAuthenticatorOwn block (p + 0x18#64) dq u.auth ∗ ptsToU64 (p + 0x48#64) dq u.epoch) p dq opt hperm hk
private theorem reaches_peek_optUcHdrSent_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderSent) {post : BitVec 64 → SepProp} (hperm : P ⊢ OptUnchunkedHeaderSentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedHeaderSentPBOwn block p dq opt) → Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post :=
  reaches_peek_niche1_vec0 (OptUnchunkedHeaderSentPBOwn block p dq) 0x68 96 (·.ek) (fun u => SpqrByteVecOwn block (p + 0x18#64) dq u.dk ∗ OptProtoAuthenticatorOwn block (p + 0x30#64) dq u.auth ∗ ptsToU64 (p + 0x60#64) dq u.epoch) p dq opt hperm hk
private theorem reaches_peek_optUcCt1EkRecv_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct1SentEkReceived) {post : BitVec 64 → SepProp} (hperm : P ⊢ OptUnchunkedCt1SentEkReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt1SentEkReceivedPBOwn block p dq opt) → Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post :=
  reaches_peek_niche1_vec0 (OptUnchunkedCt1SentEkReceivedPBOwn block p dq) 0x80 120 (·.es)
    (fun u => SpqrByteVecOwn block (p + 0x18#64) dq u.ek ∗ SpqrByteVecOwn block (p + 0x30#64) dq u.ct1 ∗ OptProtoAuthenticatorOwn block (p + 0x48#64) dq u.auth ∗ ptsToU64 (p + 0x78#64) dq u.epoch) p dq opt hperm hk
private theorem encodeOptMsg1_some {α : Type} (encRaw : α → List (BitVec 8)) (encLen : α → Nat) (u : α) (hrl : (encRaw u).length = encLen u := by rfl) :
    encodeOptMessage encRaw 1#32 (some u) = [10#8] ++ (encodeVarint (BitVec.ofNat 64 (encLen u)) ++ encRaw u) := by
  have hk1 : encodeKey 1#32 .lengthDelimited = [10#8] := rfl
  change encodeMessage encRaw 1#32 u = _; dsimp only [encodeMessage]; rw [hk1, hrl, List.append_assoc]
private theorem encLen_lt63_of_fit {α : Type} (encRaw : α → List (BitVec 8)) (encLen : α → Nat) (u : α) {pre cap : Nat}
    (hcap63 : cap < 2 ^ 63) (hf : pre + (encodeOptMessage encRaw 1#32 (some u)).length ≤ cap) (hrl : (encRaw u).length = encLen u := by rfl) : encLen u < 2 ^ 63 := by
  rw [encodeOptMsg1_some encRaw encLen u hrl] at hf; simp only [List.length_append, List.length_singleton, hrl] at hf; omega
set_option hygiene false in
local macro "step_varint_sub" subAtom:ident "," subBase:num "," hnoVen:ident "," eqOff:num "," callOff:num "," curBs:term "," tagByte:term "," valExpr:term "," hfitV:term : tactic => `(tactic| (
  have _hv := $hnoVen (Carbon.ObjLink.CodeAtom.id $subAtom) $callOff; have _hv_pos := encodeVarint_len_pos $valExpr
  have _hfit_call : ($curBs).length + 1 + (encodeVarint $valExpr).length ≤ cap := $hfitV; have _hbs_lt : ($curBs).length < cap := by omega
  sym_open_inv SpqrByteVecCapOwn as ⟨_hv24, _, _, _hbufNe, _hbufBd⟩; have _hvf : VecCapFacts (sp + 0x590#64) bufPtr cap := ⟨_hv24, hcap63, _hbufNe, _hbufBd⟩
  simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to $eqOff; sym_branch hbeq_v
  { exact False.elim (bv64_cap_ne_len _hbs_lt hcap63 hbeq_v) }
  rw [uninit_split_at bufPtr ($curBs).length 1 cap (by omega) _hbufBd]; sym_steps to $callOff
  rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_byte $curBs $tagByte _hvf (by omega)]
  sym_call (liftAtomOk $subAtom $subBase (ratchet_encode_varint_cap_atom_ok $valExpr (sp + 0x590#64) bufPtr cap ($curBs ++ [$tagByte]) hctx))))
set_option hygiene false in
local macro "step_msg_hdr_sub" subAtom:ident "," subBase:num "," hnoVen:ident "," eqOff:num "," callLenOff:num "," callVarOff:num ","
    curBs:term "," tagByte:term "," lenCall:term "," lenExpr:term "," hfitV:term : tactic => `(tactic| (
  have _hv_l := $hnoVen (Carbon.ObjLink.CodeAtom.id $subAtom) $callLenOff; have _hv_v := $hnoVen (Carbon.ObjLink.CodeAtom.id $subAtom) $callVarOff
  have _hv_pos := encodeVarint_len_pos (BitVec.ofNat 64 $lenExpr)
  have _hfit_hv : ($curBs).length + 1 + (encodeVarint (BitVec.ofNat 64 $lenExpr)).length ≤ cap := $hfitV; have _hbs_lt : ($curBs).length < cap := by omega
  sym_open_inv SpqrByteVecCapOwn as ⟨_hv24, _, _, _hbufNe, _hbufBd⟩; have _hvf : VecCapFacts (sp + 0x590#64) bufPtr cap := ⟨_hv24, hcap63, _hbufNe, _hbufBd⟩
  simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to $eqOff; sym_branch _hbeq_h
  { exact False.elim (bv64_cap_ne_len _hbs_lt hcap63 _hbeq_h) }
  rw [uninit_split_at bufPtr ($curBs).length 1 cap (by omega) _hbufBd]; sym_steps to $callLenOff
  rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_byte $curBs $tagByte _hvf (by omega)]
  sym_call (liftAtomOk $subAtom $subBase $lenCall)
  refine reaches_pull_pure_4 fun _hx0_l => ?_; have _hcs_ml := hcs; (conv in regsOwn _ => rw [_hx0_l]); sym_steps to $callVarOff
  sym_call (liftAtomOk $subAtom $subBase (ratchet_encode_varint_cap_atom_ok (BitVec.ofNat 64 $lenExpr) (sp + 0x590#64) bufPtr cap ($curBs ++ [$tagByte]) hctx))))
set_option hygiene false in
local macro "step_memcpy_sub" subAtom:ident "," subBase:num "," hnoVen:ident "," hiOff:num "," mcOff:num "," endOff:num ","
    midBs:term "," elemBs:term "," ptrE:term "," capE:term "," hfitM:term : tactic => `(tactic| (
  have _hvm := $hnoVen (Carbon.ObjLink.CodeAtom.id $subAtom) $mcOff
  sym_open_inv SpqrByteVecCapOwn as ⟨_hv24_m, _hmid_le, _, _hbufNe_m, _hbufBd_m⟩; have _hvf_m : VecCapFacts (sp + 0x590#64) bufPtr cap := ⟨_hv24_m, hcap63, _hbufNe_m, _hbufBd_m⟩
  simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to $hiOff; sym_branch _hhi
  { exact False.elim ((by omega : ¬ cap < ($midBs).length + ($elemBs).length) ((bv64_sub_lt_iff (vlen := ($elemBs).length) _hmid_le hcap63 (by omega)).mp (by simpa using _hhi))) }
  rw [vecElemTail_pos block $ptrE .full $capE $elemBs (by omega), uninit_split_at bufPtr ($midBs).length ($elemBs).length cap $hfitM _hbufBd_m]; sym_steps to $mcOff
  have _hpure_m := memcpy_bounds $hfitM hcap63 (by omega) _hbufBd_m (by omega : ($ptrE).toNat + ($elemBs).length ≤ 2 ^ 64)
  sym_call (liftSymOk $subAtom $subBase (ctx_memcpy_uninit_ok .full $elemBs hpl hctx)); sym_open_inv as ⟨_⟩; sym_steps to $endOff
  have _hclose_sl := spqrByteVecCapOwn_close_slice $midBs $elemBs (by omega) _hvf_m $hfitM
  have _htail_back := (vecElemTail_pos block $ptrE .full $capE $elemBs (by omega)).symm))
set_option hygiene false in
local macro "step_ep_auth_sub" subAtom:ident "," subBase:num "," plSub:ident "," hnoVen:ident "," ctxSub:ident ","
    brEp:num "," eqEp:num "," callEp:num "," midOff:term "," brAu:num "," callAu:num "," endOff:term ","
    epSpOff:term "," epVal:term "," authSpOff:term "," authOpt:term "," curBs:term "," restUcProp:term ","
    regA:ident "," valA:term "," regB:ident "," valB:term "," hsIn:term "," hfitEp:term "," hfitAu:term : tactic => `(tactic| (
  suffices hAfterEp : ∀ rEp : MachineRegs, EncodeSavedRegs rb0 rb rEp sretPtr → rEp.x25 = rb.x25 → rEp.$regA = $valA → rEp.$regB = $valB →
      Reaches onExit (Carbon.ObjLink.LinkPlacement.atomAddr $plSub (Carbon.ObjLink.CodeAtom.id $subAtom) + $midOff) ($ctxSub ∗ regsOwn rEp ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
          SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap ($curBs ++ encodeUint64Field 1#32 $epVal) ∗
          OptProtoAuthenticatorOwn block (sp + $authSpOff) .full $authOpt ∗ ptsToU64 (sp + $epSpOff) .full $epVal ∗ $restUcProp) post by
    sym_steps to $brEp; sym_branch _hcbz_ep
    · have _hep0 : encodeUint64Field 1#32 $epVal = [] := (by simp only [eq_of_beq _hcbz_ep, encodeUint64Field_zero])
      exact reaches_perm_from_2nd (hAfterEp _ $hsIn (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd])) (by simp only [_hep0, List.append_nil]; sep_perm)
    · have _he_ep := encodeUint64Field_ne 1#32 $epVal 8#8 rfl (fun h0 => by rw [h0] at _hcbz_ep; simp at _hcbz_ep)
      have _hfit_e : ($curBs).length + ([8#8] ++ encodeVarint $epVal).length ≤ cap := (by rw [← _he_ep]; exact $hfitEp)
      step_varint_sub $subAtom, $subBase, $hnoVen, $eqEp, $callEp, $curBs, 8#8, $epVal, (by simp only [List.length_append, List.length_cons, List.length_nil] at _hfit_e ⊢; omega)
      exact reaches_perm_from_2nd (hAfterEp _ (encodeSavedRegs_post_call $hsIn hcs) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd])) (by simp only [_he_ep, List.append_assoc]; sep_perm)
  intro rEp hsEp hx25Ep hAEp hBEp; generalize hbsU1_def : $curBs ++ encodeUint64Field 1#32 $epVal = bsU1; have hspEp : rEp.sp = sp := hsEp.1
  (conv in regsOwn rEp => rw [show rEp = { { rEp with sp := sp, x25 := rb.x25, $regA:ident := $valA } with $regB:ident := $valB } by cases rEp; subst hspEp hx25Ep; (try subst hAEp); (try subst hBEp); rfl])
  suffices hAfterAu : ∀ rAu : MachineRegs, EncodeSavedRegs rb0 rb rAu sretPtr → rAu.x25 = rb.x25 → rAu.$regA = $valA → rAu.$regB = $valB →
      Reaches onExit (Carbon.ObjLink.LinkPlacement.atomAddr $plSub (Carbon.ObjLink.CodeAtom.id $subAtom) + $endOff) ($ctxSub ∗ regsOwn rAu ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
          SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsU1 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 $authOpt) ∗
          OptProtoAuthenticatorOwn block (sp + $authSpOff) .full $authOpt ∗ ptsToU64 (sp + $epSpOff) .full $epVal ∗ $restUcProp) post by
    refine reaches_peek_optAuth_in_ctx (sp + $authSpOff) .full $authOpt (by sep_frame; exact Entails.rfl) fun _wAu _restAu _ _hwAu1 _hrepAu => ?_
    sym_steps to $brAu; sym_branch _hbr_au
    · have _hau0 : encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 $authOpt = [] := (by simp only [_hwAu1.mp _hbr_au, encodeOptMessage])
      exact reaches_perm_from_2nd (hAfterAu _ (encodeSavedRegs_step hsEp (hsp := hspEp.symm)) rfl rfl rfl) (by sep_rw [_hrepAu]; simp only [_hau0, List.append_nil]; sep_perm)
    · cases _hau : $authOpt with
      | none => exact False.elim (Bool.eq_false_iff.mp _hbr_au (_hwAu1.mpr _hau))
      | some _a =>
        have _hv_au := $hnoVen (Carbon.ObjLink.CodeAtom.id $subAtom) $callAu; sym_steps to $callAu; rw [_hau] at _hrepAu
        refine Reaches.mono_pre (sepConj_mono_right $ctxSub (sepConj_mono_right _
          (Entails.trans (show _ ⊢ (ptsToU64 (sp + $authSpOff) .full _wAu ∗ _restAu) ∗ _ by sep_frame; exact Entails.rfl) (sepConj_mono_left _ _hrepAu)))) ?_
        dsimp only [OptProtoAuthenticatorOwn]
        have _hfit_a : bsU1.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 _a).length ≤ cap := (by
          have _hf : bsU1.length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 $authOpt).length ≤ cap := $hfitAu; rw [_hau] at _hf; simpa [encodeOptMessage] using _hf)
        sym_call (liftAtomOk $subAtom $subBase (msg_enc_authenticator_cap_atom_ok block (sp + $authSpOff) (sp + 0x590#64) bufPtr .full _a cap bsU1 hpl hctx))
        exact reaches_perm_from_2nd (hAfterAu _ (encodeSavedRegs_post_call hsEp hcs) rfl rfl rfl) (by rw [_hau]; dsimp only [OptProtoAuthenticatorOwn, encodeOptMessage]; sep_perm)
  intro rAu hsAu hx25Au hAAu hBAu; generalize hbsU2_def : bsU1 ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 $authOpt = bsU2; have hspAu : rAu.sp = sp := hsAu.1
  (conv in regsOwn rAu => rw [show rAu = { { rAu with sp := sp, x25 := rb.x25, $regA:ident := $valA } with $regB:ident := $valB } by cases rAu; subst hspAu hx25Au; (try subst hAAu); (try subst hBAu); rfl])))
set_option hygiene false in
local macro "step_bytes_field" subAtom:ident "," subBase:num "," hnoVen:ident "," brCbz:num "," eqOff:num "," callVarOff:num "," hiOff:num "," mcOff:num "," endOff:num ","
    vecSpOff:term "," elemExpr:term "," tagTerm:term "," tagByte:term "," curBs:term "," hfitProof:term "," finishZero:tacticSeq "," finishNonzero:tacticSeq : tactic => `(tactic| (
  rw [unpack_vec_elem block (sp + $vecSpOff) .full $elemExpr]
  sym_open_inv as ⟨_capE, _ptrE, _he24, _he_le, _hcapE63, _ptrENe, _ptrEBd⟩
  have _he63 : ($elemExpr).length < 2 ^ 63 := Nat.lt_of_le_of_lt _he_le _hcapE63
  have _hpackE := pack_vec_elem block (sp + $vecSpOff) _ptrE .full _capE $elemExpr _he24 _he_le _hcapE63 _ptrENe _ptrEBd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at _hpackE ⊢; sym_steps to $brCbz; sym_branch _hcbz_e
  · have _hnil := List.eq_nil_of_length_eq_zero ((bv64_ofNat_eq_zero_iff (n := ($elemExpr).length) (by omega)).mp (by simpa using _hcbz_e))
    ($finishZero)
  · have _he_pos : 1 ≤ ($elemExpr).length := (bv64_ofNat_ne_zero_iff (n := ($elemExpr).length) (by omega)).mp (by simpa using _hcbz_e)
    have _he_eq : encodeBytesField $tagTerm $elemExpr = [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($elemExpr).length) ++ $elemExpr := (by rw [encodeBytesField_pos _he_pos]; rfl)
    have _hfit_b : ($curBs).length + ([$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($elemExpr).length) ++ $elemExpr).length ≤ cap := (by rw [← _he_eq]; exact $hfitProof)
    step_varint_sub $subAtom, $subBase, $hnoVen, $eqOff, $callVarOff, $curBs, $tagByte, (BitVec.ofNat 64 ($elemExpr).length), (by simp only [List.length_append, List.length_cons, List.length_nil] at _hfit_b ⊢; omega)
    have _hcs_bv := hcs; generalize _hmidE_def : ($curBs ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 ($elemExpr).length) = _midE
    have _hmidE_fit : _midE.length + ($elemExpr).length ≤ cap := (by rw [← _hmidE_def]; simp only [List.length_append, List.length_cons, List.length_nil] at _hfit_b ⊢; omega)
    step_memcpy_sub $subAtom, $subBase, $hnoVen, $hiOff, $mcOff, $endOff, _midE, $elemExpr, _ptrE, _capE, _hmidE_fit
    have _hbs_e : _midE ++ $elemExpr = $curBs ++ encodeBytesField $tagTerm $elemExpr := (by rw [← _hmidE_def, _he_eq]; simp only [List.append_assoc]); ($finishNonzero)))

/-! ## 2. Arm 1: `headerSent` (`0x1f44`) -/
set_option maxHeartbeats 400000 in
theorem v1_enc_header_sent_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {rb0 rb rArm : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat}
    (v : V1State.Chunked.HeaderSent) (bsHdr : List (BitVec 8)) (frame : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hlen_deps : SpqrSendEncodeMidLenDeps onExit pl ctx block)
    (hs : EncodeSavedRegs rb0 rb rArm sretPtr) (hx25 : rArm.x25 = rb.x25) (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : 176 ≤ calleeStack) (hcap31 : cap < 2 ^ 31)
    (hfit : bsHdr.length + (V1State.InnerState.encode (.headerSent v)).length ≤ cap) :
    V1ArmEncodeOk onExit pl ctx block rb0 rb rArm sretPtr bufPtr cap calleeStack 0x1f44#64 (.headerSent v) bsHdr frame post := by
  unfold V1ArmEncodeOk; intro sp hk; have hcode := ctx_spqr_send_code hctx
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have _hsp_al : sp.toNat % 16 = 0 := by omega
  rcases v with ⟨uc, f2, f3⟩; let chLen := V1State.Chunked.HeaderSent.encodedLen ⟨uc, f2, f3⟩
  have hch_eq : V1State.InnerState.encode (.headerSent ⟨uc, f2, f3⟩) = [26#8] ++ (encodeVarint (BitVec.ofNat 64 chLen) ++
      (encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 uc ++
        (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 f2 ++ encodeOptMessage PolynomialDecoder.encodeRaw 3#32 f3))) := by
    have hk3 : encodeKey 3#32 .lengthDelimited = [26#8] := rfl
    unfold V1State.InnerState.encode; simp only [encodeMessage, hk3]; change [26#8] ++ (encodeVarint (BitVec.ofNat 64 chLen) ++ _) = _
    unfold V1State.Chunked.HeaderSent.encodeRaw; simp [List.append_assoc]
  have hfit1 : bsHdr.length + 1 + (encodeVarint (BitVec.ofNat 64 chLen)).length ≤ cap := by rw [hch_eq] at hfit; simp [List.length_append] at hfit ⊢; omega
  have _hpos_v := encodeVarint_len_pos (BitVec.ofNat 64 chLen); have hc0 : cap ≠ 0 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hch_lt63 : chLen < 2 ^ 63 := by
    rw [hch_eq] at hfit; change (V1State.Chunked.HeaderSent.encodeRaw ⟨uc, f2, f3⟩).length < 2 ^ 63; unfold V1State.Chunked.HeaderSent.encodeRaw; simp [List.length_append] at hfit ⊢; omega
  dsimp only [V1StatePBOwn]; refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, Carbon.sepExists_sepConj_right]; exact Entails.rfl) ?_
  refine Reaches.exists_left fun tailV1 => Reaches.mono_pre
    (show _ ⊢ ⌜(sp + 0x12e0#64).toNat + 0xe0 ≤ 2 ^ 64 ∧ tailV1.length = 40⌝ ∗ (ctx ∗ regsOwn rArm ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
      SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsHdr ∗ ChunkedHeaderSentPBOwn block (sp + 0x12e8#64) .full ⟨uc, f2, f3⟩ ∗
      (ptsToU64 (sp + 0x12e0#64) .full 0x8000000000000002#64 ∗ ptsTo (sp + 0x1398#64) .full tailV1 ∗ frame)) by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) (Reaches.pure_left fun hbdV1 => ?_)
  let v1Shell : SepProp := ptsToU64 (sp + 0x12e0#64) .full 0x8000000000000002#64 ∗ ptsTo (sp + 0x1398#64) .full tailV1 ∗ frame
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ (regsOwn rArm ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
    SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsHdr ∗ ChunkedHeaderSentPBOwn block (sp + 0x12e8#64) .full ⟨uc, f2, f3⟩ ∗ v1Shell) by dsimp only [v1Shell]; sep_perm) ?_
  refine reaches_with_subAtom encSub1e6cAtom 0x1e6c 0x0d8 hcode encSub1e6cAtom_ok (by decide) ?_; intro pl1 ctx1 _
  have _ : SepPersistent ctx1 := inferInstance; have hno_ven1 : ∀ id off, pl1.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
  have hspA : rArm.sp = sp := hs.1
  (conv in regsOwn rArm => rw [show rArm = { rArm with sp := sp, x25 := rb.x25 } by cases rArm; subst hspA hx25; rfl])
  step_msg_hdr_sub encSub1e6cAtom, 0x1e6c, hno_ven1, 0x0ec, 0x108, 0x110, bsHdr, 26#8, (hlen_deps.enc_ch_hs (sp + 0x12e8#64) .full ⟨uc, f2, f3⟩), chLen, hfit1
  sym_bind_regs rV; have hs2 := encodeSavedRegs_post_call2 (r2 := rV) hs _hcs_ml hcs
  generalize hbsV_def : (bsHdr ++ [26#8]) ++ encodeVarint (BitVec.ofNat 64 chLen) = bsV; dsimp only [ChunkedHeaderSentPBOwn]
  refine reaches_extract_pure (φ := (sp + 0x12e8#64).toNat + 0xb0 ≤ 2 ^ 64) (by sep_frame; exact Entails.rfl) fun hbdCh => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  suffices hAfterUc : ∀ rU : MachineRegs, EncodeSavedRegs rb0 rb rU sretPtr → rU.x25 = rb.x25 →
      Reaches onExit (pl1.atomAddr encSub1e6cAtom.id + 0x218#64) (ctx1 ∗ regsOwn rU ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsV ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 uc) ∗
        OptUnchunkedEkSentPBOwn block (sp + 0x12e8#64) .full uc ∗ OptPolyEncoderPBOwn block (sp + 0x1338#64) .full f2 ∗ OptPolyDecoderPBOwn block (sp + 0x1370#64) .full f3 ∗ v1Shell) post by
    refine reaches_peek_optUcEkSent_in_ctx (sp + 0x12e8#64) .full uc (by sep_frame; exact Entails.rfl) fun wUc restUc hwUc_iff hrepUc => ?_
    sym_steps to 0x11c; sym_branch hbr_uc
    · exact reaches_perm_from_2nd (hAfterUc _ (encodeSavedRegs_step hs2) rfl) (by sep_rw [hrepUc]; simp only [hwUc_iff.mp hbr_uc, encodeOptMessage, List.append_nil]; sep_perm)
    · cases huc : uc with
      | none => exact False.elim (Bool.eq_false_iff.mp hbr_uc (hwUc_iff.mpr huc))
      | some u =>
        have huc_msg : encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 (some u) = [10#8] ++ (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u)) ++
            (encodeUint64Field 1#32 u.epoch ++ (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ encodeBytesField 3#32 u.dk))) := by
          rw [encodeOptMsg1_some V1State.Unchunked.EkSent.encodeRaw V1State.Unchunked.EkSent.encodedLen u]; conv_lhs => rhs; rhs; unfold V1State.Unchunked.EkSent.encodeRaw
          simp only [List.append_assoc]
        have hu_lt63 := encLen_lt63_of_fit V1State.Unchunked.EkSent.encodeRaw V1State.Unchunked.EkSent.encodedLen u hcap63
          (pre := bsV.length) (by rw [← hbsV_def]; rw [hch_eq, huc] at hfit; simp [List.length_append] at hfit ⊢; omega)
        rw [huc] at hrepUc
        refine Reaches.mono_pre (sepConj_mono_right ctx1 (sepConj_mono_right _
          (Entails.trans (show _ ⊢ (ptsToU64 (sp + 0x12e8#64) .full wUc ∗ restUc) ∗ _ by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hrepUc)))) ?_
        dsimp only [OptUnchunkedEkSentPBOwn]
        step_msg_hdr_sub encSub1e6cAtom, 0x1e6c, hno_ven1, 0x12c, 0x148, 0x150, bsV, 10#8, (enc_len_uc_ek_sent_ok block (sp + 0x12e8#64) .full u hctx),
          (V1State.Unchunked.EkSent.encodedLen u), (by rw [← hbsV_def]; rw [hch_eq, huc, huc_msg] at hfit; simp [List.length_append] at hfit ⊢; omega)
        sym_bind_regs rPreU; have hs_uv := encodeSavedRegs_post_call2 (r2 := rPreU) hs2 _hcs_ml hcs
        generalize hbsU0_def : (bsV ++ [10#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u)) = bsU0; dsimp only [UnchunkedEkSentPBOwn]
        refine reaches_extract_pure (φ := (sp + 0x12e8#64).toNat + 0x50 ≤ 2 ^ 64) (by sep_frame; exact Entails.rfl) fun huc_bd => ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        step_ep_auth_sub encSub1e6cAtom, 0x1e6c, pl1, hno_ven1, ctx1, 0x158, 0x168, 0x184, 0x188#64, 0x190, 0x1a4, 0x1a8#64, 0x1330#64, u.epoch, 0x1300#64, u.auth, bsU0,
          (SpqrByteVecOwn block (sp + 0x12e8#64) .full u.dk ∗ OptPolyEncoderPBOwn block (sp + 0x1338#64) .full f2 ∗ OptPolyDecoderPBOwn block (sp + 0x1370#64) .full f3 ∗ v1Shell),
          x20, (sp + 0x1260#64), x20, (sp + 0x1260#64), hs_uv, (by rw [← hbsU0_def, ← hbsV_def]; rw [hch_eq, huc, huc_msg] at hfit; simp [List.length_append] at hfit ⊢; omega),
          (by rw [← hbsU1_def, ← hbsU0_def, ← hbsV_def]; rw [hch_eq, huc, huc_msg] at hfit; simp [List.length_append] at hfit ⊢; omega)
        have hpackUc : (SpqrByteVecOwn block (sp + 0x12e8#64) .full u.dk ∗ OptProtoAuthenticatorOwn block (sp + 0x1300#64) .full u.auth ∗ ptsToU64 (sp + 0x1330#64) .full u.epoch) ⊢
            OptUnchunkedEkSentPBOwn block (sp + 0x12e8#64) .full (some u) := by
          dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left huc_bd (by sep_perm)
        step_bytes_field encSub1e6cAtom, 0x1e6c, hno_ven1, 0x1ac, 0x1c0, 0x1e0, 0x1f4, 0x208, 0x218, 0x12e8#64, u.dk, 3#32, 26#8, bsU2,
          (by rw [← hbsU2_def, ← hbsU1_def, ← hbsU0_def, ← hbsV_def]; rw [hch_eq, huc, huc_msg] at hfit; simp [List.length_append] at hfit ⊢; omega),
          have hbs_u : bsU2 = bsV ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 (some u) := by rw [← hbsU2_def, ← hbsU1_def, ← hbsU0_def, huc_msg, _hnil]; simp [encodeBytesField_nil, List.append_assoc]
          exact reaches_perm_from_2nd (hAfterUc _ (encodeSavedRegs_step hsAu (hsp := hspAu.symm)) rfl) (by rw [huc, hbs_u]; sep_rw [_hpackE, hpackUc]; sep_perm),
          have hbs_u : _midE ++ u.dk = bsV ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 (some u) := by rw [_hbs_e, ← hbsU2_def, ← hbsU1_def, ← hbsU0_def, huc_msg]; simp [List.append_assoc]
          exact reaches_perm_from_2nd (hAfterUc _ (encodeSavedRegs_post_call2 hsAu _hcs_bv hcs) rfl) (by rw [huc, ← hbs_u]; sep_rw [_hclose_sl, Entails.of_eq _htail_back, _hpackE, hpackUc]; sep_perm)
  intro rU hsU hx25U; generalize hbsU_def : bsV ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 uc = bsU
  have hspU : rU.sp = sp := hsU.1; (conv in regsOwn rU => rw [show rU = { rU with sp := sp, x25 := rb.x25 } by cases rU; subst hspU hx25U; rfl])
  suffices hAfterF2 : ∀ rF : MachineRegs, EncodeSavedRegs rb0 rb rF sretPtr → rF.x20 = sp + 0x1260#64 → rF.x25 = rb.x25 →
      Reaches onExit (pl1.atomAddr encSub1e6cAtom.id + 0x238#64) (ctx1 ∗ regsOwn rF ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsU ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 f2) ∗
        OptUnchunkedEkSentPBOwn block (sp + 0x12e8#64) .full uc ∗ OptPolyEncoderPBOwn block (sp + 0x1338#64) .full f2 ∗ OptPolyDecoderPBOwn block (sp + 0x1370#64) .full f3 ∗ v1Shell) post by
    refine reaches_peek_optPolyEnc_in_ctx (sp + 0x1338#64) .full f2 (by sep_frame; exact Entails.rfl) fun wF2 restF2 hwF2_iff hrepF2 => ?_
    sym_steps to 0x228; sym_branch hbr_f2
    · exact reaches_perm_from_2nd (hAfterF2 _ (encodeSavedRegs_step hsU (hsp := hspU.symm)) rfl rfl) (by sep_rw [hrepF2]; simp only [hwF2_iff.mp hbr_f2, encodeOptMessage, List.append_nil]; sep_perm)
    · cases hf2 : f2 with
      | none => exact False.elim (Bool.eq_false_iff.mp hbr_f2 (hwF2_iff.mpr hf2))
      | some pe =>
        have _hv_pe := hno_ven1 encSub1e6cAtom.id 0x234; sym_steps to 0x234; rw [hf2] at hrepF2
        refine Reaches.mono_pre (sepConj_mono_right ctx1 (sepConj_mono_right _
          (Entails.trans (show _ ⊢ (ptsToU64 (sp + 0x1338#64) .full wF2 ∗ restF2) ∗ _ by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hrepF2)))) ?_
        dsimp only [OptPolyEncoderPBOwn]
        have _hfit_pe : bsU.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pe).length ≤ cap := by
          rw [← hbsU_def, ← hbsV_def]; rw [hch_eq, hf2] at hfit; simp [encodeOptMessage, List.length_append] at hfit ⊢; omega
        sym_call (liftAtomOk encSub1e6cAtom 0x1e6c (msg_enc_poly_encoder_cap_atom_ok block (sp + 0x1338#64) (sp + 0x590#64) bufPtr .full pe cap bsU hpl hctx (enc_len_poly_encoder_ok block (sp + 0x1338#64) .full pe hctx)))
        exact reaches_perm_from_2nd (hAfterF2 _ (encodeSavedRegs_post_call hsU hcs) rfl rfl) (by rw [hf2]; dsimp only [OptPolyEncoderPBOwn, encodeOptMessage]; sep_perm)
  intro rF hsF hx20F hx25F; generalize hbsF_def : bsU ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 f2 = bsF; have hspF : rF.sp = sp := hsF.1
  (conv in regsOwn rF => rw [show rF = { rF with sp := sp, x20 := sp + 0x1260#64, x25 := rb.x25 } by cases rF; subst hspF hx20F hx25F; rfl])
  have hcloseV1 : (OptUnchunkedEkSentPBOwn block (sp + 0x12e8#64) .full uc ∗ OptPolyEncoderPBOwn block (sp + 0x1338#64) .full f2 ∗
      OptPolyDecoderPBOwn block (sp + 0x1370#64) .full f3 ∗ v1Shell) ⊢ V1StatePBOwn block (sp + 0x12e0#64) .full ⟨some (.headerSent ⟨uc, f2, f3⟩)⟩ ∗ frame := by
    have hp := pure_sepConj_intro_left hbdV1 (pure_sepConj_intro_left hbdCh (Entails.rfl :
      OptUnchunkedEkSentPBOwn block (sp + 0x12e8#64) .full uc ∗ OptPolyEncoderPBOwn block (sp + 0x1338#64) .full f2 ∗ OptPolyDecoderPBOwn block (sp + 0x1370#64) .full f3 ∗ v1Shell ⊢ _))
    dsimp only [V1StatePBOwn, ChunkedHeaderSentPBOwn]; rw [sepExists_sepConj_left]
    refine Entails.trans hp (Entails.trans ?_ (sepExists_intro _ tailV1)); dsimp only [v1Shell]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_peek_optPolyDec_in_ctx (sp + 0x1370#64) .full f3 (by sep_frame; exact Entails.rfl) fun wF3 restF3 hwF3_iff hrepF3 => ?_
  sym_steps to 0x240; sym_branch hbr_f3
  · have hf3_n := hwF3_iff.mp hbr_f3
    refine exit_subAtom 0x184c#64 (by dsimp only [pl1]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]) ?_
    have hbs_fin : bsF = bsHdr ++ V1State.InnerState.encode (.headerSent ⟨uc, f2, f3⟩) := by rw [← hbsF_def, ← hbsU_def, ← hbsV_def, hch_eq, hf3_n]; simp [encodeOptMessage, List.append_assoc]
    exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_step hsF (hsp := hspF.symm)) rfl) (by rw [hbs_fin]; sep_frame; sep_rw [hrepF3]; exact Entails.trans (by sep_perm) hcloseV1)
  · cases hf3 : f3 with
    | none => exact False.elim (Bool.eq_false_iff.mp hbr_f3 (hwF3_iff.mpr hf3))
    | some pd =>
      sym_steps 2; rw [hf3] at hrepF3
      refine exit_subAtom 0x2874#64 (by dsimp only [pl1]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
      refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right _
        (Entails.trans (show _ ⊢ (ptsToU64 (sp + 0x1370#64) .full wF3 ∗ restF3) ∗ _ by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hrepF3)))) ?_
      dsimp only [OptPolyDecoderPBOwn]
      have hfit_pd : bsF.length + (encodeMessage PolynomialDecoder.encodeRaw 3#32 pd).length ≤ cap := by
        rw [← hbsF_def, ← hbsU_def, ← hbsV_def]; rw [hch_eq, hf3] at hfit; simp [encodeOptMessage, List.length_append] at hfit ⊢; omega
      refine reaches_perm_from_2nd (step_tail_polyDec3_2874 (block := block) (bufPtr := bufPtr) (msgPtr := sp + 0x1370#64) pd bsF
        (ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ OptUnchunkedEkSentPBOwn block (sp + 0x12e8#64) .full uc ∗ OptPolyEncoderPBOwn block (sp + 0x1338#64) .full f2 ∗ v1Shell)
        hpl hctx (encodeSavedRegs_step hsF (hsp := hspF.symm)) rfl rfl hsp0_al hsp0_bnd hstack hfit_pd fun rEnd hsEnd hx25End => reaches_perm_from_2nd (hk rEnd hsEnd hx25End) ?_) (by sep_perm)
      have hbs_fin : bsF ++ encodeMessage PolynomialDecoder.encodeRaw 3#32 pd = bsHdr ++ V1State.InnerState.encode (.headerSent ⟨uc, f2, f3⟩) := by
        rw [← hbsF_def, ← hbsU_def, ← hbsV_def, hch_eq, hf3]; simp [encodeOptMessage, List.append_assoc]
      rw [hbs_fin]; rw [hf3]; rw [hf3] at hcloseV1; dsimp only [OptPolyDecoderPBOwn] at hcloseV1; dsimp only [sp] at hcloseV1 ⊢; sep_frame; exact Entails.trans (by sep_perm) hcloseV1

/-! ## 3. Shared Stage 1–2 Prefix & Arms 2–4 (`headerReceived`, `keysSampled`, `ekReceivedCt1Sampled`) -/
set_option hygiene false in
local macro "v1_inline_stage12" innerCtor:ident "," outerTag:term "," tagByte:term "," discWord:term ","
    loc1:num "," eqOff1:num "," brUc1:num "," callUcLen1:num "," brHi1:num "," midNoneOff:term "," midSomeOff:term ","
    loc2None:num "," loc2Some:num "," brF2Len:num "," callF2Len:num "," brHi2:num "," endNoneOff:term "," endSomeOff:term ","
    loc3None:num "," loc3Some:num "," brHs3:num "," callVar3:num "," rB1:ident "," rUc:ident "," rF1:ident "," rB2:ident "," rF2:ident ","
    ChOwn:ident "," ChEncRaw:ident "," tailSpOff:term "," tailByteLen:num "," chSize:term ","
    OptUcOwn:ident "," peekUc:ident "," ucLenThm:ident "," ucEncRaw:ident "," ucEncLen:ident ","
    f2SpOff:term "," OptF2Own:ident "," peekF2:ident "," f2LenThm:ident "," f2EncRaw:ident "," f2EncLen:ident : tactic => `(tactic| (
  unfold V1ArmEncodeOk; intro sp hk; have hcode := ctx_spqr_send_code hctx
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have _hsp_al : sp.toNat % 16 = 0 := by omega
  rcases v with ⟨uc, f2⟩
  let f1Len := (encodeOptMessage $ucEncRaw 1#32 uc).length; let f2Len := (encodeOptMessage $f2EncRaw 2#32 f2).length; let innerLen := f1Len + f2Len
  have hch_eq : V1State.InnerState.encode ($innerCtor ⟨uc, f2⟩) =
      [$tagByte] ++ (encodeVarint (BitVec.ofNat 64 innerLen) ++ (encodeOptMessage $ucEncRaw 1#32 uc ++ encodeOptMessage $f2EncRaw 2#32 f2)) := by
    have hkT : encodeKey $outerTag .lengthDelimited = [$tagByte] := rfl
    have hrl : ($ChEncRaw ⟨uc, f2⟩).length = innerLen := by unfold $ChEncRaw; simp only [List.length_append]; rfl
    unfold V1State.InnerState.encode; simp only [encodeMessage, hkT, hrl]; unfold $ChEncRaw; (try simp only [List.append_assoc]); (try rfl)
  have _hpos_v := encodeVarint_len_pos (BitVec.ofNat 64 innerLen)
  have hbsHdr_lt : bsHdr.length < cap := by rw [hch_eq] at hfit; simp [List.length_append] at hfit; omega
  have hc0 : cap ≠ 0 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hinner_lt63 : innerLen < 2 ^ 63 := by rw [hch_eq] at hfit; simp [List.length_append] at hfit; omega
  dsimp only [V1StatePBOwn, $ChOwn:ident]
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, Carbon.sepExists_sepConj_right]; exact Entails.rfl) ?_
  refine Reaches.exists_left fun tailV1 => Reaches.mono_pre
    (show _ ⊢ ⌜(sp + 0x12e0#64).toNat + 0xe0 ≤ 2 ^ 64 ∧ tailV1.length = $tailByteLen⌝ ∗ ⌜(sp + 0x12e8#64).toNat + $chSize ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rArm ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsHdr ∗
        ($OptUcOwn block (sp + 0x12e8#64) .full uc ∗ $OptF2Own block (sp + $f2SpOff) .full f2) ∗ (ptsToU64 (sp + 0x12e0#64) .full $discWord ∗ ptsTo (sp + $tailSpOff) .full tailV1 ∗ frame)) by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) (Reaches.pure_left fun hbdV1 => Reaches.pure_left fun hbdCh => ?_)
  let v1Shell : SepProp := ptsToU64 (sp + 0x12e0#64) .full $discWord ∗ ptsTo (sp + $tailSpOff) .full tailV1 ∗ frame
  have hcloseV1 : ($OptUcOwn block (sp + 0x12e8#64) .full uc ∗ $OptF2Own block (sp + $f2SpOff) .full f2 ∗ v1Shell) ⊢
      V1StatePBOwn block (sp + 0x12e0#64) .full ⟨some ($innerCtor ⟨uc, f2⟩)⟩ ∗ frame := by
    have hp := pure_sepConj_intro_left hbdV1 (pure_sepConj_intro_left hbdCh (Entails.rfl :
      $OptUcOwn block (sp + 0x12e8#64) .full uc ∗ $OptF2Own block (sp + $f2SpOff) .full f2 ∗ v1Shell ⊢ _))
    dsimp only [V1StatePBOwn, $ChOwn:ident]; rw [sepExists_sepConj_left]
    refine Entails.trans hp (Entails.trans ?_ (sepExists_intro _ tailV1))
    dsimp only [v1Shell]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  suffices hMid : ∀ (rM : MachineRegs) (wUc : BitVec 64), EncodeSavedRegs rb0 rb rM sretPtr →
      rM.$rB1 = sp + 0x1260#64 → rM.$rUc = wUc → ((wUc + 1#64 == 0#64) = true ↔ uc = none) → rM.$rF1 = BitVec.ofNat 64 f1Len →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + $midSomeOff) (ctx ∗ regsOwn rM ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsHdr ++ [$tagByte]) ∗ $OptUcOwn block (sp + 0x12e8#64) .full uc ∗ $OptF2Own block (sp + $f2SpOff) .full f2 ∗ v1Shell) post by
    refine $peekUc (sp + 0x12e8#64) .full uc (by sep_frame; exact Entails.rfl) fun wUc restUc hwUc_iff hrepUc => ?_
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ (regsOwn rArm ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
      SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsHdr ∗ ptsToU64 (sp + 0x12e8#64) .full wUc ∗ restUc ∗ $OptF2Own block (sp + $f2SpOff) .full f2 ∗ v1Shell) by dsimp only [v1Shell]; sep_perm) ?_
    refine reaches_with_subAtom encSub1e6cAtom 0x1e6c $loc1 hcode encSub1e6cAtom_ok (by decide) ?_; intro pl1 ctx1 _
    have _ : SepPersistent ctx1 := inferInstance; have hno_ven1 : ∀ id off, pl1.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
    have hspA : rArm.sp = sp := hs.1; (conv in regsOwn rArm => rw [show rArm = { rArm with sp := sp } by cases rArm; subst hspA; rfl])
    sym_open_inv SpqrByteVecCapOwn as ⟨hv24, _, _, hbufNe, hbufBd⟩; have hvf : VecCapFacts (sp + 0x590#64) bufPtr cap := ⟨hv24, hcap63, hbufNe, hbufBd⟩
    simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to $eqOff1; sym_branch hbeq0
    · exact False.elim (bv64_cap_ne_len hbsHdr_lt hcap63 hbeq0)
    · rw [uninit_split_at bufPtr bsHdr.length 1 cap (by omega) hbufBd]; sym_steps to $brUc1
      rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_byte bsHdr $tagByte hvf (by omega)]; sym_branch hbr_uc1
      · have huc_n := hwUc_iff.mp hbr_uc1; have hf1_0 : f1Len = 0 := by simp [f1Len, huc_n, encodeOptMessage]
        refine exit_subAtom $midNoneOff (by dsimp only [pl1]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
        refine reaches_with_subAtom encSub2434Atom 0x2434 $loc2None hcode encSub2434Atom_ok (by decide) ?_; intro pl2a ctx2a _
        have _ : SepPersistent ctx2a := inferInstance; sym_steps to $loc2Some
        refine exit_subAtom $midSomeOff (by dsimp only [pl2a]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
        exact reaches_perm_from_2nd (hMid _ wUc (encodeSavedRegs_step hs (hsp := hspA.symm)) rfl rfl hwUc_iff (by simp [hf1_0])) (by sep_rw [hrepUc]; sep_perm)
      · cases huc : uc with
        | none => exact False.elim (Bool.eq_false_iff.mp hbr_uc1 (hwUc_iff.mpr huc))
        | some u =>
          have _hv_u := hno_ven1 encSub1e6cAtom.id $callUcLen1; sym_steps to $callUcLen1; rw [huc] at hrepUc
          refine Reaches.mono_pre (sepConj_mono_right ctx1 (sepConj_mono_right _
            (Entails.trans (show _ ⊢ (ptsToU64 (sp + 0x12e8#64) .full wUc ∗ restUc) ∗ _ by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hrepUc)))) ?_
          dsimp only [$OptUcOwn:ident]
          have hf1_eq : f1Len = 1 + varintLen (BitVec.ofNat 64 ($ucEncLen u)) + $ucEncLen u := by
            dsimp only [f1Len]; rw [huc, encodeOptMessage_length $ucEncRaw 1#32 (some u) ⟨by decide, by decide⟩]; rfl
          have hu_lt63 : $ucEncLen u < 2 ^ 63 := by have := (varintLen_bounds (BitVec.ofNat 64 ($ucEncLen u))).1; omega
          sym_call (liftAtomOk encSub1e6cAtom 0x1e6c ($ucLenThm block (sp + 0x12e8#64) .full u hctx))
          refine reaches_pull_pure_4 fun hx0_u => ?_; have hcs1 := hcs; (conv in regsOwn _ => rw [hx0_u]); sym_steps to $brHi1; sym_branch hbr_hi1
          · refine exit_subAtom $midSomeOff (by dsimp only [pl1]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
            have hxF1_eq : BitVec.ofNat 64 ($ucEncLen u) + (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ($ucEncLen u) ||| 1#64)) ^^^ 63#64) +
                (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ($ucEncLen u) ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6) + 1#64 =
                BitVec.ofNat 64 f1Len := by (try rw [ubfm_lsr6]); rw [hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hf1_eq]
            exact reaches_perm_from_2nd (hMid _ wUc (encodeSavedRegs_post_call hs hcs1) rfl rfl hwUc_iff (by (try dsimp only); (try rw [ubfm_lsr6]); exact hxF1_eq))
              (by rw [huc]; dsimp only [$OptUcOwn:ident]; sep_perm)
          · (try rw [ubfm_lsr6] at hbr_hi1); rw [hw_clz_lsr6_eq_varintLen] at hbr_hi1
            exact False.elim (msg_wrap_hi_false (by have := (varintLen_bounds (BitVec.ofNat 64 ($ucEncLen u))).1; omega) hbr_hi1)
  intro rM wUc hsM hxB1M hxUcM hwUc_iff hxF1M
  suffices hEnd : ∀ (rE : MachineRegs) (wF2 : BitVec 64), EncodeSavedRegs rb0 rb rE sretPtr →
      rE.$rB1 = sp + 0x1260#64 → rE.$rB2 = sp + 0x1260#64 → rE.$rUc = wUc → rE.$rF1 = BitVec.ofNat 64 f1Len →
      rE.$rF2 = wF2 → ((wF2 + 1#64 == 0#64) = true ↔ f2 = none) → rE.x8 = BitVec.ofNat 64 f2Len →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + $endSomeOff) (ctx ∗ regsOwn rE ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsHdr ++ [$tagByte]) ∗ $OptUcOwn block (sp + 0x12e8#64) .full uc ∗ $OptF2Own block (sp + $f2SpOff) .full f2 ∗ v1Shell) post by
    refine $peekF2 (sp + $f2SpOff) .full f2 (by sep_frame; exact Entails.rfl) fun wF2 restF2 hwF2_iff hrepF2 => ?_
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ (regsOwn rM ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
      SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsHdr ++ [$tagByte]) ∗ $OptUcOwn block (sp + 0x12e8#64) .full uc ∗ ptsToU64 (sp + $f2SpOff) .full wF2 ∗ restF2 ∗ v1Shell) by sep_perm) ?_
    refine reaches_with_subAtom encSub2434Atom 0x2434 $loc2Some hcode encSub2434Atom_ok (by decide) ?_; intro pl2 ctx2 _
    have _ : SepPersistent ctx2 := inferInstance; have hno_ven2 : ∀ id off, pl2.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers; have hspM : rM.sp = sp := hsM.1
    (conv in regsOwn rM => rw [show rM = { rM with sp := sp, $rB1:ident := sp + 0x1260#64, $rUc:ident := wUc, $rF1:ident := BitVec.ofNat 64 f1Len } by
      cases rM; subst hspM hxB1M hxUcM hxF1M; rfl])
    sym_steps to $brF2Len; sym_branch hbr_f2
    · have hf2_n := hwF2_iff.mp hbr_f2; have hf2_0 : f2Len = 0 := by simp [f2Len, hf2_n, encodeOptMessage]
      refine exit_subAtom $endNoneOff (by dsimp only [pl2]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
      refine reaches_with_subAtom encSub283cAtom 0x283c $loc3None hcode encSub283cAtom_ok (by decide) ?_; intro pl3a ctx3a _
      have _ : SepPersistent ctx3a := inferInstance; sym_steps to $loc3Some
      refine exit_subAtom $endSomeOff (by dsimp only [pl3a]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
      exact reaches_perm_from_2nd (hEnd _ wF2 (encodeSavedRegs_step hsM (hsp := hspM.symm)) rfl rfl rfl rfl rfl hwF2_iff (by simp [hf2_0])) (by sep_rw [hrepF2]; sep_perm)
    · cases hf2 : f2 with
      | none => exact False.elim (Bool.eq_false_iff.mp hbr_f2 (hwF2_iff.mpr hf2))
      | some p2 =>
        have _hv_f2 := hno_ven2 encSub2434Atom.id $callF2Len; sym_steps to $callF2Len; rw [hf2] at hrepF2
        refine Reaches.mono_pre (sepConj_mono_right ctx2 (sepConj_mono_right _
          (Entails.trans (show _ ⊢ (ptsToU64 (sp + $f2SpOff) .full wF2 ∗ restF2) ∗ _ by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hrepF2)))) ?_
        dsimp only [$OptF2Own:ident]
        have hf2_eq : f2Len = 1 + varintLen (BitVec.ofNat 64 ($f2EncLen p2)) + $f2EncLen p2 := by
          dsimp only [f2Len]; rw [hf2, encodeOptMessage_length $f2EncRaw 2#32 (some p2) ⟨by decide, by decide⟩]; rfl
        have hp2_lt63 : $f2EncLen p2 < 2 ^ 63 := by have := (varintLen_bounds (BitVec.ofNat 64 ($f2EncLen p2))).1; omega
        sym_call (liftAtomOk encSub2434Atom 0x2434 ($f2LenThm block (sp + $f2SpOff) .full p2 hctx))
        refine reaches_pull_pure_4 fun hx0_p2 => ?_; have hcs2 := hcs; (conv in regsOwn _ => rw [hx0_p2]); sym_steps to $brHi2; sym_branch hbr_hi2
        · refine exit_subAtom $endSomeOff (by dsimp only [pl2]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
          have hx8_eq : BitVec.ofNat 64 ($f2EncLen p2) + (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ($f2EncLen p2) ||| 1#64)) ^^^ 63#64) +
              (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ($f2EncLen p2) ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6) + 1#64 =
              BitVec.ofNat 64 f2Len := by (try rw [ubfm_lsr6]); rw [hw_clz_lsr6_eq_varintLen, msg_wrap_eq, ← hf2_eq]
          exact reaches_perm_from_2nd (hEnd _ wF2 (encodeSavedRegs_post_call hsM hcs2) rfl rfl rfl rfl rfl hwF2_iff (by (try dsimp only); (try rw [ubfm_lsr6]); exact hx8_eq))
            (by rw [hf2]; dsimp only [$OptF2Own:ident]; sep_perm)
        · (try rw [ubfm_lsr6] at hbr_hi2); rw [hw_clz_lsr6_eq_varintLen] at hbr_hi2
          exact False.elim (msg_wrap_hi_false (by have := (varintLen_bounds (BitVec.ofNat 64 ($f2EncLen p2))).1; omega) hbr_hi2)
  intro rE wF2 hsE hxB1E hxB2E hxUcE hxF1E hxF2E hwF2_iff hx8E
  refine reaches_with_subAtom encSub283cAtom 0x283c $loc3Some hcode encSub283cAtom_ok (by decide) ?_; intro pl3 ctx3 _
  have _ : SepPersistent ctx3 := inferInstance; have hno_ven3 : ∀ id off, pl3.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
  have _hv_var3 := hno_ven3 encSub283cAtom.id $callVar3; have hspE : rE.sp = sp := hsE.1
  (conv in regsOwn rE => rw [show rE = { { rE with sp := sp, x8 := BitVec.ofNat 64 f2Len, $rB1:ident := sp + 0x1260#64, $rUc:ident := wUc, $rF1:ident := BitVec.ofNat 64 f1Len, $rF2:ident := wF2 } with $rB2:ident := sp + 0x1260#64 } by
    cases rE; subst hspE hx8E hxB1E; (try subst hxB2E); subst hxUcE hxF1E hxF2E; rfl])
  sym_steps to $brHs3; sym_branch hbr_hs3
  { exact False.elim (adds_ofNat_hs_false (by omega) hbr_hs3) }
  sym_steps to $callVar3; (conv in regsOwn _ => rw [ofNat_add_comm_eq])
  have _hfit_v : bsHdr.length + 1 + (encodeVarint (BitVec.ofNat 64 innerLen)).length ≤ cap := by rw [hch_eq] at hfit; simp [List.length_append] at hfit ⊢; omega
  sym_call (liftAtomOk encSub283cAtom 0x283c (ratchet_encode_varint_cap_atom_ok (BitVec.ofNat 64 innerLen) (sp + 0x590#64) bufPtr cap (bsHdr ++ [$tagByte]) hctx))
  sym_bind_regs rV; have hs_v := encodeSavedRegs_post_call (r2 := rV) hsE hcs; generalize hbsV_def : (bsHdr ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 innerLen) = bsV))
set_option hygiene false in
local macro "step_stage3_tail_f2" innerCtor:ident "," brF2E:num "," nSteps:num "," tailPc:term ","
    tailThm:ident "," f2SpOff:term "," OptUcOwn:ident "," OptF2Own:ident "," f2EncRaw:ident : tactic => `(tactic| (
  sym_steps to $brF2E; sym_branch hbr_f2e
  · have hf2_n := hwF2_iff.mp hbr_f2e
    refine exit_subAtom 0x184c#64 (by dsimp only [pl3]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]) ?_
    have hbs_fin : bsU = bsHdr ++ V1State.InnerState.encode ($innerCtor ⟨uc, f2⟩) := by rw [← hbsU_def, ← hbsV_def, hch_eq, hf2_n]; simp [encodeOptMessage, List.append_assoc]
    exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_step hsU (hsp := hspU.symm)) rfl) (by rw [hbs_fin]; sep_frame; exact Entails.trans (by sep_perm) hcloseV1)
  · cases hf2 : f2 with
    | none => exact False.elim (Bool.eq_false_iff.mp hbr_f2e (hwF2_iff.mpr hf2))
    | some p2 =>
      sym_steps $nSteps; refine exit_subAtom $tailPc (by dsimp only [pl3]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
      dsimp only [$OptF2Own:ident]
      have hfit_p2 : bsU.length + (encodeMessage $f2EncRaw 2#32 p2).length ≤ cap := by rw [← hbsU_def, ← hbsV_def]; rw [hch_eq, hf2] at hfit; simp [encodeOptMessage, List.length_append] at hfit ⊢; omega
      refine reaches_perm_from_2nd ($tailThm (block := block) (bufPtr := bufPtr) (msgPtr := sp + $f2SpOff) p2 bsU
        (ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ $OptUcOwn block (sp + 0x12e8#64) .full uc ∗ v1Shell) hpl hctx (encodeSavedRegs_step hsU (hsp := hspU.symm)) rfl rfl hsp0_al hsp0_bnd hstack hfit_p2
        fun rEnd hsEnd hx25End => reaches_perm_from_2nd (hk rEnd hsEnd hx25End) ?_) (by sep_perm)
      have hbs_fin : bsU ++ encodeMessage $f2EncRaw 2#32 p2 = bsHdr ++ V1State.InnerState.encode ($innerCtor ⟨uc, f2⟩) := by rw [← hbsU_def, ← hbsV_def, hch_eq, hf2]; simp [encodeOptMessage, List.append_assoc]
      rw [hbs_fin]; rw [hf2]; rw [hf2] at hcloseV1; dsimp only [$OptF2Own:ident] at hcloseV1; dsimp only [sp] at hcloseV1 ⊢; sep_frame; exact Entails.trans (by sep_perm) hcloseV1))
set_option maxHeartbeats 400000 in
private theorem step_uc_hdr_recv_283c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {rb0 rb rPre : MachineRegs} {sretPtr bufPtr wUc wF2 : BitVec 64} {cap calleeStack : Nat}
    (uc : Option V1State.Unchunked.HeaderReceived) (bsV : List (BitVec 8)) (rest : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hsPre : EncodeSavedRegs rb0 rb rPre sretPtr)
    (hx20 : rPre.x20 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx22 : rPre.x22 = wF2) (hx24 : rPre.x24 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx25 : rPre.x25 = wUc)
    (hwUc_iff : (wUc + 1#64 == 0#64) = true ↔ uc = none) (hsp_al : (rb0.sp - 0x1f80#64).toNat % 16 = 0) (hstack : 176 ≤ calleeStack) (hc0 : cap ≠ 0) (hcap63 : cap < 2 ^ 63)
    (hfitUc : bsV.length + (encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 uc).length ≤ cap)
    (hk : ∀ rU : MachineRegs, EncodeSavedRegs rb0 rb rU sretPtr → rU.x20 = (rb0.sp - 0x1f80#64) + 0x1260#64 → rU.x22 = wF2 → rU.x25 = rb.x25 →
      let sp := rb0.sp - 0x1f80#64; let pl3 := shiftAtomPl pl spqrSendCoinsAtom.id encSub283cAtom.id 0x283c
      Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x384#64) ((CodeAtomLoaded encSub283cAtom pl3 ∗ ctx) ∗ regsOwn rU ∗ StackBelow sp calleeStack ∗
        ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsV ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 uc) ∗
        OptUnchunkedHeaderReceivedPBOwn block (sp + 0x12e8#64) .full uc ∗ rest) post) :
    let sp := rb0.sp - 0x1f80#64; let pl3 := shiftAtomPl pl spqrSendCoinsAtom.id encSub283cAtom.id 0x283c
    Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x280#64) ((CodeAtomLoaded encSub283cAtom pl3 ∗ ctx) ∗ regsOwn rPre ∗ StackBelow sp calleeStack ∗
      ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsV ∗ OptUnchunkedHeaderReceivedPBOwn block (sp + 0x12e8#64) .full uc ∗ rest) post := by
  intro sp pl3; let ctx3 := CodeAtomLoaded encSub283cAtom pl3 ∗ ctx; change Reaches onExit _ (ctx3 ∗ _) post
  have _ : SepPersistent ctx3 := inferInstance; have _hcode3 : ctx3 ⊢ CodeAtomLoaded encSub283cAtom pl3 := sepConj_elim_left _ _
  have hno_ven3 : ∀ id off, pl3.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers; have _hsp_al := hsp_al; have hspPre : rPre.sp = sp := hsPre.1
  (conv in regsOwn rPre => rw [show rPre = { rPre with sp := sp, x20 := sp + 0x1260#64, x22 := wF2, x24 := sp + 0x1260#64, x25 := wUc } by cases rPre; subst hspPre hx20 hx22 hx24 hx25; rfl])
  sym_steps to 0x288; sym_branch hbr_uce
  · exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_step hsPre (hsp := hspPre.symm)) rfl rfl rfl) (by simp only [hwUc_iff.mp hbr_uce, encodeOptMessage, List.append_nil]; sep_perm)
  · cases huc : uc with
    | none => exact False.elim (Bool.eq_false_iff.mp hbr_uce (hwUc_iff.mpr huc))
    | some u =>
      have huc_msg : encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 (some u) = [10#8] ++ (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u)) ++
          (encodeUint64Field 1#32 u.epoch ++ (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ encodeBytesField 3#32 u.hdr))) := by
        rw [encodeOptMsg1_some V1State.Unchunked.HeaderReceived.encodeRaw V1State.Unchunked.HeaderReceived.encodedLen u]; conv_lhs => rhs; rhs; unfold V1State.Unchunked.HeaderReceived.encodeRaw
        simp only [List.append_assoc]
      have hu_lt63 := encLen_lt63_of_fit V1State.Unchunked.HeaderReceived.encodeRaw V1State.Unchunked.HeaderReceived.encodedLen u hcap63 (by rw [huc] at hfitUc; exact hfitUc)
      dsimp only [OptUnchunkedHeaderReceivedPBOwn]
      step_msg_hdr_sub encSub283cAtom, 0x283c, hno_ven3, 0x298, 0x2b4, 0x2bc, bsV, 10#8, (enc_len_uc_header_recv_ok block (sp + 0x12e8#64) .full u hctx),
        (V1State.Unchunked.HeaderReceived.encodedLen u), (by rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega)
      sym_bind_regs rPreU; have hs_uv := encodeSavedRegs_post_call2 (r2 := rPreU) hsPre _hcs_ml hcs
      generalize hbsU0_def : (bsV ++ [10#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderReceived.encodedLen u)) = bsU0; dsimp only [UnchunkedHeaderReceivedPBOwn]
      refine reaches_extract_pure (φ := (sp + 0x12e8#64).toNat + 0x50 ≤ 2 ^ 64) (by sep_frame; exact Entails.rfl) fun huc_bd => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      step_ep_auth_sub encSub283cAtom, 0x283c, pl3, hno_ven3, ctx3, 0x2c4, 0x2d4, 0x2f0, 0x2f4#64, 0x2fc, 0x310, 0x314#64, 0x1330#64, u.epoch, 0x1300#64, u.auth, bsU0,
        (SpqrByteVecOwn block (sp + 0x12e8#64) .full u.hdr ∗ rest), x20, (sp + 0x1260#64), x22, wF2, hs_uv, (by rw [← hbsU0_def]; rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega),
        (by rw [← hbsU1_def, ← hbsU0_def]; rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega)
      have hpackUc : (SpqrByteVecOwn block (sp + 0x12e8#64) .full u.hdr ∗ OptProtoAuthenticatorOwn block (sp + 0x1300#64) .full u.auth ∗ ptsToU64 (sp + 0x1330#64) .full u.epoch) ⊢
          OptUnchunkedHeaderReceivedPBOwn block (sp + 0x12e8#64) .full (some u) := by
        dsimp only [OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left huc_bd (by sep_perm)
      step_bytes_field encSub283cAtom, 0x283c, hno_ven3, 0x318, 0x32c, 0x34c, 0x360, 0x374, 0x384, 0x12e8#64, u.hdr, 3#32, 26#8, bsU2,
        (by rw [← hbsU2_def, ← hbsU1_def, ← hbsU0_def]; rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega),
        have hbs_u : bsU2 = bsV ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 (some u) := by rw [← hbsU2_def, ← hbsU1_def, ← hbsU0_def, huc_msg, _hnil]; simp [encodeBytesField_nil, List.append_assoc]
        exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_step hsAu (hsp := hspAu.symm)) rfl rfl rfl) (by rw [huc, hbs_u]; sep_rw [_hpackE, hpackUc]; dsimp only [sp]; sep_perm),
        have hbs_u : _midE ++ u.hdr = bsV ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 (some u) := by rw [_hbs_e, ← hbsU2_def, ← hbsU1_def, ← hbsU0_def, huc_msg]; simp [List.append_assoc]
        exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_post_call2 hsAu _hcs_bv hcs) rfl rfl rfl) (by rw [huc, ← hbs_u]; sep_rw [_hclose_sl, Entails.of_eq _htail_back, _hpackE, hpackUc]; dsimp only [sp]; sep_perm)
set_option maxHeartbeats 400000 in
theorem v1_enc_header_recv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {rb0 rb rArm : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat}
    (v : V1State.Chunked.HeaderReceived) (bsHdr : List (BitVec 8)) (frame : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hs : EncodeSavedRegs rb0 rb rArm sretPtr)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : 176 ≤ calleeStack)
    (hcap31 : cap < 2 ^ 31) (hfit : bsHdr.length + (V1State.InnerState.encode (.headerReceived v)).length ≤ cap) :
    V1ArmEncodeOk onExit pl ctx block rb0 rb rArm sretPtr bufPtr cap calleeStack 0x2258#64 (.headerReceived v) bsHdr frame post := by
  v1_inline_stage12 V1State.InnerState.headerReceived, 7#32, 58#8, 0x8000000000000006#64,
    0x3ec, 0x3f8, 0x420, 0x428, 0x450, 0x2644#64, 0x2648#64, 0x210, 0x214, 0x224, 0x22c, 0x254, 0x2aa8#64, 0x2aac#64,
    0x26c, 0x270, 0x274, 0x27c, x24, x25, x26, x20, x22, ChunkedHeaderReceivedPBOwn, V1State.Chunked.HeaderReceived.encodeRaw, 0x1360#64, 96, 0x78,
    OptUnchunkedHeaderReceivedPBOwn, reaches_peek_optUcHdrRecv_word0, enc_len_uc_header_recv_ok, V1State.Unchunked.HeaderReceived.encodeRaw, V1State.Unchunked.HeaderReceived.encodedLen,
    0x1338#64, OptPolyDecoderPBOwn, reaches_peek_optPolyDec_word0, enc_len_poly_decoder_ok, PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen
  have hfitUc : bsV.length + (encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 uc).length ≤ cap := by rw [← hbsV_def]; rw [hch_eq] at hfit; simp [List.length_append] at hfit ⊢; omega
  refine reaches_perm_from_2nd (step_uc_hdr_recv_283c (block := block) (bufPtr := bufPtr) uc bsV (OptPolyDecoderPBOwn block (sp + 0x1338#64) .full f2 ∗ v1Shell)
    hpl hctx hs_v rfl rfl rfl rfl hwUc_iff _hsp_al hstack hc0 hcap63 hfitUc ?_) (by dsimp only [sp, pl3, ctx3]; sep_perm)
  intro rU hsU hx20U hx22U hx25U; change Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x384#64) (ctx3 ∗ _) post
  generalize hbsU_def : bsV ++ encodeOptMessage V1State.Unchunked.HeaderReceived.encodeRaw 1#32 uc = bsU; have hspU : rU.sp = sp := hsU.1
  (conv in regsOwn rU => rw [show rU = { rU with sp := sp, x20 := sp + 0x1260#64, x22 := wF2, x25 := rb.x25 } by cases rU; subst hspU hx20U hx22U hx25U; rfl])
  step_stage3_tail_f2 V1State.InnerState.headerReceived, 0x388, 1, 0x2bcc#64, step_tail_polyDec2_2bcc, 0x1338#64, OptUnchunkedHeaderReceivedPBOwn, OptPolyDecoderPBOwn, PolynomialDecoder.encodeRaw
set_option maxHeartbeats 400000 in
private theorem step_uc_hdr_sent_dk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {rb0 rb rEk : MachineRegs} {sretPtr bufPtr wF2 : BitVec 64} {cap calleeStack : Nat}
    (u : V1State.Unchunked.HeaderSent) (bsV bsU3 : List (BitVec 8)) (rest : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hsEk : EncodeSavedRegs rb0 rb rEk sretPtr)
    (hx25Ek : rEk.x25 = rb.x25) (hx26Ek : rEk.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx27Ek : rEk.x27 = wF2)
    (hsp_al : (rb0.sp - 0x1f80#64).toNat % 16 = 0) (huc_bd : ((rb0.sp - 0x1f80#64) + 0x12e8#64).toNat + 0x68 ≤ 2 ^ 64)
    (hstack : 176 ≤ calleeStack) (hc0 : cap ≠ 0) (hcap63 : cap < 2 ^ 63) (hfitDk : bsU3.length + (encodeBytesField 4#32 u.dk).length ≤ cap)
    (hbs_eq : bsU3 ++ encodeBytesField 4#32 u.dk = bsV ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 (some u))
    (hk : ∀ rU : MachineRegs, EncodeSavedRegs rb0 rb rU sretPtr → rU.x25 = rb.x25 → rU.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64 → rU.x27 = wF2 →
      let sp := rb0.sp - 0x1f80#64; let pl3 := shiftAtomPl pl spqrSendCoinsAtom.id encSub283cAtom.id 0x283c
      Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x258#64) ((CodeAtomLoaded encSub283cAtom pl3 ∗ ctx) ∗ regsOwn rU ∗ StackBelow sp calleeStack ∗
        ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsV ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 (some u)) ∗
        OptUnchunkedHeaderSentPBOwn block (sp + 0x12e8#64) .full (some u) ∗ rest) post) :
    let sp := rb0.sp - 0x1f80#64; let pl3 := shiftAtomPl pl spqrSendCoinsAtom.id encSub283cAtom.id 0x283c
    Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x1e0#64) ((CodeAtomLoaded encSub283cAtom pl3 ∗ ctx) ∗ regsOwn rEk ∗ StackBelow sp calleeStack ∗
      ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsU3 ∗ SpqrByteVecOwn block (sp + 0x12e8#64) .full u.ek ∗
      SpqrByteVecOwn block (sp + 0x1300#64) .full u.dk ∗ OptProtoAuthenticatorOwn block (sp + 0x1318#64) .full u.auth ∗ ptsToU64 (sp + 0x1348#64) .full u.epoch ∗ rest) post := by
  intro sp pl3; let ctx3 := CodeAtomLoaded encSub283cAtom pl3 ∗ ctx; change Reaches onExit _ (ctx3 ∗ _) post
  have _ : SepPersistent ctx3 := inferInstance; have _hcode3 : ctx3 ⊢ CodeAtomLoaded encSub283cAtom pl3 := sepConj_elim_left _ _
  have hno_ven3 : ∀ id off, pl3.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers; have _hsp_al := hsp_al; have hspEk : rEk.sp = sp := hsEk.1
  (conv in regsOwn rEk => rw [show rEk = { rEk with sp := sp, x25 := rb.x25, x26 := sp + 0x1260#64, x27 := wF2 } by cases rEk; subst hspEk hx25Ek hx26Ek hx27Ek; rfl])
  have hpackUc : (SpqrByteVecOwn block (sp + 0x12e8#64) .full u.ek ∗ SpqrByteVecOwn block (sp + 0x1300#64) .full u.dk ∗
      OptProtoAuthenticatorOwn block (sp + 0x1318#64) .full u.auth ∗ ptsToU64 (sp + 0x1348#64) .full u.epoch) ⊢ OptUnchunkedHeaderSentPBOwn block (sp + 0x12e8#64) .full (some u) := by
    dsimp only [OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left huc_bd (by sep_perm)
  step_bytes_field encSub283cAtom, 0x283c, hno_ven3, 0x1e4, 0x1f8, 0x218, 0x22c, 0x240, 0x258, 0x1300#64, u.dk, 4#32, 34#8, bsU3, hfitDk,
    have hbs_u : bsU3 = bsV ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 (some u) := by rw [← hbs_eq, _hnil]; simp only [encodeBytesField_nil, List.append_nil]
    sym_bind_regs rEnd; refine Reaches.mono_pre ?_ (hk rEnd (encodeSavedRegs_step hsEk (hsp := hspEk.symm)) rfl rfl rfl); rw [← hbs_u]; sep_rw [_hpackE, hpackUc]; dsimp only [sp, pl3, ctx3]; sep_perm,
    have hbs_u : _midE ++ u.dk = bsV ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 (some u) := by rw [_hbs_e, ← hbs_eq]
    sym_bind_regs rEnd; refine Reaches.mono_pre ?_ (hk rEnd (encodeSavedRegs_post_call2 hsEk _hcs_bv hcs) rfl rfl rfl); rw [← hbs_u]; sep_rw [_hclose_sl, Entails.of_eq _htail_back, _hpackE, hpackUc]; dsimp only [sp, pl3, ctx3]; sep_perm
set_option maxHeartbeats 400000 in
private theorem step_uc_hdr_sent_283c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {rb0 rb rPre : MachineRegs} {sretPtr bufPtr wUc wF2 : BitVec 64} {cap calleeStack : Nat}
    (uc : Option V1State.Unchunked.HeaderSent) (bsV : List (BitVec 8)) (rest : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hsPre : EncodeSavedRegs rb0 rb rPre sretPtr)
    (hx22 : rPre.x22 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx24 : rPre.x24 = wUc) (hx25 : rPre.x25 = rb.x25) (hx26 : rPre.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx27 : rPre.x27 = wF2)
    (hwUc_iff : (wUc + 1#64 == 0#64) = true ↔ uc = none) (hsp_al : (rb0.sp - 0x1f80#64).toNat % 16 = 0) (hstack : 176 ≤ calleeStack) (hc0 : cap ≠ 0) (hcap63 : cap < 2 ^ 63)
    (hfitUc : bsV.length + (encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 uc).length ≤ cap)
    (hk : ∀ rU : MachineRegs, EncodeSavedRegs rb0 rb rU sretPtr → rU.x25 = rb.x25 → rU.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64 → rU.x27 = wF2 →
      let sp := rb0.sp - 0x1f80#64; let pl3 := shiftAtomPl pl spqrSendCoinsAtom.id encSub283cAtom.id 0x283c
      Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x258#64) ((CodeAtomLoaded encSub283cAtom pl3 ∗ ctx) ∗ regsOwn rU ∗ StackBelow sp calleeStack ∗
        ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsV ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 uc) ∗
        OptUnchunkedHeaderSentPBOwn block (sp + 0x12e8#64) .full uc ∗ rest) post) :
    let sp := rb0.sp - 0x1f80#64; let pl3 := shiftAtomPl pl spqrSendCoinsAtom.id encSub283cAtom.id 0x283c
    Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x0d8#64) ((CodeAtomLoaded encSub283cAtom pl3 ∗ ctx) ∗ regsOwn rPre ∗ StackBelow sp calleeStack ∗
      ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsV ∗ OptUnchunkedHeaderSentPBOwn block (sp + 0x12e8#64) .full uc ∗ rest) post := by
  intro sp pl3; let ctx3 := CodeAtomLoaded encSub283cAtom pl3 ∗ ctx; change Reaches onExit _ (ctx3 ∗ _) post
  have _ : SepPersistent ctx3 := inferInstance; have _hcode3 : ctx3 ⊢ CodeAtomLoaded encSub283cAtom pl3 := sepConj_elim_left _ _
  have hno_ven3 : ∀ id off, pl3.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers; have _hsp_al := hsp_al; have hspPre : rPre.sp = sp := hsPre.1
  (conv in regsOwn rPre => rw [show rPre = { rPre with sp := sp, x22 := sp + 0x1260#64, x24 := wUc, x25 := rb.x25, x26 := sp + 0x1260#64, x27 := wF2 } by cases rPre; subst hspPre hx22 hx24 hx25 hx26 hx27; rfl])
  sym_steps to 0x0dc; sym_branch hbr_uce
  · exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_step hsPre (hsp := hspPre.symm)) rfl rfl rfl) (by simp only [hwUc_iff.mp hbr_uce, encodeOptMessage, List.append_nil]; sep_perm)
  · cases huc : uc with
    | none => exact False.elim (Bool.eq_false_iff.mp hbr_uce (hwUc_iff.mpr huc))
    | some u =>
      have huc_msg : encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 (some u) = [10#8] ++ (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u)) ++
          (encodeUint64Field 1#32 u.epoch ++ (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ (encodeBytesField 3#32 u.ek ++ encodeBytesField 4#32 u.dk)))) := by
        rw [encodeOptMsg1_some V1State.Unchunked.HeaderSent.encodeRaw V1State.Unchunked.HeaderSent.encodedLen u]; conv_lhs => rhs; rhs; unfold V1State.Unchunked.HeaderSent.encodeRaw
        simp only [List.append_assoc]
      have hu_lt63 := encLen_lt63_of_fit V1State.Unchunked.HeaderSent.encodeRaw V1State.Unchunked.HeaderSent.encodedLen u hcap63 (by rw [huc] at hfitUc; exact hfitUc)
      dsimp only [OptUnchunkedHeaderSentPBOwn]
      step_msg_hdr_sub encSub283cAtom, 0x283c, hno_ven3, 0x0ec, 0x108, 0x110, bsV, 10#8, (enc_len_uc_header_sent_ok block (sp + 0x12e8#64) .full u hctx),
        (V1State.Unchunked.HeaderSent.encodedLen u), (by rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega)
      sym_bind_regs rPreU; have hs_uv := encodeSavedRegs_post_call2 (r2 := rPreU) hsPre _hcs_ml hcs
      generalize hbsU0_def : (bsV ++ [10#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u)) = bsU0; dsimp only [UnchunkedHeaderSentPBOwn]
      refine reaches_extract_pure (φ := (sp + 0x12e8#64).toNat + 0x68 ≤ 2 ^ 64) (by sep_frame; exact Entails.rfl) fun huc_bd => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      step_ep_auth_sub encSub283cAtom, 0x283c, pl3, hno_ven3, ctx3, 0x118, 0x128, 0x144, 0x148#64, 0x150, 0x164, 0x168#64, 0x1348#64, u.epoch, 0x1318#64, u.auth, bsU0,
        (SpqrByteVecOwn block (sp + 0x12e8#64) .full u.ek ∗ SpqrByteVecOwn block (sp + 0x1300#64) .full u.dk ∗ rest), x26, (sp + 0x1260#64), x27, wF2, hs_uv,
        (by rw [← hbsU0_def]; rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega),
        (by rw [← hbsU1_def, ← hbsU0_def]; rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega)
      suffices hAfterEk : ∀ rEk : MachineRegs, EncodeSavedRegs rb0 rb rEk sretPtr → rEk.x25 = rb.x25 → rEk.x26 = sp + 0x1260#64 → rEk.x27 = wF2 →
          Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x1e0#64) (ctx3 ∗ regsOwn rEk ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
            SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsU2 ++ encodeBytesField 3#32 u.ek) ∗ SpqrByteVecOwn block (sp + 0x12e8#64) .full u.ek ∗
            SpqrByteVecOwn block (sp + 0x1300#64) .full u.dk ∗ OptProtoAuthenticatorOwn block (sp + 0x1318#64) .full u.auth ∗ ptsToU64 (sp + 0x1348#64) .full u.epoch ∗ rest) post by
        step_bytes_field encSub283cAtom, 0x283c, hno_ven3, 0x16c, 0x180, 0x1a0, 0x1b4, 0x1c8, 0x1e0, 0x12e8#64, u.ek, 3#32, 26#8, bsU2,
          (by rw [← hbsU2_def, ← hbsU1_def, ← hbsU0_def]; rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega),
          sym_bind_regs rEnd; refine Reaches.mono_pre ?_ (hAfterEk rEnd (encodeSavedRegs_step hsAu (hsp := hspAu.symm)) rfl rfl rfl); simp only [show encodeBytesField 3#32 u.ek = [] by simp [_hnil, encodeBytesField_nil], List.append_nil]; sep_rw [_hpackE]; sep_perm,
          sym_bind_regs rEnd; refine Reaches.mono_pre ?_ (hAfterEk rEnd (encodeSavedRegs_post_call2 hsAu _hcs_bv hcs) rfl rfl rfl); rw [← _hbs_e]; sep_rw [_hclose_sl, Entails.of_eq _htail_back, _hpackE]; sep_perm
      intro rEk hsEk hx25Ek hx26Ek hx27Ek; generalize hbsU3_def : bsU2 ++ encodeBytesField 3#32 u.ek = bsU3
      exact step_uc_hdr_sent_dk (block := block) (bufPtr := bufPtr) u bsV bsU3 rest hpl hctx hsEk hx25Ek hx26Ek hx27Ek _hsp_al huc_bd hstack hc0 hcap63
        (by rw [← hbsU3_def, ← hbsU2_def, ← hbsU1_def, ← hbsU0_def]; rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega)
        (by rw [← hbsU3_def, ← hbsU2_def, ← hbsU1_def, ← hbsU0_def, huc_msg]; simp [List.append_assoc])
        fun rU hsU hx25U hx26U hx27U => by simpa only [huc] using hk rU hsU hx25U hx26U hx27U
set_option maxHeartbeats 400000 in
theorem v1_enc_keys_sampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {rb0 rb rArm : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat}
    (v : V1State.Chunked.KeysSampled) (bsHdr : List (BitVec 8)) (frame : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hs : EncodeSavedRegs rb0 rb rArm sretPtr)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : 176 ≤ calleeStack)
    (hcap31 : cap < 2 ^ 31) (hfit : bsHdr.length + (V1State.InnerState.encode (.keysSampled v)).length ≤ cap) :
    V1ArmEncodeOk onExit pl ctx block rb0 rb rArm sretPtr bufPtr cap calleeStack 0x21a8#64 (.keysSampled v) bsHdr frame post := by
  v1_inline_stage12 V1State.InnerState.keysSampled, 2#32, 18#8, 0x8000000000000001#64,
    0x33c, 0x348, 0x374, 0x37c, 0x3a4, 0x25f8#64, 0x25fc#64, 0x1c4, 0x1c8, 0x1d8, 0x1e0, 0x208, 0x28fc#64, 0x2900#64,
    0x0c0, 0x0c4, 0x0c8, 0x0d0, x22, x24, x25, x26, x27, ChunkedKeysSampledPBOwn, V1State.Chunked.KeysSampled.encodeRaw, 0x1388#64, 56, 0xa0,
    OptUnchunkedHeaderSentPBOwn, reaches_peek_optUcHdrSent_word0, enc_len_uc_header_sent_ok, V1State.Unchunked.HeaderSent.encodeRaw, V1State.Unchunked.HeaderSent.encodedLen,
    0x1350#64, OptPolyEncoderPBOwn, reaches_peek_optPolyEnc_word0, enc_len_poly_encoder_ok, PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen
  sym_steps 1
  have hfitUc : bsV.length + (encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 uc).length ≤ cap := by rw [← hbsV_def]; rw [hch_eq] at hfit; simp [List.length_append] at hfit ⊢; omega
  refine reaches_perm_from_2nd (step_uc_hdr_sent_283c (block := block) (bufPtr := bufPtr) uc bsV (OptPolyEncoderPBOwn block (sp + 0x1350#64) .full f2 ∗ v1Shell)
    hpl hctx (encodeSavedRegs_step hs_v) rfl rfl rfl rfl rfl hwUc_iff _hsp_al hstack hc0 hcap63 hfitUc ?_) (by dsimp only [sp, pl3, ctx3]; sep_perm)
  intro rU hsU hx25U hx26U hx27U; change Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x258#64) (ctx3 ∗ _) post
  generalize hbsU_def : bsV ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 uc = bsU; have hspU : rU.sp = sp := hsU.1
  (conv in regsOwn rU => rw [show rU = { rU with sp := sp, x25 := rb.x25, x26 := sp + 0x1260#64, x27 := wF2 } by cases rU; subst hspU hx25U hx26U hx27U; rfl])
  step_stage3_tail_f2 V1State.InnerState.keysSampled, 0x260, 2, 0x2de8#64, step_tail_polyEnc_2de8, 0x1350#64, OptUnchunkedHeaderSentPBOwn, OptPolyEncoderPBOwn, PolynomialEncoder.encodeRaw
private def encSub2cf0Atom : Carbon.ObjLink.CodeAtom :=
  { id := { unit := "__spqr_send_enc_sub", idx := 0x2cf0 }, align := 4, bytes := [
      0xf8#8, 0x8b#8, 0x49#8, 0xf9#8, 0x58#8, 0x03#8, 0x00#8, 0xb4#8, 0xe1#8, 0xd3#8, 0x42#8, 0xf9#8, 0xe8#8, 0xcb#8, 0x42#8, 0xf9#8, 0xf9#8, 0x87#8, 0x49#8, 0xf9#8, 0x1f#8, 0x01#8, 0x01#8, 0xeb#8, 0xa0#8, 0x36#8, 0x00#8, 0x54#8, 0xe8#8, 0xcf#8, 0x42#8, 0xf9#8, 0x49#8, 0x04#8, 0x80#8, 0x52#8, 0x2a#8, 0x04#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0x09#8, 0x69#8, 0x21#8, 0x38#8, 0xe1#8, 0x43#8, 0x16#8, 0x91#8, 0xea#8, 0xd3#8, 0x02#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0xd3#8, 0x42#8, 0xf9#8, 0xe8#8, 0xcb#8, 0x42#8, 0xf9#8, 0x08#8, 0x01#8, 0x1a#8, 0xcb#8, 0x1f#8, 0x03#8, 0x08#8, 0xeb#8, 0xa8#8, 0x35#8, 0x00#8, 0x54#8, 0xe8#8, 0xcf#8, 0x42#8, 0xf9#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x01#8, 0x1a#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x03#8, 0x18#8, 0x8b#8, 0xe8#8, 0xd3#8, 0x02#8, 0xf9#8, 0xf8#8, 0x97#8, 0x49#8, 0xf9#8, 0xf9#8, 0x0b#8,
      0x40#8, 0xf9#8, 0x78#8, 0x03#8, 0x00#8, 0xb4#8, 0xe1#8, 0xd3#8, 0x42#8, 0xf9#8, 0xe8#8, 0xcb#8, 0x42#8, 0xf9#8, 0xf9#8, 0x93#8, 0x49#8, 0xf9#8, 0x1f#8, 0x01#8, 0x01#8, 0xeb#8, 0xe0#8, 0x35#8, 0x00#8, 0x54#8, 0xe8#8, 0xcf#8, 0x42#8, 0xf9#8, 0x49#8, 0x05#8, 0x80#8, 0x52#8, 0x2a#8, 0x04#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0x09#8, 0x69#8, 0x21#8, 0x38#8, 0xe1#8, 0x43#8, 0x16#8, 0x91#8, 0xea#8, 0xd3#8, 0x02#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0xd3#8, 0x42#8, 0xf9#8, 0xe8#8, 0xcb#8, 0x42#8, 0xf9#8, 0x08#8, 0x01#8, 0x1a#8, 0xcb#8, 0x1f#8, 0x03#8, 0x08#8, 0xeb#8, 0xe8#8, 0x34#8, 0x00#8, 0x54#8, 0xe8#8, 0xcf#8, 0x42#8, 0xf9#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x01#8, 0x1a#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf9#8, 0x0b#8, 0x40#8, 0xf9#8, 0x48#8, 0x03#8, 0x18#8, 0x8b#8, 0xe8#8, 0xd3#8, 0x02#8, 0xf9#8, 0x7f#8, 0x07#8, 0x00#8, 0xb1#8 ],
    relocs := [ { offset := 0x38, kind := .call26, target := .atom SpqrSendPlacement.ratchetEncodeVarintAtom.id 0, addend := 0 }, { offset := 0x60, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0xa8, kind := .call26, target := .atom SpqrSendPlacement.ratchetEncodeVarintAtom.id 0, addend := 0 }, { offset := 0xd0, kind := .call26, target := .sym "memcpy" false, addend := 0 } ] }
private theorem encSub2cf0Atom_ok : SpqrSendStateEncodeSubAtom.checkSubCodeAtom spqrSendCoinsAtom encSub2cf0Atom 0x2cf0 = true := by decide
set_option maxHeartbeats 400000 in
private theorem step_uc_ct1_ek_recv_ct1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {rb0 rb rEk : MachineRegs} {sretPtr bufPtr wF2 : BitVec 64} {cap calleeStack : Nat}
    (u : V1State.Unchunked.Ct1SentEkReceived) (bsV bsU4 : List (BitVec 8)) (rest : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hsEk : EncodeSavedRegs rb0 rb rEk sretPtr) (hx27 : rEk.x27 = wF2)
    (hsp_al : (rb0.sp - 0x1f80#64).toNat % 16 = 0) (huc_bd : ((rb0.sp - 0x1f80#64) + 0x12e8#64).toNat + 0x80 ≤ 2 ^ 64)
    (hstack : 176 ≤ calleeStack) (hc0 : cap ≠ 0) (hcap63 : cap < 2 ^ 63) (hfitCt1 : bsU4.length + (encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hbs_eq : bsU4 ++ encodeBytesField 5#32 u.ct1 = bsV ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (some u))
    (hfin : ∀ rEnd : MachineRegs, EncodeSavedRegs rb0 rb rEnd sretPtr → rEnd.x25 = rb.x25 → rEnd.x27 = wF2 →
      let sp := rb0.sp - 0x1f80#64; let pl4 := shiftAtomPl pl spqrSendCoinsAtom.id encSub2cf0Atom.id 0x2cf0
      Reaches onExit (pl4.atomAddr encSub2cf0Atom.id + 0x0e0#64) ((CodeAtomLoaded encSub2cf0Atom pl4 ∗ ctx) ∗ regsOwn rEnd ∗ StackBelow sp calleeStack ∗
        ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsV ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (some u)) ∗
        OptUnchunkedCt1SentEkReceivedPBOwn block (sp + 0x12e8#64) .full (some u) ∗ rest) post) :
    let sp := rb0.sp - 0x1f80#64; let pl4 := shiftAtomPl pl spqrSendCoinsAtom.id encSub2cf0Atom.id 0x2cf0
    Reaches onExit (pl4.atomAddr encSub2cf0Atom.id + 0x06c#64) ((CodeAtomLoaded encSub2cf0Atom pl4 ∗ ctx) ∗ regsOwn rEk ∗ StackBelow sp calleeStack ∗
      ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsU4 ∗ SpqrByteVecOwn block (sp + 0x12e8#64) .full u.es ∗
      SpqrByteVecOwn block (sp + 0x1300#64) .full u.ek ∗ SpqrByteVecOwn block (sp + 0x1318#64) .full u.ct1 ∗ OptProtoAuthenticatorOwn block (sp + 0x1330#64) .full u.auth ∗ ptsToU64 (sp + 0x1360#64) .full u.epoch ∗ rest) post := by
  intro sp pl4; let ctx4 := CodeAtomLoaded encSub2cf0Atom pl4 ∗ ctx; change Reaches onExit _ (ctx4 ∗ _) post
  have _ : SepPersistent ctx4 := inferInstance; have _hcode4 : ctx4 ⊢ CodeAtomLoaded encSub2cf0Atom pl4 := sepConj_elim_left _ _
  have hno_ven4 : ∀ id off, pl4.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers; have _hsp_al := hsp_al; have hspEk : rEk.sp = sp := hsEk.1
  (conv in regsOwn rEk => rw [show rEk = { rEk with sp := sp, x27 := wF2 } by cases rEk; subst hspEk hx27; rfl])
  have hpackUc : (SpqrByteVecOwn block (sp + 0x12e8#64) .full u.es ∗ SpqrByteVecOwn block (sp + 0x1300#64) .full u.ek ∗ SpqrByteVecOwn block (sp + 0x1318#64) .full u.ct1 ∗
      OptProtoAuthenticatorOwn block (sp + 0x1330#64) .full u.auth ∗ ptsToU64 (sp + 0x1360#64) .full u.epoch) ⊢ OptUnchunkedCt1SentEkReceivedPBOwn block (sp + 0x12e8#64) .full (some u) := by
    dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact pure_sepConj_intro_left huc_bd (by sep_perm)
  step_bytes_field encSub2cf0Atom, 0x2cf0, hno_ven4, 0x074, 0x088, 0x0a8, 0x0bc, 0x0d0, 0x0e0, 0x1318#64, u.ct1, 5#32, 42#8, bsU4, hfitCt1,
    have hbs_u : bsU4 = bsV ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (some u) := by rw [← hbs_eq, _hnil]; simp only [encodeBytesField_nil, List.append_nil]
    sym_bind_regs rEnd; refine Reaches.mono_pre ?_ (hfin rEnd (encodeSavedRegs_step hsEk (hsp := hspEk.symm)) rfl rfl); rw [← hbs_u]; sep_rw [_hpackE, hpackUc]; dsimp only [sp, pl4, ctx4]; sep_perm,
    have hbs_u : _midE ++ u.ct1 = bsV ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (some u) := by rw [_hbs_e, ← hbs_eq]
    sym_bind_regs rEnd; refine Reaches.mono_pre ?_ (hfin rEnd (encodeSavedRegs_post_call2 hsEk _hcs_bv hcs) rfl rfl); rw [← hbs_u]; sep_rw [_hclose_sl, Entails.of_eq _htail_back, _hpackE, hpackUc]; dsimp only [sp, pl4, ctx4]; sep_perm
set_option maxHeartbeats 400000 in
private theorem step_uc_ct1_ek_recv_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {rb0 rb rEs : MachineRegs} {sretPtr bufPtr wF2 : BitVec 64} {cap calleeStack : Nat} (u : V1State.Unchunked.Ct1SentEkReceived) (bsV bsU3 : List (BitVec 8)) (rest : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hsEs : EncodeSavedRegs rb0 rb rEs sretPtr) (hx27 : rEs.x27 = wF2) (hsp_al : (rb0.sp - 0x1f80#64).toNat % 16 = 0) (huc_bd : ((rb0.sp - 0x1f80#64) + 0x12e8#64).toNat + 0x80 ≤ 2 ^ 64)
    (hstack : 176 ≤ calleeStack) (hc0 : cap ≠ 0) (hcap63 : cap < 2 ^ 63) (hfitRem : bsU3.length + (encodeBytesField 4#32 u.ek ++ encodeBytesField 5#32 u.ct1).length ≤ cap)
    (hbs_eq : bsU3 ++ (encodeBytesField 4#32 u.ek ++ encodeBytesField 5#32 u.ct1) = bsV ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (some u))
    (hk : ∀ rU : MachineRegs, EncodeSavedRegs rb0 rb rU sretPtr → rU.x25 = rb.x25 → rU.x27 = wF2 →
      let sp := rb0.sp - 0x1f80#64; let pl3 := shiftAtomPl pl spqrSendCoinsAtom.id encSub283cAtom.id 0x283c
      Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x594#64) ((CodeAtomLoaded encSub283cAtom pl3 ∗ ctx) ∗ regsOwn rU ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsV ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (some u)) ∗ OptUnchunkedCt1SentEkReceivedPBOwn block (sp + 0x12e8#64) .full (some u) ∗ rest) post) :
    let sp := rb0.sp - 0x1f80#64; let pl3 := shiftAtomPl pl spqrSendCoinsAtom.id encSub283cAtom.id 0x283c
    Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x4b4#64) ((CodeAtomLoaded encSub283cAtom pl3 ∗ ctx) ∗ regsOwn rEs ∗ StackBelow sp calleeStack ∗
      ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsU3 ∗ SpqrByteVecOwn block (sp + 0x12e8#64) .full u.es ∗
      SpqrByteVecOwn block (sp + 0x1300#64) .full u.ek ∗ SpqrByteVecOwn block (sp + 0x1318#64) .full u.ct1 ∗ OptProtoAuthenticatorOwn block (sp + 0x1330#64) .full u.auth ∗ ptsToU64 (sp + 0x1360#64) .full u.epoch ∗ rest) post := by
  intro sp pl3; have hcode := ctx_spqr_send_code hctx
  refine exit_subAtom 0x2cf0#64 (by dsimp only [pl3]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
  refine reaches_with_subAtom encSub2cf0Atom 0x2cf0 0 hcode encSub2cf0Atom_ok (by decide) ?_; intro pl4 ctx4 _
  have _ : SepPersistent ctx4 := inferInstance; have hno_ven4 : ∀ id off, pl4.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
  have _hsp_al := hsp_al; have hspEs : rEs.sp = sp := hsEs.1; (conv in regsOwn rEs => rw [show rEs = { rEs with sp := sp, x27 := wF2 } by cases rEs; subst hspEs hx27; rfl])
  suffices hAfterEk : ∀ rEk : MachineRegs, EncodeSavedRegs rb0 rb rEk sretPtr → rEk.x27 = wF2 →
      Reaches onExit (pl4.atomAddr encSub2cf0Atom.id + 0x06c#64) (ctx4 ∗ regsOwn rEk ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsU3 ++ encodeBytesField 4#32 u.ek) ∗ SpqrByteVecOwn block (sp + 0x12e8#64) .full u.es ∗
        SpqrByteVecOwn block (sp + 0x1300#64) .full u.ek ∗ SpqrByteVecOwn block (sp + 0x1318#64) .full u.ct1 ∗ OptProtoAuthenticatorOwn block (sp + 0x1330#64) .full u.auth ∗ ptsToU64 (sp + 0x1360#64) .full u.epoch ∗ rest) post by
    step_bytes_field encSub2cf0Atom, 0x2cf0, hno_ven4, 0x004, 0x018, 0x038, 0x04c, 0x060, 0x06c, 0x1300#64, u.ek, 4#32, 34#8, bsU3, (by simp only [List.length_append] at hfitRem; omega),
      sym_bind_regs rEnd; refine Reaches.mono_pre ?_ (hAfterEk rEnd (encodeSavedRegs_step hsEs (hsp := hspEs.symm)) rfl); simp only [show encodeBytesField 4#32 u.ek = [] by simp [_hnil, encodeBytesField_nil], List.append_nil]; sep_rw [_hpackE]; sep_perm,
      sym_bind_regs rEnd; refine Reaches.mono_pre ?_ (hAfterEk rEnd (encodeSavedRegs_post_call2 hsEs _hcs_bv hcs) rfl); rw [← _hbs_e]; sep_rw [_hclose_sl, Entails.of_eq _htail_back, _hpackE]; sep_perm
  intro rEk hsEk hx27Ek; generalize hbsU4_def : bsU3 ++ encodeBytesField 4#32 u.ek = bsU4
  exact step_uc_ct1_ek_recv_ct1 (block := block) (bufPtr := bufPtr) u bsV bsU4 rest hpl hctx hsEk hx27Ek _hsp_al huc_bd hstack hc0 hcap63
    (by rw [← hbsU4_def]; simp only [List.length_append] at hfitRem ⊢; omega) (by rw [← hbsU4_def, ← hbs_eq, List.append_assoc])
    fun rEnd hsEnd hx25End hx27End => exit_subAtom 0x2dd0#64 (by rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) (reaches_with_subAtom encSub283cAtom 0x283c 0x594 hcode encSub283cAtom_ok (by decide) fun _ => hk rEnd hsEnd hx25End hx27End)
set_option maxHeartbeats 400000 in
private theorem step_uc_ct1_ek_recv_283c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {rb0 rb rPre : MachineRegs} {sretPtr bufPtr wUc wF2 : BitVec 64} {cap calleeStack : Nat} (uc : Option V1State.Unchunked.Ct1SentEkReceived) (bsV : List (BitVec 8)) (rest : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hsPre : EncodeSavedRegs rb0 rb rPre sretPtr) (hx22 : rPre.x22 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx24 : rPre.x24 = wUc) (hx25 : rPre.x25 = rb.x25) (hx27 : rPre.x27 = wF2)
    (hwUc_iff : (wUc + 1#64 == 0#64) = true ↔ uc = none) (hsp_al : (rb0.sp - 0x1f80#64).toNat % 16 = 0) (hstack : 176 ≤ calleeStack) (hc0 : cap ≠ 0) (hcap63 : cap < 2 ^ 63)
    (hfitUc : bsV.length + (encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 uc).length ≤ cap) (hk : ∀ rU : MachineRegs, EncodeSavedRegs rb0 rb rU sretPtr → rU.x25 = rb.x25 → rU.x27 = wF2 →
      let sp := rb0.sp - 0x1f80#64; let pl3 := shiftAtomPl pl spqrSendCoinsAtom.id encSub283cAtom.id 0x283c
      Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x594#64) ((CodeAtomLoaded encSub283cAtom pl3 ∗ ctx) ∗ regsOwn rU ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsV ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 uc) ∗ OptUnchunkedCt1SentEkReceivedPBOwn block (sp + 0x12e8#64) .full uc ∗ rest) post) :
    let sp := rb0.sp - 0x1f80#64; let pl3 := shiftAtomPl pl spqrSendCoinsAtom.id encSub283cAtom.id 0x283c
    Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x3b8#64) ((CodeAtomLoaded encSub283cAtom pl3 ∗ ctx) ∗ regsOwn rPre ∗ StackBelow sp calleeStack ∗
      ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsV ∗ OptUnchunkedCt1SentEkReceivedPBOwn block (sp + 0x12e8#64) .full uc ∗ rest) post := by
  intro sp pl3; let ctx3 := CodeAtomLoaded encSub283cAtom pl3 ∗ ctx; change Reaches onExit _ (ctx3 ∗ _) post
  have _ : SepPersistent ctx3 := inferInstance; have _hcode3 : ctx3 ⊢ CodeAtomLoaded encSub283cAtom pl3 := sepConj_elim_left _ _
  have hno_ven3 : ∀ id off, pl3.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers; have _hsp_al := hsp_al; have hspPre : rPre.sp = sp := hsPre.1
  (conv in regsOwn rPre => rw [show rPre = { rPre with sp := sp, x22 := sp + 0x1260#64, x24 := wUc, x25 := rb.x25, x27 := wF2 } by cases rPre; subst hspPre hx22 hx24 hx25 hx27; rfl])
  sym_steps to 0x3bc; sym_branch hbr_uce
  · exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_step hsPre (hsp := hspPre.symm)) rfl rfl) (by simp only [hwUc_iff.mp hbr_uce, encodeOptMessage, List.append_nil]; sep_perm)
  · cases huc : uc with
    | none => exact False.elim (Bool.eq_false_iff.mp hbr_uce (hwUc_iff.mpr huc))
    | some u =>
      have huc_msg : encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (some u) = [10#8] ++ (encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)) ++
          (encodeUint64Field 1#32 u.epoch ++ (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ (encodeBytesField 3#32 u.es ++ (encodeBytesField 4#32 u.ek ++ encodeBytesField 5#32 u.ct1))))) := by
        rw [encodeOptMsg1_some V1State.Unchunked.Ct1SentEkReceived.encodeRaw V1State.Unchunked.Ct1SentEkReceived.encodedLen u]; conv_lhs => rhs; rhs; unfold V1State.Unchunked.Ct1SentEkReceived.encodeRaw
        simp only [List.append_assoc]
      have hu_lt63 := encLen_lt63_of_fit V1State.Unchunked.Ct1SentEkReceived.encodeRaw V1State.Unchunked.Ct1SentEkReceived.encodedLen u hcap63 (by rw [huc] at hfitUc; exact hfitUc)
      dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]
      step_msg_hdr_sub encSub283cAtom, 0x283c, hno_ven3, 0x3cc, 0x3e8, 0x3f0, bsV, 10#8, (enc_len_uc_ct1_sent_ek_recv_ok block (sp + 0x12e8#64) .full u hctx),
        (V1State.Unchunked.Ct1SentEkReceived.encodedLen u), (by rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega)
      sym_bind_regs rPreU; have hs_uv := encodeSavedRegs_post_call2 (r2 := rPreU) hsPre _hcs_ml hcs
      generalize hbsU0_def : (bsV ++ [10#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)) = bsU0; dsimp only [UnchunkedCt1SentEkReceivedPBOwn]
      refine reaches_extract_pure (φ := (sp + 0x12e8#64).toNat + 0x80 ≤ 2 ^ 64) (by sep_frame; exact Entails.rfl) fun huc_bd => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      step_ep_auth_sub encSub283cAtom, 0x283c, pl3, hno_ven3, ctx3, 0x3f8, 0x408, 0x424, 0x428#64, 0x430, 0x444, 0x448#64, 0x1360#64, u.epoch, 0x1330#64, u.auth, bsU0,
        (SpqrByteVecOwn block (sp + 0x12e8#64) .full u.es ∗ SpqrByteVecOwn block (sp + 0x1300#64) .full u.ek ∗ SpqrByteVecOwn block (sp + 0x1318#64) .full u.ct1 ∗ rest), x22, (sp + 0x1260#64), x27, wF2, hs_uv,
        (by rw [← hbsU0_def]; rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega),
        (by rw [← hbsU1_def, ← hbsU0_def]; rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega)
      suffices hAfterEs : ∀ rEs : MachineRegs, EncodeSavedRegs rb0 rb rEs sretPtr → rEs.x27 = wF2 →
          Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x4b4#64) (ctx3 ∗ regsOwn rEs ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
            SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsU2 ++ encodeBytesField 3#32 u.es) ∗ SpqrByteVecOwn block (sp + 0x12e8#64) .full u.es ∗ SpqrByteVecOwn block (sp + 0x1300#64) .full u.ek ∗
            SpqrByteVecOwn block (sp + 0x1318#64) .full u.ct1 ∗ OptProtoAuthenticatorOwn block (sp + 0x1330#64) .full u.auth ∗ ptsToU64 (sp + 0x1360#64) .full u.epoch ∗ rest) post by
        step_bytes_field encSub283cAtom, 0x283c, hno_ven3, 0x44c, 0x460, 0x480, 0x494, 0x4a8, 0x4b4, 0x12e8#64, u.es, 3#32, 26#8, bsU2,
          (by rw [← hbsU2_def, ← hbsU1_def, ← hbsU0_def]; rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega),
          sym_bind_regs rEnd; refine Reaches.mono_pre ?_ (hAfterEs rEnd (encodeSavedRegs_step hsAu (hsp := hspAu.symm)) rfl); simp only [show encodeBytesField 3#32 u.es = [] by simp [_hnil, encodeBytesField_nil], List.append_nil]; sep_rw [_hpackE]; sep_perm,
          sym_bind_regs rEnd; refine Reaches.mono_pre ?_ (hAfterEs rEnd (encodeSavedRegs_post_call2 hsAu _hcs_bv hcs) rfl); rw [← _hbs_e]; sep_rw [_hclose_sl, Entails.of_eq _htail_back, _hpackE]; sep_perm
      intro rEs hsEs hx27Es; generalize hbsU3_def : bsU2 ++ encodeBytesField 3#32 u.es = bsU3
      exact step_uc_ct1_ek_recv_tail (block := block) (bufPtr := bufPtr) u bsV bsU3 rest hpl hctx hsEs hx27Es _hsp_al huc_bd hstack hc0 hcap63
        (by rw [← hbsU3_def, ← hbsU2_def, ← hbsU1_def, ← hbsU0_def]; rw [huc, huc_msg] at hfitUc; simp [List.length_append] at hfitUc ⊢; omega)
        (by rw [← hbsU3_def, ← hbsU2_def, ← hbsU1_def, ← hbsU0_def, huc_msg]; simp [List.append_assoc]) fun rU hsU hx25U hx27U => by simpa only [huc] using hk rU hsU hx25U hx27U
set_option maxHeartbeats 400000 in
theorem v1_enc_ek_recv_ct1_sampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {rb0 rb rArm : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat} (v : V1State.Chunked.EkReceivedCt1Sampled) (bsHdr : List (BitVec 8)) (frame : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hs : EncodeSavedRegs rb0 rb rArm sretPtr) (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hstack : 176 ≤ calleeStack)
    (hcap31 : cap < 2 ^ 31) (hfit : bsHdr.length + (V1State.InnerState.encode (.ekReceivedCt1Sampled v)).length ≤ cap) :
    V1ArmEncodeOk onExit pl ctx block rb0 rb rArm sretPtr bufPtr cap calleeStack 0x2304#64 (.ekReceivedCt1Sampled v) bsHdr frame post := by
  v1_inline_stage12 V1State.InnerState.ekReceivedCt1Sampled, 9#32, 74#8, 0x8000000000000008#64,
    0x498, 0x4a4, 0x4d0, 0x4d8, 0x500, 0x2690#64, 0x2694#64, 0x25c, 0x260, 0x270, 0x278, 0x2a0, 0x2bdc#64, 0x2be0#64,
    0x3a0, 0x3a4, 0x3a8, 0x3b0, x22, x24, x25, x22, x27, ChunkedEkReceivedCt1SampledPBOwn, V1State.Chunked.EkReceivedCt1Sampled.encodeRaw, 0x13a0#64, 32, 0xb8,
    OptUnchunkedCt1SentEkReceivedPBOwn, reaches_peek_optUcCt1EkRecv_word0, enc_len_uc_ct1_sent_ek_recv_ok, V1State.Unchunked.Ct1SentEkReceived.encodeRaw, V1State.Unchunked.Ct1SentEkReceived.encodedLen,
    0x1368#64, OptPolyEncoderPBOwn, reaches_peek_optPolyEnc_word0, enc_len_poly_encoder_ok, PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen
  sym_steps 1
  have hfitUc : bsV.length + (encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 uc).length ≤ cap := by rw [← hbsV_def]; rw [hch_eq] at hfit; simp [List.length_append] at hfit ⊢; omega
  refine reaches_perm_from_2nd (step_uc_ct1_ek_recv_283c (block := block) (bufPtr := bufPtr) uc bsV (OptPolyEncoderPBOwn block (sp + 0x1368#64) .full f2 ∗ v1Shell)
    hpl hctx (encodeSavedRegs_step hs_v) rfl rfl rfl rfl hwUc_iff _hsp_al hstack hc0 hcap63 hfitUc ?_) (by dsimp only [sp, pl3, ctx3]; sep_perm)
  intro rU hsU hx25U hx27U; change Reaches onExit (pl3.atomAddr encSub283cAtom.id + 0x594#64) (ctx3 ∗ _) post
  generalize hbsU_def : bsV ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 uc = bsU; have hspU : rU.sp = sp := hsU.1
  (conv in regsOwn rU => rw [show rU = { rU with sp := sp, x25 := rb.x25, x27 := wF2 } by cases rU; subst hspU hx25U hx27U; rfl])
  step_stage3_tail_f2 V1State.InnerState.ekReceivedCt1Sampled, 0x59c, 3, 0x2de8#64, step_tail_polyEnc_2de8, 0x1368#64, OptUnchunkedCt1SentEkReceivedPBOwn, OptPolyEncoderPBOwn, PolynomialEncoder.encodeRaw
end LibsignalBinary.Proofs.Cli.SpqrSendStateEncode4
