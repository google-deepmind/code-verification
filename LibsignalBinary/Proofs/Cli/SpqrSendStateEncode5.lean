/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenMid
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenTop
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePoly
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeUc
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode2

/-! # SPQR State Encoding Part 5: Budgets, Helpers, & Remaining 2 `InnerState` Arms (`Cli.SpqrSendStateEncode5`)
Proves `mkSpqrSendEncodeMidLenDeps`, worst-case SPQR encoding allocation budgets, 16-byte pair/JT
helpers, and the remaining 2 `V1State.InnerState` arms (`keysUnsampled` at `0x19ec`, `ct1Sampled` at
`0x2124`) in [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon.ObjLink (LinkPlacement RODataAtomLoaded)
open Carbon (MachineRegs SepProp SepPersistent Dfrac Entails ptsTo ptsToU64 ptsTo_append sepConj_assoc
  StackBelow regsOwn Reaches sepConj_elim_right sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left)
open VerifiedLibraries.Mallocng.Pure (MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (V1State ProtoAuthenticator PolynomialEncoder PolynomialDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeKey encodeUint64Field
  encodeMessage encodeOptMessage)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen varintLen_bounds)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx
  spqrSendCoinsAtom spqrSendCoinsJtAtom roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (reaches_pull_pure_4 reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (OptProtoAuthenticatorOwn OptPolyEncoderPBOwn
  OptPolyDecoderPBOwn UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  OptUnchunkedCt1SentPBOwn ChunkedKeysUnsampledPBOwn ChunkedCt1SampledPBOwn V1StatePBOwn
  SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (prostEncodedLenSpec_frameX16
  prostEncodedLenSpec_frameX30 encodeOptMessage_length encodeMessage_length)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs (ubfm_lsr6 hw_clz_lsr6_eq_varintLen
  msg_wrap_eq msg_wrap_ls_false)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenLeaf (enc_len_poly_encoder_ok
  enc_len_uc_keys_unsampled_ok enc_len_uc_ct1_sent_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenMid (enc_len_epoch_ok enc_len_chain_ok
  enc_len_ch_header_sent_ok enc_len_ch_ct1_sampled_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenTop (enc_len_v1_state_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec_frameX16
  prostEncodeVarintCapSpec_frameX30 bv64_cap_ne_len encodeVarint_len_pos uninit_split_at
  ratchet_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (VecCapFacts prostMsgEncodeFixedTagCapSpec_frameX16
  prostMsgEncodeFixedTagCapSpec_frameX30 prostMsgEncodeDynTagCapSpec_frameX16
  prostMsgEncodeDynTagCapSpec_frameX30 spqrByteVecCapOwn_close_byte)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir (msg_enc_authenticator_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePoly (msg_enc_poly_encoder_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeUc (encodeUint64Field_zero)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncode (msg_enc_ct1_sent_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self
  shiftAtomPl_atomAddr_ne shiftAtomPl_no_veneers liftAtomOk reaches_with_subAtom exit_subAtom
  encSub19c4Atom encSub19c4Atom_ok encSub1e6cAtom encSub1e6cAtom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase (SpqrSendEncodeMidLenDeps EncodeSavedRegs
  encodeSavedRegs_step ctx_spqr_send_code)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode1 (V1Word0Tag)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode2 (encodeSavedRegs_post_call encodeSavedRegs_post_call2
  encodeSavedRegs_post_call3 mov_strb_byte encodeUint64Field_ne)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode3 (V1ArmEncodeOk v1Word0Tag_ct1Sampled_uc_iff
  reaches_extract_pure reaches_peek_optPolyDec_in_ctx reaches_peek_optPolyEnc_in_ctx
  reaches_peek_niche2_auth0 step_tail_polyDec3_2874)

attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000
attribute [local simp] prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeFixedTagCapSpec_frameX16 prostMsgEncodeFixedTagCapSpec_frameX30
  prostMsgEncodeDynTagCapSpec_frameX16 prostMsgEncodeDynTagCapSpec_frameX30

/-! ## 1. `encoded_len` Bundle Constructor, Worst-Case Budgets, & Pair/JT Helpers -/

theorem mkSpqrSendEncodeMidLenDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    SpqrSendEncodeMidLenDeps onExit pl ctx block where
  enc_epoch selfPtr dq ep := enc_len_epoch_ok block selfPtr dq ep hctx
  enc_chain selfPtr dq ch := enc_len_chain_ok block selfPtr dq ch hpl hctx
  enc_ch_hs selfPtr dq v := enc_len_ch_header_sent_ok block selfPtr dq v hpl hctx
  enc_ch_ct1 selfPtr dq v := enc_len_ch_ct1_sampled_ok block selfPtr dq v hpl hctx
  enc_v1 selfPtr dq pb := enc_len_v1_state_ok block selfPtr dq pb hpl hctx

/-- Worst-case `physMem` needed to allocate any serialized SPQR state buffer (`≤ 1360000` B) on `≤ 300000`-byte input states. -/
@[expose] def spqrEncodeMaxPhysNeed : Nat := 1380352

/-- Worst-case `vaSlots` needed to allocate any serialized SPQR state buffer (`max(32, 12) = 32`). -/
@[expose] def spqrEncodeMaxSlotsNeed : Nat := 32

theorem mallocPhysCost_le_spqrEncodeMaxPhysNeed {n : Nat} (hn : n ≤ 1360000) :
    mallocPhysCost n ≤ spqrEncodeMaxPhysNeed := by
  unfold spqrEncodeMaxPhysNeed mallocPhysCost; split
  · exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
  · unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega

theorem mallocSlotsCost_le_spqrEncodeMaxSlotsNeed (n : Nat) :
    mallocSlotsCost n ≤ spqrEncodeMaxSlotsNeed := by
  unfold spqrEncodeMaxSlotsNeed mallocSlotsCost; split <;> omega

theorem u64_pair_to_16 (p : BitVec 64) (a b : BitVec 64) (_hbnd : p.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) = ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  dsimp only [ptsToU64]
  exact (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)).symm

@[local simp] theorem q128_pair_raw (a b : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

@[local simp] theorem q128_pair_eq (a b : BitVec 64) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0) =
      leBytes64 a ++ leBytes64 b := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp
  rw [Carbon.Pure.readSlice, List.drop_zero, List.take_of_length_le (by omega), q128_pair_raw]

@[local simp] theorem word64_readSlice_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  simp [Carbon.Pure.readSlice, List.take_of_length_le (by simp : (leBytes64 a ++ leBytes64 b).length ≤ 16)]

@[local simp] theorem word64_readSlice_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  simp [Carbon.Pure.readSlice, List.take_of_length_le (by simp : (leBytes64 a ++ leBytes64 b).length ≤ 16)]

@[local simp] theorem word64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

@[local simp] theorem word64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

private theorem reaches_peek_optUcKu_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.KeysUnsampled) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptUnchunkedKeysUnsampledPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 2#64 == 0#64) = true ↔ opt = none) →
      (∀ u, opt = some u → ((w + 1#64 == 0#64) = true ↔ u.auth = none)) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedKeysUnsampledPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post :=
  reaches_peek_niche2_auth0 (block := block) (OptUnchunkedKeysUnsampledPBOwn block p dq)
    (·.auth) (·.epoch) p dq opt hperm hk

theorem reaches_with_jt_19c4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {ctx state : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hsplit : state ⊢ ctx ∗ state) (hro : ctx ⊢ RODataAtomLoaded spqrSendCoinsJtAtom pl)
    (hk : let plSub := shiftAtomPl pl spqrSendCoinsAtom.id encSub19c4Atom.id 0x19c4
      (plSub.atomAddr spqrSendCoinsJtAtom.id).toNat % Nat.max spqrSendCoinsJtAtom.align 1 = 0 →
      (plSub.atomAddr spqrSendCoinsJtAtom.id).toNat + spqrSendCoinsJtAtom.size ≤ 2 ^ 48 →
      Reaches onExit pc (ptsTo (plSub.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗ state) post) :
    Reaches onExit pc state post := by
  have hout := Entails.trans hro (roDataAtomLoaded_ptsTo_bounds rfl (by decide))
  rw [← shiftAtomPl_atomAddr_ne pl spqrSendCoinsAtom.id encSub19c4Atom.id spqrSendCoinsJtAtom.id 0x19c4] at hout
  refine Reaches.mono_pre (Entails.trans hsplit (Entails.trans (sepConj_mono_left state hout)
    (by rw [sepConj_assoc]; exact Entails.rfl))) ?_
  exact Reaches.pure_left fun h => hk h.1 h.2

theorem reaches_drop_jt_19c4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {P Rest : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ ptsTo ((shiftAtomPl pl spqrSendCoinsAtom.id encSub19c4Atom.id 0x19c4).atomAddr
      spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗ Rest)
    (hk : Reaches onExit pc Rest post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hpull (sepConj_elim_right _ _)) hk

/-! ## 2. Remaining `InnerState` Arms: `keysUnsampled` (`0x19ec`) & `ct1Sampled` (`0x2124`) -/

set_option maxHeartbeats 400000 in
private theorem step_keys_unsampled_some_2374 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rMid : MachineRegs} {sretPtr bufPtr wUc : BitVec 64} {cap calleeStack : Nat}
    (u : V1State.Unchunked.KeysUnsampled) (bsHdr : List (BitVec 8)) (v1Shell : SepProp)
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hsMid : EncodeSavedRegs rb0 rb rMid sretPtr) (hx20 : rMid.x20 = wUc) (hx25 : rMid.x25 = rb.x25)
    (hwAu : (wUc + 1#64 == 0#64) = true ↔ u.auth = none)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hstack : 176 ≤ calleeStack) (hcap31 : cap < 2 ^ 31)
    (hfit : bsHdr.length + (V1State.InnerState.encode (.keysUnsampled ⟨some u⟩)).length ≤ cap)
    (hk : ∀ rEnd : MachineRegs, EncodeSavedRegs rb0 rb rEnd sretPtr → rEnd.x25 = rb.x25 →
      let sp := rb0.sp - 0x1f80#64
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x184c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
          SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap
            (bsHdr ++ V1State.InnerState.encode (.keysUnsampled ⟨some u⟩)) ∗
          UnchunkedKeysUnsampledPBOwn block (sp + 0x12e8#64) .full u ∗ v1Shell) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x2374#64)
      (ctx ∗ regsOwn rMid ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsHdr ++ [10#8]) ∗
        UnchunkedKeysUnsampledPBOwn block (sp + 0x12e8#64) .full u ∗ v1Shell) post := by
  intro sp; have hcode := ctx_spqr_send_code hctx
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have _hsp_al : sp.toNat % 16 = 0 := by omega
  let uLen := V1State.Unchunked.KeysUnsampled.encodedLen u
  let chLen := 1 + varintLen (BitVec.ofNat 64 uLen) + uLen
  have hch_len : (V1State.Chunked.KeysUnsampled.encodeRaw ⟨some u⟩).length = chLen := by
    unfold V1State.Chunked.KeysUnsampled.encodeRaw
    rw [encodeOptMessage_length V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 (some u) ⟨by decide, by decide⟩]; rfl
  have hch_eq : V1State.InnerState.encode (.keysUnsampled ⟨some u⟩) =
      [10#8] ++ (encodeVarint (BitVec.ofNat 64 chLen) ++
        ([10#8] ++ (encodeVarint (BitVec.ofNat 64 uLen) ++
          (encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth)))) := by
    have hk1 : encodeKey 1#32 .lengthDelimited = [10#8] := rfl
    have hrl : (V1State.Unchunked.KeysUnsampled.encodeRaw u).length = uLen := rfl
    have hu_msg : encodeOptMessage V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 (some u) =
        [10#8] ++ (encodeVarint (BitVec.ofNat 64 uLen) ++ V1State.Unchunked.KeysUnsampled.encodeRaw u) := by
      dsimp only [encodeOptMessage, encodeMessage]; rw [hk1, hrl, List.append_assoc]
    have hur : V1State.Unchunked.KeysUnsampled.encodeRaw u =
        encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth := rfl
    unfold V1State.InnerState.encode; dsimp only [encodeMessage]; rw [hk1, hch_len]
    unfold V1State.Chunked.KeysUnsampled.encodeRaw; rw [hu_msg, hur]; simp only [List.append_assoc]
  have _hv_c := encodeVarint_len_pos (BitVec.ofNat 64 chLen)
  have _hv_u := encodeVarint_len_pos (BitVec.ofNat 64 uLen)
  have hc0 : cap ≠ 0 := by rw [hch_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hu_lt63 : u.encodedLen < 2 ^ 63 := by
    have hu_sum : u.encodedLen =
        (encodeUint64Field 1#32 u.epoch).length + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length := by
      change (V1State.Unchunked.KeysUnsampled.encodeRaw u).length = _
      unfold V1State.Unchunked.KeysUnsampled.encodeRaw; simp [List.length_append]
    rw [hch_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit
    have := varintLen_bounds (BitVec.ofNat 64 uLen); omega
  refine reaches_with_subAtom encSub1e6cAtom 0x1e6c 0x508 hcode encSub1e6cAtom_ok (by decide) ?_; intro pl1 ctx1 _
  have _ : SepPersistent ctx1 := inferInstance; have hno_ven : ∀ id off, pl1.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
  have _hv514 := hno_ven encSub1e6cAtom.id 0x514; have _hv544 := hno_ven encSub1e6cAtom.id 0x544
  have _hv570 := hno_ven encSub1e6cAtom.id 0x570; have _hv578 := hno_ven encSub1e6cAtom.id 0x578
  have hspM : rMid.sp = sp := hsMid.1
  (conv in regsOwn rMid => rw [show rMid = { rMid with sp := sp, x20 := wUc, x25 := rb.x25 } by cases rMid; subst hspM hx20 hx25; rfl])
  sym_steps to 0x514
  sym_call (liftAtomOk encSub1e6cAtom 0x1e6c (enc_len_uc_keys_unsampled_ok block (sp + 0x12e8#64) .full u hctx))
  refine reaches_pull_pure_4 fun hx0_u => ?_; have hcs1 := hcs; (conv in regsOwn _ => rw [hx0_u])
  sym_steps to 0x53c; sym_branch hbr_ls
  · rw [hw_clz_lsr6_eq_varintLen] at hbr_ls
    exact False.elim (msg_wrap_ls_false (by have := varintLen_bounds (BitVec.ofNat 64 u.encodedLen); omega) hbr_ls)
  · have hx0_ch : BitVec.ofNat 64 uLen + (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 uLen ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 uLen ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6) + 1#64 =
        BitVec.ofNat 64 chLen := by rw [hw_clz_lsr6_eq_varintLen, msg_wrap_eq]
    sym_steps to 0x544; (conv in regsOwn _ => rw [hx0_ch])
    have _hfit_cv : bsHdr.length + 1 + (encodeVarint (BitVec.ofNat 64 chLen)).length ≤ cap := by
      rw [hch_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit ⊢; omega
    sym_call (liftAtomOk encSub1e6cAtom 0x1e6c (ratchet_encode_varint_cap_atom_ok (BitVec.ofNat 64 chLen) (sp + 0x590#64) bufPtr cap (bsHdr ++ [10#8]) hctx))
    have hcs2 := hcs; generalize hbsV_def : (bsHdr ++ [10#8]) ++ encodeVarint (BitVec.ofNat 64 chLen) = bsV
    have hbsV_lt : bsV.length < cap := by
      rw [← hbsV_def]; rw [hch_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit ⊢; omega
    sym_open_inv SpqrByteVecCapOwn as ⟨hv24, _, _, hbufNe, hbufBd⟩
    have hvf : VecCapFacts (sp + 0x590#64) bufPtr cap := ⟨hv24, hcap63, hbufNe, hbufBd⟩
    simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x554; sym_branch hbeq_v
    · exact False.elim (bv64_cap_ne_len hbsV_lt hcap63 hbeq_v)
    · rw [uninit_split_at bufPtr bsV.length 1 cap (by omega) hbufBd]; sym_steps to 0x570
      rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_byte bsV 10#8 hvf (by omega)]
      sym_call (liftAtomOk encSub1e6cAtom 0x1e6c (enc_len_uc_keys_unsampled_ok block (sp + 0x12e8#64) .full u hctx))
      refine reaches_pull_pure_4 fun hx0_u2 => ?_; have hcs3 := hcs; (conv in regsOwn _ => rw [hx0_u2]); sym_steps to 0x578
      have _hfit_uv : bsV.length + 1 + (encodeVarint (BitVec.ofNat 64 uLen)).length ≤ cap := by
        rw [← hbsV_def]; rw [hch_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit ⊢; omega
      sym_bind_regs rPre4
      have hs3 : EncodeSavedRegs rb0 rb rPre4 sretPtr := encodeSavedRegs_post_call3 (r2 := rPre4) hsMid hcs1 hcs2 hcs3
      sym_call (liftAtomOk encSub1e6cAtom 0x1e6c (ratchet_encode_varint_cap_atom_ok (BitVec.ofNat 64 uLen) (sp + 0x590#64) bufPtr cap (bsV ++ [10#8]) hctx))
      sym_bind_regs rU0
      have hs_u0 : EncodeSavedRegs rb0 rb rU0 sretPtr := encodeSavedRegs_post_call (r2 := rU0) hs3 hcs
      generalize hbsU0_def : (bsV ++ [10#8]) ++ encodeVarint (BitVec.ofNat 64 uLen) = bsU0
      dsimp only [UnchunkedKeysUnsampledPBOwn]
      refine reaches_extract_pure (φ := (sp + 0x12e8#64).toNat + 0x38 ≤ 2 ^ 64) (by sep_frame; exact Entails.rfl) fun huc_bd => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      suffices hAfterEp : ∀ rEp : MachineRegs, EncodeSavedRegs rb0 rb rEp sretPtr →
          rEp.x20 = wUc → rEp.x22 = sp + 0x1260#64 → rEp.x25 = rb.x25 →
          Reaches onExit (pl1.atomAddr encSub1e6cAtom.id + 0x5b0#64)
            (ctx1 ∗ regsOwn rEp ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
              SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsU0 ++ encodeUint64Field 1#32 u.epoch) ∗
              OptProtoAuthenticatorOwn block (sp + 0x12e8#64) .full u.auth ∗
              ptsToU64 (sp + 0x1318#64) .full u.epoch ∗ v1Shell) post by
        sym_steps to 0x580; sym_branch hcbz_ep
        · exact reaches_perm_from_2nd (hAfterEp _ (encodeSavedRegs_step hs_u0) rfl (by simp) rfl)
            (by simp only [eq_of_beq hcbz_ep, encodeUint64Field_zero, List.append_nil]; sep_perm)
        · have he_ep := encodeUint64Field_ne 1#32 u.epoch 8#8 rfl (fun h0 => by rw [h0] at hcbz_ep; simp at hcbz_ep)
          have _hv5ac := hno_ven encSub1e6cAtom.id 0x5ac; have _hep_pos := encodeVarint_len_pos u.epoch
          have hfit_ep : bsU0.length + 1 + (encodeVarint u.epoch).length ≤ cap := by
            rw [← hbsU0_def, ← hbsV_def]; rw [hch_eq, he_ep] at hfit; simp only [List.length_append, List.length_singleton] at hfit ⊢; omega
          sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩; simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
          sym_steps to 0x590; sym_branch hbeq_ep
          · exact False.elim (bv64_cap_ne_len (by omega : bsU0.length < cap) hcap63 hbeq_ep)
          · rw [uninit_split_at bufPtr bsU0.length 1 cap (by omega) hbufBd]; sym_steps to 0x5ac
            rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_byte bsU0 8#8 hvf (by omega)]
            sym_call (liftAtomOk encSub1e6cAtom 0x1e6c (ratchet_encode_varint_cap_atom_ok u.epoch (sp + 0x590#64) bufPtr cap (bsU0 ++ [8#8]) hctx))
            exact reaches_perm_from_2nd (hAfterEp _ (encodeSavedRegs_post_call hs_u0 hcs) rfl (by simp) rfl)
              (by simp only [he_ep, List.append_assoc]; sep_perm)
      intro rEp hsEp hx20Ep hx22Ep hx25Ep
      generalize hbsU1_def : bsU0 ++ encodeUint64Field 1#32 u.epoch = bsU1; have hspEp : rEp.sp = sp := hsEp.1
      (conv in regsOwn rEp => rw [show rEp = { rEp with sp := sp, x20 := wUc, x22 := sp + 0x1260#64, x25 := rb.x25 } by
        cases rEp; subst hspEp hx20Ep hx22Ep hx25Ep; rfl])
      have hpackUc : (OptProtoAuthenticatorOwn block (sp + 0x12e8#64) .full u.auth ∗ ptsToU64 (sp + 0x1318#64) .full u.epoch) ⊢
          UnchunkedKeysUnsampledPBOwn block (sp + 0x12e8#64) .full u := by
        dsimp only [UnchunkedKeysUnsampledPBOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact pure_sepConj_intro_left huc_bd (by sep_perm)
      sym_steps to 0x5b4; sym_branch hbr_au
      · have hau_n := hwAu.mp hbr_au
        refine exit_subAtom 0x184c#64 (by dsimp only [pl1]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]) ?_
        have hbs_fin : bsU1 = bsHdr ++ V1State.InnerState.encode (.keysUnsampled ⟨some u⟩) := by
          rw [← hbsU1_def, ← hbsU0_def, ← hbsV_def, hch_eq, hau_n]; simp [encodeOptMessage, List.append_assoc]
        exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_step hsEp (hsp := hspEp.symm)) rfl) (by rw [hbs_fin]; sep_rw [hpackUc]; sep_perm)
      · cases hau : u.auth with
        | none => exact False.elim (Bool.eq_false_iff.mp hbr_au (hwAu.mpr hau))
        | some a =>
          have _hv5c0 := hno_ven encSub1e6cAtom.id 0x5c0; sym_steps to 0x5c0
          dsimp only [OptProtoAuthenticatorOwn]
          have _hfit_au : bsU1.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length ≤ cap := by
            rw [← hbsU1_def, ← hbsU0_def, ← hbsV_def]; rw [hch_eq, hau] at hfit; simp [encodeOptMessage, List.length_append] at hfit ⊢; omega
          sym_call (liftAtomOk encSub1e6cAtom 0x1e6c (msg_enc_authenticator_cap_atom_ok block (sp + 0x12e8#64) (sp + 0x590#64) bufPtr .full a cap bsU1 hpl hctx))
          sym_steps 1
          refine exit_subAtom 0x184c#64 (by dsimp only [pl1]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]) ?_
          have hbs_fin : bsU1 ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a =
              bsHdr ++ V1State.InnerState.encode (.keysUnsampled ⟨some u⟩) := by
            rw [← hbsU1_def, ← hbsU0_def, ← hbsV_def, hch_eq, hau]; simp [encodeOptMessage, List.append_assoc]
          rw [hau] at hpackUc; dsimp only [OptProtoAuthenticatorOwn] at hpackUc
          exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_post_call hsEp hcs) rfl) (by rw [hbs_fin]; sep_rw [hpackUc]; sep_perm)

set_option maxHeartbeats 400000 in
theorem v1_enc_keys_unsampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rArm : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat}
    (v : V1State.Chunked.KeysUnsampled) (bsHdr : List (BitVec 8)) (frame : SepProp)
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hs : EncodeSavedRegs rb0 rb rArm sretPtr) (hx25 : rArm.x25 = rb.x25)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hstack : 176 ≤ calleeStack) (hcap31 : cap < 2 ^ 31)
    (hfit : bsHdr.length + (V1State.InnerState.encode (.keysUnsampled v)).length ≤ cap) :
    V1ArmEncodeOk onExit pl ctx block rb0 rb rArm sretPtr bufPtr cap calleeStack 0x19ec#64
      (.keysUnsampled v) bsHdr frame post := by
  unfold V1ArmEncodeOk; intro sp hk; have hcode := ctx_spqr_send_code hctx
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have _hsp_al : sp.toNat % 16 = 0 := by omega
  rcases v with ⟨uc⟩
  have hpos_enc : 2 ≤ (V1State.InnerState.encode (.keysUnsampled ⟨uc⟩)).length := by
    have hm := encodeMessage_length V1State.Chunked.KeysUnsampled.encodeRaw 1#32 ⟨uc⟩ ⟨by decide, by decide⟩
    have hv := (varintLen_bounds (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw ⟨uc⟩).length)).1
    dsimp only [V1State.InnerState.encode]; omega
  have hc0 : cap ≠ 0 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  dsimp only [V1StatePBOwn, ChunkedKeysUnsampledPBOwn]
  refine Reaches.mono_pre (by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; exact Entails.rfl) ?_
  refine Reaches.exists_left fun tailV1 => Reaches.mono_pre
    (show _ ⊢ ⌜(sp + 0x12e0#64).toNat + 0xe0 ≤ 2 ^ 64 ∧ tailV1.length = 160⌝ ∗
      (ctx ∗ regsOwn rArm ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsHdr ∗ OptUnchunkedKeysUnsampledPBOwn block (sp + 0x12e8#64) .full uc ∗
        (ptsToU64 (sp + 0x12e0#64) .full 0x8000000000000000#64 ∗ ptsTo (sp + 0x1320#64) .full tailV1 ∗ frame)) by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (Reaches.pure_left fun hbdV1 => ?_)
  let v1Shell : SepProp := ptsToU64 (sp + 0x12e0#64) .full 0x8000000000000000#64 ∗ ptsTo (sp + 0x1320#64) .full tailV1 ∗ frame
  have hcloseV1 : (OptUnchunkedKeysUnsampledPBOwn block (sp + 0x12e8#64) .full uc ∗ v1Shell) ⊢
      V1StatePBOwn block (sp + 0x12e0#64) .full ⟨some (.keysUnsampled ⟨uc⟩)⟩ ∗ frame := by
    have hp := pure_sepConj_intro_left hbdV1 (Entails.rfl :
      OptUnchunkedKeysUnsampledPBOwn block (sp + 0x12e8#64) .full uc ∗ v1Shell ⊢ _)
    dsimp only [V1StatePBOwn, ChunkedKeysUnsampledPBOwn]; rw [sepExists_sepConj_left]
    refine Entails.trans hp (Entails.trans ?_ (sepExists_intro _ tailV1))
    dsimp only [v1Shell]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_peek_optUcKu_word0 (sp + 0x12e8#64) .full uc (by sep_frame; exact Entails.rfl) fun wUc restUc hwUc2 hwUc1 hrepUc => ?_
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ (regsOwn rArm ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
    SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsHdr ∗ ptsToU64 (sp + 0x12e8#64) .full wUc ∗ restUc ∗ v1Shell) by dsimp only [v1Shell]; sep_perm) ?_
  refine reaches_with_subAtom encSub19c4Atom 0x19c4 0x028 hcode encSub19c4Atom_ok (by decide) ?_; intro plSub _ _
  have hspA : rArm.sp = sp := hs.1
  (conv in regsOwn rArm => rw [show rArm = { rArm with sp := sp, x25 := rb.x25 } by cases rArm; subst hspA hx25; rfl])
  sym_open_inv SpqrByteVecCapOwn as ⟨hv24, _, _, hbufNe, hbufBd⟩
  have hvf : VecCapFacts (sp + 0x590#64) bufPtr cap := ⟨hv24, hcap63, hbufNe, hbufBd⟩
  simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x034; sym_branch hbeq0
  · exact False.elim (bv64_cap_ne_len (by omega : bsHdr.length < cap) hcap63 hbeq0)
  · rw [uninit_split_at bufPtr bsHdr.length 1 cap (by omega) hbufBd]; sym_steps to 0x054
    rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_byte bsHdr 10#8 hvf (by omega)]
    sym_branch hbr_uc
    · cases huc : uc with
      | none => exfalso; simp [bne, hwUc2.mpr huc] at hbr_uc
      | some u =>
        refine exit_subAtom 0x2374#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
        rw [huc] at hrepUc hfit hcloseV1
        refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right _
          (Entails.trans (show _ ⊢ (ptsToU64 (sp + 0x12e8#64) .full wUc ∗ restUc) ∗ _ by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hrepUc)))) ?_
        dsimp only [OptUnchunkedKeysUnsampledPBOwn] at hcloseV1 ⊢
        refine reaches_perm_from_2nd (step_keys_unsampled_some_2374 (block := block) (bufPtr := bufPtr) u bsHdr v1Shell hpl hctx
          (encodeSavedRegs_step hs (hsp := hspA.symm)) rfl rfl (hwUc1 u huc) hsp0_al hsp0_bnd hstack hcap31 hfit
          fun rEnd hsEnd hx25End => reaches_perm_from_2nd (hk rEnd hsEnd hx25End) ?_) (by dsimp only [sp]; sep_perm)
        dsimp only [sp] at hcloseV1 ⊢; rw [huc]; sep_rw [hcloseV1]; sep_perm
    · have huc_n : uc = none := hwUc2.mp (by simpa [bne] using hbr_uc)
      have henc_none : V1State.InnerState.encode (.keysUnsampled ⟨none⟩) = [10#8, 0#8] := rfl
      generalize hbs1_def : bsHdr ++ [10#8] = bs1
      have hbs1_lt : bs1.length < cap := by
        rw [← hbs1_def]; rw [huc_n, henc_none] at hfit; simp only [List.length_append, List.length_cons, List.length_nil] at hfit ⊢; omega
      have hlen1_bv : BitVec.ofNat 64 bsHdr.length + 1#64 = BitVec.ofNat 64 bs1.length := by
        rw [← hbs1_def]; simp [List.length_append, BitVec.ofNat_add]
      (conv in regsOwn _ => simp only [hlen1_bv])
      sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩; simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x060; sym_branch hbeq1
      · exact False.elim (bv64_cap_ne_len hbs1_lt hcap63 hbeq1)
      · rw [uninit_split_at bufPtr bs1.length 1 cap (by omega) hbufBd]
        sym_steps to 0x074; sym_steps 1
        refine exit_subAtom 0x184c#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]) ?_
        dsimp only [BitVec.truncate]
        sep_rw [spqrByteVecCapOwn_close_byte bs1 0#8 hvf (by omega)]
        have hbs_fin : bs1 ++ [0#8] = bsHdr ++ V1State.InnerState.encode (.keysUnsampled ⟨uc⟩) := by
          rw [← hbs1_def, huc_n, henc_none]; simp [List.append_assoc]
        sym_bind_regs rEnd
        refine Reaches.mono_pre ?_ (hk rEnd (encodeSavedRegs_step hs (hsp := hspA.symm)) rfl)
        rw [← hbs_fin]; sep_rw [hrepUc, hcloseV1]; sep_perm

set_option maxHeartbeats 400000 in
theorem v1_enc_ct1_sampled_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rArm : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat}
    (v : V1State.Chunked.Ct1Sampled) (bsHdr : List (BitVec 8)) (frame : SepProp)
    {post : BitVec 64 → SepProp} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hlen_deps : SpqrSendEncodeMidLenDeps onExit pl ctx block) (hs : EncodeSavedRegs rb0 rb rArm sretPtr)
    (htag : V1Word0Tag ⟨some (.ct1Sampled v)⟩ rArm.x20) (hx25 : rArm.x25 = rb.x25)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hstack : 176 ≤ calleeStack) (hcap31 : cap < 2 ^ 31)
    (hfit : bsHdr.length + (V1State.InnerState.encode (.ct1Sampled v)).length ≤ cap) :
    V1ArmEncodeOk onExit pl ctx block rb0 rb rArm sretPtr bufPtr cap calleeStack 0x2124#64
      (.ct1Sampled v) bsHdr frame post := by
  unfold V1ArmEncodeOk; intro sp hk; have hcode := ctx_spqr_send_code hctx
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have _hsp_al : sp.toNat % 16 = 0 := by omega
  rcases v with ⟨uc, f2, f3⟩
  have hwUc_iff : (rArm.x20 + 1#64 == 0#64) = true ↔ uc = none := v1Word0Tag_ct1Sampled_uc_iff htag
  let chLen := V1State.Chunked.Ct1Sampled.encodedLen ⟨uc, f2, f3⟩
  have hch_eq : V1State.InnerState.encode (.ct1Sampled ⟨uc, f2, f3⟩) = [66#8] ++ (encodeVarint (BitVec.ofNat 64 chLen) ++
      (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 uc ++
        (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 f2 ++ encodeOptMessage PolynomialDecoder.encodeRaw 3#32 f3))) := by
    have hk8 : encodeKey 8#32 .lengthDelimited = [66#8] := rfl
    unfold V1State.InnerState.encode; simp only [encodeMessage, hk8]; change [66#8] ++ (encodeVarint (BitVec.ofNat 64 chLen) ++ _) = _
    unfold V1State.Chunked.Ct1Sampled.encodeRaw; simp [List.append_assoc]
  have hfit1 : bsHdr.length + 1 + (encodeVarint (BitVec.ofNat 64 chLen)).length ≤ cap := by
    rw [hch_eq] at hfit; simp [List.length_append] at hfit ⊢; omega
  have _hpos_v := encodeVarint_len_pos (BitVec.ofNat 64 chLen)
  have hc0 : cap ≠ 0 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hch_lt63 : chLen < 2 ^ 63 := by
    rw [hch_eq] at hfit; change (V1State.Chunked.Ct1Sampled.encodeRaw ⟨uc, f2, f3⟩).length < 2 ^ 63
    unfold V1State.Chunked.Ct1Sampled.encodeRaw; simp [List.length_append] at hfit ⊢; omega
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ (regsOwn rArm ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
    SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsHdr ∗ ChunkedCt1SampledPBOwn block (sp + 0x12e0#64) .full ⟨uc, f2, f3⟩ ∗ frame) by
    dsimp only [V1StatePBOwn]; sep_perm) ?_
  refine reaches_with_subAtom encSub1e6cAtom 0x1e6c 0x2b8 hcode encSub1e6cAtom_ok (by decide) ?_; intro pl1 ctx1 _
  have _ : SepPersistent ctx1 := inferInstance; have hno_ven : ∀ id off, pl1.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
  have _hv2e8 := hno_ven encSub1e6cAtom.id 0x2e8; have _hv2f0 := hno_ven encSub1e6cAtom.id 0x2f0
  have hspA : rArm.sp = sp := hs.1
  (conv in regsOwn rArm => rw [show rArm = { rArm with sp := sp, x25 := rb.x25 } by cases rArm; subst hspA hx25; rfl])
  sym_open_inv SpqrByteVecCapOwn as ⟨hv24, _, _, hbufNe, hbufBd⟩
  have hvf : VecCapFacts (sp + 0x590#64) bufPtr cap := ⟨hv24, hcap63, hbufNe, hbufBd⟩
  simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x2cc; sym_branch hbeq0
  · exact False.elim (bv64_cap_ne_len (by omega : bsHdr.length < cap) hcap63 hbeq0)
  · rw [uninit_split_at bufPtr bsHdr.length 1 cap (by omega) hbufBd]; sym_steps to 0x2e8
    rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_byte bsHdr 66#8 hvf (by omega)]
    sym_call (liftAtomOk encSub1e6cAtom 0x1e6c (hlen_deps.enc_ch_ct1 (sp + 0x12e0#64) .full ⟨uc, f2, f3⟩))
    refine reaches_pull_pure_4 fun hx0_ch => ?_; have hcs1 := hcs; (conv in regsOwn _ => rw [hx0_ch]); sym_steps to 0x2f0
    sym_call (liftAtomOk encSub1e6cAtom 0x1e6c (ratchet_encode_varint_cap_atom_ok (BitVec.ofNat 64 chLen) (sp + 0x590#64) bufPtr cap (bsHdr ++ [66#8]) hctx))
    have hcs2 := hcs; generalize hbsV_def : (bsHdr ++ [66#8]) ++ encodeVarint (BitVec.ofNat 64 chLen) = bsV
    dsimp only [ChunkedCt1SampledPBOwn]
    refine reaches_extract_pure (φ := (sp + 0x12e0#64).toNat + 0xe0 ≤ 2 ^ 64) (by sep_frame; exact Entails.rfl) fun hbdCh => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    suffices hAfterUc : ∀ rU : MachineRegs, EncodeSavedRegs rb0 rb rU sretPtr → rU.x25 = rb.x25 →
        Reaches onExit (pl1.atomAddr encSub1e6cAtom.id + 0x308#64)
          (ctx1 ∗ regsOwn rU ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
            SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsV ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 uc) ∗
            OptUnchunkedCt1SentPBOwn block (sp + 0x12e0#64) .full uc ∗ OptPolyEncoderPBOwn block (sp + 0x1360#64) .full f2 ∗
            OptPolyDecoderPBOwn block (sp + 0x1398#64) .full f3 ∗ frame) post by
      sym_steps to 0x2f8; sym_branch hbr_uc
      · exact reaches_perm_from_2nd (hAfterUc _ (encodeSavedRegs_post_call2 hs hcs1 hcs2) rfl)
          (by rw [hwUc_iff.mp hbr_uc]; simp only [encodeOptMessage, List.append_nil]; sep_perm)
      · cases huc : uc with
        | none => exact False.elim (Bool.eq_false_iff.mp hbr_uc (hwUc_iff.mpr huc))
        | some u =>
          have _hv304 := hno_ven encSub1e6cAtom.id 0x304; sym_steps to 0x304
          dsimp only [OptUnchunkedCt1SentPBOwn]
          have _hfit_u : bsV.length + (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u).length ≤ cap := by
            rw [← hbsV_def]; rw [hch_eq, huc] at hfit; simp [encodeOptMessage, List.length_append] at hfit ⊢; omega
          sym_call (liftAtomOk encSub1e6cAtom 0x1e6c
            (msg_enc_ct1_sent_cap_atom_ok block (sp + 0x12e0#64) (sp + 0x590#64) bufPtr .full u cap bsV hpl hctx
              (enc_len_uc_ct1_sent_ok block (sp + 0x12e0#64) .full u hctx)))
          exact reaches_perm_from_2nd (hAfterUc _ (encodeSavedRegs_post_call3 hs hcs1 hcs2 hcs) rfl)
            (by rw [huc]; dsimp only [OptUnchunkedCt1SentPBOwn, encodeOptMessage]; sep_perm)
    intro rU hsU hx25U; generalize hbsU_def : bsV ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 uc = bsU
    have hspU : rU.sp = sp := hsU.1
    (conv in regsOwn rU => rw [show rU = { rU with sp := sp, x25 := rb.x25 } by cases rU; subst hspU hx25U; rfl])
    suffices hAfterF2 : ∀ rF : MachineRegs, EncodeSavedRegs rb0 rb rF sretPtr → rF.x20 = sp + 0x1260#64 → rF.x25 = rb.x25 →
        Reaches onExit (pl1.atomAddr encSub1e6cAtom.id + 0x328#64)
          (ctx1 ∗ regsOwn rF ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
            SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsU ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 f2) ∗
            OptUnchunkedCt1SentPBOwn block (sp + 0x12e0#64) .full uc ∗ OptPolyEncoderPBOwn block (sp + 0x1360#64) .full f2 ∗
            OptPolyDecoderPBOwn block (sp + 0x1398#64) .full f3 ∗ frame) post by
      refine reaches_peek_optPolyEnc_in_ctx (sp + 0x1360#64) .full f2 (by sep_frame; exact Entails.rfl) fun wF2 restF2 hwF2_iff hrepF2 => ?_
      sym_steps to 0x318; sym_branch hbr_f2
      · exact reaches_perm_from_2nd (hAfterF2 _ (encodeSavedRegs_step hsU (hsp := hspU.symm)) (by simp) rfl)
          (by sep_rw [hrepF2]; simp only [hwF2_iff.mp hbr_f2, encodeOptMessage, List.append_nil]; sep_perm)
      · cases hf2 : f2 with
        | none => exact False.elim (Bool.eq_false_iff.mp hbr_f2 (hwF2_iff.mpr hf2))
        | some pe =>
          have _hv324 := hno_ven encSub1e6cAtom.id 0x324; sym_steps to 0x324; rw [hf2] at hrepF2
          refine Reaches.mono_pre (sepConj_mono_right ctx1 (sepConj_mono_right _
            (Entails.trans (show _ ⊢ (ptsToU64 (sp + 0x1360#64) .full wF2 ∗ restF2) ∗ _ by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hrepF2)))) ?_
          dsimp only [OptPolyEncoderPBOwn]
          have _hfit_pe : bsU.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pe).length ≤ cap := by
            rw [← hbsU_def, ← hbsV_def]; rw [hch_eq, hf2] at hfit; simp [encodeOptMessage, List.length_append] at hfit ⊢; omega
          sym_call (liftAtomOk encSub1e6cAtom 0x1e6c
            (msg_enc_poly_encoder_cap_atom_ok block (sp + 0x1360#64) (sp + 0x590#64) bufPtr .full pe cap bsU hpl hctx
              (enc_len_poly_encoder_ok block (sp + 0x1360#64) .full pe hctx)))
          exact reaches_perm_from_2nd (hAfterF2 _ (encodeSavedRegs_post_call hsU hcs) (by simp) rfl)
            (by rw [hf2]; dsimp only [OptPolyEncoderPBOwn, encodeOptMessage]; sep_perm)
    intro rF hsF hx20F hx25F; generalize hbsF_def : bsU ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 f2 = bsF
    have hspF : rF.sp = sp := hsF.1
    (conv in regsOwn rF => rw [show rF = { rF with sp := sp, x20 := sp + 0x1260#64, x25 := rb.x25 } by cases rF; subst hspF hx20F hx25F; rfl])
    have hcloseV1 : (OptUnchunkedCt1SentPBOwn block (sp + 0x12e0#64) .full uc ∗ OptPolyEncoderPBOwn block (sp + 0x1360#64) .full f2 ∗
        OptPolyDecoderPBOwn block (sp + 0x1398#64) .full f3) ⊢ V1StatePBOwn block (sp + 0x12e0#64) .full ⟨some (.ct1Sampled ⟨uc, f2, f3⟩)⟩ := by
      dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left hbdCh (by sep_perm)
    refine reaches_peek_optPolyDec_in_ctx (sp + 0x1398#64) .full f3 (by sep_frame; exact Entails.rfl) fun wF3 restF3 hwF3_iff hrepF3 => ?_
    sym_steps to 0x330; sym_branch hbr_f3
    · have hf3_n := hwF3_iff.mp hbr_f3
      refine exit_subAtom 0x184c#64 (by dsimp only [pl1]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]) ?_
      have hbs_fin : bsF = bsHdr ++ V1State.InnerState.encode (.ct1Sampled ⟨uc, f2, f3⟩) := by
        rw [← hbsF_def, ← hbsU_def, ← hbsV_def, hch_eq, hf3_n]; simp [encodeOptMessage, List.append_assoc]
      exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_step hsF (hsp := hspF.symm)) rfl) (by rw [hbs_fin]; sep_rw [hrepF3, hcloseV1]; sep_perm)
    · cases hf3 : f3 with
      | none => exact False.elim (Bool.eq_false_iff.mp hbr_f3 (hwF3_iff.mpr hf3))
      | some pd =>
        sym_steps 2; rw [hf3] at hrepF3
        refine exit_subAtom 0x2874#64 (by dsimp only [pl1]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
        refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right _
          (Entails.trans (show _ ⊢ (ptsToU64 (sp + 0x1398#64) .full wF3 ∗ restF3) ∗ _ by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hrepF3)))) ?_
        dsimp only [OptPolyDecoderPBOwn]
        have hfit_pd : bsF.length + (encodeMessage PolynomialDecoder.encodeRaw 3#32 pd).length ≤ cap := by
          rw [← hbsF_def, ← hbsU_def, ← hbsV_def]; rw [hch_eq, hf3] at hfit; simp [encodeOptMessage, List.length_append] at hfit ⊢; omega
        refine reaches_perm_from_2nd (step_tail_polyDec3_2874 (block := block) (bufPtr := bufPtr) (msgPtr := sp + 0x1398#64) pd bsF
          (ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ OptUnchunkedCt1SentPBOwn block (sp + 0x12e0#64) .full uc ∗ OptPolyEncoderPBOwn block (sp + 0x1360#64) .full f2 ∗ frame)
          hpl hctx (encodeSavedRegs_step hsF (hsp := hspF.symm)) (by simp) rfl hsp0_al hsp0_bnd hstack hfit_pd
          fun rEnd hsEnd hx25End => reaches_perm_from_2nd (hk rEnd hsEnd hx25End) ?_) (by sep_perm)
        have hbs_fin : bsF ++ encodeMessage PolynomialDecoder.encodeRaw 3#32 pd = bsHdr ++ V1State.InnerState.encode (.ct1Sampled ⟨uc, f2, f3⟩) := by
          rw [← hbsF_def, ← hbsU_def, ← hbsV_def, hch_eq, hf3]; simp [encodeOptMessage, List.append_assoc]
        rw [hbs_fin]; rw [hf3]; rw [hf3] at hcloseV1; dsimp only [OptPolyDecoderPBOwn] at hcloseV1; dsimp only [sp] at hcloseV1 ⊢; sep_rw [hcloseV1]; sep_perm

end LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5
