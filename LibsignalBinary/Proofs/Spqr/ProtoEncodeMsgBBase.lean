/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytes

/-!
# SPQR v1.6.0 `message::encode` Helpers & `PolynomialDecoder::encode` (`ProtoEncodeMsgBBase`)

Shared stack-frame, capacity-buffer byte-push, and `Vec<Vec<u8>>` slice-extraction helpers
plus the pre-reserved `AbiCallOk` contract for `prost::encoding::message::encode` on
`pqrpb::PolynomialDecoder` (`msgEncPolyDecoderAtom`, dynamic tag) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepConj_mono_left sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeUint32Field encodeBoolField
  encodeRepeatedBytes encodeMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecSliceOwn SpqrNestedByteVecOwn ProtoPolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialDecoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encodeVarintAtom encLenPolyDecoderAtom msgEncPolyDecoderAtom msgEncPolyEncoderAtom
  ProtoEncodePlacement ProtoVarintCodeCtx ProtoEncodeCodeCtx
  veneer_none_of_all SpqrByteVecCapOwn uninit_split_at ptsTo_append_at
  prostMsgEncodeDynTagCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  bv64_ofNat_add_one encodeVarint_len_pos reaches_perm_from_2nd
  prost_encode_varint_cap_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytes (
  key_orr_eq pack_byteVecCapOwn
  prost_bytes_encode_repeated_cap_atom_ok
)

/-! ## 1. Shared Code-Context, Stack-Frame, Cap-Buffer, & `Vec<Vec<u8>>` Helpers -/

theorem ctx_varint_of_encode {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ctx ⊢ ProtoVarintCodeCtx pl :=
  Entails.trans hctx (by unfold ProtoEncodeCodeCtx; sep_cancel)

theorem ctx_code_encode_varint {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded encodeVarintAtom pl :=
  Entails.trans (ctx_varint_of_encode hctx) (by unfold ProtoVarintCodeCtx; sep_cancel)

theorem ctx_code_msg_poly_dec {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded msgEncPolyDecoderAtom pl :=
  Entails.trans hctx (by unfold ProtoEncodeCodeCtx; sep_cancel)

theorem ctx_code_msg_poly_enc {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded msgEncPolyEncoderAtom pl :=
  Entails.trans hctx (by unfold ProtoEncodeCodeCtx; sep_cancel)

theorem bv64_cap_ne_len {len cap : Nat} (hlt : len < cap) (hc64 : cap < 2 ^ 64) :
    BitVec.ofNat 64 cap ≠ BitVec.ofNat 64 len := by
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc64, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at h
  omega

theorem zext64_u32_eq_zero_iff (v : BitVec 32) :
    BitVec.zeroExtend 64 v = 0#64 ↔ v = 0#32 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hn := congrArg BitVec.toNat h
    simpa [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using hn
  · intro h; subst h; rfl

theorem encodeKey_pos (tag : BitVec 32) (wt : WireType) :
    1 ≤ (encodeKey tag wt).length := by
  dsimp [encodeKey]; exact encodeVarint_len_pos _

theorem encodeMessage_len_eq {M : Type} (encodeRaw : M → List (BitVec 8))
    (tag : BitVec 32) (m : M) :
    (encodeMessage encodeRaw tag m).length =
      (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 (encodeRaw m).length)).length +
        (encodeRaw m).length := by
  simp [encodeMessage, List.length_append, Nat.add_assoc]

theorem encodeUint32Field_zero (tag : BitVec 32) :
    encodeUint32Field tag 0#32 = [] := by
  simp [encodeUint32Field]

theorem encodeUint32Field_nonzero {tag : BitVec 32} {v : BitVec 32} (hv : v ≠ 0#32) :
    encodeUint32Field tag v = encodeKey tag .varint ++ encodeVarint (v.zeroExtend 64) := by
  simp [encodeUint32Field, hv]

theorem reaches_cap_bounds {onExit : ProcessOutcome → Prop} {pc vecPtr bufPtr : BitVec 64}
    {cap : Nat} {bs : List (BitVec 8)} {P F : SepProp} {post : BitVec 64 → SepProp}
    (hpos : 1 ≤ cap)
    (hextract : P ⊢ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ F)
    (hk : vecPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc (SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ F) post) :
    Reaches onExit pc P post := by
  have hc0 : cap ≠ 0 := by omega
  have hdup : SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap bs := by
    unfold SpqrByteVecCapOwn
    simp only [hc0, ↓reduceIte]
    exact pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  have hperm :
      ((⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs) ∗ F) ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      (SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ F) := by sep_perm
  refine Reaches.mono_pre
    (Entails.trans hextract (Entails.trans (sepConj_mono_left F hdup) hperm))
    (Reaches.pure_left fun ⟨h1, h2, h3, h4, h5⟩ => hk h1 h2 h3 h4 h5)

theorem store_byte_cap_close (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hfit : curBs.length + 1 ≤ cap)
    (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (curBs.length + 1)) ∗
      ptsTo bufPtr .full curBs ∗
      ptsToU8 (bufPtr + BitVec.ofNat 64 curBs.length) .full b ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b]) := by
  have hlen1 : (curBs ++ [b]).length = curBs.length + 1 := List.length_append ..
  have hpts : ptsTo bufPtr .full curBs ∗
      ptsToU8 (bufPtr + BitVec.ofNat 64 curBs.length) .full b =
      ptsTo bufPtr .full (curBs ++ [b]) := by
    have hb_len : [b].length = 1 := rfl
    simpa [AtomSep.ptsToU8] using (ptsTo_append_at bufPtr curBs [b] (by rw [hb_len]; omega))
  refine Entails.trans ?_
    (pack_byteVecCapOwn vecPtr bufPtr cap (curBs ++ [b])
      (by omega) hvec24 (by rw [hlen1]; exact hfit) h63 hne hbd)
  rw [hlen1, ← hpts]
  sep_perm

@[expose] def NestedVecRest (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (vCap vLen : Nat) : SepProp :=
  ptsToU64 hdrPtr dq (BitVec.ofNat 64 vCap) ∗
  ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 vLen) ∗
  (if vCap = 0 then emp
   else if dq = .full then
     ptsToUninit (bufPtr + BitVec.ofNat 64 (vLen * 24)) ((vCap - vLen) * 24) ∗
     block bufPtr (vCap * 24)
   else emp)

theorem nestedByteVec_unpack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (vecs : List (List (BitVec 8))) :
    SpqrNestedByteVecOwn block hdrPtr dq vecs ⊢
      ∃ₛ vCap : Nat, ∃ₛ vBufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecs.length ≤ vCap ∧ vCap * 24 < 2 ^ 63 ∧
          vBufPtr ≠ 0#64 ∧ vBufPtr.toNat % 8 = 0 ∧ vBufPtr.toNat + vCap * 24 ≤ 2 ^ 64 ∧
          vBufPtr.toNat + 24 * vecs.length ≤ 2 ^ 64⌝ ∗
        SpqrByteVecSliceOwn block vBufPtr dq vecs ∗
        NestedVecRest block hdrPtr vBufPtr dq vCap vecs.length := by
  unfold SpqrNestedByteVecOwn NestedVecRest
  apply sepExists_elim; intro vCap
  apply sepExists_elim; intro vBufPtr
  apply pure_sepConj_elim_left; intro ⟨hhdr, hle, h63, hne, hal, hbd⟩
  have hsl_bd : vBufPtr.toNat + 24 * vecs.length ≤ 2 ^ 64 := by omega
  refine Entails.trans ?_ (sepExists_intro _ vCap)
  refine Entails.trans ?_ (sepExists_intro _ vBufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, hle, h63, hne, hal, hbd, hsl_bd⟩ ?_
  by_cases hc : vCap = 0
  · have hvnil : vecs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc hvnil
    simp only [↓reduceIte, SpqrByteVecSliceOwn]
    sep_perm
  · simp only [hc, ↓reduceIte]
    sep_perm

theorem nestedByteVec_pack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr vBufPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (vecs : List (List (BitVec 8)))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : vecs.length ≤ vCap) (h63 : vCap * 24 < 2 ^ 63)
    (hne : vBufPtr ≠ 0#64) (hal : vBufPtr.toNat % 8 = 0)
    (hbd : vBufPtr.toNat + vCap * 24 ≤ 2 ^ 64) :
    (SpqrByteVecSliceOwn block vBufPtr dq vecs ∗
      NestedVecRest block hdrPtr vBufPtr dq vCap vecs.length) ⊢
    SpqrNestedByteVecOwn block hdrPtr dq vecs := by
  unfold SpqrNestedByteVecOwn NestedVecRest
  refine Entails.trans ?_ (sepExists_intro _ vCap)
  refine Entails.trans ?_ (sepExists_intro _ vBufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, hle, h63, hne, hal, hbd⟩ ?_
  by_cases hc : vCap = 0
  · have hvnil : vecs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc hvnil
    simp only [↓reduceIte, SpqrByteVecSliceOwn]
    sep_perm
  · simp only [hc, ↓reduceIte]
    sep_perm

@[expose] def MsgBSavedRegs (rb rCur : MachineRegs) : Prop :=
  rCur.sp = rb.sp - 48#64 ∧
  CalleeSavedPreserved { rb with
    sp := rb.sp - 48#64,
    x19 := rCur.x19, x20 := rCur.x20, x21 := rCur.x21, x29 := rCur.x29 } rCur

theorem msgBSavedRegs_step {rb rCur rNext : MachineRegs}
    (hs : MsgBSavedRegs rb rCur)
    (hsp : rNext.sp = rb.sp - 48#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { rCur with x19 := rNext.x19, x20 := rNext.x20, x21 := rNext.x21,
                  x29 := rNext.x29, sp := rNext.sp } rNext := by exact {}) :
    MsgBSavedRegs rb rNext := by
  rcases hs with ⟨_, hcs⟩
  refine ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl,
    x22_eq := hnext.x22_eq.trans hcs.x22_eq, x23_eq := hnext.x23_eq.trans hcs.x23_eq,
    x24_eq := hnext.x24_eq.trans hcs.x24_eq, x25_eq := hnext.x25_eq.trans hcs.x25_eq,
    x26_eq := hnext.x26_eq.trans hcs.x26_eq, x27_eq := hnext.x27_eq.trans hcs.x27_eq,
    x28_eq := hnext.x28_eq.trans hcs.x28_eq, x29_eq := rfl, sp_eq := hsp,
    d8_eq := hnext.d8_eq.trans hcs.d8_eq, d9_eq := hnext.d9_eq.trans hcs.d9_eq,
    d10_eq := hnext.d10_eq.trans hcs.d10_eq, d11_eq := hnext.d11_eq.trans hcs.d11_eq,
    d12_eq := hnext.d12_eq.trans hcs.d12_eq, d13_eq := hnext.d13_eq.trans hcs.d13_eq,
    d14_eq := hnext.d14_eq.trans hcs.d14_eq, d15_eq := hnext.d15_eq.trans hcs.d15_eq }⟩

theorem msgBSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : MsgBSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 48#64 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21,
                  x29 := rMid.x29, sp := rMid.sp } rMid := by exact {}) :
    MsgBSavedRegs rb
      { rbRet with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
        x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } := by
  rcases hs with ⟨_, hcs⟩
  refine ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl,
    x22_eq := hmid.x22_eq.trans hcs.x22_eq, x23_eq := hmid.x23_eq.trans hcs.x23_eq,
    x24_eq := hmid.x24_eq.trans hcs.x24_eq, x25_eq := hmid.x25_eq.trans hcs.x25_eq,
    x26_eq := hmid.x26_eq.trans hcs.x26_eq, x27_eq := hmid.x27_eq.trans hcs.x27_eq,
    x28_eq := hmid.x28_eq.trans hcs.x28_eq, x29_eq := rfl, sp_eq := hsp,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hcs.d8_eq),
    d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hcs.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hcs.d10_eq),
    d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hcs.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hcs.d12_eq),
    d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hcs.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hcs.d14_eq),
    d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hcs.d15_eq) }⟩

theorem msgBSavedRegs_epilogue {rb rCur rRet : MachineRegs}
    (hs : MsgBSavedRegs rb rCur)
    (hx19 : rRet.x19 = rb.x19 := by rfl) (hx20 : rRet.x20 = rb.x20 := by rfl)
    (hx21 : rRet.x21 = rb.x21 := by rfl) (hx29 : rRet.x29 = rb.x29 := by rfl)
    (hsp : rRet.sp = rb.sp := by rfl)
    (hrest : CalleeSavedPreserved
      { rCur with x19 := rRet.x19, x20 := rRet.x20, x21 := rRet.x21,
                  x29 := rRet.x29, sp := rRet.sp } rRet := by exact {}) :
    CalleeSavedPreserved rb rRet := by
  rcases hs with ⟨_, hcs⟩
  exact {
    x19_eq := hx19, x20_eq := hx20, x21_eq := hx21,
    x22_eq := hrest.x22_eq.trans hcs.x22_eq, x23_eq := hrest.x23_eq.trans hcs.x23_eq,
    x24_eq := hrest.x24_eq.trans hcs.x24_eq, x25_eq := hrest.x25_eq.trans hcs.x25_eq,
    x26_eq := hrest.x26_eq.trans hcs.x26_eq, x27_eq := hrest.x27_eq.trans hcs.x27_eq,
    x28_eq := hrest.x28_eq.trans hcs.x28_eq, x29_eq := hx29, sp_eq := hsp,
    d8_eq := hrest.d8_eq.trans hcs.d8_eq, d9_eq := hrest.d9_eq.trans hcs.d9_eq,
    d10_eq := hrest.d10_eq.trans hcs.d10_eq, d11_eq := hrest.d11_eq.trans hcs.d11_eq,
    d12_eq := hrest.d12_eq.trans hcs.d12_eq, d13_eq := hrest.d13_eq.trans hcs.d13_eq,
    d14_eq := hrest.d14_eq.trans hcs.d14_eq, d15_eq := hrest.d15_eq.trans hcs.d15_eq }

@[expose] def MsgBStackFrame (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 48#64) subStack ∗
  ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU64 (rb.sp - 48#64 + 16#64) .full rb.x21 ∗
  ptsToUninit (rb.sp - 48#64 + 24#64) 8 ∗
  ptsTo (rb.sp - 48#64 + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

/-! ## 2. `PolynomialDecoder::encode` (`prost_msg_encode_poly_decoder_cap_with_len_ok`) -/

theorem prost_msg_encode_poly_decoder_cap_with_len_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (pb : PolynomialDecoder) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyDecoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (PolynomialDecoderPBOwn block msgPtr dq pb)
        (PolynomialDecoder.encodedLen pb) 16))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr msgEncPolyDecoderAtom.id) ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
        (PolynomialDecoderPBOwn block msgPtr dq pb)
        (encodeMessage PolynomialDecoder.encodeRaw tag pb) cap bs 176) := by
  have hcode := ctx_code_msg_poly_dec hctx
  have hvarint := ctx_code_encode_varint hctx
  have hctx_v := ctx_varint_of_encode hctx
  have hv24 := veneer_none_of_all hpl.ven_msg_enc_dec (off := 0x24)
  have hv2c := veneer_none_of_all hpl.ven_msg_enc_dec (off := 0x2c)
  have hv34 := veneer_none_of_all hpl.ven_msg_enc_dec (off := 0x34)
  have hv68 := veneer_none_of_all hpl.ven_msg_enc_dec (off := 0x68)
  have hv9c := veneer_none_of_all hpl.ven_msg_enc_dec (off := 0x9c)
  have hvac := veneer_none_of_all hpl.ven_msg_enc_dec (off := 0xac)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [prostMsgEncodeDynTagCapSpec]
  refine Reaches.mono_pre
    (show _ ⊢ ⌜rb.x0.truncate 32 = tag ∧ rb.x1 = msgPtr ∧ rb.x2 = vecPtr ∧
        1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
        bs.length + (encodeMessage PolynomialDecoder.encodeRaw tag pb).length ≤ cap⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 176 ∗
        PolynomialDecoderPBOwn block msgPtr dq pb ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs) by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1, hx2, _, _, hfit⟩ => ?_)
  have hmsg_len := encodeMessage_len_eq PolynomialDecoder.encodeRaw tag pb
  have hraw_len_eq : (PolynomialDecoder.encodeRaw pb).length = PolynomialDecoder.encodedLen pb := rfl
  rw [hraw_len_eq] at hmsg_len
  have hkpos := encodeKey_pos tag .lengthDelimited
  have hpos_cap : 1 ≤ cap := by omega
  have hc0 : cap ≠ 0 := by omega
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with x1 := msgPtr, x2 := vecPtr } by
    cases rb; dsimp at hx1 hx2; subst hx1 hx2; rfl]
  refine reaches_cap_bounds hpos_cap (by sep_frame; exact Entails.rfl)
    fun hvec24 _ hcap63 hbufNe hbufBd => ?_
  sym_stack_alloc 48
  sym_steps
  rw [key_orr_eq hx0]
  have hs0 : MsgBSavedRegs rb { rb with
      x0 := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64,
      x1 := vecPtr, x2 := vecPtr,
      x8 := BitVec.zeroExtend 64 (BitVec.truncate 32 2#64),
      x19 := vecPtr, x20 := msgPtr,
      x29 := rb.sp - 48#64, sp := rb.sp - 48#64 } := ⟨rfl, {}⟩
  have hcall_k := prost_encode_varint_cap_atom_ok (onExit := onExit)
    (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64)
    vecPtr bufPtr cap bs hvarint
  have hfit_k :
      bs.length +
        (encodeVarint (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64)).length ≤ cap := by
    change bs.length + (encodeKey tag .lengthDelimited).length ≤ cap; omega
  sym_call hcall_k
  have hcs_k : CalleeSavedPreserved _ _ := ‹_›
  have hs_k := msgBSavedRegs_after_call hs0 hcs_k
  sym_steps
  have hpure_len : msgPtr = msgPtr ∧ PolynomialDecoder.encodedLen pb < 2 ^ 63 :=
    ⟨rfl, by omega⟩
  sym_call henc_len
  have hcs_len : CalleeSavedPreserved _ _ := ‹_›
  have hs_len := msgBSavedRegs_after_call hs_k hcs_len
  sym_open_inv as ⟨hx0_len⟩
  sym_steps
  let bsH1 := bs ++ encodeKey tag .lengthDelimited
  have hcall_l := prost_encode_varint_cap_atom_ok (onExit := onExit)
    (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pb)) vecPtr bufPtr cap bsH1 hvarint
  have hpure_l :
      _ ∧ vecPtr = vecPtr ∧
      bsH1.length + (encodeVarint (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pb))).length ≤ cap :=
    ⟨hx0_len, rfl, by simp [bsH1, List.length_append]; omega⟩
  sym_call hcall_l
  have hcs_l : CalleeSavedPreserved _ _ := ‹_›
  have hs_l := msgBSavedRegs_after_call hs_len hcs_l
  generalize hbs0_def :
      bsH1 ++ encodeVarint (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pb)) = bs0
  have hbs0_fit : bs0.length + (PolynomialDecoder.encodeRaw pb).length ≤ cap := by
    rw [← hbs0_def, hraw_len_eq]; simp [bsH1, List.length_append] at *; omega
  have hraw_def : PolynomialDecoder.encodeRaw pb =
      encodeUint32Field 1#32 pb.ptsNeeded ++ encodeUint32Field 2#32 pb.polys ++
        encodeRepeatedBytes 3#32 pb.pts ++ encodeBoolField 4#32 pb.isComplete := rfl
  sym_open_inv [PolynomialDecoderPBOwn, ProtoPolyDecoderOwn] as ⟨pad, hmsg40, hpad7⟩
  dsimp only [pbToProtoPolyDecoder] at *
  let bs1 := bs0 ++ encodeUint32Field 1#32 pb.ptsNeeded
  let bs2 := bs1 ++ encodeUint32Field 2#32 pb.polys
  let bs3 := bs2 ++ encodeRepeatedBytes 3#32 pb.pts
  let bs4 := bs3 ++ encodeBoolField 4#32 pb.isComplete
  have hbs4_eq : bs4 = bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb := by
    simp [bs4, bs3, bs2, bs1, ← hbs0_def, bsH1, encodeMessage, hraw_def,
      PolynomialDecoder.encodedLen, List.append_assoc]
  have hbs4_le : bs4.length ≤ cap := by rw [hbs4_eq, List.length_append]; exact hfit
  have hbs3_le : bs3.length + (encodeBoolField 4#32 pb.isComplete).length ≤ cap := by
    rw [← List.length_append]; exact hbs4_le
  have hbs2_le : bs2.length + (encodeRepeatedBytes 3#32 pb.pts).length ≤ cap := by
    have : bs2.length + (encodeRepeatedBytes 3#32 pb.pts).length ≤ bs3.length := by
      simp [bs3, List.length_append]
    omega
  have hbs1_le : bs1.length + (encodeUint32Field 2#32 pb.polys).length ≤ cap := by
    have : bs1.length + (encodeUint32Field 2#32 pb.polys).length ≤ bs2.length := by
      simp [bs2, List.length_append]
    omega
  have hbs0_u1_le : bs0.length + (encodeUint32Field 1#32 pb.ptsNeeded).length ≤ cap := by
    have : bs0.length + (encodeUint32Field 1#32 pb.ptsNeeded).length ≤ bs1.length := by
      simp [bs1, List.length_append]
    omega
  suffices h_at_6c : ∀ {r1 : MachineRegs},
      MsgBSavedRegs rb r1 → r1.x19 = vecPtr → r1.x20 = msgPtr →
      Reaches onExit (pl.atomAddr msgEncPolyDecoderAtom.id + 0x6c#64)
        (ctx ∗ regsOwn r1 ∗ MsgBStackFrame rb 128 ∗
          SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
          ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗
          ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
          ptsToU8 (msgPtr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
          ptsTo (msgPtr + 0x21#64) dq pad ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap bs1)
        _ by
    sym_steps; sym_branch hcbz1
    · have hz : pb.ptsNeeded = 0#32 := by simpa using hcbz1
      have he1 : bs0 = bs1 := by simp [bs1, hz, encodeUint32Field_zero]
      apply reaches_perm_from_2nd
      · exact h_at_6c (msgBSavedRegs_step hs_l) rfl rfl
      · rw [he1]; dsimp only [MsgBStackFrame]; sep_perm
    · have hnz : pb.ptsNeeded ≠ 0#32 := by simpa using hcbz1
      have he1 : encodeUint32Field 1#32 pb.ptsNeeded =
          [8#8] ++ encodeVarint (pb.ptsNeeded.zeroExtend 64) := by
        rw [encodeUint32Field_nonzero hnz]; rfl
      have hv_pos := encodeVarint_len_pos (pb.ptsNeeded.zeroExtend 64)
      have hbs0_lt : bs0.length < cap := by rw [he1] at hbs0_u1_le; simp at hbs0_u1_le; omega
      generalize hb0_gen : bs0 = b0Atom
      rw [hb0_gen] at hbs0_lt hbs0_u1_le
      sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
      simp only [hc0, ↓reduceIte]
      sym_steps; sym_branch hbeq1
      · exfalso
        exact bv64_cap_ne_len hbs0_lt (by omega) (by simpa using hbeq1)
      · rw [uninit_split_at bufPtr b0Atom.length 1 cap (by omega) hbufBd]
        sym_steps
        rw [bv64_ofNat_add_one (by omega : b0Atom.length + 1 < 2 ^ 64)]
        sep_rw [store_byte_cap_close vecPtr bufPtr cap b0Atom 8#8
          hvec24 (by omega) hcap63 hbufNe hbufBd]
        have hcall_u1 := prost_encode_varint_cap_atom_ok (onExit := onExit)
          (pb.ptsNeeded.zeroExtend 64) vecPtr bufPtr cap (b0Atom ++ [8#8]) hvarint
        have hfit_u1 :
            b0Atom.length + 1 + (encodeVarint (pb.ptsNeeded.zeroExtend 64)).length ≤ cap := by
          rw [he1] at hbs0_u1_le; simp at hbs0_u1_le ⊢; omega
        sym_call hcall_u1
        have hcs_u1 : CalleeSavedPreserved _ _ := ‹_›
        have hs_u1 := msgBSavedRegs_after_call hs_l hcs_u1
        have hbs1_eq : (b0Atom ++ [8#8]) ++ encodeVarint (pb.ptsNeeded.zeroExtend 64) = bs1 := by
          simp [bs1, ← hb0_gen, he1, List.append_assoc]
        apply reaches_perm_from_2nd
        · exact h_at_6c (msgBSavedRegs_step hs_u1) rfl rfl
        · rw [hbs1_eq]; dsimp only [MsgBStackFrame]; sep_perm
  intro r1 hs1 hx19_1 hx20_1
  suffices h_at_a0 : ∀ {r2 : MachineRegs},
      MsgBSavedRegs rb r2 → r2.x19 = vecPtr → r2.x20 = msgPtr →
      Reaches onExit (pl.atomAddr msgEncPolyDecoderAtom.id + 0xa0#64)
        (ctx ∗ regsOwn r2 ∗ MsgBStackFrame rb 128 ∗
          SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
          ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗
          ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
          ptsToU8 (msgPtr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
          ptsTo (msgPtr + 0x21#64) dq pad ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap bs2)
        _ by
    dsimp only [MsgBStackFrame]
    have hsp1 := hs1.1
    conv => arg 3; arg 2; arg 1; rw [show r1 = { r1 with
        x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 48#64 } by
      cases r1; dsimp at hx19_1 hx20_1 hsp1; subst hx19_1 hx20_1 hsp1; rfl]
    sym_steps; sym_branch hcbz2
    · have hz : pb.polys = 0#32 := by simpa using hcbz2
      have he2 : bs1 = bs2 := by simp [bs2, hz, encodeUint32Field_zero]
      apply reaches_perm_from_2nd
      · exact h_at_a0 (msgBSavedRegs_step hs1) rfl rfl
      · rw [he2]; dsimp only [MsgBStackFrame]; sep_perm
    · have hnz : pb.polys ≠ 0#32 := by simpa using hcbz2
      have he2 : encodeUint32Field 2#32 pb.polys =
          [16#8] ++ encodeVarint (pb.polys.zeroExtend 64) := by
        rw [encodeUint32Field_nonzero hnz]; rfl
      have hv_pos := encodeVarint_len_pos (pb.polys.zeroExtend 64)
      have hbs1_lt : bs1.length < cap := by rw [he2] at hbs1_le; simp at hbs1_le; omega
      generalize hb1_gen : bs1 = b1Atom
      rw [hb1_gen] at hbs1_lt hbs1_le
      sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
      simp only [hc0, ↓reduceIte]
      sym_steps; sym_branch hbeq2
      · exfalso
        exact bv64_cap_ne_len hbs1_lt (by omega) (by simpa using hbeq2)
      · rw [uninit_split_at bufPtr b1Atom.length 1 cap (by omega) hbufBd]
        sym_steps
        rw [bv64_ofNat_add_one (by omega : b1Atom.length + 1 < 2 ^ 64)]
        sep_rw [store_byte_cap_close vecPtr bufPtr cap b1Atom 16#8
          hvec24 (by omega) hcap63 hbufNe hbufBd]
        have hcall_u2 := prost_encode_varint_cap_atom_ok (onExit := onExit)
          (pb.polys.zeroExtend 64) vecPtr bufPtr cap (b1Atom ++ [16#8]) hvarint
        have hfit_u2 :
            b1Atom.length + 1 + (encodeVarint (pb.polys.zeroExtend 64)).length ≤ cap := by
          rw [he2] at hbs1_le; simp at hbs1_le ⊢; omega
        sym_call hcall_u2
        have hcs_u2 : CalleeSavedPreserved _ _ := ‹_›
        have hs_u2 := msgBSavedRegs_after_call hs1 hcs_u2
        have hbs2_eq : (b1Atom ++ [16#8]) ++ encodeVarint (pb.polys.zeroExtend 64) = bs2 := by
          simp [bs2, ← hb1_gen, he2, List.append_assoc]
        apply reaches_perm_from_2nd
        · exact h_at_a0 (msgBSavedRegs_step hs_u2) rfl rfl
        · rw [hbs2_eq]; dsimp only [MsgBStackFrame]; sep_perm
  intro r2 hs2 hx19_2 hx20_2
  dsimp only [MsgBStackFrame]
  have hsp2 := hs2.1
  conv => arg 3; arg 2; arg 1; rw [show r2 = { r2 with
      x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 48#64 } by
    cases r2; dsimp at hx19_2 hx20_2 hsp2; subst hx19_2 hx20_2 hsp2; rfl]
  sep_rw [nestedByteVec_unpack block msgPtr dq pb.pts]
  sym_open_inv [NestedVecRest] as ⟨ptsCap, ptsBufPtr, hpts24, hpts_le, hpts63, hptsNe, hptsAl, hptsBd, hptsSlBd⟩
  sym_steps
  have hcall_rep := prost_bytes_encode_repeated_cap_atom_ok (onExit := onExit)
    block 3#32 ptsBufPtr vecPtr bufPtr dq pb.pts cap bs2 hpl hctx_v hmemcpy
  have hpure_rep :
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#32 ∧
      ptsBufPtr = ptsBufPtr ∧
      BitVec.ofNat 64 pb.pts.length = BitVec.ofNat 64 pb.pts.length ∧
      vecPtr = vecPtr ∧ 1 ≤ (3#32).toNat ∧ (3#32).toNat < 2 ^ 29 ∧
      ptsBufPtr.toNat + 24 * pb.pts.length ≤ 2 ^ 64 ∧
      bs2.length + (encodeRepeatedBytes 3#32 pb.pts).length ≤ cap :=
    ⟨rfl, rfl, rfl, rfl, by decide, by decide, hptsSlBd, hbs2_le⟩
  sym_call hcall_rep
  have hcs_rep : CalleeSavedPreserved _ _ := ‹_›
  have hs_rep := msgBSavedRegs_after_call hs2 hcs_rep
  have hpts_rest_pack :
      (SpqrByteVecSliceOwn block ptsBufPtr dq pb.pts ∗
        ptsToU64 msgPtr dq (BitVec.ofNat 64 ptsCap) ∗
        ptsToU64 (msgPtr + 8#64) dq ptsBufPtr ∗
        ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 pb.pts.length) ∗
        (if ptsCap = 0 then emp
         else if dq = .full then
           ptsToUninit (ptsBufPtr + BitVec.ofNat 64 (pb.pts.length * 24)) ((ptsCap - pb.pts.length) * 24) ∗
           block ptsBufPtr (ptsCap * 24)
         else emp)) ⊢
      SpqrNestedByteVecOwn block msgPtr dq pb.pts :=
    Entails.trans (by unfold NestedVecRest; sep_perm)
      (nestedByteVec_pack block msgPtr ptsBufPtr dq ptsCap pb.pts hpts24 hpts_le hpts63 hptsNe hptsAl hptsBd)
  sep_rw [hpts_rest_pack]
  cases hcomp : pb.isComplete
  · sym_steps
    have hcs_fields := hs_rep.2; cases hcs_fields
    sym_stack_free
    sym_ret
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    have hpb_close :
        (SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
          ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗
          ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
          ptsToU8 (msgPtr + 0x20#64) dq 0#8 ∗
          ptsTo (msgPtr + 0x21#64) dq pad) ⊢
        PolynomialDecoderPBOwn block msgPtr dq pb := by
      unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn
      simp only [pbToProtoPolyDecoder, hcomp, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans ?_ (sepExists_intro _ pad)
      exact pure_sepConj_intro_left ⟨hmsg40, hpad7⟩ (by sep_perm)
    sep_rw [hpb_close]
    have hb_eq : bs2 ++ encodeRepeatedBytes 3#32 pb.pts =
        bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb := by
      have : bs3 = bs4 := by simp [bs4, hcomp, encodeBoolField]
      simpa [bs3] using this.trans hbs4_eq
    rw [hb_eq]
    sep_frame
  · have hbs3_fit2 : bs3.length + 2 ≤ cap := by
      have hbf : encodeBoolField 4#32 true = [32#8, 1#8] := by decide
      rw [hcomp, hbf] at hbs3_le; exact hbs3_le
    generalize hb3_gen : bs2 ++ encodeRepeatedBytes 3#32 pb.pts = b3Atom
    have hb3_eq_bs3 : b3Atom = bs3 := hb3_gen.symm
    rw [← hb3_eq_bs3] at hbs3_fit2
    sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
    simp only [hc0, ↓reduceIte]
    sym_steps; sym_branch hbeq_b1
    · exfalso
      exact bv64_cap_ne_len (by omega : b3Atom.length < cap) (by omega) (by simpa using hbeq_b1)
    · rw [uninit_split_at bufPtr b3Atom.length 1 cap (by omega) hbufBd]
      sym_steps
      rw [bv64_ofNat_add_one (by omega : b3Atom.length + 1 < 2 ^ 64)]
      sym_branch hbeq_b2
      · exfalso
        exact bv64_cap_ne_len (by omega : b3Atom.length + 1 < cap) (by omega) (by simpa using hbeq_b2)
      · rw [uninit_split_at bufPtr (b3Atom.length + 1) 1 cap (by omega) hbufBd]
        sym_steps
        rw [bv64_ofNat_add_one (by omega : (b3Atom.length + 1) + 1 < 2 ^ 64)]
        have hcs_fields := hs_rep.2; cases hcs_fields
        sym_stack_free
        sym_ret
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        have hpts1 : ptsTo bufPtr .full b3Atom ∗
            ptsToU8 (bufPtr + BitVec.ofNat 64 b3Atom.length) .full 32#8 =
            ptsTo bufPtr .full (b3Atom ++ [32#8]) := by
          have hb_len : [(32#8 : BitVec 8)].length = 1 := rfl
          simpa [AtomSep.ptsToU8] using (ptsTo_append_at bufPtr b3Atom [32#8] (by rw [hb_len]; omega))
        sep_rw [Entails.of_eq hpts1]
        have hpts2 : ptsTo bufPtr .full (b3Atom ++ [32#8]) ∗
            ptsToU8 (bufPtr + BitVec.ofNat 64 (b3Atom.length + 1)) .full 1#8 =
            ptsTo bufPtr .full ((b3Atom ++ [32#8]) ++ [1#8]) := by
          have hl : b3Atom.length + 1 = (b3Atom ++ [32#8]).length := by simp
          have hb_len : [(1#8 : BitVec 8)].length = 1 := rfl
          rw [hl]
          simpa [AtomSep.ptsToU8] using (ptsTo_append_at bufPtr (b3Atom ++ [32#8]) [1#8] (by rw [hb_len]; omega))
        sep_rw [Entails.of_eq hpts2]
        have hb_final : (b3Atom ++ [32#8]) ++ [1#8] =
            bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb := by
          have hbf : encodeBoolField 4#32 true = [32#8, 1#8] := by decide
          rw [hb3_eq_bs3, List.append_assoc]
          simpa [bs4, hcomp, hbf] using hbs4_eq
        have hlen2 : b3Atom.length + 1 + 1 = (bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb).length := by
          rw [← hb_final]; simp
        rw [hb_final, hlen2]
        have hcap_close := pack_byteVecCapOwn vecPtr bufPtr cap
          (bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb)
          hpos_cap hvec24 (by rw [← hlen2]; omega) hcap63 hbufNe hbufBd
        sep_rw [hcap_close]
        have hpb_close :
            (SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
              ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗
              ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
              ptsToU8 (msgPtr + 0x20#64) dq 1#8 ∗
              ptsTo (msgPtr + 0x21#64) dq pad) ⊢
            PolynomialDecoderPBOwn block msgPtr dq pb := by
          unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn
          simp only [pbToProtoPolyDecoder, hcomp, ↓reduceIte]
          refine Entails.trans ?_ (sepExists_intro _ pad)
          exact pure_sepConj_intro_left ⟨hmsg40, hpad7⟩ (by sep_perm)
        sep_rw [hpb_close]
        sep_frame

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase
