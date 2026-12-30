/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytes
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5EncMsgBDecomp

/-!
# SPQR v1.6.0 `message::encode` Helpers & `PolynomialDecoder::encode` (`ProtoEncodeMsgBBase`)

Shared stack-frame, capacity-buffer byte-push, and `Vec<Vec<u8>>` slice-extraction helpers
plus the pre-reserved `AbiCallOk` contract for `prost::encoding::message::encode` on
`pqrpb::PolynomialDecoder` (`msgEncPolyDecoderAtom`, dynamic tag) for `LibsignalBinary`,
proved with ProofLib V5 (`MidProg` / `wpProgCall`).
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
  encodeVarintAtom encLenPolyDecoderAtom bytesEncodeRepeatedAtom
  msgEncPolyDecoderAtom msgEncPolyEncoderAtom msgEncPolyDecoderOffs
  ProtoEncodePlacement ProtoVarintCodeCtx ProtoEncodeCodeCtx
  veneer_none_of_all SpqrByteVecCapOwn uninit_split_at ptsTo_append_at
  prostEncodeVarintCapSpec prostBytesEncodeRepeatedCapSpec prostMsgEncodeDynTagCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  bv64_ofNat_add_one encodeVarint_len_pos
  prost_encode_varint_cap_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytes (
  pack_byteVecCapOwn prost_bytes_encode_repeated_cap_atom_ok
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

/-! ## 2. ProofLib V5 Linking & `PolynomialDecoder::encode` -/

open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open AtomSep.ABI.V2 (CallSig)
open GeneratedLean.VDec.SpqrV5EncMsgBDecomp (
  spqrEncMsgB_cc spqrEncMsgB_ccTable spqrEncMsgB_hints spqrEncMsgB_l1
)

private def msgBSelfSym : SymId := 10

private def msgBStackOf : SymId → Nat
  | 0 => 48
  | 1 => 16
  | 2 => 128
  | 10 => 176
  | _ => 0

private def msgBDeadBlocks : List Nat := [11, 12, 13, 14]

private def msgBHints : Arm64AtomHints := { spqrEncMsgB_hints with
  blocks := spqrEncMsgB_hints.blocks.zipIdx.map fun (b, i) =>
    if i ∈ msgBDeadBlocks then { b with dead := true } else b }

private def msgBL1 : V4Fn := { spqrEncMsgB_l1 with
  blocks := spqrEncMsgB_l1.blocks.zipIdx.map fun (b, i) =>
    if i ∈ msgBDeadBlocks then { b with ops := [], term := .unreachable } else b }

private def msgBL2 : V4Fn := L2.raiseFn .erased msgBL1 {}

private theorem msgB_atom_ok :
    checkArm64Atom msgEncPolyDecoderAtom spqrEncMsgB_ccTable msgBHints msgBL1 = true := by
  decide +kernel

private theorem msgB_no_tls : fnUsesTlsBase msgBL1 = false := by
  decide +kernel

private theorem msgB_live_relocs_in_offs :
    msgEncPolyDecoderAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if msgBHints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          msgEncPolyDecoderOffs.contains r.offset
        else true
      else true) = true := by
  decide +kernel

private theorem msgB_live_veneers_loaded {pl : LinkPlacement}
    (hpl : ProtoEncodePlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded msgEncPolyDecoderAtom msgBHints pl := by
  apply atomLiveVeneersLoaded_of_relocs
  intro r hmem hkind hlive
  have hall := List.all_eq_true.mp msgB_live_relocs_in_offs r hmem
  have hkindB : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rcases hlive with ⟨b, hbMem, hbDead, hlo, hhi⟩
  have hliveB : (msgBHints.blocks.any fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    refine List.any_eq_true.mpr ⟨b, hbMem, ?_⟩
    simp [hbDead, hlo, hhi]
  simp only [hkindB, hliveB, ↓reduceIte] at hall
  exact veneer_none_of_all hpl.ven_msg_enc_dec (List.contains_iff_mem.mp hall)

private theorem sep_drop_left {A B : SepProp} : (A ∗ B) ⊢ B := by sep_cancel

private theorem sep_pull_pure_l {φ : Prop} {A B : SepProp} :
    ((⌜φ⌝ ∗ A) ∗ B) ⊢ ⌜φ⌝ ∗ (A ∗ B) := by sep_perm

private theorem sep_pull_pure_r {φ : Prop} {A B : SepProp} :
    (A ∗ (⌜φ⌝ ∗ B)) ⊢ ⌜φ⌝ ∗ (A ∗ B) := by sep_perm

private theorem cap_bounds_dup (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hc0 : cap ≠ 0) :
    SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap bs := by
  unfold SpqrByteVecCapOwn; simp only [hc0, ↓reduceIte]
  exact pure_sepConj_elim_left fun h =>
    pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

private theorem cap_unpack (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hc0 : cap ≠ 0) :
    SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) := by
  unfold SpqrByteVecCapOwn; simp only [hc0, ↓reduceIte]
  exact pure_sepConj_elim_left fun _ => by sep_perm

private theorem store_two_bytes_cap_close (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (curBs : List (BitVec 8)) (b1 b2 : BitVec 8)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hfit : curBs.length + 2 ≤ cap)
    (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (curBs.length + 1 + 1)) ∗
      ptsTo bufPtr .full curBs ∗
      ptsToU8 (bufPtr + BitVec.ofNat 64 curBs.length) .full b1 ∗
      ptsToU8 (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) .full b2 ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1 + 1)) (cap - (curBs.length + 1 + 1))) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap ((curBs ++ [b1]) ++ [b2]) := by
  have hpts1 : ptsTo bufPtr .full curBs ∗
      ptsToU8 (bufPtr + BitVec.ofNat 64 curBs.length) .full b1 =
      ptsTo bufPtr .full (curBs ++ [b1]) := by
    simpa [AtomSep.ptsToU8] using (ptsTo_append_at bufPtr curBs [b1] (by simp; omega))
  have hpts2 : ptsTo bufPtr .full (curBs ++ [b1]) ∗
      ptsToU8 (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) .full b2 =
      ptsTo bufPtr .full ((curBs ++ [b1]) ++ [b2]) := by
    have hl : curBs.length + 1 = (curBs ++ [b1]).length := by simp
    rw [hl]
    simpa [AtomSep.ptsToU8] using (ptsTo_append_at bufPtr (curBs ++ [b1]) [b2] (by simp; omega))
  have hlen : ((curBs ++ [b1]) ++ [b2]).length = curBs.length + 1 + 1 := by simp
  refine Entails.trans ?_
    (pack_byteVecCapOwn vecPtr bufPtr cap ((curBs ++ [b1]) ++ [b2])
      (by omega) hvec24 (by rw [hlen]; omega) h63 hne hbd)
  rw [hlen, ← hpts2, ← hpts1]; sep_perm

private theorem pb_unpack_own (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64)
    (dq : Dfrac) (pb : PolynomialDecoder) :
    PolynomialDecoderPBOwn block msgPtr dq pb ⊢
      ∃ₛ pad : List (BitVec 8),
        ⌜msgPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad.length = 7⌝ ∗
        SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
        ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗
        ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
        ptsToU8 (msgPtr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
        ptsTo (msgPtr + 0x21#64) dq pad := by
  unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn
  dsimp only [pbToProtoPolyDecoder]
  apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; intro h
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left h (by sep_perm)

private theorem pb_pack_own (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64)
    (dq : Dfrac) (pb : PolynomialDecoder) (pad : List (BitVec 8))
    (hmsg40 : msgPtr.toNat + 40 ≤ 2 ^ 64) (hpad7 : pad.length = 7) :
    (SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
      ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗
      ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
      ptsToU8 (msgPtr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
      ptsTo (msgPtr + 0x21#64) dq pad) ⊢
    PolynomialDecoderPBOwn block msgPtr dq pb := by
  unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn
  dsimp only [pbToProtoPolyDecoder]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨hmsg40, hpad7⟩ (by sep_perm)

private def encVarintV4Pre (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [x0, x1] =>
      ⌜x0 = val ∧ x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap bs
  | _ => ⌜False⌝

private def encVarintV4Post (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, _], [_] => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val)
  | _, _ => ⌜False⌝

private def encLenV4Pre (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64)
    (dq : Dfrac) (pb : PolynomialDecoder) : List (BitVec 64) → SepProp
  | [x0] =>
      ⌜x0 = msgPtr ∧ PolynomialDecoder.encodedLen pb < 2 ^ 63⌝ ∗
      PolynomialDecoderPBOwn block msgPtr dq pb
  | _ => ⌜False⌝

private def encLenV4Post (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64)
    (dq : Dfrac) (pb : PolynomialDecoder) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_], [r0] =>
      ⌜r0 = BitVec.ofNat 64 (PolynomialDecoder.encodedLen pb)⌝ ∗
      PolynomialDecoderPBOwn block msgPtr dq pb
  | _, _ => ⌜False⌝

private def repBytesV4Pre (block : BitVec 64 → Nat → SepProp)
    (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (cap : Nat) (bs : List (BitVec 8)) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2, x3] =>
      ⌜x0.truncate 32 = 3#32 ∧ x1 = slicePtr ∧ x2 = BitVec.ofNat 64 vss.length ∧
        x3 = vecPtr ∧ slicePtr.toNat + 24 * vss.length ≤ 2 ^ 64 ∧
        bs.length + (encodeRepeatedBytes 3#32 vss).length ≤ cap⌝ ∗
      SpqrByteVecSliceOwn block slicePtr dq vss ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap bs
  | _ => ⌜False⌝

private def repBytesV4Post (block : BitVec 64 → Nat → SepProp)
    (slicePtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (vss : List (List (BitVec 8))) (cap : Nat) (bs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, _, _, _], [_] =>
      SpqrByteVecSliceOwn block slicePtr dq vss ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeRepeatedBytes 3#32 vss)
  | _, _ => ⌜False⌝

private def msgBExt (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (pb : PolynomialDecoder)
    (cap : Nat) : Arm64EnvCtx where
  symAddr
    | 0 => pl.atomAddr encodeVarintAtom.id
    | 1 => pl.atomAddr encLenPolyDecoderAtom.id
    | 2 => pl.atomAddr bytesEncodeRepeatedAtom.id
    | 3 => pl.atomAddr { unit := "spqr", idx := 63 }
    | 10 => pl.atomAddr msgEncPolyDecoderAtom.id
    | _ => 0#64
  calls sym cc spec :=
    (sym = 0 ∧ cc = 1 ∧ ∃ (val : BitVec 64) (curBs : List (BitVec 8)),
      spec = mkV4GprSpec 1 2 1
        (encVarintV4Pre val vecPtr bufPtr cap curBs)
        (encVarintV4Post val vecPtr bufPtr cap curBs)) ∨
    (sym = 1 ∧ cc = 2 ∧
      spec = mkV4GprSpec 2 1 1
        (encLenV4Pre block msgPtr dq pb)
        (encLenV4Post block msgPtr dq pb)) ∨
    (sym = 2 ∧ cc = 3 ∧ ∃ (slicePtr : BitVec 64) (curBs : List (BitVec 8)),
      spec = mkV4GprSpec 3 4 1
        (repBytesV4Pre block slicePtr vecPtr bufPtr dq pb.pts cap curBs)
        (repBytesV4Post block slicePtr vecPtr bufPtr dq pb.pts cap curBs))
  callsInd _ _ _ := False
  callConvs := spqrEncMsgB_ccTable

private def msgBProg : MidProg :=
  MidProg.add MidProg.empty msgBSelfSym { fn := msgBL2, cc := 0, abPred := fun _ => True }

private theorem msgBExt_sound {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (pb : PolynomialDecoder) (cap : Nat)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyDecoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (PolynomialDecoderPBOwn block msgPtr dq pb)
        (PolynomialDecoder.encodedLen pb) 16))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    Arm64ExtSound onExit ctx (msgBExt pl block msgPtr vecPtr bufPtr dq pb cap)
      msgBStackOf .sysv := by
  intro s cId c sig sp hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, val, curBs, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, slicePtr, curBs, rfl⟩
  · have hc : c = aapcs64CallConv 2 1 0 0 false :=
      Option.some.inj (hCc.symm.trans (show spqrEncMsgB_ccTable.lookup 1 = some _ from by decide +kernel))
    subst hc
    have hs : sig = CallSig.c 2 1 48 .sysv := Option.some.inj (hSig.symm.trans rfl)
    subst hs
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 2) (nRets := 1) (stackNeed := 48)
      (preFn := encVarintV4Pre val vecPtr bufPtr cap curBs)
      (postFn := encVarintV4Post val vecPtr bufPtr cap curBs) (Nat.le_refl 48)
      (fun rb => by simp only [aapcs64GprVals, encVarintV4Pre, prostEncodeVarintCapSpec]; sep_perm)
      (fun rb rb' => by simp only [aapcs64GprVals, encVarintV4Post, prostEncodeVarintCapSpec]; exact Entails.rfl)
      (prost_encode_varint_cap_atom_ok (onExit := onExit) val vecPtr bufPtr cap curBs
        (ctx_code_encode_varint hctx))
  · have hc : c = aapcs64CallConv 1 1 0 0 false :=
      Option.some.inj (hCc.symm.trans (show spqrEncMsgB_ccTable.lookup 2 = some _ from by decide +kernel))
    subst hc
    have hs : sig = CallSig.c 1 1 16 .sysv := Option.some.inj (hSig.symm.trans rfl)
    subst hs
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 1) (nRets := 1) (stackNeed := 16)
      (preFn := encLenV4Pre block msgPtr dq pb)
      (postFn := encLenV4Post block msgPtr dq pb) (Nat.le_refl 16)
      (fun rb => by simp only [aapcs64GprVals, encLenV4Pre, prostEncodedLenSpec]; sep_perm)
      (fun rb rb' => by simp only [aapcs64GprVals, encLenV4Post, prostEncodedLenSpec]; sep_perm)
      henc_len
  · have hc : c = aapcs64CallConv 4 1 0 0 false :=
      Option.some.inj (hCc.symm.trans (show spqrEncMsgB_ccTable.lookup 3 = some _ from by decide +kernel))
    subst hc
    have hs : sig = CallSig.c 4 1 128 .sysv := Option.some.inj (hSig.symm.trans rfl)
    subst hs
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 3) (nArgs := 4) (nRets := 1) (stackNeed := 128)
      (preFn := repBytesV4Pre block slicePtr vecPtr bufPtr dq pb.pts cap curBs)
      (postFn := repBytesV4Post block slicePtr vecPtr bufPtr dq pb.pts cap curBs) (Nat.le_refl 128)
      (fun rb => by
        simp only [aapcs64GprVals, repBytesV4Pre, prostBytesEncodeRepeatedCapSpec]
        apply pure_sepConj_elim_left; intro ⟨h1, h2, h3, h4, h5, h6⟩
        exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, by decide, by decide, h5, h6⟩ (by sep_perm))
      (fun rb rb' => by simp only [aapcs64GprVals, repBytesV4Post, prostBytesEncodeRepeatedCapSpec]; sep_perm)
      (prost_bytes_encode_repeated_cap_atom_ok (onExit := onExit)
        block 3#32 slicePtr vecPtr bufPtr dq pb.pts cap curBs hpl (ctx_varint_of_encode hctx) hmemcpy)

private theorem msgBProg_linked {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (pb : PolynomialDecoder) (cap : Nat)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyDecoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (PolynomialDecoderPBOwn block msgPtr dq pb)
        (PolynomialDecoder.encodedLen pb) 16))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    Arm64ProgLinked onExit ctx msgBProg
      (msgBExt pl block msgPtr vecPtr bufPtr dq pb cap) msgBStackOf .sysv := by
  refine arm64ProgLinked_add
    (arm64ProgLinked_empty
      (msgBExt_sound block msgPtr vecPtr bufPtr dq pb cap hpl hctx henc_len hmemcpy))
    (cc := spqrEncMsgB_cc)
    (show spqrEncMsgB_ccTable.lookup 0 = some spqrEncMsgB_cc from by decide +kernel) ?_
  intro envCtx hSym hInd hCC hEnv
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr msgEncPolyDecoderAtom.id) ctx envCtx spqrEncMsgB_cc
      (msgBHints.frameSize + 128) .sysv (fun _ => True) msgBL1 := by
    have hL1Base := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit msgEncPolyDecoderAtom pl ctx spqrEncMsgB_ccTable spqrEncMsgB_cc
      msgBHints msgBL1 envCtx 128 (fun d => msgBStackOf d.sym)
      (by decide +kernel) (fun _ hl => hl) msgB_no_tls
      (ctx_code_msg_poly_dec hctx)
      (Entails.trans (by sep_cancel : ctx ⊢ emp) (msgB_live_veneers_loaded hpl))
      msgB_atom_ok (by decide +kernel)
      (fun desc calleeCc sig spec hMem hCc hSig hCall => by
        simp only [msgBHints, spqrEncMsgB_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl <;>
          refine ⟨rfl, ?_⟩ <;> (
            have h := hEnv _ _ calleeCc sig spec hCc hSig hCall
            simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
              AtomSep.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl,
              BitVec.add_zero]
            exact h))
      (fun _ h => nomatch h)
    exact arm64NoTpidr_to_with hL1Base.forget
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic) msgBL2 msgBL1 :=
    L2.raiseFn_refines_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic) msgBL1 {}
      (by simp [L2.RodataCtxOk]) (by intro _ _ h; simp [L2.rawTableLookup] at h)
  have hL2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (hAlloc := (L2.raiseFn_meta .erased msgBL1 {}).2.2)
    (by sep_cancel : ctx ⊢ emp) hRef hL1
  have hSnEq : msgBHints.frameSize + 128 = 176 := by decide +kernel
  rw [hSnEq] at hL2
  exact hL2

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
  let ext := msgBExt pl block msgPtr vecPtr bufPtr dq pb cap
  have hLinked : Arm64ProgLinked onExit ctx msgBProg ext msgBStackOf .sysv :=
    msgBProg_linked block msgPtr vecPtr bufPtr dq pb cap hpl hctx henc_len hmemcpy
  refine abiCallOk_of_wpProgCall_gpr (P := msgBProg) (ext := ext) (tp := 0#64)
    (stackOf := msgBStackOf) (sym := msgBSelfSym) (ccId := 0) (nArgs := 3) (nRets := 0)
    hLinked
    (show spqrEncMsgB_ccTable.lookup 0 = some (aapcs64CallConv 3 0 0 0 false) from by decide +kernel)
    (Nat.le_refl 176)
    (preFn := fun xs =>
      match xs with
      | [x0, x1, x2] =>
          ⌜x0.truncate 32 = tag ∧ x1 = msgPtr ∧ x2 = vecPtr ∧
            1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
            bs.length + (encodeMessage PolynomialDecoder.encodeRaw tag pb).length ≤ cap⌝ ∗
          PolynomialDecoderPBOwn block msgPtr dq pb ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (postFn := fun _ _ =>
      PolynomialDecoderPBOwn block msgPtr dq pb ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap
        (bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb))
    (fun rb => by simp only [aapcs64GprVals, prostMsgEncodeDynTagCapSpec]; sep_perm)
    (fun rb rb' => by simp only [prostMsgEncodeDynTagCapSpec]; sep_perm)
    ?_
  intro xs hxsLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hxsLen
  dsimp only
  refine Entails.trans sep_drop_left ?_
  apply pure_sepConj_elim_left; intro ⟨hx0, hx1, hx2, _, _, hfit⟩
  subst x1; subst x2
  have hmsg_len := encodeMessage_len_eq PolynomialDecoder.encodeRaw tag pb
  have hraw_len_eq : (PolynomialDecoder.encodeRaw pb).length = PolynomialDecoder.encodedLen pb := rfl
  rw [hraw_len_eq] at hmsg_len
  have hkpos := encodeKey_pos tag .lengthDelimited
  have hpos_cap : 1 ≤ cap := by omega
  have hc0 : cap ≠ 0 := by omega
  refine Entails.trans (AtomSep.sepConj_mono_right _ (cap_bounds_dup vecPtr bufPtr cap bs hc0)) ?_
  refine Entails.trans sep_pull_pure_r ?_
  apply pure_sepConj_elim_left; intro ⟨hvec24, _, hcap63, hbufNe, hbufBd⟩
  prog_inline; intro ab _
  dsimp only [List.map, msgBL2]
  prog_enter
  prog_steps_block
  -- Call 1: encodeVarint(key, vecPtr)
  have hkey_eq : BitVec.zeroExtend 64 (2#32 ||| x0.truncate 32 <<< 3) =
      ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 := by
    rw [hx0, BitVec.or_comm]; rfl
  let keyVal : BitVec 64 := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64
  have hfit_k : bs.length + (encodeVarint keyVal).length ≤ cap := by
    change bs.length + (encodeKey tag .lengthDelimited).length ≤ cap; omega
  refine wpProgOps_call_ext_gpr1
    (xs := [keyVal, vecPtr]) (F := PolynomialDecoderPBOwn block msgPtr dq pb)
    rfl (Or.inl ⟨rfl, rfl, keyVal, bs, rfl⟩) (by simp [envGetList, keyVal, hkey_eq]) rfl
    (by
      dsimp only [encVarintV4Pre]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hfit_k⟩ Entails.rfl)))
    (fun _ => ?_)
  dsimp only [encVarintV4Post]
  prog_steps_block
  -- Call 2: PolynomialDecoder::encoded_len(msgPtr)
  let bsH1 := bs ++ encodeKey tag .lengthDelimited
  change (SpqrByteVecCapOwn vecPtr bufPtr cap bsH1 ∗ _) ⊢ _
  refine wpProgOps_call_ext_gpr1
    (xs := [msgPtr]) (F := SpqrByteVecCapOwn vecPtr bufPtr cap bsH1)
    rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simp [envGetList]) rfl
    (by
      dsimp only [encLenV4Pre]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by omega⟩ Entails.rfl)))
    (fun rLen => ?_)
  dsimp only [encLenV4Post]
  refine Entails.trans sep_pull_pure_l ?_
  apply pure_sepConj_elim_left; intro hrLen; subst hrLen
  prog_steps_block
  -- Call 3: encodeVarint(encodedLen, vecPtr)
  let encLenBv : BitVec 64 := BitVec.ofNat 64 (PolynomialDecoder.encodedLen pb)
  have hfit_l : bsH1.length + (encodeVarint encLenBv).length ≤ cap := by
    simp only [bsH1, encLenBv, List.length_append]; omega
  refine wpProgOps_call_ext_gpr1
    (xs := [encLenBv, vecPtr]) (F := PolynomialDecoderPBOwn block msgPtr dq pb)
    rfl (Or.inl ⟨rfl, rfl, encLenBv, bsH1, rfl⟩) (by simp [envGetList, encLenBv]) rfl
    (by
      dsimp only [encVarintV4Pre]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hfit_l⟩ Entails.rfl)))
    (fun _ => ?_)
  dsimp only [encVarintV4Post]
  generalize hbs0_def : bsH1 ++ encodeVarint encLenBv = bs0
  have hraw_def : PolynomialDecoder.encodeRaw pb =
      encodeUint32Field 1#32 pb.ptsNeeded ++ encodeUint32Field 2#32 pb.polys ++
        encodeRepeatedBytes 3#32 pb.pts ++ encodeBoolField 4#32 pb.isComplete := rfl
  let bs1 := bs0 ++ encodeUint32Field 1#32 pb.ptsNeeded
  let bs2 := bs1 ++ encodeUint32Field 2#32 pb.polys
  let bs3 := bs2 ++ encodeRepeatedBytes 3#32 pb.pts
  let bs4 := bs3 ++ encodeBoolField 4#32 pb.isComplete
  have hbs4_eq : bs4 = bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb := by
    simp [bs4, bs3, bs2, bs1, ← hbs0_def, bsH1, encLenBv, encodeMessage, hraw_def,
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
  refine Entails.trans (AtomSep.sepConj_mono_right _ (pb_unpack_own block msgPtr dq pb)) ?_
  rw [AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro pad
  refine Entails.trans sep_pull_pure_r ?_
  apply pure_sepConj_elim_left; intro ⟨hmsg40, hpad7⟩
  let finalPost : List Val → SepProp := fun rets =>
    matchGprList 0 rets fun _ =>
      PolynomialDecoderPBOwn block msgPtr dq pb ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap
          (bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb)
  let pbFields : SepProp :=
    SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
      ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗
      ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
      ptsToU8 (msgPtr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
      ptsTo (msgPtr + 0x21#64) dq pad
  -- Merge point at Block 3 (after ptsNeeded field)
  suffices h_at_b3 : (pbFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs1) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased msgBProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } (L2.raiseFn .erased msgBL1 {}) ab
        finalPost finalPost (fun o _ => onExit o) 3 [.int .w64 vecPtr, .int .w64 msgPtr] by
    prog_steps_block
    by_cases hz : pb.ptsNeeded = 0#32
    · have hbeqT : (pb.ptsNeeded == 0#32) = true := beq_iff_eq.mpr hz
      simp only [hbeqT, ↓reduceIte]
      have he1 : bs0 = bs1 := by simp [bs1, hz, encodeUint32Field_zero]
      rw [he1]; exact Entails.trans (by dsimp only [pbFields]; sep_perm) h_at_b3
    · have hbeqF : (pb.ptsNeeded == 0#32) = false := beq_false_of_ne hz
      simp only [hbeqF, Bool.false_eq_true, ↓reduceIte]
      have he1 : encodeUint32Field 1#32 pb.ptsNeeded =
          [8#8] ++ encodeVarint (pb.ptsNeeded.zeroExtend 64) := by
        rw [encodeUint32Field_nonzero hz]; rfl
      have hv_pos := encodeVarint_len_pos (pb.ptsNeeded.zeroExtend 64)
      have hbs0_lt : bs0.length < cap := by rw [he1] at hbs0_u1_le; simp at hbs0_u1_le; omega
      generalize hb0_gen : bs0 = b0Atom
      rw [hb0_gen] at hbs0_lt hbs0_u1_le
      refine Entails.trans (sepConj_mono_left _ (cap_unpack vecPtr bufPtr cap b0Atom hc0)) ?_
      prog_enter; prog_steps_block
      have hneCap1 : (BitVec.ofNat 64 cap == BitVec.ofNat 64 b0Atom.length) = false :=
        beq_false_of_ne (bv64_cap_ne_len hbs0_lt (by omega))
      simp only [hneCap1, Bool.false_eq_true, ↓reduceIte]
      rw [uninit_split_at bufPtr b0Atom.length 1 cap (by omega) hbufBd]
      prog_enter; prog_steps_block
      rw [bv64_ofNat_add_one (by omega : b0Atom.length + 1 < 2 ^ 64)]
      have hclose1 := store_byte_cap_close vecPtr bufPtr cap b0Atom 8#8
        hvec24 (by omega) hcap63 hbufNe hbufBd
      have hfit_u1 : (b0Atom ++ [8#8]).length + (encodeVarint (pb.ptsNeeded.zeroExtend 64)).length ≤ cap := by
        rw [he1] at hbs0_u1_le; simp at hbs0_u1_le ⊢; omega
      refine wpProgOps_call_ext_gpr1
        (xs := [pb.ptsNeeded.zeroExtend 64, vecPtr]) (F := pbFields)
        rfl (Or.inl ⟨rfl, rfl, pb.ptsNeeded.zeroExtend 64, b0Atom ++ [8#8], rfl⟩)
        (by simp [envGetList]) rfl
        (by
          dsimp only [encVarintV4Pre, pbFields]
          exact Entails.trans (by sep_perm)
            (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hfit_u1⟩ hclose1)))
        (fun _ => ?_)
      dsimp only [encVarintV4Post, wpOps, wpTerm, envGetList, envGet]
      have hbs1_eq : (b0Atom ++ [8#8]) ++ encodeVarint (pb.ptsNeeded.zeroExtend 64) = bs1 := by
        simp [bs1, ← hb0_gen, he1, List.append_assoc]
      rw [hbs1_eq]; exact Entails.trans (by sep_perm) h_at_b3
  -- Merge point at Block 6 (after polys field)
  suffices h_at_b6 : (pbFields ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased msgBProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } (L2.raiseFn .erased msgBL1 {}) ab
        finalPost finalPost (fun o _ => onExit o) 6 [.int .w64 vecPtr, .int .w64 msgPtr] by
    dsimp only [pbFields]
    prog_enter; prog_steps_block
    by_cases hz : pb.polys = 0#32
    · have hbeqT : (pb.polys == 0#32) = true := beq_iff_eq.mpr hz
      simp only [hbeqT, ↓reduceIte]
      have he2 : bs1 = bs2 := by simp [bs2, hz, encodeUint32Field_zero]
      rw [he2]; exact Entails.trans (by dsimp only [pbFields]; sep_perm) h_at_b6
    · have hbeqF : (pb.polys == 0#32) = false := beq_false_of_ne hz
      simp only [hbeqF, Bool.false_eq_true, ↓reduceIte]
      have he2 : encodeUint32Field 2#32 pb.polys =
          [16#8] ++ encodeVarint (pb.polys.zeroExtend 64) := by
        rw [encodeUint32Field_nonzero hz]; rfl
      have hv_pos := encodeVarint_len_pos (pb.polys.zeroExtend 64)
      have hbs1_lt : bs1.length < cap := by rw [he2] at hbs1_le; simp at hbs1_le; omega
      generalize hb1_gen : bs1 = b1Atom
      rw [hb1_gen] at hbs1_lt hbs1_le
      refine Entails.trans (AtomSep.sepConj_mono_right _ (cap_unpack vecPtr bufPtr cap b1Atom hc0)) ?_
      prog_enter; prog_steps_block
      have hneCap2 : (BitVec.ofNat 64 cap == BitVec.ofNat 64 b1Atom.length) = false :=
        beq_false_of_ne (bv64_cap_ne_len hbs1_lt (by omega))
      simp only [hneCap2, Bool.false_eq_true, ↓reduceIte]
      rw [uninit_split_at bufPtr b1Atom.length 1 cap (by omega) hbufBd]
      prog_enter; prog_steps_block
      rw [bv64_ofNat_add_one (by omega : b1Atom.length + 1 < 2 ^ 64)]
      have hclose2 := store_byte_cap_close vecPtr bufPtr cap b1Atom 16#8
        hvec24 (by omega) hcap63 hbufNe hbufBd
      have hfit_u2 : (b1Atom ++ [16#8]).length + (encodeVarint (pb.polys.zeroExtend 64)).length ≤ cap := by
        rw [he2] at hbs1_le; simp at hbs1_le ⊢; omega
      refine wpProgOps_call_ext_gpr1
        (xs := [pb.polys.zeroExtend 64, vecPtr]) (F := pbFields)
        rfl (Or.inl ⟨rfl, rfl, pb.polys.zeroExtend 64, b1Atom ++ [16#8], rfl⟩)
        (by simp [envGetList]) rfl
        (by
          dsimp only [encVarintV4Pre, pbFields]
          exact Entails.trans (by sep_perm)
            (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hfit_u2⟩ hclose2)))
        (fun _ => ?_)
      dsimp only [encVarintV4Post, wpOps, wpTerm, envGetList, envGet]
      have hbs2_eq : (b1Atom ++ [16#8]) ++ encodeVarint (pb.polys.zeroExtend 64) = bs2 := by
        simp [bs2, ← hb1_gen, he2, List.append_assoc]
      rw [hbs2_eq]; exact Entails.trans (by sep_perm) h_at_b6
  -- Block 6: encode repeated bytes field 3 (`pb.pts`), then bool field 4 (`pb.isComplete`)
  dsimp only [pbFields]
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (nestedByteVec_unpack block msgPtr dq pb.pts))) ?_
  simp only [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro ptsCap
  apply sepExists_elim; intro ptsBufPtr
  refine Entails.trans (Entails.trans (sepConj_mono_left _ sep_pull_pure_l) sep_pull_pure_l) ?_
  apply pure_sepConj_elim_left
  intro ⟨hpts24, hpts_le, hpts63, hptsNe, hptsAl, hptsBd, hptsSlBd⟩
  dsimp only [NestedVecRest]
  prog_enter; prog_steps_block
  -- Call 5: bytes::encode_repeated(3, ptsBufPtr, pts.length, vecPtr)
  refine wpProgOps_call_ext_gpr1
    (xs := [3#64, ptsBufPtr, BitVec.ofNat 64 pb.pts.length, vecPtr])
    (F := NestedVecRest block msgPtr ptsBufPtr dq ptsCap pb.pts.length ∗
      ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗
      ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
      ptsToU8 (msgPtr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
      ptsTo (msgPtr + 0x21#64) dq pad)
    rfl (Or.inr (Or.inr ⟨rfl, rfl, ptsBufPtr, bs2, rfl⟩)) (by simp [envGetList]) rfl
    (by
      dsimp only [repBytesV4Pre, NestedVecRest]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, hptsSlBd, hbs2_le⟩ Entails.rfl)))
    (fun _ => ?_)
  dsimp only [repBytesV4Post]
  have hptsPack := nestedByteVec_pack block msgPtr ptsBufPtr dq ptsCap pb.pts
    hpts24 hpts_le hpts63 hptsNe hptsAl hptsBd
  refine Entails.trans (Entails.trans (by sep_perm) (sepConj_mono_left _ hptsPack)) ?_
  prog_steps_block
  cases hcomp : pb.isComplete
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcondF : (BitVec.zeroExtend 32 0#8 != 1#32) = true := by decide
    simp only [hcondF, ↓reduceIte]
    prog_enter; prog_steps_block
    dsimp only [finalPost, matchGprList]
    have hpbClose := pb_pack_own block msgPtr dq pb pad hmsg40 hpad7
    rw [hcomp] at hpbClose; simp only [Bool.false_eq_true, ↓reduceIte] at hpbClose
    have hb_eq : bs2 ++ encodeRepeatedBytes 3#32 pb.pts =
        bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb := by
      have : bs3 = bs4 := by simp [bs4, hcomp, encodeBoolField]
      simpa [bs3] using this.trans hbs4_eq
    rw [hb_eq]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpbClose)
  · simp only [↓reduceIte]
    have hcondT : (BitVec.zeroExtend 32 1#8 != 1#32) = false := by decide
    simp only [hcondT, Bool.false_eq_true, ↓reduceIte]
    have hbs3_fit2 : bs3.length + 2 ≤ cap := by
      have hbf : encodeBoolField 4#32 true = [32#8, 1#8] := by decide
      rw [hcomp, hbf] at hbs3_le; exact hbs3_le
    generalize hb3_gen : bs2 ++ encodeRepeatedBytes 3#32 pb.pts = b3Atom
    have hb3_eq_bs3 : b3Atom = bs3 := hb3_gen.symm
    rw [← hb3_eq_bs3] at hbs3_fit2
    refine Entails.trans (by sep_perm : (_ ∗ SpqrByteVecCapOwn vecPtr bufPtr cap b3Atom ∗ _) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap b3Atom ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (cap_unpack vecPtr bufPtr cap b3Atom hc0)) ?_
    prog_enter; prog_steps_block
    have hneCap3 : (BitVec.ofNat 64 cap == BitVec.ofNat 64 b3Atom.length) = false :=
      beq_false_of_ne (bv64_cap_ne_len (by omega : b3Atom.length < cap) (by omega))
    simp only [hneCap3, Bool.false_eq_true, ↓reduceIte]
    rw [uninit_split_at bufPtr b3Atom.length 1 cap (by omega) hbufBd]
    prog_enter; prog_steps_block
    rw [bv64_ofNat_add_one (by omega : b3Atom.length + 1 < 2 ^ 64)]
    have hneCap4 : (BitVec.ofNat 64 cap == BitVec.ofNat 64 (b3Atom.length + 1)) = false :=
      beq_false_of_ne (bv64_cap_ne_len (by omega : b3Atom.length + 1 < cap) (by omega))
    simp only [hneCap4, Bool.false_eq_true, ↓reduceIte]
    rw [uninit_split_at bufPtr (b3Atom.length + 1) 1 cap (by omega) hbufBd]
    prog_enter; prog_steps_block
    rw [bv64_ofNat_add_one (by omega : (b3Atom.length + 1) + 1 < 2 ^ 64)]
    prog_enter; prog_steps_block
    dsimp only [finalPost, matchGprList]
    have hb_final : (b3Atom ++ [32#8]) ++ [1#8] =
        bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb := by
      have hbf : encodeBoolField 4#32 true = [32#8, 1#8] := by decide
      rw [hb3_eq_bs3, List.append_assoc]
      simpa [bs4, hcomp, hbf] using hbs4_eq
    have hcapClose := store_two_bytes_cap_close vecPtr bufPtr cap b3Atom 32#8 1#8
      hvec24 hbs3_fit2 hcap63 hbufNe hbufBd
    rw [hb_final] at hcapClose
    have hpbClose := pb_pack_own block msgPtr dq pb pad hmsg40 hpad7
    rw [hcomp] at hpbClose; simp only [↓reduceIte] at hpbClose
    exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono hpbClose hcapClose)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase
