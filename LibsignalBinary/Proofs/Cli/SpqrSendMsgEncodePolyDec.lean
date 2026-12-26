/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5MsgEncPolyDecDecomp
import GeneratedLean.VDec.CliV5MsgEncPolyEncDecomp
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase

/-!
# SPQR `PolynomialDecoder::encode` & `PolynomialEncoder::encode` (`Cli.SpqrSendMsgEncodePolyDec`)

Provides shared `Vec<Vec<u8>>` slice-extraction, `store_byte_cap_close`, and 48-byte stack-frame
helpers alongside `0-sorry` pre-reserved `AbiCallOk` contracts for `msgEncPolyDecoderAtom` (`92i`)
and `msgEncPolyEncoderAtom` (`55i`) via ProofLib V5 (`MidProg`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk MachineRegs SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit StackBelow Reaches
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val SymId V4CallSpec CallConvId)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg MidBlockCtx)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr aapcs64GprVals)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder ProtoPolynomialDecoder
  pbToProtoPolyDecoder protoPolyDecoderToPb PolynomialEncoder ProtoPolynomialEncoder
  pbToProtoPolyEncoder protoPolyEncoderToPb)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType encodeVarint encodeKey encodeUint32Field
  encodeBoolField encodeRepeatedBytes encodeMessage)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8SliceOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx
  ratchetEncodeVarintAtom ratchetBytesEncodeRepeatedAtom
  encLenPolyDecoderAtom msgEncPolyDecoderAtom encLenPolyEncoderAtom msgEncPolyEncoderAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  ProtoPolyDecoderOwn ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolynomialDecoderPBOwn PolynomialEncoderPBOwn
  SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec bv64_ofNat_add_one
  bv64_cap_ne_len encodeVarint_len_pos uninit_split_at ratchet_encode_varint_cap_code_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (prostBytesEncodeRepeatedCapSpec
  ratchet_bytes_encode_repeated_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (prostEncodedLenSpec
  prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec ctx_encode_varint
  VecCapFacts spqrByteVecCapOwn_close_byte)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (encodeUint32Field_zero encodeUint32Field_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (encodeKey_pos encodeMessage_len_eq)
open GeneratedLean.VDec.CliV5MsgEncPolyDecDecomp (
  cliMsgEncPolyDec_ccTable cliMsgEncPolyDec_hints
  cliMsgEncPolyDec_l2 cliMsgEncPolyDec_lowerSoundWith
)
open GeneratedLean.VDec.CliV5MsgEncPolyEncDecomp (
  cliMsgEncPolyEnc_ccTable cliMsgEncPolyEnc_hints
  cliMsgEncPolyEnc_l2 cliMsgEncPolyEnc_lowerSoundWith
)

/-! ## 1. Shared Code-Context, `Vec<Vec<u8>>`, & 48-Byte Stack Helpers -/

theorem reaches_cap_bounds {onExit : ProcessOutcome → Prop} {pc vecPtr bufPtr : BitVec 64}
    {cap : Nat} {bs : List (BitVec 8)} {P F : SepProp} {post : BitVec 64 → SepProp}
    (hpos : 1 ≤ cap) (hextract : P ⊢ SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ F)
    (hk : vecPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc (SpqrByteVecCapOwn vecPtr bufPtr cap bs ∗ F) post) :
    Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase.reaches_cap_bounds hpos hextract hk

theorem store_byte_cap_close (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (hfit : curBs.length + 1 ≤ cap)
    (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (curBs.length + 1)) ∗
      ptsTo bufPtr .full curBs ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 curBs.length) .full b ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b]) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase.store_byte_cap_close
    vecPtr bufPtr cap curBs b hvec24 hfit h63 hne hbd

theorem ctx_code_msg_poly_dec {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncPolyDecoderAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem ctx_code_msg_poly_enc {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) : ctx ⊢ CodeAtomLoaded msgEncPolyEncoderAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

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
  apply sepExists_elim; intro vCap; apply sepExists_elim; intro vBufPtr
  apply pure_sepConj_elim_left; intro ⟨hhdr, hle, h63, hne, hal, hbd⟩
  refine Entails.trans ?_ (sepExists_intro _ vCap)
  refine Entails.trans ?_ (sepExists_intro _ vBufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, hle, h63, hne, hal, hbd, by omega⟩ ?_
  by_cases hc : vCap = 0
  · have hvnil : vecs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc hvnil; simp only [↓reduceIte, SpqrByteVecSliceOwn, RustVecU8SliceOwn]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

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
    subst hc hvnil; simp only [↓reduceIte, SpqrByteVecSliceOwn, RustVecU8SliceOwn]; sep_perm
  · simp only [hc, ↓reduceIte]; sep_perm

theorem nestedByteVec_pack_flat (block : BitVec 64 → Nat → SepProp)
    (hdrPtr vBufPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (vecs : List (List (BitVec 8)))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : vecs.length ≤ vCap) (h63 : vCap * 24 < 2 ^ 63)
    (hne : vBufPtr ≠ 0#64) (hal : vBufPtr.toNat % 8 = 0)
    (hbd : vBufPtr.toNat + vCap * 24 ≤ 2 ^ 64) :
    (SpqrByteVecSliceOwn block vBufPtr dq vecs ∗
      ptsToU64 hdrPtr dq (BitVec.ofNat 64 vCap) ∗
      ptsToU64 (hdrPtr + 8#64) dq vBufPtr ∗
      ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 vecs.length) ∗
      (if vCap = 0 then emp
       else if dq = .full then
         ptsToUninit (vBufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((vCap - vecs.length) * 24) ∗
         block vBufPtr (vCap * 24)
       else emp)) ⊢
    SpqrNestedByteVecOwn block hdrPtr dq vecs :=
  Entails.trans (by unfold NestedVecRest; sep_perm)
    (nestedByteVec_pack block hdrPtr vBufPtr dq vCap vecs hhdr hle h63 hne hal hbd)

@[expose] def MsgBStackFrame (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 48#64) subStack ∗
  ptsTo (rb.sp - 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU64 (rb.sp - 48#64 + 16#64) .full rb.x21 ∗
  ptsToUninit (rb.sp - 48#64 + 24#64) 8 ∗
  ptsTo (rb.sp - 48#64 + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

/-! ## 2. Shared ProofLib V5 Specs & Helpers -/

private theorem close_byte_v5 {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + 1 ≤ cap) :
    (ptsTo vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (vecPtr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 curBs.length + 1#64)) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full [b] ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b]) :=
  spqrByteVecCapOwn_close_byte curBs b hvf hle

private def encodeVarintV4Spec (ccId : CallConvId) (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (val : BitVec 64) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 2 1
    (fun
      | [x0, x1] =>
        ⌜x0 = val ∧ x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val))

private def encLenV4Spec (ccId : CallConvId) (selfPtr : BitVec 64) (ownPred : SepProp)
    (encLen : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 1 1
    (fun
      | [x0] => ⌜x0 = selfPtr ∧ encLen < 2 ^ 63⌝ ∗ ownPred
      | _ => ⌜False⌝)
    (fun _ => fun
      | [r0] => ⌜r0 = BitVec.ofNat 64 encLen⌝ ∗ ownPred
      | _ => ⌜False⌝)

private def encRepV4Spec (block : BitVec 64 → Nat → SepProp) (vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (cap : Nat) (tag : BitVec 32) (slicePtr : BitVec 64)
    (vss : List (List (BitVec 8))) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 4 1
    (fun
      | [x0, x1, x2, x3] =>
        ⌜x0.truncate 32 = tag ∧ x1 = slicePtr ∧ x2 = BitVec.ofNat 64 vss.length ∧
          x3 = vecPtr ∧ 1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
          slicePtr.toNat + 24 * vss.length ≤ 2 ^ 64 ∧
          bs.length + (encodeRepeatedBytes tag vss).length ≤ cap⌝ ∗
        SpqrByteVecSliceOwn block slicePtr dq vss ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ =>
      SpqrByteVecSliceOwn block slicePtr dq vss ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeRepeatedBytes tag vss))

private def polyStackOf : SymId → Nat | 4 => 176 | _ => 128

private theorem close_poly_dec_pb (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64)
    (dq : Dfrac) (pb : PolynomialDecoder) (pad : List (BitVec 8))
    (hmsg40 : msgPtr.toNat + 40 ≤ 2 ^ 64) (hpad7 : pad.length = 7) :
    (SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
      ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗
      ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
      ptsToU8 (msgPtr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
      ptsTo (msgPtr + 0x21#64) dq pad) ⊢
    PolynomialDecoderPBOwn block msgPtr dq pb := by
  unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn; dsimp only [pbToProtoPolyDecoder]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨hmsg40, hpad7⟩ (by sep_perm)

private theorem close_poly_enc_pb (block : BitVec 64 → Nat → SepProp) (msgPtr : BitVec 64)
    (dq : Dfrac) (pb : PolynomialEncoder) (pad : List (BitVec 8))
    (hmsg56 : msgPtr.toNat + 56 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    (SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
      SpqrNestedByteVecOwn block (msgPtr + 0x18#64) dq pb.polys ∗
      ptsToU32 (msgPtr + 0x30#64) dq pb.idx ∗
      ptsTo (msgPtr + 0x34#64) dq pad) ⊢
    PolynomialEncoderPBOwn block msgPtr dq pb := by
  unfold PolynomialEncoderPBOwn ProtoPolyEncoderOwn; dsimp only [pbToProtoPolyEncoder]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨hmsg56, hpad4⟩ (by sep_perm)

/-! ## 3. `PolynomialDecoder::encode` (`msg_enc_poly_decoder_cap_atom_ok`) -/

private def polyDecExt (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (pb : PolynomialDecoder) (cap : Nat) :
    Arm64EnvCtx where
  symAddr
    | 0 => pl.atomAddr ratchetEncodeVarintAtom.id
    | 1 => pl.atomAddr encLenPolyDecoderAtom.id
    | 2 => pl.atomAddr ratchetBytesEncodeRepeatedAtom.id
    | 3 => pl.atomAddr { unit := "libsignal_cli_ratchet", idx := 38 }
    | 4 => pl.atomAddr msgEncPolyDecoderAtom.id
    | _ => 0#64
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ ∃ val curBs, spec = encodeVarintV4Spec 1 vecPtr bufPtr cap val curBs) ∨
    (sym = 1 ∧ cc = 2 ∧
      spec = encLenV4Spec 2 msgPtr (PolynomialDecoderPBOwn block msgPtr dq pb)
        (PolynomialDecoder.encodedLen pb)) ∨
    (sym = 2 ∧ cc = 3 ∧ ∃ tag slicePtr vss curBs,
      spec = encRepV4Spec block vecPtr bufPtr dq cap tag slicePtr vss curBs)
  callsInd := fun _ _ _ => False
  callConvs := cliMsgEncPolyDec_ccTable

private def polyDecProg : MidProg :=
  MidProg.add MidProg.empty 4
    { fn := cliMsgEncPolyDec_l2, cc := 0
      abPred := FrameChunksAbLayout cliMsgEncPolyDec_hints.frameSize
        cliMsgEncPolyDec_hints.chunks }

private theorem polyDecExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (pb : PolynomialDecoder) (cap : Nat)
    {encLenStack : Nat} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyDecoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (PolynomialDecoderPBOwn block msgPtr dq pb)
        (PolynomialDecoder.encodedLen pb) encLenStack))
    (hsn : encLenStack ≤ 128) :
    Arm64ExtSound onExit ctx (polyDecExt pl block msgPtr vecPtr bufPtr dq pb cap) polyStackOf .sysv := by
  intro _ _ _ _ _ hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, val, curBs, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, tag, slicePtr, vss, curBs, rfl⟩
  · cases Option.some.inj hCc; cases Option.some.inj hSig
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 2) (nRets := 1) (stackNeed := 128)
      (by simp [prostEncodeVarintCapSpec])
      (fun _ => by dsimp only [aapcs64GprVals, prostEncodeVarintCapSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [aapcs64GprVals, prostEncodeVarintCapSpec]; exact Entails.rfl)
      (ratchet_encode_varint_cap_code_ok (onExit := onExit) val vecPtr bufPtr cap curBs
        (ctx_encode_varint hctx))
  · cases Option.some.inj hCc; cases Option.some.inj hSig
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 1) (nRets := 1) (stackNeed := 128)
      (by simp [prostEncodedLenSpec]; exact hsn)
      (fun _ => by dsimp only [aapcs64GprVals, prostEncodedLenSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [aapcs64GprVals, prostEncodedLenSpec]; exact Entails.rfl)
      henc_len
  · cases Option.some.inj hCc; cases Option.some.inj hSig
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 3) (nArgs := 4) (nRets := 1) (stackNeed := 128)
      (by simp [prostBytesEncodeRepeatedCapSpec])
      (fun _ => by dsimp only [aapcs64GprVals, prostBytesEncodeRepeatedCapSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [aapcs64GprVals, prostBytesEncodeRepeatedCapSpec]; exact Entails.rfl)
      (ratchet_bytes_encode_repeated_cap_atom_ok (onExit := onExit) block tag slicePtr vecPtr bufPtr
        dq vss cap curBs hpl hctx)

private theorem polyDecLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (pb : PolynomialDecoder) (cap : Nat)
    {encLenStack : Nat} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyDecoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (PolynomialDecoderPBOwn block msgPtr dq pb)
        (PolynomialDecoder.encodedLen pb) encLenStack))
    (hsn : encLenStack ≤ 128) :
    Arm64ProgLinked onExit ctx polyDecProg
      (polyDecExt pl block msgPtr vecPtr bufPtr dq pb cap) polyStackOf .sysv := by
  have hcode := ctx_code_msg_poly_dec hctx
  have hven : ctx ⊢ AtomVeneersLoaded msgEncPolyDecoderAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers msgEncPolyDecoderAtom.id))
  refine arm64ProgLinked_add
    (arm64ProgLinked_empty (polyDecExtSound block msgPtr vecPtr bufPtr dq pb cap hpl hctx henc_len hsn))
    (by rfl) fun envCtx _ _ _ hFn => ?_
  refine cliMsgEncPolyDec_lowerSoundWith onExit pl ctx envCtx 128 (fun _ => 128) hcode hven
    (fun _ _ => Nat.le_refl _) ?_
  intro desc calleeCc sig spec hMem hCc hSig hCall
  simp only [cliMsgEncPolyDec_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, by
      dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] at *
      simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      first | exact hFn 0 1 calleeCc sig spec hCc hSig hCall
            | exact hFn 1 2 calleeCc sig spec hCc hSig hCall
            | exact hFn 2 3 calleeCc sig spec hCc hSig hCall
            | exact hFn 3 4 calleeCc sig spec hCc hSig hCall⟩

/-- Pre-reserved `prost::encoding::message::encode<PolynomialDecoder, Vec<u8>>` (`msgEncPolyDecoderAtom`, `92i`). -/
theorem msg_enc_poly_decoder_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (pb : PolynomialDecoder) (cap : Nat) (bs : List (BitVec 8)) {encLenStack : Nat}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyDecoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (PolynomialDecoderPBOwn block msgPtr dq pb)
        (PolynomialDecoder.encodedLen pb) encLenStack))
    (hsn : encLenStack ≤ 128 := by decide) :
    AbiCallOk onExit (pl.atomAddr msgEncPolyDecoderAtom.id) ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
        (PolynomialDecoderPBOwn block msgPtr dq pb)
        (encodeMessage PolynomialDecoder.encodeRaw tag pb) cap bs 176) := by
  let ext := polyDecExt pl block msgPtr vecPtr bufPtr dq pb cap
  refine abiCallOk_of_wpProgCall_gpr (P := polyDecProg) (ext := ext) (tp := 0#64)
    (stackOf := polyStackOf) (sym := 4) (ccId := 0) (nArgs := 3) (nRets := 1)
    (polyDecLinked block msgPtr vecPtr bufPtr dq pb cap hpl hctx henc_len hsn) (by rfl)
    (by simp [polyStackOf, prostMsgEncodeDynTagCapSpec])
    (fun
      | [x0, x1, x2] =>
        ⌜x0.truncate 32 = tag ∧ x1 = msgPtr ∧ x2 = vecPtr ∧
          1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29 ∧
          bs.length + (encodeMessage PolynomialDecoder.encodeRaw tag pb).length ≤ cap⌝ ∗
        PolynomialDecoderPBOwn block msgPtr dq pb ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ =>
      PolynomialDecoderPBOwn block msgPtr dq pb ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb))
    (fun _ => by dsimp only [aapcs64GprVals, prostMsgEncodeDynTagCapSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [aapcs64GprVals, prostMsgEncodeDynTagCapSpec]; exact Entails.rfl)
    ?_
  intro xs hlen
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hlen
  ipm enter as [_, hpre]; ipm exit
  prog_inline; intro ab _
  ipm enter as [_, pure hp, hpb, hcapOwn]
  rcases hp with ⟨hx0, hx1, hx2, _, _, hfit⟩; subst a1 a2
  dsimp only [ProofLib.V4.wpFnTerm, List.map]
  rw [show cliMsgEncPolyDec_l2.entry = 0 from rfl]
  have hmsg_len := encodeMessage_len_eq PolynomialDecoder.encodeRaw tag pb
  have hraw_len_eq : (PolynomialDecoder.encodeRaw pb).length = PolynomialDecoder.encodedLen pb := rfl
  rw [hraw_len_eq] at hmsg_len
  have hkpos := encodeKey_pos tag .lengthDelimited
  have hpos_cap : 1 ≤ cap := by omega
  have hc0 : cap ≠ 0 := by omega
  ipm have [pure hvf, hcapOwn'] consuming [hcapOwn] by
    (show SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
        ⌜VecCapFacts vecPtr bufPtr cap⌝ ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs by
      unfold SpqrByteVecCapOwn; ipm enter as [pure hv, hrest]
      ipm goal split; · exact ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩
      ipm goal split; · exact hv
      ipm goal exact hrest)
  rcases hvf with ⟨hvec24, hcap63, hbufNe, hbufBd⟩
  let keyVal := ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64
  have hkey_enc : encodeVarint keyVal = encodeKey tag .lengthDelimited := rfl
  ipm exit
  prog_steps_block
  have hkey_eq : BitVec.zeroExtend 64 (2#32 ||| BitVec.truncate 32 a0 <<< (3 % 32)) = keyVal := by
    rw [hx0]; exact congrArg (BitVec.zeroExtend 64) (BitVec.or_comm _ _)
  rw [hkey_eq]
  prog_ext_call! (Or.inl ⟨rfl, rfl, keyVal, bs, rfl⟩ : ext.calls 0 1 _) => _rk
  · exact ⟨rfl, rfl, by rw [hkey_enc]; omega⟩
  let bsH1 := bs ++ encodeKey tag .lengthDelimited
  change (SpqrByteVecCapOwn vecPtr bufPtr cap bsH1 ∗ _) ⊢ _
  prog_steps_block
  prog_ext_call! (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩) : ext.calls 1 2 _) => rLen
  · exact ⟨rfl, by omega⟩
  ipm enter as [[pure hrLen, hpb'], hvecH1]
  subst hrLen; ipm exit
  prog_steps_block
  prog_ext_call! (Or.inl ⟨rfl, rfl, BitVec.ofNat 64 (PolynomialDecoder.encodedLen pb), bsH1, rfl⟩ : ext.calls 0 1 _) => _rl
  · exact ⟨rfl, rfl, by simp [bsH1, List.length_append]; omega⟩
  let bs0 := bsH1 ++ encodeVarint (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pb))
  change (SpqrByteVecCapOwn vecPtr bufPtr cap bs0 ∗ _) ⊢ _
  have hraw_def : PolynomialDecoder.encodeRaw pb =
      encodeUint32Field 1#32 pb.ptsNeeded ++ encodeUint32Field 2#32 pb.polys ++
        encodeRepeatedBytes 3#32 pb.pts ++ encodeBoolField 4#32 pb.isComplete := rfl
  let bs1 := bs0 ++ encodeUint32Field 1#32 pb.ptsNeeded
  let bs2 := bs1 ++ encodeUint32Field 2#32 pb.polys
  let bs3 := bs2 ++ encodeRepeatedBytes 3#32 pb.pts
  let bs4 := bs3 ++ encodeBoolField 4#32 pb.isComplete
  have hbs4_eq : bs4 = bs ++ encodeMessage PolynomialDecoder.encodeRaw tag pb := by
    simp [bs4, bs3, bs2, bs1, bs0, bsH1, encodeMessage, hraw_def,
      PolynomialDecoder.encodedLen, List.append_assoc]
  have hbs4_le : bs4.length ≤ cap := by rw [hbs4_eq, List.length_append]; exact hfit
  have hbs3_le : bs3.length + (encodeBoolField 4#32 pb.isComplete).length ≤ cap := by
    rw [← List.length_append]; exact hbs4_le
  have hbs2_le : bs2.length + (encodeRepeatedBytes 3#32 pb.pts).length ≤ cap := by
    have : bs2.length + (encodeRepeatedBytes 3#32 pb.pts).length ≤ bs3.length := by simp [bs3]
    omega
  have hbs1_le : bs1.length + (encodeUint32Field 2#32 pb.polys).length ≤ cap := by
    have : bs1.length + (encodeUint32Field 2#32 pb.polys).length ≤ bs2.length := by simp [bs2]
    omega
  have hbs0_u1_le : bs0.length + (encodeUint32Field 1#32 pb.ptsNeeded).length ≤ cap := by
    have : bs0.length + (encodeUint32Field 1#32 pb.ptsNeeded).length ≤ bs1.length := by simp [bs1]
    omega
  ipm enter as [hvec0, _, [hpb0, _]]
  ipm have hpbOpen consuming [hpb0] by
    (show PolynomialDecoderPBOwn block msgPtr dq pb ⊢
        ∃ₛ pad : List (BitVec 8),
          ⌜msgPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad.length = 7⌝ ∗
          SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
          ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗
          ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
          ptsToU8 (msgPtr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
          ptsTo (msgPtr + 0x21#64) dq pad by
      unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn; dsimp only [pbToProtoPolyDecoder]; exact Entails.rfl)
  ipm have exists pad, hpbOpen from hyp hpbOpen
  ipm have [pure hmsgPad, hpts, hptsN, hpolys, hcomp, hpad] from hyp hpbOpen
  rcases hmsgPad with ⟨hmsg40, hpad7⟩
  let bctx : MidBlockCtx arm64V4Arch .erased :=
    { prog := polyDecProg, ext := ext, cfg := { tlsBase := 0#64 }, fn := cliMsgEncPolyDec_l2,
      ab := ab,
      post := fun rets => matchGprList 1 rets (fun _ =>
        PolynomialDecoderPBOwn block msgPtr dq pb ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs4),
      onExit := fun o _ => onExit o }
  -- Helper for blk 6 (repeated bytes field 3 + bool field 4)
  have hblk6 :
      (SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
        ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗
        ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
        ptsToU8 (msgPtr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
        ptsTo (msgPtr + 0x21#64) dq pad ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs2) ⊢
        bctx.wpBlk 6 [.int .w64 vecPtr, .int .w64 msgPtr] := by
    ipm enter as [hpts6, hptsN6, hpolys6, hcomp6, hpad6, hvec2]
    ipm have hu consuming [hpts6] by nestedByteVec_unpack block msgPtr dq pb.pts
    ipm have exists rCap, hu from hyp hu
    ipm have exists rBufPtr, hu from hyp hu
    ipm have [pure hr, hsl, hrest] from hyp hu
    rcases hr with ⟨hr24, hr_le, hr63, hrNe, hrAl, hrBd, hrSlBd⟩
    ipm ctx unfold [NestedVecRest, ptsToU64, ptsToU8]; ipm exit
    prog_steps_block
    prog_ext_call! (Or.inr (Or.inr ⟨rfl, rfl, 3#32, rBufPtr, pb.pts, bs2, rfl⟩) : ext.calls 2 3 _) => _rrep
    change ((SpqrByteVecSliceOwn block rBufPtr dq pb.pts ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3) ∗ _) ⊢ _
    prog_steps_block
    cases hcb : pb.isComplete
    · simp only [Bool.false_eq_true, ↓reduceIte]
      prog_branch_true by decide
      prog_steps
      simp only [bctx, matchGprList]
      rw [show bs4 = bs3 by simp [bs4, hcb, encodeBoolField]]
      ipm enter as [[hsl', hvec3], _, [[[[hptsN', hpolys'], hcomp'], hpad'], hrc, hrp, hrl, hrt]]
      ipm have hrest' := combine [hrc, hrp, hrl, hrt]
      ipm have hpts' consuming [hsl', hrest'] by
        nestedByteVec_pack block msgPtr rBufPtr dq rCap pb.pts hr24 hr_le hr63 hrNe hrAl hrBd
      ipm have hpbClose consuming [hpts', hptsN', hpolys', hcomp', hpad'] by
        (by
          have h := close_poly_dec_pb block msgPtr dq pb pad hmsg40 hpad7
          simp only [hcb, Bool.false_eq_true, ↓reduceIte] at h
          exact h)
      ipm frame!
    · simp only [↓reduceIte]
      have hbf : encodeBoolField 4#32 true = [32#8, 1#8] := by decide
      have hbs3_fit2 : bs3.length + 2 ≤ cap := by rw [hcb, hbf] at hbs3_le; exact hbs3_le
      prog_branch_false by decide
      ipm enter as [[hsl', hvec3], hrest0]
      ipm have [pure _, hvCap, hvPtr, hvLen, hvBs, hvUn] consuming [hvec3] by
        (show SpqrByteVecCapOwn vecPtr bufPtr cap bs3 ⊢
            ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs3.length ≤ cap ∧ cap < 2 ^ 63 ∧
              bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
            ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs3.length) ∗
            ptsTo bufPtr .full bs3 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs3.length) (cap - bs3.length) by
          unfold SpqrByteVecCapOwn; rw [ite_eq_right hc0]; exact Entails.rfl)
      ipm ctx unfold [ptsToU64]; ipm exit
      prog_steps_block
      prog_branch_false by
        exact Bool.eq_false_iff.mpr fun h => bv64_cap_ne_len (by omega : bs3.length < cap) hcap63 (beq_iff_eq.mp h)
      rw [uninit_split_at bufPtr bs3.length 1 cap (by omega) hbufBd]
      prog_steps_block
      rw [bv64_ofNat_add_one (by omega : bs3.length + 1 < 2 ^ 64)]
      prog_branch_false by
        exact Bool.eq_false_iff.mpr fun h => bv64_cap_ne_len (by omega : bs3.length + 1 < cap) hcap63 (beq_iff_eq.mp h)
      rw [uninit_split_at bufPtr (bs3.length + 1) 1 cap (by omega) hbufBd]
      prog_steps_block; prog_steps
      rw [show Val.encodeLE .w8 (.int .w8 0x20#8) = [0x20#8] from rfl,
          show Val.encodeLE .w8 (.int .w8 0x01#8) = [0x01#8] from rfl,
          show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 (bs3.length + 1) + 1#64)) =
            leBytes64 (BitVec.ofNat 64 (bs3.length + 1) + 1#64) from rfl]
      simp only [bctx, matchGprList]
      ipm enter as [hlen2, hb2, hb1, _, [[[[[hsl', _, [[[[hptsN', hpolys'], hcomp'], hpad'], hrc, hrp, hrl, hrt]], hvCap'], hvPtr'], hvBs'], hun2]]
      ipm have hbuf1 consuming [hvBs', hb1] by
        Entails.of_eq (SpqrSendVarint.ptsTo_append_at bufPtr bs3 [32#8] (by simp; omega))
      ipm have hvecMid consuming [hvCap', hvPtr', hlen2, hbuf1, hb2, hun2] by
        (by
          have h2 := close_byte_v5 (bs3 ++ [32#8]) 1#8 ⟨hvec24, hcap63, hbufNe, hbufBd⟩ (by simp; omega)
          simp only [List.length_append, List.length_singleton] at h2
          exact h2)
      rw [show (bs3 ++ [32#8]) ++ [1#8] = bs4 by simp [bs4, hcb, hbf, List.append_assoc]]
      ipm have hrest' := combine [hrc, hrp, hrl, hrt]
      ipm have hpts' consuming [hsl', hrest'] by
        nestedByteVec_pack block msgPtr rBufPtr dq rCap pb.pts hr24 hr_le hr63 hrNe hrAl hrBd
      ipm have hpbClose consuming [hpts', hptsN', hpolys', hcomp', hpad'] by
        (by
          have h := close_poly_dec_pb block msgPtr dq pb pad hmsg40 hpad7
          simp only [hcb, ↓reduceIte] at h
          exact h)
      ipm frame!
  -- Helper for blk 3 (u32 field 2 `polys`)
  have hblk3 :
      (SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
        ptsToU32 (msgPtr + 0x18#64) dq pb.ptsNeeded ∗
        ptsToU32 (msgPtr + 0x1c#64) dq pb.polys ∗
        ptsToU8 (msgPtr + 0x20#64) dq (if pb.isComplete then 1#8 else 0#8) ∗
        ptsTo (msgPtr + 0x21#64) dq pad ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs1) ⊢
        bctx.wpBlk 3 [.int .w64 vecPtr, .int .w64 msgPtr] := by
    unfold ptsToU32
    prog_steps_block
    by_cases hcbz : (pb.polys == 0#32) = true
    · rw [ite_eq_left hcbz]
      have hz : pb.polys = 0#32 := beq_iff_eq.mp hcbz
      have he : bs1 = bs2 := by simp [bs2, hz, encodeUint32Field_zero]
      rw [he]
      refine Entails.trans ?_ hblk6; ipm ctx unfold [ptsToU32]; ipm frame!
    · rw [ite_eq_right hcbz]
      have hnz : pb.polys ≠ 0#32 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hcbz)
      have he : encodeUint32Field 2#32 pb.polys = [16#8] ++ encodeVarint (pb.polys.zeroExtend 64) := by
        rw [encodeUint32Field_ne_zero 2#32 pb.polys hnz]; rfl
      have hv_pos := encodeVarint_len_pos (pb.polys.zeroExtend 64)
      have hlt : bs1.length < cap := by rw [he] at hbs1_le; simp at hbs1_le; omega
      ipm enter as [hpts3, hptsN3, hpolys3, hcomp3, hpad3, hvec1]
      ipm have [pure _, hvCap, hvPtr, hvLen, hvBs, hvUn] consuming [hvec1] by
        (show SpqrByteVecCapOwn vecPtr bufPtr cap bs1 ⊢
            ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs1.length ≤ cap ∧ cap < 2 ^ 63 ∧
              bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
            ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs1.length) ∗
            ptsTo bufPtr .full bs1 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs1.length) (cap - bs1.length) by
          unfold SpqrByteVecCapOwn; rw [ite_eq_right hc0]; exact Entails.rfl)
      ipm ctx unfold [ptsToU64]; ipm exit
      prog_steps_block
      rw [ite_eq_right (show ¬((BitVec.ofNat 64 cap == BitVec.ofNat 64 bs1.length) = true) from
        fun h => bv64_cap_ne_len hlt hcap63 (beq_iff_eq.mp h))]
      rw [uninit_split_at bufPtr bs1.length 1 cap (by omega) hbufBd]
      prog_steps_block
      rw [show Val.encodeLE .w8 (.int .w8 16#8) = [16#8] from rfl,
          show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs1.length + 1#64)) =
            leBytes64 (BitVec.ofNat 64 bs1.length + 1#64) from rfl]
      ipm enter as [hbyte, hlen', _, [[[[[[[[hpts3', hptsN3'], hpolys3'], hcomp3'], hpad3'], hvCap'], hvPtr'], hvBs'], hun']]
      ipm have hvec' consuming [hvCap', hvPtr', hlen', hvBs', hbyte, hun'] by
        close_byte_v5 bs1 16#8 ⟨hvec24, hcap63, hbufNe, hbufBd⟩ (by omega)
      ipm exit
      prog_ext_call! (Or.inl ⟨rfl, rfl, pb.polys.zeroExtend 64, bs1 ++ [16#8], rfl⟩ : ext.calls 0 1 _) => _ru
      · exact ⟨rfl, rfl, by rw [he] at hbs1_le; simp only [List.length_append, List.length_singleton] at hbs1_le ⊢; omega⟩
      change (SpqrByteVecCapOwn vecPtr bufPtr cap ((bs1 ++ [16#8]) ++ encodeVarint (pb.polys.zeroExtend 64)) ∗ _) ⊢ _
      rw [show (bs1 ++ [16#8]) ++ encodeVarint (pb.polys.zeroExtend 64) = bs2 by
        simp [bs2, he, List.append_assoc]]
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
      refine Entails.trans ?_ hblk6; ipm ctx unfold [ptsToU32]; ipm frame!
  -- Now finish blk 0 (u32 field 1 `ptsNeeded`)
  ipm ctx unfold [ptsToU32]; ipm exit
  prog_steps_block
  by_cases hcbz : (pb.ptsNeeded == 0#32) = true
  · rw [ite_eq_left hcbz]
    have hz : pb.ptsNeeded = 0#32 := beq_iff_eq.mp hcbz
    have he : bs0 = bs1 := by simp [bs1, hz, encodeUint32Field_zero]
    rw [he, ← hbs4_eq]
    refine Entails.trans ?_ hblk3; ipm ctx unfold [ptsToU32]; ipm frame!
  · rw [ite_eq_right hcbz]
    have hnz : pb.ptsNeeded ≠ 0#32 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hcbz)
    have he : encodeUint32Field 1#32 pb.ptsNeeded = [8#8] ++ encodeVarint (pb.ptsNeeded.zeroExtend 64) := by
      rw [encodeUint32Field_ne_zero 1#32 pb.ptsNeeded hnz]; rfl
    have hv_pos := encodeVarint_len_pos (pb.ptsNeeded.zeroExtend 64)
    have hlt : bs0.length < cap := by rw [he] at hbs0_u1_le; simp at hbs0_u1_le; omega
    ipm enter as [_, [[[[[hvec0', hpts0], hptsN0], hpolys0], hcomp0], hpad0]]
    ipm have [pure _, hvCap, hvPtr, hvLen, hvBs, hvUn] consuming [hvec0'] by
      (show SpqrByteVecCapOwn vecPtr bufPtr cap bs0 ⊢
          ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs0.length ≤ cap ∧ cap < 2 ^ 63 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs0.length) ∗
          ptsTo bufPtr .full bs0 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs0.length) (cap - bs0.length) by
        unfold SpqrByteVecCapOwn; rw [ite_eq_right hc0]; exact Entails.rfl)
    ipm ctx unfold [ptsToU64]; ipm exit
    prog_steps_block
    rw [ite_eq_right (show ¬((BitVec.ofNat 64 cap == BitVec.ofNat 64 bs0.length) = true) from
      fun h => bv64_cap_ne_len hlt hcap63 (beq_iff_eq.mp h))]
    rw [uninit_split_at bufPtr bs0.length 1 cap (by omega) hbufBd]
    prog_steps_block
    rw [show Val.encodeLE .w8 (.int .w8 8#8) = [8#8] from rfl,
        show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs0.length + 1#64)) =
          leBytes64 (BitVec.ofNat 64 bs0.length + 1#64) from rfl]
    ipm enter as [hbyte, hlen', _, [[[[[[[[hpts0', hptsN0'], hpolys0'], hcomp0'], hpad0'], hvCap'], hvPtr'], hvBs'], hun']]
    ipm have hvec' consuming [hvCap', hvPtr', hlen', hvBs', hbyte, hun'] by
      close_byte_v5 bs0 8#8 ⟨hvec24, hcap63, hbufNe, hbufBd⟩ (by omega)
    ipm exit
    prog_ext_call! (Or.inl ⟨rfl, rfl, pb.ptsNeeded.zeroExtend 64, bs0 ++ [8#8], rfl⟩ : ext.calls 0 1 _) => _ru
    · exact ⟨rfl, rfl, by rw [he] at hbs0_u1_le; simp only [List.length_append, List.length_singleton] at hbs0_u1_le ⊢; omega⟩
    change (SpqrByteVecCapOwn vecPtr bufPtr cap ((bs0 ++ [8#8]) ++ encodeVarint (pb.ptsNeeded.zeroExtend 64)) ∗ _) ⊢ _
    rw [show (bs0 ++ [8#8]) ++ encodeVarint (pb.ptsNeeded.zeroExtend 64) = bs1 by
      simp [bs1, he, List.append_assoc], ← hbs4_eq]
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
    refine Entails.trans ?_ hblk3; ipm ctx unfold [ptsToU32]; ipm frame!

theorem msg_enc_proto_poly_decoder_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (pb : ProtoPolynomialDecoder) (cap : Nat) (bs : List (BitVec 8)) {encLenStack : Nat}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyDecoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (ProtoPolyDecoderOwn block msgPtr dq pb)
        (PolynomialDecoder.encodedLen (protoPolyDecoderToPb pb)) encLenStack))
    (hsn : encLenStack ≤ 128 := by decide) :
    AbiCallOk onExit (pl.atomAddr msgEncPolyDecoderAtom.id) ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
        (ProtoPolyDecoderOwn block msgPtr dq pb)
        (encodeMessage PolynomialDecoder.encodeRaw tag (protoPolyDecoderToPb pb)) cap bs 176) := by
  cases pb
  exact msg_enc_poly_decoder_cap_atom_ok block tag msgPtr vecPtr bufPtr dq
    (protoPolyDecoderToPb _) cap bs hpl hctx henc_len hsn

/-! ## 4. `PolynomialEncoder::encode` (`msg_enc_poly_encoder_cap_atom_ok`) -/

private def polyEncExt (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (pb : PolynomialEncoder) (cap : Nat) :
    Arm64EnvCtx where
  symAddr
    | 0 => pl.atomAddr encLenPolyEncoderAtom.id
    | 1 => pl.atomAddr ratchetEncodeVarintAtom.id
    | 2 => pl.atomAddr ratchetBytesEncodeRepeatedAtom.id
    | 3 => pl.atomAddr { unit := "libsignal_cli_ratchet", idx := 38 }
    | 4 => pl.atomAddr msgEncPolyEncoderAtom.id
    | _ => 0#64
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧
      spec = encLenV4Spec 1 msgPtr (PolynomialEncoderPBOwn block msgPtr dq pb)
        (PolynomialEncoder.encodedLen pb)) ∨
    (sym = 1 ∧ cc = 2 ∧ ∃ val curBs, spec = encodeVarintV4Spec 2 vecPtr bufPtr cap val curBs) ∨
    (sym = 2 ∧ cc = 3 ∧ ∃ tag slicePtr vss curBs,
      spec = encRepV4Spec block vecPtr bufPtr dq cap tag slicePtr vss curBs)
  callsInd := fun _ _ _ => False
  callConvs := cliMsgEncPolyEnc_ccTable

private def polyEncProg : MidProg :=
  MidProg.add MidProg.empty 4
    { fn := cliMsgEncPolyEnc_l2, cc := 0
      abPred := FrameChunksAbLayout cliMsgEncPolyEnc_hints.frameSize
        cliMsgEncPolyEnc_hints.chunks }

private theorem polyEncExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (pb : PolynomialEncoder) (cap : Nat)
    {encLenStack : Nat} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyEncoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (PolynomialEncoderPBOwn block msgPtr dq pb)
        (PolynomialEncoder.encodedLen pb) encLenStack))
    (hsn : encLenStack ≤ 128) :
    Arm64ExtSound onExit ctx (polyEncExt pl block msgPtr vecPtr bufPtr dq pb cap) polyStackOf .sysv := by
  intro _ _ _ _ _ hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, val, curBs, rfl⟩ | ⟨rfl, rfl, tag, slicePtr, vss, curBs, rfl⟩
  · cases Option.some.inj hCc; cases Option.some.inj hSig
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 1) (nRets := 1) (stackNeed := 128)
      (by simp [prostEncodedLenSpec]; exact hsn)
      (fun _ => by dsimp only [aapcs64GprVals, prostEncodedLenSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [aapcs64GprVals, prostEncodedLenSpec]; exact Entails.rfl)
      henc_len
  · cases Option.some.inj hCc; cases Option.some.inj hSig
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 2) (nRets := 1) (stackNeed := 128)
      (by simp [prostEncodeVarintCapSpec])
      (fun _ => by dsimp only [aapcs64GprVals, prostEncodeVarintCapSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [aapcs64GprVals, prostEncodeVarintCapSpec]; exact Entails.rfl)
      (ratchet_encode_varint_cap_code_ok (onExit := onExit) val vecPtr bufPtr cap curBs
        (ctx_encode_varint hctx))
  · cases Option.some.inj hCc; cases Option.some.inj hSig
    exact fnSpecAt_of_abiCallOk_gpr (ccId := 3) (nArgs := 4) (nRets := 1) (stackNeed := 128)
      (by simp [prostBytesEncodeRepeatedCapSpec])
      (fun _ => by dsimp only [aapcs64GprVals, prostBytesEncodeRepeatedCapSpec]; exact Entails.rfl)
      (fun _ _ => by dsimp only [aapcs64GprVals, prostBytesEncodeRepeatedCapSpec]; exact Entails.rfl)
      (ratchet_bytes_encode_repeated_cap_atom_ok (onExit := onExit) block tag slicePtr vecPtr bufPtr
        dq vss cap curBs hpl hctx)

private theorem polyEncLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (pb : PolynomialEncoder) (cap : Nat)
    {encLenStack : Nat} (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyEncoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (PolynomialEncoderPBOwn block msgPtr dq pb)
        (PolynomialEncoder.encodedLen pb) encLenStack))
    (hsn : encLenStack ≤ 128) :
    Arm64ProgLinked onExit ctx polyEncProg
      (polyEncExt pl block msgPtr vecPtr bufPtr dq pb cap) polyStackOf .sysv := by
  have hcode := ctx_code_msg_poly_enc hctx
  have hven : ctx ⊢ AtomVeneersLoaded msgEncPolyEncoderAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (hpl.no_veneers msgEncPolyEncoderAtom.id))
  refine arm64ProgLinked_add
    (arm64ProgLinked_empty (polyEncExtSound block msgPtr vecPtr bufPtr dq pb cap hpl hctx henc_len hsn))
    (by rfl) fun envCtx _ _ _ hFn => ?_
  refine cliMsgEncPolyEnc_lowerSoundWith onExit pl ctx envCtx 128 (fun _ => 128) hcode hven
    (fun _ _ => Nat.le_refl _) ?_
  intro desc calleeCc sig spec hMem hCc hSig hCall
  simp only [cliMsgEncPolyEnc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, by
      dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase] at *
      simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      first | exact hFn 0 1 calleeCc sig spec hCc hSig hCall
            | exact hFn 1 2 calleeCc sig spec hCc hSig hCall
            | exact hFn 2 3 calleeCc sig spec hCc hSig hCall
            | exact hFn 3 4 calleeCc sig spec hCc hSig hCall⟩

/-- Pre-reserved `prost::encoding::message::encode<PolynomialEncoder, Vec<u8>>` (`msgEncPolyEncoderAtom`, `55i`). -/
theorem msg_enc_poly_encoder_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (pb : PolynomialEncoder) (cap : Nat) (bs : List (BitVec 8)) {encLenStack : Nat}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyEncoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (PolynomialEncoderPBOwn block msgPtr dq pb)
        (PolynomialEncoder.encodedLen pb) encLenStack))
    (hsn : encLenStack ≤ 128 := by decide) :
    AbiCallOk onExit (pl.atomAddr msgEncPolyEncoderAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (PolynomialEncoderPBOwn block msgPtr dq pb)
        (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) cap bs 176) := by
  let ext := polyEncExt pl block msgPtr vecPtr bufPtr dq pb cap
  refine abiCallOk_of_wpProgCall_gpr (P := polyEncProg) (ext := ext) (tp := 0#64)
    (stackOf := polyStackOf) (sym := 4) (ccId := 0) (nArgs := 2) (nRets := 1)
    (polyEncLinked block msgPtr vecPtr bufPtr dq pb cap hpl hctx henc_len hsn) (by rfl)
    (by simp [polyStackOf, prostMsgEncodeFixedTagCapSpec])
    (fun
      | [x0, x1] =>
        ⌜x0 = msgPtr ∧ x1 = vecPtr ∧
          bs.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb).length ≤ cap⌝ ∗
        PolynomialEncoderPBOwn block msgPtr dq pb ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs
      | _ => ⌜False⌝)
    (fun _ _ =>
      PolynomialEncoderPBOwn block msgPtr dq pb ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pb))
    (fun _ => by dsimp only [aapcs64GprVals, prostMsgEncodeFixedTagCapSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [aapcs64GprVals, prostMsgEncodeFixedTagCapSpec]; exact Entails.rfl)
    ?_
  intro xs hlen
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
  ipm enter as [_, hpre]; ipm exit
  prog_inline; intro ab _
  ipm enter as [_, pure hp, hpb, hcapOwn]
  rcases hp with ⟨hx0, hx1, hfit⟩; subst a0 a1
  dsimp only [ProofLib.V4.wpFnTerm, List.map]
  rw [show cliMsgEncPolyEnc_l2.entry = 0 from rfl]
  have hmsg_len := encodeMessage_len_eq PolynomialEncoder.encodeRaw 2#32 pb
  have hraw_len_eq : (PolynomialEncoder.encodeRaw pb).length = PolynomialEncoder.encodedLen pb := rfl
  rw [hraw_len_eq] at hmsg_len
  have hkey2 : encodeKey 2#32 .lengthDelimited = [18#8] := by decide
  have hkpos := encodeKey_pos 2#32 .lengthDelimited
  have hpos_cap : 1 ≤ cap := by omega
  have hc0 : cap ≠ 0 := by omega
  ipm have [pure hvf, hvCap, hvPtr, hvLen, hvBs, hvUn] consuming [hcapOwn] by
    (show SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
        ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) by
      unfold SpqrByteVecCapOwn; rw [ite_eq_right hc0]; exact Entails.rfl)
  rcases hvf with ⟨hvec24, _, hcap63, hbufNe, hbufBd⟩
  ipm ctx unfold [ptsToU64]; ipm exit
  prog_steps_block
  prog_branch_false by
    exact Bool.eq_false_iff.mpr fun h => bv64_cap_ne_len (by omega : bs.length < cap) hcap63 (beq_iff_eq.mp h)
  rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hbufBd]
  prog_steps_block
  rw [show Val.encodeLE .w8 (.int .w8 18#8) = [18#8] from rfl,
      show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs.length + 1#64)) =
        leBytes64 (BitVec.ofNat 64 bs.length + 1#64) from rfl]
  ipm enter as [hbyte, hlen', _, [[[[hpb', hvCap'], hvPtr'], hvBs'], hun']]
  ipm have hvec1 consuming [hvCap', hvPtr', hlen', hvBs', hbyte, hun'] by
    close_byte_v5 bs 18#8 ⟨hvec24, hcap63, hbufNe, hbufBd⟩ (by omega)
  ipm exit
  prog_ext_call! (Or.inl ⟨rfl, rfl, rfl⟩ : ext.calls 0 1 _) => rLen
  · exact ⟨rfl, by omega⟩
  ipm enter as [[pure hrLen, hpb''], hvec1']
  subst hrLen; ipm exit
  prog_steps_block
  prog_ext_call! (Or.inr (Or.inl ⟨rfl, rfl, BitVec.ofNat 64 (PolynomialEncoder.encodedLen pb), bs ++ [18#8], rfl⟩) : ext.calls 1 2 _) => _rl
  · exact ⟨rfl, rfl, by rw [hkey2] at hmsg_len; simp at hmsg_len ⊢; omega⟩
  let bs0 := (bs ++ [18#8]) ++ encodeVarint (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pb))
  change (SpqrByteVecCapOwn vecPtr bufPtr cap bs0 ∗ _) ⊢ _
  let bs1 := bs0 ++ encodeUint32Field 1#32 pb.idx
  let bs2 := bs1 ++ encodeRepeatedBytes 2#32 pb.pts
  let bs3 := bs2 ++ encodeRepeatedBytes 3#32 pb.polys
  have hraw_def : PolynomialEncoder.encodeRaw pb =
      encodeUint32Field 1#32 pb.idx ++ encodeRepeatedBytes 2#32 pb.pts ++ encodeRepeatedBytes 3#32 pb.polys := rfl
  have hbs3_eq : bs3 = bs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pb := by
    simp [bs3, bs2, bs1, bs0, encodeMessage, hkey2, hraw_def,
      PolynomialEncoder.encodedLen, List.append_assoc]
  have hbs3_le : bs3.length ≤ cap := by rw [hbs3_eq, List.length_append]; exact hfit
  have hbs2_le : bs2.length + (encodeRepeatedBytes 3#32 pb.polys).length ≤ cap := by
    simpa [bs3, List.length_append] using hbs3_le
  have hbs1_le : bs1.length + (encodeRepeatedBytes 2#32 pb.pts).length ≤ cap := by
    have : bs1.length + (encodeRepeatedBytes 2#32 pb.pts).length ≤ bs2.length := by simp [bs2]
    omega
  have hbs0_le : bs0.length + (encodeUint32Field 1#32 pb.idx).length ≤ cap := by
    have : bs0.length + (encodeUint32Field 1#32 pb.idx).length ≤ bs1.length := by simp [bs1]
    omega
  ipm enter as [hvec0, _, [hpb0, _]]
  ipm have hpbOpen consuming [hpb0] by
    (show PolynomialEncoderPBOwn block msgPtr dq pb ⊢
        ∃ₛ pad : List (BitVec 8),
          ⌜msgPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
          SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
          SpqrNestedByteVecOwn block (msgPtr + 0x18#64) dq pb.polys ∗
          ptsToU32 (msgPtr + 0x30#64) dq pb.idx ∗
          ptsTo (msgPtr + 0x34#64) dq pad by
      unfold PolynomialEncoderPBOwn ProtoPolyEncoderOwn; dsimp only [pbToProtoPolyEncoder]; exact Entails.rfl)
  ipm have exists pad, hpbOpen from hyp hpbOpen
  ipm have [pure hmsgPad, hpts, hpolys, hidx, hpad] from hyp hpbOpen
  rcases hmsgPad with ⟨hmsg56, hpad4⟩
  let bctx : MidBlockCtx arm64V4Arch .erased :=
    { prog := polyEncProg, ext := ext, cfg := { tlsBase := 0#64 }, fn := cliMsgEncPolyEnc_l2,
      ab := ab,
      post := fun rets => matchGprList 1 rets (fun _ =>
        PolynomialEncoderPBOwn block msgPtr dq pb ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3),
      onExit := fun o _ => onExit o }
  -- Helper for blk 4 (repeated bytes field 2 `pts` + tail-call repeated bytes field 3 `polys`)
  have hblk4 :
      (SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
        SpqrNestedByteVecOwn block (msgPtr + 0x18#64) dq pb.polys ∗
        ptsToU32 (msgPtr + 0x30#64) dq pb.idx ∗
        ptsTo (msgPtr + 0x34#64) dq pad ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs1) ⊢
        bctx.wpBlk 4 [.int .w64 vecPtr, .int .w64 msgPtr] := by
    ipm enter as [hpts4, hpolys4, hidx4, hpad4', hvec1]
    ipm have hu1 consuming [hpts4] by nestedByteVec_unpack block msgPtr dq pb.pts
    ipm have exists rCap, hu1 from hyp hu1
    ipm have exists rBufPtr, hu1 from hyp hu1
    ipm have [pure hr, hsl1, hrest1] from hyp hu1
    rcases hr with ⟨hr24, hr_le, hr63, hrNe, hrAl, hrBd, hrSlBd⟩
    ipm ctx unfold [NestedVecRest, ptsToU64]; ipm exit
    prog_steps_block
    prog_ext_call! (Or.inr (Or.inr ⟨rfl, rfl, 2#32, rBufPtr, pb.pts, bs1, rfl⟩) : ext.calls 2 3 _) => _r1
    change ((SpqrByteVecSliceOwn block rBufPtr dq pb.pts ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2) ∗ _) ⊢ _
    ipm enter as [[hsl1', hvec2], _, [[[hpolys4', hidx4'], hpad4''], hrc1, hrp1, hrl1, hrt1]]
    ipm have hrest1' := combine [hrc1, hrp1, hrl1, hrt1]
    ipm have hptsPack consuming [hsl1', hrest1'] by
      nestedByteVec_pack block msgPtr rBufPtr dq rCap pb.pts hr24 hr_le hr63 hrNe hrAl hrBd
    ipm have hu2 consuming [hpolys4'] by nestedByteVec_unpack block (msgPtr + 0x18#64) dq pb.polys
    ipm have exists plCap, hu2 from hyp hu2
    ipm have exists plBufPtr, hu2 from hyp hu2
    ipm have [pure hplF, hsl2, hrest2] from hyp hu2
    rcases hplF with ⟨hpl24, hpl_le, hpl63, hplNe, hplAl, hplBd, hplSlBd⟩
    ipm ctx unfold [NestedVecRest, ptsToU64]; ipm exit
    have hoff32 : (msgPtr + 0x18#64) + 8#64 = msgPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    have hoff40 : (msgPtr + 0x18#64) + 16#64 = msgPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    rw [hoff32, hoff40]
    prog_steps_block
    prog_ext_call! (Or.inr (Or.inr ⟨rfl, rfl, 3#32, plBufPtr, pb.polys, bs2, rfl⟩) : ext.calls 2 3 _) => _r2
    change ((SpqrByteVecSliceOwn block plBufPtr dq pb.polys ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs3) ∗ _) ⊢ _
    simp only [bctx, matchGprList]
    rw [← hoff32, ← hoff40]
    ipm enter as [[hsl2', hvec3], _, [[[hidx4'', hpad4'''], hptsPack'], hrc2, hrp2, hrl2, hrt2]]
    ipm have hrest2' := combine [hrc2, hrp2, hrl2, hrt2]
    ipm have hpolysPack consuming [hsl2', hrest2'] by
      nestedByteVec_pack block (msgPtr + 0x18#64) plBufPtr dq plCap pb.polys hpl24 hpl_le hpl63 hplNe hplAl hplBd
    ipm have hpbClose consuming [hptsPack', hpolysPack, hidx4'', hpad4'''] by
      close_poly_enc_pb block msgPtr dq pb pad hmsg56 hpad4
    ipm frame!
  -- Finish blk 1 (u32 field 1 `idx`)
  ipm ctx unfold [ptsToU32]; ipm exit
  prog_steps_block
  prog_branch
  · next hcbz =>
    have hz : pb.idx = 0#32 := beq_iff_eq.mp (by simpa using hcbz)
    have he : bs0 = bs1 := by simp [bs1, hz, encodeUint32Field_zero]
    rw [he, ← hbs3_eq]
    refine Entails.trans ?_ hblk4; ipm ctx unfold [ptsToU32]; ipm frame!
  · next hcbz =>
    have hnz : pb.idx ≠ 0#32 := beq_eq_false_iff_ne.mp (by simpa using hcbz)
    have he : encodeUint32Field 1#32 pb.idx = [8#8] ++ encodeVarint (pb.idx.zeroExtend 64) := by
      rw [encodeUint32Field_ne_zero 1#32 pb.idx hnz]; rfl
    have hv_pos := encodeVarint_len_pos (pb.idx.zeroExtend 64)
    have hlt : bs0.length < cap := by rw [he] at hbs0_le; simp at hbs0_le; omega
    ipm enter as [_, [[[[hvec0', hpts0], hpolys0], hidx0], hpad0]]
    ipm have [pure _, hvCap, hvPtr, hvLen, hvBs, hvUn] consuming [hvec0'] by
      (show SpqrByteVecCapOwn vecPtr bufPtr cap bs0 ⊢
          ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs0.length ≤ cap ∧ cap < 2 ^ 63 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs0.length) ∗
          ptsTo bufPtr .full bs0 ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs0.length) (cap - bs0.length) by
        unfold SpqrByteVecCapOwn; rw [ite_eq_right hc0]; exact Entails.rfl)
    ipm ctx unfold [ptsToU64]; ipm exit
    prog_steps_block
    prog_branch_false by
      exact Bool.eq_false_iff.mpr fun h => bv64_cap_ne_len hlt hcap63 (beq_iff_eq.mp h)
    rw [uninit_split_at bufPtr bs0.length 1 cap (by omega) hbufBd]
    prog_steps_block
    rw [show Val.encodeLE .w8 (.int .w8 8#8) = [8#8] from rfl,
        show Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs0.length + 1#64)) =
          leBytes64 (BitVec.ofNat 64 bs0.length + 1#64) from rfl]
    ipm enter as [hbyte, hlen', _, [[[[[[[hpts0', hpolys0'], hidx0'], hpad0'], hvCap'], hvPtr'], hvBs'], hun']]
    ipm have hvec' consuming [hvCap', hvPtr', hlen', hvBs', hbyte, hun'] by
      close_byte_v5 bs0 8#8 ⟨hvec24, hcap63, hbufNe, hbufBd⟩ (by omega)
    ipm exit
    prog_ext_call! (Or.inr (Or.inl ⟨rfl, rfl, pb.idx.zeroExtend 64, bs0 ++ [8#8], rfl⟩) : ext.calls 1 2 _) => _ru
    · exact ⟨rfl, rfl, by rw [he] at hbs0_le; simp only [List.length_append, List.length_singleton] at hbs0_le ⊢; omega⟩
    change (SpqrByteVecCapOwn vecPtr bufPtr cap ((bs0 ++ [8#8]) ++ encodeVarint (pb.idx.zeroExtend 64)) ∗ _) ⊢ _
    rw [show (bs0 ++ [8#8]) ++ encodeVarint (pb.idx.zeroExtend 64) = bs1 by
      simp [bs1, he, List.append_assoc], ← hbs3_eq]
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
    refine Entails.trans ?_ hblk4; ipm ctx unfold [ptsToU32]; ipm frame!

theorem msg_enc_proto_poly_encoder_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (pb : ProtoPolynomialEncoder) (cap : Nat) (bs : List (BitVec 8)) {encLenStack : Nat}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyEncoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (ProtoPolyEncoderOwn block msgPtr dq pb)
        (PolynomialEncoder.encodedLen (protoPolyEncoderToPb pb)) encLenStack))
    (hsn : encLenStack ≤ 128 := by decide) :
    AbiCallOk onExit (pl.atomAddr msgEncPolyEncoderAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (ProtoPolyEncoderOwn block msgPtr dq pb)
        (encodeMessage PolynomialEncoder.encodeRaw 2#32 (protoPolyEncoderToPb pb)) cap bs 176) := by
  cases pb
  exact msg_enc_poly_encoder_cap_atom_ok block msgPtr vecPtr bufPtr dq
    (protoPolyEncoderToPb _) cap bs hpl hctx henc_len hsn

end LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec
