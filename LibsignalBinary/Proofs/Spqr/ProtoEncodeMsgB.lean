/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytes
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase

/-!
# SPQR v1.6.0 `PolynomialEncoder::encode` (`ProtoEncodeMsgB`)

Proves the pre-reserved `AbiCallOk` contract for `prost::encoding::message::encode` on
`pqrpb::PolynomialEncoder` (`msgEncPolyEncoderAtom`, hardcoded tag `2#32`, ending in a
`.jump26` tail jump to `bytes::encode_repeated` at `+0xa8`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgB

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepConj_mono_right sepExists_intro
  pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder pbToProtoPolyEncoder)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeKey encodeUint32Field encodeRepeatedBytes encodeMessage
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecSliceOwn SpqrNestedByteVecOwn ProtoPolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialEncoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encLenPolyEncoderAtom msgEncPolyEncoderAtom
  ProtoEncodePlacement ProtoEncodeCodeCtx
  veneer_none_of_all SpqrByteVecCapOwn uninit_split_at
  prostMsgEncodeFixedTagCapSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  bv64_ofNat_add_one encodeVarint_len_pos reaches_perm_from_2nd
  prost_encode_varint_cap_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytes (
  prost_bytes_encode_repeated_cap_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgBBase (
  ctx_varint_of_encode ctx_code_encode_varint ctx_code_msg_poly_enc
  bv64_cap_ne_len zext64_u32_eq_zero_iff encodeKey_pos encodeMessage_len_eq
  encodeUint32Field_zero encodeUint32Field_nonzero
  reaches_cap_bounds store_byte_cap_close
  NestedVecRest nestedByteVec_unpack nestedByteVec_pack
  MsgBSavedRegs msgBSavedRegs_step msgBSavedRegs_after_call msgBSavedRegs_epilogue
  MsgBStackFrame
)

/-! ## 1. `PolynomialEncoder::encode` (`prost_msg_encode_poly_encoder_cap_with_len_ok`) -/

theorem prost_msg_encode_poly_encoder_cap_with_len_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (msgPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac)
    (pb : PolynomialEncoder) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl)
    (henc_len : AbiCallOk onExit (pl.atomAddr encLenPolyEncoderAtom.id) ctx
      (prostEncodedLenSpec msgPtr (PolynomialEncoderPBOwn block msgPtr dq pb)
        (PolynomialEncoder.encodedLen pb) 16))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr msgEncPolyEncoderAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (PolynomialEncoderPBOwn block msgPtr dq pb)
        (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) cap bs 176) := by
  have hcode := ctx_code_msg_poly_enc hctx
  have hvarint := ctx_code_encode_varint hctx
  have hctx_v := ctx_varint_of_encode hctx
  have hv40 := veneer_none_of_all hpl.ven_msg_enc_enc (off := 0x40)
  have hv48 := veneer_none_of_all hpl.ven_msg_enc_enc (off := 0x48)
  have hv7c := veneer_none_of_all hpl.ven_msg_enc_enc (off := 0x7c)
  have hv8c := veneer_none_of_all hpl.ven_msg_enc_enc (off := 0x8c)
  have hva8 := veneer_none_of_all hpl.ven_msg_enc_enc (off := 0xa8)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [prostMsgEncodeFixedTagCapSpec]
  refine Reaches.mono_pre
    (show _ ⊢ ⌜rb.x0 = msgPtr ∧ rb.x1 = vecPtr ∧
        bs.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb).length ≤ cap⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 176 ∗
        PolynomialEncoderPBOwn block msgPtr dq pb ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs) by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1, hfit⟩ => ?_)
  have hmsg_len := encodeMessage_len_eq PolynomialEncoder.encodeRaw 2#32 pb
  have hraw_len_eq : (PolynomialEncoder.encodeRaw pb).length = PolynomialEncoder.encodedLen pb := rfl
  rw [hraw_len_eq] at hmsg_len
  have hkey2 : encodeKey 2#32 .lengthDelimited = [18#8] := by decide
  have hpos_cap : 1 ≤ cap := by
    have := encodeKey_pos 2#32 .lengthDelimited; omega
  have hc0 : cap ≠ 0 := by omega
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with x0 := msgPtr, x1 := vecPtr } by
    cases rb; dsimp at hx0 hx1; subst hx0 hx1; rfl]
  refine reaches_cap_bounds hpos_cap (by sep_frame; exact Entails.rfl)
    fun hvec24 _ hcap63 hbufNe hbufBd => ?_
  sym_stack_alloc 48
  sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩
  simp only [hc0, ↓reduceIte]
  sym_steps; sym_branch hbeq0
  · exfalso
    have hbs_lt : bs.length < cap := by
      have := encodeKey_pos 2#32 .lengthDelimited; omega
    exact bv64_cap_ne_len hbs_lt (by omega) (by simpa using hbeq0)
  · rw [uninit_split_at bufPtr bs.length 1 cap (by
      have := encodeKey_pos 2#32 .lengthDelimited; omega) hbufBd]
    sym_steps
    rw [bv64_ofNat_add_one (by
      have := encodeKey_pos 2#32 .lengthDelimited; omega : bs.length + 1 < 2 ^ 64)]
    sep_rw [store_byte_cap_close vecPtr bufPtr cap bs 18#8
      hvec24 (by have := encodeKey_pos 2#32 .lengthDelimited; omega) hcap63 hbufNe hbufBd]
    have hs0 : MsgBSavedRegs rb { rb with
        x0 := msgPtr, x1 := BitVec.ofNat 64 bs.length,
        x8 := bufPtr, x9 := BitVec.zeroExtend 64 (BitVec.truncate 32 18#64),
        x10 := BitVec.ofNat 64 (bs.length + 1),
        x19 := vecPtr, x20 := msgPtr,
        x29 := rb.sp - 48#64, sp := rb.sp - 48#64,
        pstate := AtomSep.subPState (BitVec.ofNat 64 cap) (BitVec.ofNat 64 bs.length) } := ⟨rfl, {}⟩
    have hpure_len : msgPtr = msgPtr ∧ PolynomialEncoder.encodedLen pb < 2 ^ 63 := by
      refine ⟨rfl, ?_⟩
      have : PolynomialEncoder.encodedLen pb = (PolynomialEncoder.encodeRaw pb).length := rfl
      omega
    sym_call henc_len
    have hcs_len : CalleeSavedPreserved _ _ := ‹_›
    have hs_len := msgBSavedRegs_after_call hs0 hcs_len
    sym_open_inv as ⟨hx0_len⟩
    sym_steps
    have hcall_l := prost_encode_varint_cap_atom_ok (onExit := onExit)
      (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pb)) vecPtr bufPtr cap (bs ++ [18#8]) hvarint
    have hpure_l :
        _ ∧ vecPtr = vecPtr ∧
        bs.length + 1 +
          (encodeVarint (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pb))).length ≤ cap :=
      ⟨hx0_len, rfl, by rw [hkey2] at hmsg_len; simp at hmsg_len; omega⟩
    sym_call hcall_l
    have hcs_l : CalleeSavedPreserved _ _ := ‹_›
    have hs_l := msgBSavedRegs_after_call hs_len hcs_l
    generalize hbs0_def :
        (bs ++ [18#8]) ++ encodeVarint (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pb)) = bs0
    let bs1 := bs0 ++ encodeUint32Field 1#32 pb.idx
    let bs2 := bs1 ++ encodeRepeatedBytes 2#32 pb.pts
    let bs3 := bs2 ++ encodeRepeatedBytes 3#32 pb.polys
    have hraw_def : PolynomialEncoder.encodeRaw pb =
        encodeUint32Field 1#32 pb.idx ++ encodeRepeatedBytes 2#32 pb.pts ++
          encodeRepeatedBytes 3#32 pb.polys := rfl
    have hbs3_eq : bs3 = bs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pb := by
      simp [bs3, bs2, bs1, ← hbs0_def, encodeMessage, hkey2, hraw_def,
        PolynomialEncoder.encodedLen, List.append_assoc]
    have hbs3_le : bs3.length ≤ cap := by rw [hbs3_eq, List.length_append]; exact hfit
    have hbs2_le : bs2.length + (encodeRepeatedBytes 3#32 pb.polys).length ≤ cap := by
      simpa [bs3, List.length_append] using hbs3_le
    have hbs1_le : bs1.length + (encodeRepeatedBytes 2#32 pb.pts).length ≤ cap := by
      have : bs1.length + (encodeRepeatedBytes 2#32 pb.pts).length ≤ bs2.length := by
        simp [bs2, List.length_append]
      omega
    have hbs0_le : bs0.length + (encodeUint32Field 1#32 pb.idx).length ≤ cap := by
      have : bs0.length + (encodeUint32Field 1#32 pb.idx).length ≤ bs1.length := by
        simp [bs1, List.length_append]
      omega
    sym_open_inv [PolynomialEncoderPBOwn, ProtoPolyEncoderOwn] as ⟨pad, hmsg56, hpad4⟩
    dsimp only [pbToProtoPolyEncoder] at *
    suffices h_at_80 : ∀ {r1 : MachineRegs},
        MsgBSavedRegs rb r1 → r1.x19 = vecPtr → r1.x20 = msgPtr →
        Reaches onExit (pl.atomAddr msgEncPolyEncoderAtom.id + 0x80#64)
          (ctx ∗ regsOwn r1 ∗ MsgBStackFrame rb 128 ∗
            SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
            SpqrNestedByteVecOwn block (msgPtr + 0x18#64) dq pb.polys ∗
            ptsToU32 (msgPtr + 0x30#64) dq pb.idx ∗
            ptsTo (msgPtr + 0x34#64) dq pad ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap bs1)
          _ by
      sym_steps; sym_branch hcbz1
      · have hz : pb.idx = 0#32 := by simpa using hcbz1
        have he1 : bs0 = bs1 := by simp [bs1, hz, encodeUint32Field_zero]
        apply reaches_perm_from_2nd
        · exact h_at_80 (msgBSavedRegs_step hs_l) rfl rfl
        · rw [he1]; dsimp only [MsgBStackFrame]; sep_perm
      · have hnz : pb.idx ≠ 0#32 := by simpa using hcbz1
        have he1 : encodeUint32Field 1#32 pb.idx =
            [8#8] ++ encodeVarint (pb.idx.zeroExtend 64) := by
          rw [encodeUint32Field_nonzero hnz]; rfl
        have hv_pos := encodeVarint_len_pos (pb.idx.zeroExtend 64)
        have hbs0_lt : bs0.length < cap := by rw [he1] at hbs0_le; simp at hbs0_le; omega
        generalize hb0_gen : bs0 = b0Atom
        rw [hb0_gen] at hbs0_lt hbs0_le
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
            (pb.idx.zeroExtend 64) vecPtr bufPtr cap (b0Atom ++ [8#8]) hvarint
          have hfit_u1 :
              b0Atom.length + 1 + (encodeVarint (pb.idx.zeroExtend 64)).length ≤ cap := by
            rw [he1] at hbs0_le; simp at hbs0_le ⊢; omega
          sym_call hcall_u1
          have hcs_u1 : CalleeSavedPreserved _ _ := ‹_›
          have hs_u1 := msgBSavedRegs_after_call hs_l hcs_u1
          have hbs1_eq : (b0Atom ++ [8#8]) ++ encodeVarint (pb.idx.zeroExtend 64) = bs1 := by
            simp [bs1, ← hb0_gen, he1, List.append_assoc]
          apply reaches_perm_from_2nd
          · exact h_at_80 (msgBSavedRegs_step hs_u1) rfl rfl
          · rw [hbs1_eq]; dsimp only [MsgBStackFrame]; sep_perm
    intro r1 hs1 hx19_1 hx20_1
    dsimp only [MsgBStackFrame]
    have hsp1 := hs1.1
    conv => arg 3; arg 2; arg 1; rw [show r1 = { r1 with
        x19 := vecPtr, x20 := msgPtr, sp := rb.sp - 48#64 } by
      cases r1; dsimp at hx19_1 hx20_1 hsp1; subst hx19_1 hx20_1 hsp1; rfl]
    sep_rw [nestedByteVec_unpack block msgPtr dq pb.pts]
    sym_open_inv [NestedVecRest] as ⟨ptsCap, ptsBufPtr, hpts24, hpts_le, hpts63, hptsNe, hptsAl, hptsBd, hptsSlBd⟩
    sym_steps
    have hcall_rep1 := prost_bytes_encode_repeated_cap_atom_ok (onExit := onExit)
      block 2#32 ptsBufPtr vecPtr bufPtr dq pb.pts cap bs1 hpl hctx_v hmemcpy
    have hpure_rep1 :
        BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) = 2#32 ∧
        ptsBufPtr = ptsBufPtr ∧
        BitVec.ofNat 64 pb.pts.length = BitVec.ofNat 64 pb.pts.length ∧
        vecPtr = vecPtr ∧ 1 ≤ (2#32).toNat ∧ (2#32).toNat < 2 ^ 29 ∧
        ptsBufPtr.toNat + 24 * pb.pts.length ≤ 2 ^ 64 ∧
        bs1.length + (encodeRepeatedBytes 2#32 pb.pts).length ≤ cap :=
      ⟨rfl, rfl, rfl, rfl, by decide, by decide, hptsSlBd, hbs1_le⟩
    sym_call hcall_rep1
    have hcs_rep1 : CalleeSavedPreserved _ _ := ‹_›
    have hs_rep1 := msgBSavedRegs_after_call hs1 hcs_rep1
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
    sep_rw [nestedByteVec_unpack block (msgPtr + 0x18#64) dq pb.polys]
    sym_open_inv [NestedVecRest] as ⟨plCap, plBufPtr, hpl24, hpl_le, hpl63, hplNe, hplAl, hplBd, hplSlBd⟩
    have hoff32 : (msgPtr + 0x18#64) + 8#64 = msgPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    have hoff40 : (msgPtr + 0x18#64) + 16#64 = msgPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    rw [hoff32, hoff40]
    sym_steps to 0xa8
    have hcs_fields := hs_rep1.2; cases hcs_fields
    sym_stack_free
    refine Reaches.mono_post
      (post' := fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 176 ∗
            (SpqrByteVecSliceOwn block plBufPtr dq pb.polys ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap (bs2 ++ encodeRepeatedBytes 3#32 pb.polys) ∗
            ptsToU64 (msgPtr + 0x18#64) dq (BitVec.ofNat 64 plCap) ∗
            ptsToU64 (msgPtr + 0x20#64) dq plBufPtr ∗
            ptsToU64 (msgPtr + 0x28#64) dq (BitVec.ofNat 64 pb.polys.length) ∗
            (if plCap = 0 then emp
             else if dq = .full then
               ptsToUninit (plBufPtr + BitVec.ofNat 64 (pb.polys.length * 24)) ((plCap - pb.polys.length) * 24) ∗
               block plBufPtr (plCap * 24)
             else emp) ∗
            SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
            ptsToU32 (msgPtr + 0x30#64) dq pb.idx ∗
            ptsTo (msgPtr + 0x34#64) dq pad))
      ?_ ?_
    · intro pc'
      apply sepConj_mono_right; apply AtomSep.sepExists_mono; intro rb'
      apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
      rw [← hoff32, ← hoff40, show bs2 ++ encodeRepeatedBytes 3#32 pb.polys =
        bs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pb from hbs3_eq]
      have hpl_pack :
          (SpqrByteVecSliceOwn block plBufPtr dq pb.polys ∗
            ptsToU64 (msgPtr + 0x18#64) dq (BitVec.ofNat 64 plCap) ∗
            ptsToU64 ((msgPtr + 0x18#64) + 8#64) dq plBufPtr ∗
            ptsToU64 ((msgPtr + 0x18#64) + 16#64) dq (BitVec.ofNat 64 pb.polys.length) ∗
            (if plCap = 0 then emp
             else if dq = .full then
               ptsToUninit (plBufPtr + BitVec.ofNat 64 (pb.polys.length * 24)) ((plCap - pb.polys.length) * 24) ∗
               block plBufPtr (plCap * 24)
             else emp)) ⊢
          SpqrNestedByteVecOwn block (msgPtr + 0x18#64) dq pb.polys :=
        Entails.trans (by unfold NestedVecRest; sep_perm)
          (nestedByteVec_pack block (msgPtr + 0x18#64) plBufPtr dq plCap pb.polys
            hpl24 hpl_le hpl63 hplNe hplAl hplBd)
      sep_rw [hpl_pack]
      have hpb_close :
          (SpqrNestedByteVecOwn block msgPtr dq pb.pts ∗
            SpqrNestedByteVecOwn block (msgPtr + 0x18#64) dq pb.polys ∗
            ptsToU32 (msgPtr + 0x30#64) dq pb.idx ∗
            ptsTo (msgPtr + 0x34#64) dq pad) ⊢
          PolynomialEncoderPBOwn block msgPtr dq pb := by
        unfold PolynomialEncoderPBOwn ProtoPolyEncoderOwn
        dsimp only [pbToProtoPolyEncoder]
        refine Entails.trans ?_ (sepExists_intro _ pad)
        exact pure_sepConj_intro_left ⟨hmsg56, hpad4⟩ (by sep_perm)
      sep_rw [hpb_close]
      sep_perm
    · have hcall_rep2 := prost_bytes_encode_repeated_cap_atom_ok (onExit := onExit)
        block 3#32 plBufPtr vecPtr bufPtr dq pb.polys cap bs2 hpl hctx_v hmemcpy
      have hpure_rep2 :
          BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#32 ∧
          plBufPtr = plBufPtr ∧
          BitVec.ofNat 64 pb.polys.length = BitVec.ofNat 64 pb.polys.length ∧
          vecPtr = vecPtr ∧ 1 ≤ (3#32).toNat ∧ (3#32).toNat < 2 ^ 29 ∧
          plBufPtr.toNat + 24 * pb.polys.length ≤ 2 ^ 64 ∧
          bs2.length + (encodeRepeatedBytes 3#32 pb.polys).length ≤ cap :=
        ⟨rfl, rfl, rfl, rfl, by decide, by decide, hplSlBd, hbs2_le⟩
      sym_call hcall_rep2

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgB
