/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `Message::deserialize` Verification (`LibsignalBinary.Proofs.Spqr.MsgDeserialize`)

Proves `0-sorry` `AbiCallOk` contracts in `LibsignalBinary`
for
`Message::deserialize` (`spqrMessageDeserializeAtom`), covering both the tightened
`.ct1Ack` `[outPtr + 9] = 1#8` contract (`messageDeserializeCt1AckByteSpec`) and
`messageDeserializeSpec` (matching `TopApiSpecs.messageDeserializeSpec`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.MsgDeserialize

open Arm64 (leBytes16 leBytes32 leBytes64 word16OfBytesLE word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU8 ptsToU16 ptsToU64 ptsToUninit regsOwn StackBelow Reaches sepExists_intro
  bupd_intro bupd_frame_l bupd_frame_r sepConj_mono_left sepConj_mono_right
  emp_sepConj pure_sepConj_intro_left ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  CodeAtomLoaded)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (Epoch Chunk Message MessagePayload MessageType spqrPolyApi
  MAX_VARINT_BYTES_LEN decodeVarintLoop decode_varint decode_chunk bytesToVector?)
open LibsignalBinary.Proofs.Spqr.Defs (extRustDeallocSym extFormatInnerSym extDisplayU8Sym
  SpqrByteVecOwn ChunkOwn MessageOwn reaches_pull_pure_4)
open LibsignalBinary.Proofs.Spqr.RawVecBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (spqrMessageDeserializeAtom SpqrMsgFmtPlacement
  NonFrameCS22 nonFrameCS22_step nonFrameCS22_call nonFrameCS22_to_cs regs_eta_sp reaches_of_perm
  reaches_bupd_from_2nd reaches_materialize_4th reaches_materialize_5th with_nf22
  bupd_sepConj forget_ptsTo bupd_with_frame
  with_cur_regs1 with_cur_regs2 with_cur_regs3 with_cur_regs4 with_cur_regs5
  trunc16_zext64 trunc32_zext64 take1_getD_eq_head writeSlice_exact_eq writeSlice25_pair
  lsr64_ubfm_eq_16 bv_add_ofNat_eq bv_add_ofNat_assoc sp_sub_aligned take_drop_split
  readSlice_pair25_0 readSlice_pair25_9 chunk32_reassemble
  MessageOwnCt1AckByte MessageDeserializeOutOwn MessageDeserializeOutOwnCt1AckByte
  messageDeserializeOutOwnCt1AckByte_to_outOwn
  allocFmtFormatInnerU8Spec allocFmtFormatInnerU8Spec_frameX16 allocFmtFormatInnerU8Spec_frameX30
  messageDeserializeSpec messageDeserializeCt1AckByteSpec
  DeserPost DeserFrame DeserLens deserFrame_to_uninit uninit48_split_err pack_msgDecode_err mdes_err_epilogue
  sbfm_sxtb_bit31 byte_and80_zero_iff varint_step_acc_eq min10_bv_eq decodeVarintLoop_at_limit cap_ne_niche)
open LibsignalBinary.Generated.Spqr (str1_1_offad3Atom)

attribute [local simp] freeBlockBudgetSpec_frameX16 freeBlockBudgetSpec_frameX30
  allocFmtFormatInnerU8Spec_frameX16 allocFmtFormatInnerU8Spec_frameX30
  trunc16_zext64 trunc32_zext64

@[local simp] private theorem trunc8_zext64 (x : BitVec 8) : (x.zeroExtend 64).truncate 8 = x := by ext i hi; simp

set_option hygiene false in
local macro "cur_regs" x:ident : tactic =>
  `(tactic| (first | refine with_cur_regs1 ?_ | refine with_cur_regs2 ?_ | refine with_cur_regs3 ?_ | refine with_cur_regs4 ?_ | refine with_cur_regs5 ?_) <;> intro $x:ident)

/-! ## 1. Success & Chunk-Decode Block Lemmas -/

set_option maxHeartbeats 400000 in
private theorem mdes_ok_24c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {rb rCur : MachineRegs} {outPtr remPtr : BitVec 64} {dqRem : Dfrac} {epoch : Epoch}
    {rem : List (BitVec 8)} {pa0 sa0 pn sn stn : Nat}
    {s24 q0 q1 s11 s4 s2 s2b : List (BitVec 8)} {b0 tag8 : BitVec 8} {s3 s16 : List (BitVec 8)} {msgOut : Message spqrPolyApi}
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageDeserializeAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp144 : 144 ≤ rb.sp.toNat) (hstn : 144 ≤ stn) (_hout48 : outPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hnf : NonFrameCS22 rb rCur) (hx0 : rCur.x0 = outPtr) (hx1 : rCur.x1 = epoch)
    (hx8 : rCur.x8.truncate 8 = tag8) (hx29 : rCur.x29 = rb.sp - 144#64 + 0x60#64) (hrsp : rCur.sp = rb.sp - 144#64)
    (hq0 : q0.length = 16) (hq1 : q1.length = 16) (hov : q0.drop 9 = q1.take 7)
    (hl : DeserLens s24 (q0.take 9 ++ q1) s11 s4 s2 s2b s3 s16)
    (hdes : Message.deserialize spqrPolyApi epoch rem = .ok msgOut)
    (hmsg_pack : ∀ p1 : List (BitVec 8), p1.length = 4 →
      (ptsToU64 outPtr .full epoch ∗ ptsToU8 (outPtr + 8#64) .full tag8 ∗ ptsTo (outPtr + 9#64) .full [1#8] ∗
        ptsTo (outPtr + 0x0a#64) .full (s4 ++ (s2 ++ ([rCur.x10.truncate 8] ++ (q0.take 9 ++ q1)))) ∗
        ptsToU16 (outPtr + 0x2a#64) .full (rCur.x9.truncate 16) ∗ ptsTo (outPtr + 0x2c#64) .full p1) ⊢
      MessageOwnCt1AckByte outPtr .full msgOut) :
    Reaches onExit (pl.atomAddr spqrMessageDeserializeAtom.id + 0x24c#64)
      (ctx ∗ regsOwn rCur ∗ DeserFrame rb stn s24 (q0.take 9 ++ q1) s11 s4 s2 s2b b0 s3 s16 ∗
        ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem rem ∗ heap pa0 sa0)
      (DeserPost heap outPtr remPtr dqRem epoch rem pa0 sa0 pn sn stn rb) := by
  have hcs_base := nonFrameCS22_to_cs hnf; have ⟨_, hsp0_nw⟩ := sp_sub_aligned hsp hsp144 (by decide)
  have h4 := hl.h4; have h2 := hl.h2; have h25_len := hl.h25
  (conv => arg 3; arg 2; arg 1; rw [regs_eta_sp (h0 := hx0) (h1 := hx1) (h29 := hx29) (hsp := hrsp)])
  refine reaches_materialize_4th outPtr 48 fun oInit ho48 => ?_
  let o25 := (oInit.drop 17).take 25; let op1 := oInit.drop 44
  have ho25 : o25.length = 25 := by simp [o25, ho48]
  have hop1 : op1.length = 4 := by simp [op1, ho48]
  have hsplit_out : ptsTo outPtr .full oInit ⊢ |==>
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 1 ∗ ptsToUninit (outPtr + 9#64) 1 ∗ ptsToUninit (outPtr + 0x0a#64) 4 ∗
        ptsToUninit (outPtr + 0x0e#64) 2 ∗ ptsToUninit (outPtr + 0x10#64) 1 ∗ ptsTo (outPtr + 0x11#64) .full o25 ∗
        ptsToUninit (outPtr + 0x2a#64) 2 ∗ ptsTo (outPtr + 0x2c#64) .full op1) := by
    let o17 := oInit.take 17; let o2 := (oInit.drop 42).take 2
    have hcat : oInit = o17 ++ (o25 ++ (o2 ++ op1)) := by
      simp only [o17, o25, o2, op1]; conv => lhs; rw [← List.take_append_drop 17 oInit, take_drop_split oInit 17 25, take_drop_split oInit 42 2]
    conv => lhs; rw [hcat]
    rw [ptsTo_append (by simp [o17, o25, o2, op1, ho48]), show o17.length = 17 by simp [o17, ho48],
        ptsTo_append (by simp [o25, o2, op1, ho48]), ho25, BitVec.add_assoc, show (17#64 : BitVec 64) + 25#64 = 0x2a#64 from rfl,
        ptsTo_append (by simp [o2, op1, ho48]), show o2.length = 2 by simp [o2, ho48], BitVec.add_assoc, show (0x2a#64 : BitVec 64) + 2#64 = 0x2c#64 from rfl]
    refine Entails.trans (bupd_sepConj (forget_ptsTo (n := 17) _ _ (by simp [o17, ho48]))
      (bupd_sepConj (bupd_intro _) (bupd_sepConj (forget_ptsTo (n := 2) _ _ (by simp [o2, ho48])) (bupd_intro _)))) (Carbon.bupd_mono ?_)
    rw [show (17 : Nat) = 8 + (1 + (1 + (4 + (2 + 1)))) from rfl, ptsToUninit_add (addr := outPtr) (m := 8) (n := 9) (by decide),
        ptsToUninit_add (addr := outPtr + 8#64) (m := 1) (n := 8) (by decide), BitVec.add_assoc outPtr 8#64 1#64, show (8#64 : BitVec 64) + 1#64 = 9#64 from rfl,
        ptsToUninit_add (addr := outPtr + 9#64) (m := 1) (n := 7) (by decide), BitVec.add_assoc outPtr 9#64 1#64, show (9#64 : BitVec 64) + 1#64 = 0x0a#64 from rfl,
        ptsToUninit_add (addr := outPtr + 0x0a#64) (m := 4) (n := 3) (by decide), BitVec.add_assoc outPtr 0x0a#64 4#64, show (0x0a#64 : BitVec 64) + 4#64 = 0x0e#64 from rfl,
        ptsToUninit_add (addr := outPtr + 0x0e#64) (m := 2) (n := 1) (by decide), BitVec.add_assoc outPtr 0x0e#64 2#64, show (0x0e#64 : BitVec 64) + 2#64 = 0x10#64 from rfl]
    sep_perm
  refine reaches_bupd_from_2nd (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hsplit_out) (bupd_frame_r _ _))) (bupd_frame_l _ _)) ?_
  unfold DeserFrame; sym_steps
  rw [readSlice_pair25_0 hq0 hq1 hov, readSlice_pair25_9 (by simp [hq0]) hq1, Carbon.Pure.leBytes128_word128OfBytesLE (xs := q0) (by omega)]
  simp only [trunc16_zext64, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hq0)]; try simp only [List.take_of_length_le (Nat.le_of_eq h4)]
  have hws_o25 : (Carbon.Pure.writeSlice o25 0 q0).length = 25 := by unfold Carbon.Pure.writeSlice; simp [ho25, hq0]
  sym_steps
  rw [hx8, Carbon.Pure.leBytes32_word32OfBytesLE (xs := s4) (by omega), Carbon.Pure.leBytes16_word16OfBytesLE (xs := s2) (by omega), Carbon.Pure.leBytes128_word128OfBytesLE (xs := q1) (by omega)]
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq h4), List.take_of_length_le (Nat.le_of_eq h2), List.take_of_length_le (Nat.le_of_eq hq1)]
  rw [writeSlice25_pair ho25 hq0 hq1]
  have hmerge32 : (ptsTo (outPtr + 0x0a#64) .full s4 ∗ ptsTo (outPtr + 0x0e#64) .full s2 ∗
      ptsTo (outPtr + 0x10#64) .full [rCur.x10.truncate 8] ∗ ptsTo (outPtr + 0x11#64) .full (q0.take 9 ++ q1)) =
      ptsTo (outPtr + 0x0a#64) .full (s4 ++ (s2 ++ ([rCur.x10.truncate 8] ++ (q0.take 9 ++ q1)))) := by
    conv => rhs; rw [ptsTo_append (by simp [h4, h2, h25_len]), h4, BitVec.add_assoc, show (0x0a#64 : BitVec 64) + 4#64 = 0x0e#64 from rfl,
                     ptsTo_append (by simp [h2, h25_len]), h2, BitVec.add_assoc, show (0x0e#64 : BitVec 64) + 2#64 = 0x10#64 from rfl,
                     ptsTo_append (by simp [h25_len]), List.length_singleton, BitVec.add_assoc, show (0x10#64 : BitVec 64) + 1#64 = 0x11#64 from rfl]
  have hf96 := deserFrame_to_uninit (rb := rb) (stn := stn) (b0 := b0) hsp0_nw hl; unfold DeserFrame at hf96
  let okFrame := ptsToU64 outPtr .full epoch ∗ ptsToU8 (outPtr + 8#64) .full tag8 ∗ ptsTo (outPtr + 9#64) .full [1#8] ∗
    ptsTo (outPtr + 0x0a#64) .full (s4 ++ (s2 ++ ([rCur.x10.truncate 8] ++ (q0.take 9 ++ q1)))) ∗
    ptsToU16 (outPtr + 0x2a#64) .full (rCur.x9.truncate 16) ∗ ptsTo (outPtr + 0x2c#64) .full op1 ∗
    ptsTo remPtr dqRem rem ∗ heap pa0 sa0
  refine reaches_bupd_from_2nd (rest' := (StackBelow (rb.sp - 144#64) (stn - 144) ∗ ptsToUninit (rb.sp - 144#64) 96 ∗
      ptsTo (rb.sp - 144#64 + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (rb.sp - 144#64 + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
      ptsTo (rb.sp - 144#64 + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)) ∗ okFrame) ?_ ?_
  · exact bupd_with_frame (frame := okFrame) hf96
      (by dsimp only [okFrame]; rw [← hmerge32]; dsimp [ptsToU8, ptsToU16, ptsToU64]; sep_perm) Entails.rfl
  dsimp only [okFrame]; (conv => arg 3; simp only [Carbon.sepConj_assoc])
  sym_stack_free; sym_ret; rw [hdes]; unfold MessageDeserializeOutOwnCt1AckByte
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro (fun pa' => ∃ₛ sa', ⌜pa0 - pn ≤ pa' ∧ sa0 - sn ≤ sa'⌝ ∗ MessageOwnCt1AckByte outPtr .full msgOut ∗ ptsTo remPtr dqRem rem ∗ heap pa' sa') pa0)
  refine Entails.trans ?_ (sepExists_intro (fun sa' => ⌜pa0 - pn ≤ pa0 ∧ sa0 - sn ≤ sa'⌝ ∗ MessageOwnCt1AckByte outPtr .full msgOut ∗ ptsTo remPtr dqRem rem ∗ heap pa0 sa') sa0)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl); sep_rw [hmsg_pack op1 hop1]; sep_cancel

set_option maxHeartbeats 400000 in
private theorem mdes_after_208 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {rb rCur : MachineRegs} {outPtr remPtr : BitVec 64} {dqRem : Dfrac} {epoch : Epoch}
    {b0 : BitVec 8} {rest : List (BitVec 8)} {pa0 sa0 pn sn stn k : Nat} {acc : BitVec 64} {bLast : BitVec 8}
    {s24 s25 s11 s4 s2 s2b s3 s16 : List (BitVec 8)} {ctor : Chunk → MessagePayload spqrPolyApi}
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageDeserializeAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp144 : 144 ≤ rb.sp.toNat) (hstn : 144 ≤ stn) (hout48 : outPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hrem63 : (b0 :: rest).length < 2 ^ 63) (_hremBd : remPtr.toNat + (b0 :: rest).length ≤ 2 ^ 64)
    (hnf : NonFrameCS22 rb rCur) (hx0 : rCur.x0 = outPtr) (hx1 : rCur.x1 = epoch)
    (hx2 : rCur.x2 = remPtr) (hx3 : rCur.x3 = BitVec.ofNat 64 (b0 :: rest).length)
    (hx8 : rCur.x8.truncate 8 = b0) (hx9 : rCur.x9 = acc) (hx10 : rCur.x10 = BitVec.ofNat 64 k)
    (hx14 : rCur.x14[31] = bLast[7]) (hx29 : rCur.x29 = rb.sp - 144#64 + 0x60#64) (hrsp : rCur.sp = rb.sp - 144#64)
    (hk1 : 1 ≤ k) (hk_le : k ≤ rest.length) (hl : DeserLens s24 s25 s11 s4 s2 s2b s3 s16)
    (hloop : if bLast[7] = true then decodeVarintLoop 0 0#64 rest = none else decodeVarintLoop 0 0#64 rest = some (acc, rest.drop k))
    (hdes_eq : Message.deserialize spqrPolyApi epoch (b0 :: rest) = (do let (c, _) ← decode_chunk spqrPolyApi rest; .ok { epoch := epoch, payload := ctor c }))
    (hchunk_own : ∀ (c : Chunk) (p0 p1 : List (BitVec 8)), p0.length = 1 → p1.length = 4 →
      (ptsToU64 outPtr .full epoch ∗ ptsToU8 (outPtr + 8#64) .full b0 ∗ ptsTo (outPtr + 9#64) .full p0 ∗
        ChunkOwn (outPtr + 0x0a#64) .full c ∗ ptsTo (outPtr + 0x2c#64) .full p1) ⊢ MessageOwnCt1AckByte outPtr .full { epoch := epoch, payload := ctor c }) :
    Reaches onExit (pl.atomAddr spqrMessageDeserializeAtom.id + 0x208#64)
      (ctx ∗ regsOwn rCur ∗ DeserFrame rb stn s24 s25 s11 s4 s2 s2b b0 s3 s16 ∗
        ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ heap pa0 sa0)
      (DeserPost heap outPtr remPtr dqRem epoch (b0 :: rest) pa0 sa0 pn sn stn rb) := by
  have hr63 : rest.length + 1 < 2 ^ 63 := by simpa using hrem63
  (conv => arg 3; arg 2; arg 1; rw [regs_eta_sp (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3) (h9 := hx9) (h10 := hx10) (h29 := hx29) (hsp := hrsp)])
  sym_branch hcont
  · have hb7 : bLast[7] = true := hx14.symm.trans (by simpa using hcont)
    simp only [hb7, ↓reduceIte] at hloop
    exact mdes_err_epilogue hcode hsp hsp144 hstn hout48 (Or.inl ⟨rfl, rfl⟩) (nonFrameCS22_step hnf) rfl (by omega) (by omega) hl
      (by rw [hdes_eq]; simp only [decode_chunk, decode_varint, hloop]; rfl)
  · have hb7 : bLast[7] = false := hx14.symm.trans (by simpa using hcont)
    simp only [hb7, Bool.false_eq_true, ↓reduceIte] at hloop
    sym_steps; sym_branch hshort
    · have hlt32 : (rest.drop k).length < 32 := by
        have h33 : (0x21#64 : BitVec 64).toNat = 33 := rfl
        have h1 : (BitVec.ofNat 64 k + 0x21#64).toNat = k + 33 := by
          rw [BitVec.toNat_add, h33, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hhi : BitVec.ofNat 64 (b0 :: rest).length < BitVec.ofNat 64 k + 0x21#64 := by simpa using hshort
        rw [BitVec.lt_def, h1, List.length_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hhi; simp only [List.length_drop]; omega
      have hchk : decode_chunk spqrPolyApi rest = .error .msgDecode := by
        have hlt_sub : rest.length - k < 32 := by simp only [List.length_drop] at hlt32; exact hlt32
        unfold decode_chunk decode_varint; rw [hloop]; change Except.bind (Except.ok _) _ = _; dsimp only [Except.bind]
        simp [hlt_sub]
      exact mdes_err_epilogue hcode hsp hsp144 hstn hout48 (Or.inl ⟨rfl, rfl⟩) (nonFrameCS22_step hnf) rfl (by omega) (by omega) hl (by rw [hdes_eq, hchk]; rfl)
    · have hge32 : 32 ≤ (rest.drop k).length := by
        have h33 : (0x21#64 : BitVec 64).toNat = 33 := rfl
        have h1 : (BitVec.ofNat 64 k + 0x21#64).toNat = k + 33 := by
          rw [BitVec.toNat_add, h33, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hle' : ¬ BitVec.ofNat 64 (b0 :: rest).length < BitVec.ofNat 64 k + 0x21#64 := by simpa using hshort
        rw [BitVec.lt_def, h1, List.length_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hle'; simp only [List.length_drop]; omega
      sym_steps; sym_branch hidx_hi
      · rw [lsr64_ubfm_eq_16] at hidx_hi
        have hgt16 : 65535 < acc.toNat := by
          have hne : (acc >>> 16) ≠ 0#64 := by simpa using hidx_hi
          by_contra hle16; apply hne; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; change acc.toNat / 65536 = 0; omega
        have hchk : decode_chunk spqrPolyApi rest = .error .msgDecode := by
          unfold decode_chunk decode_varint; rw [hloop]; change Except.bind (Except.ok _) _ = _; dsimp only [Except.bind]
          simp [hgt16]
        exact mdes_err_epilogue hcode hsp hsp144 hstn hout48 (Or.inl ⟨rfl, rfl⟩) (nonFrameCS22_step hnf) rfl (by omega) (by omega) hl (by rw [hdes_eq, hchk]; rfl)
      · rw [lsr64_ubfm_eq_16] at hidx_hi
        have hle16 : acc.toNat ≤ 65535 := by
          have ht := congrArg BitVec.toNat (by simpa using hidx_hi : acc >>> 16 = 0#64)
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at ht; change acc.toNat / 65536 = 0 at ht; omega
        let c32 := (rest.drop k).take 32; have hc32 : c32.length = 32 := by simp only [c32, List.length_take]; omega
        let chk : Chunk := ⟨acc.truncate 16, ⟨c32, hc32⟩⟩
        have hdes : Message.deserialize spqrPolyApi epoch (b0 :: rest) = .ok { epoch := epoch, payload := ctor chk } := by
          have hge_sub : ¬ rest.length - k < 32 := by simp only [List.length_drop] at hge32; omega
          have hchk : decode_chunk spqrPolyApi rest = .ok (chk, (rest.drop k).drop 32) := by
            unfold decode_chunk decode_varint; rw [hloop]; change Except.bind (Except.ok _) _ = _; dsimp only [Except.bind]
            simp [hge_sub, show ¬ acc.toNat > 65535 by omega, bytesToVector?, c32, hc32, spqrPolyApi]; rfl
          rw [hdes_eq, hchk]; rfl
        let preK := (b0 :: rest).take (k - 1); let mid34 := (((b0 :: rest).drop (k - 1)).take 2) ++ c32; let postR := (b0 :: rest).drop (k + 33)
        have hrem_cat : (b0 :: rest) = preK ++ (mid34 ++ postR) := by
          have hc_eq : c32 = (((b0 :: rest).drop (k - 1)).drop 2).take 32 := by
            simp only [c32, List.drop_drop]; rw [show k - 1 + 2 = k + 1 by omega]; simp only [List.drop_succ_cons]
          have hm2 : ((b0 :: rest).drop (k - 1)).take 2 ++ c32 = ((b0 :: rest).drop (k - 1)).take 34 := by
            rw [hc_eq]; exact (List.take_add (l := (b0 :: rest).drop (k - 1)) (i := 2) (j := 32)).symm
          dsimp only [preK, mid34, postR]
          rw [hm2, ← List.append_assoc, show (b0 :: rest).take (k - 1) ++ ((b0 :: rest).drop (k - 1)).take 34 = (b0 :: rest).take (k + 33) by
            simpa [show k - 1 + 34 = k + 33 by omega] using (List.take_add (l := b0 :: rest) (i := k - 1) (j := 34)).symm]
          exact (List.take_append_drop (k + 33) (b0 :: rest)).symm
        have hpre2_len : (((b0 :: rest).drop (k - 1)).take 2).length = 2 := by simp; omega
        have hmid34_len : mid34.length = 34 := by simp [mid34, hpre2_len, hc32]
        have hr64 : rest.length + 1 ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hr63 (by decide))
        have hsplit_rem : ptsTo remPtr dqRem (b0 :: rest) =
            (ptsTo remPtr dqRem preK ∗ ptsTo (remPtr + BitVec.ofNat 64 (k - 1)) dqRem mid34 ∗ ptsTo (remPtr + BitVec.ofNat 64 (k + 33)) dqRem postR) := by
          have h1_64 : preK.length + (mid34 ++ postR).length ≤ 2 ^ 64 := by
            simp only [preK, mid34, postR, List.length_append, List.length_take, List.length_drop, hc32, List.length_cons]; omega
          have h2_64 : mid34.length + postR.length ≤ 2 ^ 64 := by simp only [hmid34_len, postR, List.length_drop, List.length_cons]; omega
          conv => lhs; rw [hrem_cat]
          rw [ptsTo_append h1_64, show preK.length = k - 1 by simp [preK]; omega,
              ptsTo_append h2_64, hmid34_len, bv_add_ofNat_assoc remPtr (k - 1) 34 (by omega), show k - 1 + 34 = k + 33 by omega]
        rw [hsplit_rem]; unfold DeserFrame
        have hk_sub1 : BitVec.ofNat 64 k - 1#64 = BitVec.ofNat 64 (k - 1) := by
          have c1 : (1#64 : BitVec 64).toNat = 1 := rfl
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, c1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk1),
              c1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        sym_steps; (conv => arg 3; simp only [hk_sub1])
        rcases (⟨remPtr + BitVec.ofNat 64 (k - 1), rfl⟩ : ∃ p, p = remPtr + BitVec.ofNat 64 (k - 1)) with ⟨ptrBase, hptrBase⟩
        rw [← hptrBase]; sym_steps
        let q0 := (c32.drop 7).take 16; let q1 := (c32.drop 16).take 16
        have hq0 : q0.length = 16 := by simp [q0, hc32]
        have hq1 : q1.length = 16 := by simp [q1, hc32]
        have ⟨hov, hreasm⟩ := chunk32_reassemble hc32
        have hr_w11 : word32OfBytesLE (Carbon.Pure.readSlice mid34 2 4) 0 = word32OfBytesLE c32 0 := by
          simp only [mid34]; rw [Carbon.readSlice_append_right_of_le hpre2_len (by decide)]; unfold Carbon.Pure.readSlice; simp [Arm64.word32OfBytesLE]
        have hr_w12 : word16OfBytesLE (Carbon.Pure.readSlice mid34 6 2) 0 = word16OfBytesLE c32 4 := by
          simp only [mid34]; rw [Carbon.readSlice_append_right_of_le hpre2_len (by decide)]; unfold Carbon.Pure.readSlice; simp [Arm64.word16OfBytesLE]
        have hr_q0 : word128OfBytesLE (Carbon.Pure.readSlice mid34 9 16) 0 = word128OfBytesLE q0 0 := by
          simp only [mid34, q0]; rw [Carbon.readSlice_append_right_of_le hpre2_len (by decide)]; rfl
        have hr_q1 : word128OfBytesLE (Carbon.Pure.readSlice mid34 18 16) 0 = word128OfBytesLE q1 0 := by
          simp only [mid34, q1]; rw [Carbon.readSlice_append_right_of_le hpre2_len (by decide)]; rfl
        have hr_b10 : (Carbon.Pure.readSlice mid34 8 1).getD 0 0#8 = (c32.drop 6).head (by simp [hc32]) := by
          simp only [mid34]; rw [Carbon.readSlice_append_right_of_le hpre2_len (by decide)]
          unfold Carbon.Pure.readSlice; exact take1_getD_eq_head (c32.drop 6) (by simp [hc32])
        try rw [hr_w11]; try rw [hr_w12]; try rw [hr_q0]; try rw [hr_q1]
        (conv => arg 3; simp only [trunc16_zext64, trunc32_zext64])
        try rw [Carbon.Pure.leBytes32_word32OfBytesLE (xs := c32) (by omega)]
        try rw [Carbon.Pure.leBytes16_word16OfBytesLE (xs := c32) (by omega)]
        rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := q0) (by omega)]
        simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hq0)]
        try rw [writeSlice_exact_eq (old := s4) (by simp [hl.h4, hc32])]
        try rw [writeSlice_exact_eq (old := s2) (by simp [hl.h2, hc32])]
        have hws_s25 : (Carbon.Pure.writeSlice s25 0 q0).length = 25 := by unfold Carbon.Pure.writeSlice; simp [hl.h25, hq0]
        sym_steps to 0x24c
        rw [hptrBase, Carbon.Pure.leBytes128_word128OfBytesLE (xs := q1) (by omega)]
        simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hq1)]
        rw [writeSlice25_pair hl.h25 hq0 hq1]
        sep_rw [Entails.of_eq hsplit_rem.symm]
        cur_regs rEnd
        apply reaches_of_perm
        · refine mdes_ok_24c (heap := heap) (rb := rb) (rCur := rEnd) (outPtr := outPtr) (remPtr := remPtr)
            (dqRem := dqRem) (epoch := epoch) (rem := b0 :: rest) (pa0 := pa0) (sa0 := sa0) (pn := pn) (sn := sn) (stn := stn)
            (b0 := b0) (tag8 := b0) (msgOut := { epoch := epoch, payload := ctor chk })
            (s24 := s24) (q0 := q0) (q1 := q1) (s11 := s11)
            (s4 := (c32.drop 0).take 4) (s2 := (c32.drop 4).take 2) (s2b := s2b) (s3 := s3) (s16 := s16)
            hcode hsp hsp144 hstn hout48 (nonFrameCS22_step hnf) rfl rfl ?_ rfl rfl hq0 hq1 hov
            ⟨hl.h24, by simp [List.length_append, hq0, hq1], hl.h11, by simp [hc32], by simp [hc32], hl.h2b, hl.h3, hl.h16⟩ hdes ?_
          · dsimp [rEnd]; exact hx8
          · intro p1 hp1; dsimp only [rEnd]
            rw [trunc8_zext64, hr_b10, hreasm]
            have hchk_own : (ptsTo (outPtr + 0x0a#64) .full c32 ∗ ptsToU16 (outPtr + 0x2a#64) .full (acc.truncate 16)) ⊢
                ChunkOwn (outPtr + 0x0a#64) .full chk := by
              unfold ChunkOwn; dsimp only [chk]
              rw [show (outPtr + 0x0a#64) + 0x20#64 = outPtr + 0x2a#64 by rw [BitVec.add_assoc]; rfl]
              exact pure_sepConj_intro_left (by rw [BitVec.toNat_add, show (0x0a#64 : BitVec 64).toNat = 10 from rfl, Nat.mod_eq_of_lt (by omega)]; omega) (by dsimp only [List.Vector.toList]; sep_perm)
            sep_rw [hchk_own]
            exact Entails.trans (by sep_perm) (hchunk_own chk [1#8] p1 rfl hp1)
        · unfold DeserFrame; sep_cancel

private abbrev MdesVarintBlkStmt (blkOff : BitVec 64) : Prop :=
  ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {heap : Nat → Nat → SepProp}
    {rb rCur : MachineRegs} {outPtr remPtr : BitVec 64} {dqRem : Dfrac} {epoch : Epoch}
    {b0 : BitVec 8} {rest : List (BitVec 8)} {pa0 sa0 pn sn stn : Nat}
    {s24 s25 s11 s4 s2 s2b s3 s16 : List (BitVec 8)} {ctor : Chunk → MessagePayload spqrPolyApi},
    (ctx ⊢ CodeAtomLoaded spqrMessageDeserializeAtom pl) →
    rb.sp.toNat % 16 = 0 → 144 ≤ rb.sp.toNat → 144 ≤ stn → outPtr.toNat + 0x30 ≤ 2 ^ 64 →
    (b0 :: rest).length < 2 ^ 63 → remPtr.toNat + (b0 :: rest).length ≤ 2 ^ 64 →
    NonFrameCS22 rb rCur → rCur.x0 = outPtr → rCur.x1 = epoch → rCur.x2 = remPtr →
    rCur.x3 = BitVec.ofNat 64 (b0 :: rest).length → rCur.x8.truncate 8 = b0 →
    rCur.x29 = rb.sp - 144#64 + 0x60#64 → rCur.sp = rb.sp - 144#64 →
    DeserLens s24 s25 s11 s4 s2 s2b s3 s16 →
    (Message.deserialize spqrPolyApi epoch (b0 :: rest) = (do let (c, _) ← decode_chunk spqrPolyApi rest; .ok { epoch := epoch, payload := ctor c })) →
    (∀ (c : Chunk) (p0 p1 : List (BitVec 8)), p0.length = 1 → p1.length = 4 →
      (ptsToU64 outPtr .full epoch ∗ ptsToU8 (outPtr + 8#64) .full b0 ∗ ptsTo (outPtr + 9#64) .full p0 ∗
        ChunkOwn (outPtr + 0x0a#64) .full c ∗ ptsTo (outPtr + 0x2c#64) .full p1) ⊢ MessageOwnCt1AckByte outPtr .full { epoch := epoch, payload := ctor c }) →
    Reaches onExit (pl.atomAddr spqrMessageDeserializeAtom.id + blkOff)
      (ctx ∗ regsOwn rCur ∗ DeserFrame rb stn s24 s25 s11 s4 s2 s2b b0 s3 s16 ∗
        ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ heap pa0 sa0)
      (DeserPost heap outPtr remPtr dqRem epoch (b0 :: rest) pa0 sa0 pn sn stn rb)

set_option hygiene false in
local macro "prove_mdes_varint_blk" loopHex:num loopOff:term:max : tactic =>
  `(tactic| {
    intro onExit pl ctx _ heap rb rCur outPtr remPtr dqRem epoch b0 rest pa0 sa0 pn sn stn
      s24 s25 s11 s4 s2 s2b s3 s16 ctor hcode hsp hsp144 hstn hout48 hrem63 hremBd
      hnf hx0 hx1 hx2 hx3 hx8 hx29 hrsp hl hdes_eq hchunk_own
    have hr63 : rest.length + 1 < 2 ^ 63 := by simpa using hrem63
    have hr64 : rest.length + 1 ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hr63 (by decide))
    (conv => arg 3; arg 2; arg 1; rw [regs_eta_sp (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3) (h29 := hx29) (hsp := hrsp)])
    sym_steps; sym_branch hempty
    · have ht := congrArg BitVec.toNat (LawfulBEq.eq_of_beq (by simpa using hempty : (BitVec.ofNat 64 (rest.length + 1) == 1#64) = true))
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change rest.length + 1 = 1 at ht
      rcases List.eq_nil_of_length_eq_zero (by omega : rest.length = 0) with rfl
      cur_regs rEmpty
      exact mdes_err_epilogue (rCur := rEmpty) (paF := pa0) (saF := sa0) hcode hsp hsp144 hstn hout48 (Or.inl ⟨rfl, rfl⟩) (nonFrameCS22_step hnf) rfl (by omega) (by omega) hl (by rw [hdes_eq]; rfl)
    · have hr_pos : 1 ≤ rest.length := by
        by_contra h0; have hz : rest.length = 0 := by omega
        simp [hz] at hempty
      sym_steps to $loopHex
      let limit := Nat.min rest.length 10
      have hlim_pos : 1 ≤ limit := by simp [limit, Nat.min_def]; split <;> omega
      have hlim_le10 : limit ≤ 10 := Nat.min_le_right _ _
      have hlim_le_r : limit ≤ rest.length := Nat.min_le_left _ _
      have hloop_inv : ∀ (fuel i : Nat) (acc : BitVec 64) (rL : MachineRegs),
          fuel = limit - i → i < limit → NonFrameCS22 rb rL → rL.x0 = outPtr → rL.x1 = epoch → rL.x2 = remPtr →
          rL.x3 = BitVec.ofNat 64 (b0 :: rest).length → rL.x8.truncate 8 = b0 →
          rL.x9 = acc → rL.x10 = BitVec.ofNat 64 i → rL.x11 = BitVec.ofNat 64 (7 * i) →
          rL.x12 = BitVec.ofNat 64 limit → rL.x13 = remPtr + 1#64 →
          rL.x29 = rb.sp - 144#64 + 0x60#64 → rL.sp = rb.sp - 144#64 →
          decodeVarintLoop 0 0#64 rest = decodeVarintLoop i acc (rest.drop i) →
          Reaches onExit (pl.atomAddr spqrMessageDeserializeAtom.id + $loopOff)
            (ctx ∗ regsOwn rL ∗ DeserFrame rb stn s24 s25 s11 s4 s2 s2b b0 s3 s16 ∗
              ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ heap pa0 sa0)
            (DeserPost heap outPtr remPtr dqRem epoch (b0 :: rest) pa0 sa0 pn sn stn rb) := by
        intro fuel; induction fuel with
        | zero => intro i _ _ hfuel hlt; omega
        | succ f ih =>
          intro i acc rL hfuel hlt hnfL hx0L hx1L hx2L hx3L hx8L hx9L hx10L hx11L hx12L hx13L hx29L hrspL hdecL
          (conv => arg 3; arg 2; arg 1; rw [regs_eta_sp (h0 := hx0L) (h1 := hx1L) (h2 := hx2L) (h3 := hx3L)
            (h9 := hx9L) (h10 := hx10L) (h11 := hx11L) (h12 := hx12L) (h13 := hx13L) (h29 := hx29L) (hsp := hrspL)])
          have hi_r : i < rest.length := Nat.lt_of_lt_of_le hlt hlim_le_r
          rcases hdrop_i : rest.drop i with _ | ⟨bi, tl⟩
          · exfalso; have := congrArg List.length hdrop_i; simp at this; omega
          have htl_eq : tl = rest.drop (i + 1) := by rw [show rest.drop (i + 1) = (rest.drop i).drop 1 by rw [List.drop_drop], hdrop_i]; rfl
          have hsplit_i : ptsTo remPtr dqRem (b0 :: rest) =
              (ptsTo remPtr dqRem ((b0 :: rest).take (1 + i)) ∗ ptsTo ((remPtr + 1#64) + BitVec.ofNat 64 i) dqRem (bi :: tl)) := by
            have hcat_i : (b0 :: rest) = (b0 :: rest).take (1 + i) ++ (bi :: tl) := by
              rw [← hdrop_i, ← (by simp [Nat.add_comm 1 i] : (b0 :: rest).drop (1 + i) = rest.drop i), List.take_append_drop]
            have hcat_len := congrArg List.length hcat_i; simp only [List.length_append, List.length_cons] at hcat_len
            conv => lhs; rw [hcat_i]
            rw [ptsTo_append (by simp only [List.length_take, List.length_cons] at *; omega),
                show ((b0 :: rest).take (1 + i)).length = 1 + i by simp; omega,
                BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (1 + i) from bv_add_ofNat_eq (by omega)]
          rw [hsplit_i]
          rcases (⟨remPtr + 1#64, rfl⟩ : ∃ p, p = remPtr + 1#64) with ⟨ptr1, hptr1⟩
          rcases (⟨BitVec.ofNat 64 i, rfl⟩ : ∃ x, x = BitVec.ofNat 64 i) with ⟨idxI, hidxI⟩
          rw [← hptr1, ← hidxI]; sym_steps; rw [hptr1, hidxI]
          sep_rw [Entails.of_eq hsplit_i.symm]
          let acc' := acc ||| ((bi &&& 0x7f#8).zeroExtend 64 <<< (7 * i))
          have hacc_eq : ((BitVec.zeroExtend 64 bi &&& 0x7f#64) <<< ((BitVec.ofNat 64 (7 * i)).toNat % 64)) ||| acc = acc' :=
            varint_step_acc_eq acc bi i (Nat.lt_of_lt_of_le hlt hlim_le10)
          have hi1_eq : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := bv_add_ofNat_eq (by omega)
          have hsbfm_bi : (if bi[7] = true then 18446744073709551615#64 else 0#64)[31] = bi[7] := by cases bi[7] <;> simp
          sym_branch hhs
          · have heq_lim : i + 1 = limit := by
              try rw [hi1_eq] at hhs
              have hge : BitVec.ofNat 64 limit ≤ BitVec.ofNat 64 (i + 1) := by simpa using hhs
              rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hge; omega
            cur_regs rLim
            refine Reaches.mono_pre (P' := ctx ∗ regsOwn rLim ∗ DeserFrame rb stn s24 s25 s11 s4 s2 s2b b0 s3 s16 ∗
              ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ heap pa0 sa0) (by sep_cancel) ?_
            refine mdes_after_208 (rCur := rLim) (k := i + 1) (acc := acc') (bLast := bi) (ctor := ctor)
              hcode hsp hsp144 hstn hout48 hrem63 hremBd
              (nonFrameCS22_step hnfL) rfl rfl rfl rfl ?_ ?_ ?_ ?_ rfl rfl (by omega) (by omega) hl ?_ hdes_eq hchunk_own
            · dsimp [rLim]; first | exact hx8L | simp
            · dsimp [rLim]; exact hacc_eq
            · dsimp [rLim]; first | rfl | exact hi1_eq
            · dsimp [rLim]; change _ = bi.getLsbD 7; cases bi.getLsbD 7 <;> simp
            · rw [hdecL, hdrop_i, ← htl_eq]; exact decodeVarintLoop_at_limit heq_lim (by rw [htl_eq, List.length_drop])
          · have hlt_lim : i + 1 < limit := by
              try rw [hi1_eq] at hhs
              have hn : ¬ BitVec.ofNat 64 limit ≤ BitVec.ofNat 64 (i + 1) := by simpa using hhs
              rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn; omega
            sym_steps; sym_branch hcont_loop
            · have hb7 : bi[7] = true := hsbfm_bi.symm.trans (by simpa using hcont_loop)
              have hnz : ¬ (bi &&& 0x80#8 = 0#8) := by rw [byte_and80_zero_iff, hb7]; decide
              have hne10 : i + 1 ≠ MAX_VARINT_BYTES_LEN := by dsimp [MAX_VARINT_BYTES_LEN]; omega
              cur_regs rNext
              refine Reaches.mono_pre (P' := ctx ∗ regsOwn rNext ∗ DeserFrame rb stn s24 s25 s11 s4 s2 s2b b0 s3 s16 ∗
                ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ heap pa0 sa0) (by sep_cancel) ?_
              refine ih (i + 1) acc' rNext (by omega) hlt_lim (nonFrameCS22_step hnfL) rfl rfl rfl rfl ?_ ?_ ?_ ?_ rfl rfl rfl rfl
                (by rw [hdecL, hdrop_i]; (conv => lhs; unfold decodeVarintLoop); simp [hnz, hne10, htl_eq, acc'])
              · dsimp [rNext]; first | exact hx8L | simp
              · dsimp [rNext]; exact hacc_eq
              · dsimp [rNext]; first | rfl | exact hi1_eq
              · dsimp [rNext]; exact bv_add_ofNat_eq (by omega : 7 * i + 7 < 2 ^ 64)
            · have hf7 : bi[7] = false := hsbfm_bi.symm.trans (by simpa using hcont_loop)
              try sym_steps to 0x208
              cur_regs rExit
              refine Reaches.mono_pre (P' := ctx ∗ regsOwn rExit ∗ DeserFrame rb stn s24 s25 s11 s4 s2 s2b b0 s3 s16 ∗
                ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ heap pa0 sa0) (by sep_cancel) ?_
              refine mdes_after_208 (rCur := rExit) (k := i + 1) (acc := acc') (bLast := bi) (ctor := ctor)
                hcode hsp hsp144 hstn hout48 hrem63 hremBd
                (nonFrameCS22_step hnfL) rfl rfl rfl rfl ?_ ?_ ?_ ?_ rfl rfl (by omega) (by omega) hl ?_ hdes_eq hchunk_own
              · dsimp [rExit]; first | exact hx8L | simp
              · dsimp [rExit]; exact hacc_eq
              · dsimp [rExit]; first | rfl | exact hi1_eq
              · dsimp [rExit]; change _ = bi.getLsbD 7; cases bi.getLsbD 7 <;> simp
              · simp only [hf7, Bool.false_eq_true, ↓reduceIte]; rw [hdecL, hdrop_i, ← htl_eq]; (conv => lhs; unfold decodeVarintLoop); simp [(byte_and80_zero_iff bi).mpr hf7, acc']
      cur_regs rInit
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rInit ∗ DeserFrame rb stn s24 s25 s11 s4 s2 s2b b0 s3 s16 ∗
        ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ heap pa0 sa0) (by sep_cancel) ?_
      refine hloop_inv limit 0 0#64 rInit rfl hlim_pos (nonFrameCS22_step hnf) rfl rfl rfl rfl hx8 rfl rfl rfl ?_ rfl rfl rfl rfl
      dsimp [rInit]
      have hsub1 : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
            show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hsub1]; simpa using min10_bv_eq (n := rest.length) (by omega) })

set_option maxHeartbeats 400000 in private theorem mdes_blk_40 : MdesVarintBlkStmt 0x40#64 := by prove_mdes_varint_blk 0x64 0x64#64
set_option maxHeartbeats 400000 in private theorem mdes_blk_c4 : MdesVarintBlkStmt 0xc4#64 := by prove_mdes_varint_blk 0xe8 0xe8#64
set_option maxHeartbeats 400000 in private theorem mdes_blk_11c : MdesVarintBlkStmt 0x11c#64 := by prove_mdes_varint_blk 0x140 0x140#64
set_option maxHeartbeats 400000 in private theorem mdes_blk_16c : MdesVarintBlkStmt 0x16c#64 := by prove_mdes_varint_blk 0x190 0x190#64
set_option maxHeartbeats 400000 in private theorem mdes_blk_1bc : MdesVarintBlkStmt 0x1bc#64 := by prove_mdes_varint_blk 0x1e0 0x1e0#64

/-! ## 2. Invalid-Tag Formatting Path & Top-Level `Message::deserialize` Contracts -/

set_option maxHeartbeats 400000 in
private theorem mdes_invalid_tag_2bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hpl : SpqrMsgFmtPlacement pl)
    {rb rCur : MachineRegs} {outPtr remPtr : BitVec 64} {dqRem : Dfrac} {epoch : Epoch}
    {b0 : BitVec 8} {rest : List (BitVec 8)} {pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat}
    {s24 s25 s11 s4 s2 s2b s3 s16 : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageDeserializeAtom pl)
    (hfmt : ∀ argsPtr valPtr sretFmtPtr val pa sa, AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id) argsPtr valPtr sretFmtPtr .full val pa sa fmtPN fmtSN fmtStN))
    (hdealloc : ∀ fmtPtr cap pa sa, AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block fmtPtr cap pa sa deallocStN))
    (hsp : rb.sp.toNat % 16 = 0) (hsp144 : 144 ≤ rb.sp.toNat) (hout48 : outPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hpa0 : fmtPN ≤ pa0) (hsa0 : fmtSN ≤ sa0)
    (hnf : NonFrameCS22 rb rCur) (hx0 : rCur.x0 = outPtr) (hx1 : rCur.x1 = epoch)
    (hx2 : rCur.x2 = remPtr) (hx3 : rCur.x3 = BitVec.ofNat 64 (b0 :: rest).length)
    (hx29 : rCur.x29 = rb.sp - 144#64 + 0x60#64) (hrsp : rCur.sp = rb.sp - 144#64)
    (hl : DeserLens s24 s25 s11 s4 s2 s2b s3 s16)
    (hdes : Message.deserialize spqrPolyApi epoch (b0 :: rest) = .error .msgDecode) :
    let stn := 144 + Nat.max fmtStN deallocStN
    Reaches onExit (pl.atomAddr spqrMessageDeserializeAtom.id + 0x2bc#64)
      (ctx ∗ regsOwn rCur ∗ DeserFrame rb stn s24 s25 s11 s4 s2 s2b b0 s3 s16 ∗
        ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa0 sa0)
      (DeserPost m.Heap outPtr remPtr dqRem epoch (b0 :: rest) pa0 sa0 fmtPN fmtSN stn rb) := by
  intro stn; have hstn : 144 ≤ stn := Nat.le_add_right 144 _
  have ⟨hsp0_16, hsp0_nw⟩ := sp_sub_aligned hsp hsp144 (by decide)
  (conv => arg 3; arg 2; arg 1; rw [regs_eta_sp (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3) (h29 := hx29) (hsp := hrsp)])
  unfold DeserFrame
  have hf24_16 : (ptsTo (rb.sp - 144#64 + 8#64) .full s24 ∗ ptsTo (rb.sp - 144#64 + 0x50#64) .full s16) ⊢
      |==> (ptsToUninit (rb.sp - 144#64 + 8#64) 24 ∗ ptsToUninit (rb.sp - 144#64 + 0x50#64) 16) :=
    bupd_sepConj (forget_ptsTo _ _ hl.h24) (forget_ptsTo _ _ hl.h16)
  let frame1 := StackBelow (rb.sp - 144#64) (Nat.max fmtStN deallocStN) ∗ ptsToUninit (rb.sp - 144#64) 8 ∗
    ptsTo (rb.sp - 144#64 + 0x20#64) .full s25 ∗ ptsTo (rb.sp - 144#64 + 0x39#64) .full s11 ∗
    ptsTo (rb.sp - 144#64 + 0x44#64) .full s4 ∗ ptsTo (rb.sp - 144#64 + 0x48#64) .full s2 ∗
    ptsTo (rb.sp - 144#64 + 0x4a#64) .full s2b ∗ ptsToU8 (rb.sp - 144#64 + 0x4c#64) .full b0 ∗
    ptsTo (rb.sp - 144#64 + 0x4d#64) .full s3 ∗
    ptsTo (rb.sp - 144#64 + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 144#64 + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
    ptsTo (rb.sp - 144#64 + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
    ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa0 sa0
  refine reaches_bupd_from_2nd (rest' := ptsToUninit (rb.sp - 144#64 + 8#64) 24 ∗ ptsToUninit (rb.sp - 144#64 + 0x50#64) 16 ∗ frame1) ?_ ?_
  · rw [show stn - 144 = Nat.max fmtStN deallocStN by dsimp [stn]; omega]
    exact bupd_with_frame (frame := frame1) hf24_16 (by dsimp [frame1, ptsToU8]; sep_perm) (by dsimp [frame1, ptsToU8]; sep_perm)
  dsimp only [frame1]
  have hven2ec := hpl.ven_mdes_2ec; have hven328 := hpl.ven_mdes_328
  have hm50 : (rb.sp - 144#64 + 0x60#64) - 0x10#64 = rb.sp - 144#64 + 0x50#64 := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  have hm4c : (rb.sp - 144#64 + 0x60#64) - 0x14#64 = rb.sp - 144#64 + 0x4c#64 := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  sym_steps; try rw [hm4c]; try rw [hm50]
  have hargs_al : (rb.sp - 144#64 + 0x50#64).toNat % 8 = 0 ∧ (rb.sp - 144#64 + 0x50#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x50#64 : BitVec 64).toNat = 80 from rfl, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; omega
  have hsret_al : (rb.sp - 144#64 + 8#64).toNat % 8 = 0 ∧ (rb.sp - 144#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; omega
  have hval_bd : (rb.sp - 144#64 + 0x4c#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x4c#64 : BitVec 64).toNat = 76 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hf_call := hfmt (rb.sp - 144#64 + 0x50#64) (rb.sp - 144#64 + 0x4c#64) (rb.sp - 144#64 + 8#64) b0 pa0 sa0
  sym_call hf_call; apply with_nf22 (nonFrameCS22_call hnf (by assumption)); intro hnf_fmt
  (conv => arg 3; simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right])
  refine Reaches.exists_left fun fmtBytes => Reaches.exists_left fun pa1 => Reaches.exists_left fun sa1 => ?_
  (conv => arg 3; simp only [Carbon.sepConj_assoc]); refine reaches_pull_pure_4 fun ⟨hpa1, hsa1⟩ => ?_
  conv => arg 3; dsimp only [SpqrByteVecOwn]; simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
  refine Reaches.exists_left fun cap => Reaches.exists_left fun fmtPtr => ?_
  (conv => arg 3; simp only [Carbon.sepConj_assoc]); refine reaches_pull_pure_4 fun ⟨_, hfmt_le, hcap63, hfmt_ne, hfmt_bd⟩ => ?_
  rw [BitVec.add_assoc (rb.sp - 144#64) 8#64 8#64, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      BitVec.add_assoc (rb.sp - 144#64) 8#64 16#64, show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl]
  have hmerge_hdr : (ptsToU64 (rb.sp - 144#64 + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (rb.sp - 144#64 + 16#64) .full fmtPtr ∗ ptsToU64 (rb.sp - 144#64 + 24#64) .full (BitVec.ofNat 64 fmtBytes.length)) =
      ptsTo (rb.sp - 144#64 + 8#64) .full (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 fmtPtr ++ leBytes64 (BitVec.ofNat 64 fmtBytes.length)) := by
    rw [← Carbon.sepConj_assoc, show rb.sp - 144#64 + 16#64 = (rb.sp - 144#64 + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl, ptsToU64_pair_eq _ _ _,
        show rb.sp - 144#64 + 24#64 = (rb.sp - 144#64 + 8#64) + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 fmtPtr).length by rw [BitVec.add_assoc]; rfl]
    dsimp only [ptsToU64]; exact (ptsTo_append (by simp [Arm64.leBytes64])).symm
  sym_steps; sym_branch hcap0
  · have hc0 : cap = 0 := by
      have ht := congrArg BitVec.toNat (LawfulBEq.eq_of_beq (by simpa using hcap0 : (BitVec.ofNat 64 cap == 0#64) = true))
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change cap = 0 at ht; exact ht
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    cur_regs rCap0
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rCap0 ∗
        DeserFrame rb stn (leBytes64 0#64 ++ leBytes64 fmtPtr ++ leBytes64 (BitVec.ofNat 64 fmtBytes.length)) s25 s11 s4 s2 s2b b0 s3
          (leBytes64 (rb.sp - 144#64 + 0x4c#64) ++ leBytes64 (pl.symAddr extDisplayU8Sym)) ∗
        ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa1 sa1)
      (by unfold DeserFrame; rw [show stn - 144 = Nat.max fmtStN deallocStN by dsimp [stn]; omega]; sep_rw [Entails.of_eq hmerge_hdr]; dsimp [ptsToU8]; sep_cancel) ?_
    exact mdes_err_epilogue hcode hsp hsp144 hstn hout48 (Or.inr ⟨rfl, rfl⟩)
      (nonFrameCS22_step hnf_fmt) rfl hpa1 hsa1
      ⟨by simp [Arm64.leBytes64], hl.h25, hl.h11, hl.h4, hl.h2, hl.h2b, hl.h3, by simp [Arm64.leBytes64]⟩ hdes
  · have hc_ne0 : cap ≠ 0 := by intro hc; subst hc; simp at hcap0
    simp only [hc_ne0, ↓reduceIte]; sym_steps; sym_branch hcmn; swap
    · exfalso; have ⟨hne_add, _⟩ := cap_ne_niche hcap63; simp [hne_add] at hcmn
    · sym_steps
      have hforget_fmt : (ptsTo fmtPtr .full fmtBytes ∗ ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (cap - fmtBytes.length)) ⊢ |==> ptsToUninit fmtPtr cap :=
        Entails.trans (Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full fmtPtr fmtBytes)) (bupd_frame_r _ _))
          (Carbon.bupd_mono (by rw [← ptsToUninit_add (m := fmtBytes.length) (n := cap - fmtBytes.length) (by omega), show fmtBytes.length + (cap - fmtBytes.length) = cap by omega]; exact Entails.rfl))
      let frame2 := StackBelow (rb.sp - 144#64) (Nat.max fmtStN deallocStN) ∗
        ptsToUninit (rb.sp - 144#64) 8 ∗ ptsToU64 (rb.sp - 144#64 + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (rb.sp - 144#64 + 16#64) .full fmtPtr ∗ ptsToU64 (rb.sp - 144#64 + 24#64) .full (BitVec.ofNat 64 fmtBytes.length) ∗
        ptsTo (rb.sp - 144#64 + 0x20#64) .full s25 ∗ ptsTo (rb.sp - 144#64 + 0x39#64) .full s11 ∗
        ptsTo (rb.sp - 144#64 + 0x44#64) .full s4 ∗ ptsTo (rb.sp - 144#64 + 0x48#64) .full s2 ∗
        ptsTo (rb.sp - 144#64 + 0x4a#64) .full s2b ∗ ptsToU8 (rb.sp - 144#64 + 0x4c#64) .full b0 ∗
        ptsTo (rb.sp - 144#64 + 0x4d#64) .full s3 ∗
        ptsTo (rb.sp - 144#64 + 0x50#64) .full (leBytes64 (rb.sp - 144#64 + 0x4c#64) ++ leBytes64 (pl.symAddr extDisplayU8Sym)) ∗
        ptsTo (rb.sp - 144#64 + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 144#64 + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 144#64 + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ m.Block fmtPtr cap ∗ m.Heap pa1 sa1
      refine reaches_bupd_from_2nd (rest' := ptsToUninit fmtPtr cap ∗ frame2) ?_ ?_
      · exact bupd_with_frame (frame := frame2) hforget_fmt (by dsimp [frame2, ptsToU8, ptsToU64]; sep_perm) Entails.rfl
      dsimp only [frame2]
      have hd_call := hdealloc fmtPtr cap pa1 sa1; sym_call hd_call; apply with_nf22 (nonFrameCS22_call hnf_fmt (by assumption)); intro hnf_dl
      cur_regs rDl
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rDl ∗
          DeserFrame rb stn (leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 fmtPtr ++ leBytes64 (BitVec.ofNat 64 fmtBytes.length)) s25 s11 s4 s2 s2b b0 s3
            (leBytes64 (rb.sp - 144#64 + 0x4c#64) ++ leBytes64 (pl.symAddr extDisplayU8Sym)) ∗
          ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap _ sa1)
        (by unfold DeserFrame; rw [show stn - 144 = Nat.max fmtStN deallocStN by dsimp [stn]; omega]; sep_rw [Entails.of_eq hmerge_hdr]; dsimp [ptsToU8]; sep_cancel) ?_
      exact mdes_err_epilogue hcode hsp hsp144 hstn hout48 (Or.inr ⟨rfl, rfl⟩)
        hnf_dl rfl (by omega) hsa1
        ⟨by simp [Arm64.leBytes64], hl.h25, hl.h11, hl.h4, hl.h2, hl.h2b, hl.h3, by simp [Arm64.leBytes64]⟩ hdes

set_option hygiene false in
local macro "mdes_chunk_tag" blkHex:num b0Lit:term:max blkThm:ident ctorTm:term:max s24Prf:term:max : tactic =>
  `(tactic| {
    sym_steps to $blkHex; cur_regs rTag
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rTag ∗ DeserFrame rb stn _ s25 s11 s4 s2 s2b $b0Lit s3 s16 ∗
        ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem ($b0Lit :: rest) ∗ m.Heap pa0 sa0)
      (by unfold DeserFrame; sep_cancel) ?_
    refine $blkThm (ctor := ($ctorTm : Chunk → MessagePayload spqrPolyApi)) hcode hsp hsp144 hstn
      hout48 hrem63 hremBd {} rfl rfl rfl rfl rfl rfl rfl ⟨$s24Prf, hs25, hs11, hs4, hs2, hs2b, hs3, hs16⟩
      (by simp [Message.deserialize, MessageType.tryFromU8]; rfl) ?_
    intro c p0 p1 hp0 hp1; unfold MessageOwnCt1AckByte MessageOwn; dsimp only
    refine pure_sepConj_intro_left hout48 (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro (fun p0 => ∃ₛ p1, ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (outPtr + 8#64) .full $b0Lit ∗ ptsTo (outPtr + 9#64) .full p0 ∗ ChunkOwn (outPtr + 0x0a#64) .full c ∗ ptsTo (outPtr + 0x2c#64) .full p1) p0)
    refine Entails.trans ?_ (sepExists_intro (fun p1 => ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (outPtr + 8#64) .full $b0Lit ∗ ptsTo (outPtr + 9#64) .full p0 ∗ ChunkOwn (outPtr + 0x0a#64) .full c ∗ ptsTo (outPtr + 0x2c#64) .full p1) p1)
    exact pure_sepConj_intro_left ⟨hp0, hp1⟩ (by sep_perm) })

set_option maxHeartbeats 400000 in
/-- Verification of `Message::deserialize` (`spqrMessageDeserializeAtom`) with the tightened
`.ct1Ack` `[outPtr + 9] = 1#8` postcondition (`messageDeserializeCt1AckByteSpec`). -/
theorem spqr_message_deserialize_atom_ct1AckByte_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hpl : SpqrMsgFmtPlacement pl)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8))
    (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageDeserializeAtom pl)
    (hfmt : ∀ argsPtr valPtr sretFmtPtr val pa sa, AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id) argsPtr valPtr sretFmtPtr .full val pa sa fmtPN fmtSN fmtStN))
    (hdealloc : ∀ fmtPtr cap pa sa, AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block fmtPtr cap pa sa deallocStN)) :
    AbiCallOk onExit (pl.atomAddr spqrMessageDeserializeAtom.id) ctx
      (messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN (144 + Nat.max fmtStN deallocStN)) := by
  let stn := 144 + Nat.max fmtStN deallocStN; have hstn : 144 ≤ stn := Nat.le_add_right 144 _
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [messageDeserializeCt1AckByteSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hx3, _, _, hout48, hrem63, hremNe, hpa0, hsa0⟩ => ?_
  (conv => arg 3; arg 2; arg 1; rw [regs_eta_sp (h0 := hx0) (h1 := hx1) (h2 := hx2) (h3 := hx3)])
  rcases rem with _ | ⟨b0, rest⟩
  · refine reaches_materialize_4th outPtr 48 fun sInit hs48 => ?_
    refine reaches_bupd_from_2nd (Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ (uninit48_split_err outPtr sInit hs48 hout48)) (bupd_frame_r _ _))) (bupd_frame_l _ _)) ?_
    sym_steps; sym_ret
    have hpack := pack_msgDecode_err outPtr hout48 (sInit.take 8) ((sInit.drop 9).take 7) ((sInit.drop 17).take 23) (sInit.drop 40)
      (by simp [hs48]) (by simp [hs48]) (by simp [hs48]) (by simp [hs48])
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro (fun pa' => ∃ₛ sa', ⌜pa0 - fmtPN ≤ pa' ∧ sa0 - fmtSN ≤ sa'⌝ ∗ MessageDeserializeOutOwnCt1AckByte outPtr .full (.error .msgDecode) ∗ ptsTo remPtr dqRem [] ∗ m.Heap pa' sa') pa0)
    refine Entails.trans ?_ (sepExists_intro (fun sa' => ⌜pa0 - fmtPN ≤ pa0 ∧ sa0 - fmtSN ≤ sa'⌝ ∗ MessageDeserializeOutOwnCt1AckByte outPtr .full (.error .msgDecode) ∗ ptsTo remPtr dqRem [] ∗ m.Heap pa0 sa') sa0)
    refine Entails.trans ?_ (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl); sep_rw [hpack]; sep_cancel
  · have ⟨_, hremBd⟩ := hremNe (List.cons_ne_nil b0 rest)
    sym_branch hcbz
    · exfalso
      have ht := congrArg BitVec.toNat (LawfulBEq.eq_of_beq (by simpa using hcbz : (BitVec.ofNat 64 (b0 :: rest).length == 0#64) = true))
      simp only [List.length_cons] at hrem63 ht; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change rest.length + 1 = 0 at ht; omega
    sym_stack_alloc 144; have hsp144 : 144 ≤ rb.sp.toNat := by assumption
    have ⟨_, hsp0_nw⟩ := sp_sub_aligned hsp hsp144 (by decide)
    have hu144 : ptsToUninit (rb.sp - 144#64) 144 =
        (ptsToUninit (rb.sp - 144#64) 8 ∗ ptsToUninit (rb.sp - 144#64 + 8#64) 88 ∗
          ptsToUninit (rb.sp - 144#64 + 0x60#64) 16 ∗ ptsToUninit (rb.sp - 144#64 + 0x70#64) 16 ∗
          ptsToUninit (rb.sp - 144#64 + 0x80#64) 16) := by
      change ptsToUninit (rb.sp - 144#64) (8 + (88 + (16 + (16 + 16)))) = _
      rw [ptsToUninit_add (addr := rb.sp - 144#64) (m := 8) (n := 88 + (16 + (16 + 16))) (by decide),
          ptsToUninit_add (addr := rb.sp - 144#64 + 8#64) (m := 88) (n := 16 + (16 + 16)) (by decide),
          BitVec.add_assoc (rb.sp - 144#64) 8#64 88#64, show (8#64 : BitVec 64) + 88#64 = 0x60#64 from rfl,
          ptsToUninit_add (addr := rb.sp - 144#64 + 0x60#64) (m := 16) (n := 16 + 16) (by decide),
          BitVec.add_assoc (rb.sp - 144#64) 0x60#64 16#64, show (0x60#64 : BitVec 64) + 16#64 = 0x70#64 from rfl,
          ptsToUninit_add (addr := rb.sp - 144#64 + 0x70#64) (m := 16) (n := 16) (by decide),
          BitVec.add_assoc (rb.sp - 144#64) 0x70#64 16#64, show (0x70#64 : BitVec 64) + 16#64 = 0x80#64 from rfl]
    rw [hu144]; cur_regs rEntry
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rEntry ∗ StackBelow (rb.sp - 144#64) (144 + fmtStN.max deallocStN - 144) ∗
        ptsToUninit (rb.sp - 144#64) 8 ∗ ptsToUninit (rb.sp - 144#64 + 8#64) 88 ∗
        (ptsToUninit (rb.sp - 144#64 + 0x60#64) 16 ∗ ptsToUninit (rb.sp - 144#64 + 0x70#64) 16 ∗
          ptsToUninit (rb.sp - 144#64 + 0x80#64) 16 ∗ ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa0 sa0))
      (by dsimp [rEntry]; sep_perm) ?_
    refine reaches_materialize_5th (rb.sp - 144#64 + 8#64) 88 fun stk88 hstk88 => ?_
    let s24 := stk88.take 24; let s25 := (stk88.drop 24).take 25; let s11 := (stk88.drop 49).take 11
    let s4 := (stk88.drop 60).take 4; let s2 := (stk88.drop 64).take 2; let s2b := (stk88.drop 66).take 2
    let bOld := (stk88.drop 68).take 1; let s3 := (stk88.drop 69).take 3; let s16 := stk88.drop 72
    have hsplit88 : ptsTo (rb.sp - 144#64 + 8#64) .full stk88 ⊢ |==>
        (ptsTo (rb.sp - 144#64 + 8#64) .full s24 ∗ ptsTo (rb.sp - 144#64 + 0x20#64) .full s25 ∗
          ptsTo (rb.sp - 144#64 + 0x39#64) .full s11 ∗ ptsTo (rb.sp - 144#64 + 0x44#64) .full s4 ∗
          ptsTo (rb.sp - 144#64 + 0x48#64) .full s2 ∗ ptsTo (rb.sp - 144#64 + 0x4a#64) .full s2b ∗
          ptsToUninit (rb.sp - 144#64 + 0x4c#64) 1 ∗ ptsTo (rb.sp - 144#64 + 0x4d#64) .full s3 ∗
          ptsTo (rb.sp - 144#64 + 0x50#64) .full s16) := by
      have hcat : stk88 = s24 ++ (s25 ++ (s11 ++ (s4 ++ (s2 ++ (s2b ++ (bOld ++ (s3 ++ s16))))))) := by
        simp only [s24, s25, s11, s4, s2, s2b, bOld, s3, s16]
        conv => lhs; rw [← List.take_append_drop 24 stk88, take_drop_split stk88 24 25, take_drop_split stk88 49 11,
          take_drop_split stk88 60 4, take_drop_split stk88 64 2, take_drop_split stk88 66 2, take_drop_split stk88 68 1, take_drop_split stk88 69 3]
      conv => lhs; rw [hcat]
      rw [ptsTo_append (by simp [s24, s25, s11, s4, s2, s2b, bOld, s3, s16, hstk88]), show s24.length = 24 by simp [s24, hstk88], BitVec.add_assoc, show (8#64 : BitVec 64) + 24#64 = 0x20#64 from rfl,
          ptsTo_append (by simp [s25, s11, s4, s2, s2b, bOld, s3, s16, hstk88]), show s25.length = 25 by simp [s25, hstk88], BitVec.add_assoc, show (0x20#64 : BitVec 64) + 25#64 = 0x39#64 from rfl,
          ptsTo_append (by simp [s11, s4, s2, s2b, bOld, s3, s16, hstk88]), show s11.length = 11 by simp [s11, hstk88], BitVec.add_assoc, show (0x39#64 : BitVec 64) + 11#64 = 0x44#64 from rfl,
          ptsTo_append (by simp [s4, s2, s2b, bOld, s3, s16, hstk88]), show s4.length = 4 by simp [s4, hstk88], BitVec.add_assoc, show (0x44#64 : BitVec 64) + 4#64 = 0x48#64 from rfl,
          ptsTo_append (by simp [s2, s2b, bOld, s3, s16, hstk88]), show s2.length = 2 by simp [s2, hstk88], BitVec.add_assoc, show (0x48#64 : BitVec 64) + 2#64 = 0x4a#64 from rfl,
          ptsTo_append (by simp [s2b, bOld, s3, s16, hstk88]), show s2b.length = 2 by simp [s2b, hstk88], BitVec.add_assoc, show (0x4a#64 : BitVec 64) + 2#64 = 0x4c#64 from rfl,
          ptsTo_append (by simp [bOld, s3, s16, hstk88]), show bOld.length = 1 by simp [bOld, hstk88], BitVec.add_assoc, show (0x4c#64 : BitVec 64) + 1#64 = 0x4d#64 from rfl,
          ptsTo_append (by simp [s3, s16, hstk88]), show s3.length = 3 by simp [s3, hstk88], BitVec.add_assoc, show (0x4d#64 : BitVec 64) + 3#64 = 0x50#64 from rfl]
      exact bupd_sepConj (bupd_intro _) (bupd_sepConj (bupd_intro _) (bupd_sepConj (bupd_intro _)
        (bupd_sepConj (bupd_intro _) (bupd_sepConj (bupd_intro _) (bupd_sepConj (bupd_intro _)
          (bupd_sepConj (forget_ptsTo (n := 1) _ bOld (by simp [bOld, hstk88])) (bupd_intro _)))))))
    refine reaches_bupd_from_2nd (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hsplit88) (bupd_frame_r _ _))))
      (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))) ?_
    have hs24 : s24.length = 24 := by simp [s24, hstk88]
    have hs25 : s25.length = 25 := by simp [s25, hstk88]
    have hs11 : s11.length = 11 := by simp [s11, hstk88]
    have hs4 : s4.length = 4 := by simp [s4, hstk88]
    have hs2 : s2.length = 2 := by simp [s2, hstk88]
    have hs2b : s2b.length = 2 := by simp [s2b, hstk88]
    have hs3 : s3.length = 3 := by simp [s3, hstk88]
    have hs16 : s16.length = 16 := by simp [s16, hstk88]
    by_cases hb7 : 7 ≤ b0.toNat
    · have hb_lt256 : b0.toNat < 256 := b0.isLt
      have hb0_z32 : (b0.zeroExtend 32).toNat = b0.toNat := by simp; omega
      sym_steps; sym_branch hge5; swap
      · exfalso; have hn : ¬ (5#32 ≤ b0.zeroExtend 32) := by simpa using hge5
        rw [BitVec.le_def, hb0_z32] at hn; change ¬ (5 ≤ b0.toNat) at hn; omega
      · sym_steps; sym_branch hgt6; swap
        · exfalso; have hn : ¬ (1#32 < b0.zeroExtend 32 - 5#32) := by simpa using hgt6
          rw [BitVec.lt_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hb0_z32]; exact Nat.le_trans (by decide) hb7), hb0_z32] at hn
          change ¬ (1 < b0.toNat - 5) at hn; omega
        · have htry : MessageType.tryFromU8 b0 = Option.none := by
            unfold MessageType.tryFromU8
            have hne : ∀ k : BitVec 8, k.toNat < 7 → (b0 == k) = false := fun k hk => by
              cases h : (b0 == k) <;> [rfl; (exfalso; have := congrArg BitVec.toNat (LawfulBEq.eq_of_beq h); omega)]
            simp [hne 0#8 (by decide), hne 1#8 (by decide), hne 2#8 (by decide), hne 3#8 (by decide), hne 4#8 (by decide), hne 5#8 (by decide), hne 6#8 (by decide)]
          cur_regs rInv
          refine Reaches.mono_pre (P' := ctx ∗ regsOwn rInv ∗ DeserFrame rb stn _ s25 s11 s4 s2 s2b b0 s3 s16 ∗
              ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (b0 :: rest) ∗ m.Heap pa0 sa0)
            (by unfold DeserFrame; simp only [trunc8_zext64]; sep_cancel) ?_
          exact mdes_invalid_tag_2bc m hpl (rCur := rInv) hcode hfmt hdealloc hsp hsp144 hout48 hpa0 hsa0 {} rfl rfl rfl rfl rfl rfl
            ⟨hs24, hs25, hs11, hs4, hs2, hs2b, hs3, hs16⟩
            (by simp [Message.deserialize, htry])
    · let u0 := s25.take 16; let u1 := s25.drop 9
      have hu0 : u0.length = 16 := by simp [u0, hs25]
      have hu1 : u1.length = 16 := by simp [u1, hs25]
      have hu_ov : u0.drop 9 = u1.take 7 := by simp only [u0, u1, List.drop_take]
      have hu_cat : u0.take 9 ++ u1 = s25 := by simp [u0, u1, List.take_take, List.take_append_drop]
      have hm38 : ∀ (bMid : BitVec 8) (idx16 : BitVec 16) (p1 : List (BitVec 8)), p1.length = 4 →
          (ptsTo (outPtr + 0x0a#64) .full (s4 ++ (s2 ++ ([bMid] ++ (u0.take 9 ++ u1)))) ∗
            ptsToU16 (outPtr + 0x2a#64) .full idx16 ∗ ptsTo (outPtr + 0x2c#64) .full p1) =
          ptsTo (outPtr + 0x0a#64) .full (((s4 ++ (s2 ++ ([bMid] ++ (u0.take 9 ++ u1)))) ++ leBytes16 idx16) ++ p1) := by
        intro bMid idx16 p1 hp1; dsimp [ptsToU16]
        let mid32 := s4 ++ (s2 ++ ([bMid] ++ (u0.take 9 ++ u1)))
        have hm32 : mid32.length = 32 := by simp [mid32, hs4, hs2, hu0, hu1]
        change (ptsTo (outPtr + 0x0a#64) .full mid32 ∗ ptsTo (outPtr + 0x2a#64) .full (leBytes16 idx16) ∗ ptsTo (outPtr + 0x2c#64) .full p1) =
          ptsTo (outPtr + 0x0a#64) .full ((mid32 ++ leBytes16 idx16) ++ p1)
        conv => rhs; rw [ptsTo_append (by simp [hm32, hp1, Arm64.leBytes16]), show (mid32 ++ leBytes16 idx16).length = 34 by simp [hm32, Arm64.leBytes16],
          BitVec.add_assoc, show (0x0a#64 : BitVec 64) + 34#64 = 0x2c#64 from rfl,
          ptsTo_append (by simp [hm32, Arm64.leBytes16]), show mid32.length = 32 from hm32,
          BitVec.add_assoc, show (0x0a#64 : BitVec 64) + 32#64 = 0x2a#64 from rfl]
        simp only [Carbon.sepConj_assoc]
      rcases (by omega : b0.toNat = 0 ∨ b0.toNat = 1 ∨ b0.toNat = 2 ∨ b0.toNat = 3 ∨ b0.toNat = 4 ∨ b0.toNat = 5 ∨ b0.toNat = 6) with
        ht0 | ht1 | ht2 | ht3 | ht4 | ht5 | ht6
      · rcases BitVec.eq_of_toNat_eq (y := 0#8) ht0 with rfl; sym_steps to 0x24c; cur_regs rT0
        refine Reaches.mono_pre (P' := ctx ∗ regsOwn rT0 ∗ DeserFrame rb stn _ (u0.take 9 ++ u1) s11 s4 s2 s2b 0#8 s3 s16 ∗
            ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (0#8 :: rest) ∗ m.Heap pa0 sa0)
          (by unfold DeserFrame; rw [hu_cat]; sep_cancel) ?_
        refine mdes_ok_24c (rCur := rT0) (tag8 := 0#8) hcode hsp hsp144 hstn hout48 {} rfl rfl rfl rfl rfl hu0 hu1 hu_ov
          ⟨hs24, by rw [hu_cat]; exact hs25, hs11, hs4, hs2, hs2b, hs3, hs16⟩
          (by simp [Message.deserialize, MessageType.tryFromU8]; rfl) ?_
        intro p1 hp1; unfold MessageOwnCt1AckByte MessageOwn; dsimp only
        let tail39 := 1#8 :: (((s4 ++ (s2 ++ ([rT0.x10.truncate 8] ++ (u0.take 9 ++ u1)))) ++ leBytes16 (rT0.x9.truncate 16)) ++ p1)
        have hm39 : (ptsTo (outPtr + 9#64) .full [1#8] ∗
            (ptsTo (outPtr + 0x0a#64) .full (s4 ++ (s2 ++ ([rT0.x10.truncate 8] ++ (u0.take 9 ++ u1)))) ∗
              ptsToU16 (outPtr + 0x2a#64) .full (rT0.x9.truncate 16) ∗ ptsTo (outPtr + 0x2c#64) .full p1)) =
            ptsTo (outPtr + 9#64) .full tail39 := by
          rw [hm38 (rT0.x10.truncate 8) (rT0.x9.truncate 16) p1 hp1, show outPtr + 0x0a#64 = (outPtr + 9#64) + 1#64 by rw [BitVec.add_assoc]; rfl]
          exact (ptsTo_append (by simp [hs4, hs2, hu0, hu1, hp1, Arm64.leBytes16])).symm
        sep_rw [Entails.of_eq hm39]; refine Entails.trans ?_ (pure_sepConj_intro_left hout48 Entails.rfl)
        have hex0 : (ptsToU8 (outPtr + 8#64) .full 0#8 ∗ ptsTo (outPtr + 9#64) .full tail39) ⊢
            ∃ₛ t : List (BitVec 8), ⌜t.length = 39⌝ ∗ ptsToU8 (outPtr + 8#64) .full 0#8 ∗ ptsTo (outPtr + 9#64) .full t :=
          Entails.trans (pure_sepConj_intro_left (by simp [tail39, hs4, hs2, hu0, hu1, hp1, Arm64.leBytes16]) (by sep_perm))
            (sepExists_intro (fun t => ⌜t.length = 39⌝ ∗ ptsToU8 (outPtr + 8#64) .full 0#8 ∗ ptsTo (outPtr + 9#64) .full t) tail39)
        sep_rw [hex0]; sep_perm
      · rcases BitVec.eq_of_toNat_eq (y := 1#8) ht1 with rfl; mdes_chunk_tag 0xc4 1#8 mdes_blk_c4 (@MessagePayload.hdr spqrPolyApi) hs24
      · rcases BitVec.eq_of_toNat_eq (y := 2#8) ht2 with rfl; mdes_chunk_tag 0x16c 2#8 mdes_blk_16c (@MessagePayload.ek spqrPolyApi) hs24
      · rcases BitVec.eq_of_toNat_eq (y := 3#8) ht3 with rfl; mdes_chunk_tag 0x40 3#8 mdes_blk_40 (@MessagePayload.ekCt1Ack spqrPolyApi) hs24
      · rcases BitVec.eq_of_toNat_eq (y := 4#8) ht4 with rfl; sym_steps to 0x24c; cur_regs rT4
        refine Reaches.mono_pre (P' := ctx ∗ regsOwn rT4 ∗ DeserFrame rb stn _ (u0.take 9 ++ u1) s11 s4 s2 s2b 4#8 s3 s16 ∗
            ptsToUninit outPtr 0x30 ∗ ptsTo remPtr dqRem (4#8 :: rest) ∗ m.Heap pa0 sa0)
          (by unfold DeserFrame; rw [hu_cat]; sep_cancel) ?_
        refine mdes_ok_24c (rCur := rT4) (tag8 := 4#8) hcode hsp hsp144 hstn hout48 {} rfl rfl rfl rfl rfl hu0 hu1 hu_ov
          ⟨hs24, by rw [hu_cat]; exact hs25, hs11, hs4, hs2, hs2b, hs3, hs16⟩
          (by simp [Message.deserialize, MessageType.tryFromU8]; rfl) ?_
        intro p1 hp1; unfold MessageOwnCt1AckByte; simp only [↓reduceIte]
        let tail38 := ((s4 ++ (s2 ++ ([rT4.x10.truncate 8] ++ (u0.take 9 ++ u1)))) ++ leBytes16 (rT4.x9.truncate 16)) ++ p1
        sep_rw [Entails.of_eq (hm38 (rT4.x10.truncate 8) (rT4.x9.truncate 16) p1 hp1)]
        refine Entails.trans ?_ (pure_sepConj_intro_left hout48 Entails.rfl)
        have hex4 : (ptsToU8 (outPtr + 8#64) .full 4#8 ∗ ptsTo (outPtr + 9#64) .full [1#8] ∗ ptsTo (outPtr + 0x0a#64) .full tail38) ⊢
            ∃ₛ t : List (BitVec 8), ⌜t.length = 38⌝ ∗ ptsToU8 (outPtr + 8#64) .full 4#8 ∗ ptsToU8 (outPtr + 9#64) .full 1#8 ∗ ptsTo (outPtr + 0x0a#64) .full t :=
          Entails.trans (pure_sepConj_intro_left (by simp [tail38, hs4, hs2, hu0, hu1, hp1, Arm64.leBytes16]) (by dsimp [ptsToU8]; sep_perm))
            (sepExists_intro (fun t => ⌜t.length = 38⌝ ∗ ptsToU8 (outPtr + 8#64) .full 4#8 ∗ ptsToU8 (outPtr + 9#64) .full 1#8 ∗ ptsTo (outPtr + 0x0a#64) .full t) tail38)
        sep_rw [hex4]; sep_perm
      · rcases BitVec.eq_of_toNat_eq (y := 5#8) ht5 with rfl
        mdes_chunk_tag 0x11c 5#8 mdes_blk_11c (@MessagePayload.ct1 spqrPolyApi) (by unfold Carbon.Pure.writeSlice; simp [List.length_append, hs24])
      · rcases BitVec.eq_of_toNat_eq (y := 6#8) ht6 with rfl
        mdes_chunk_tag 0x1bc 6#8 mdes_blk_1bc (@MessagePayload.ct2 spqrPolyApi) (by unfold Carbon.Pure.writeSlice; simp [List.length_append, hs24])

/-- Verification of `Message::deserialize` (`spqrMessageDeserializeAtom`). -/
theorem spqr_message_deserialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (hpl : SpqrMsgFmtPlacement pl)
    (outPtr remPtr : BitVec 64) (dqRem : Dfrac) (epoch : Epoch) (rem : List (BitVec 8))
    (pa0 sa0 fmtPN fmtSN fmtStN deallocStN : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrMessageDeserializeAtom pl)
    (hfmt : ∀ argsPtr valPtr sretFmtPtr val pa sa, AbiCallOk onExit (pl.symAddr extFormatInnerSym) ctx
      (allocFmtFormatInnerU8Spec pl m.Heap m.Block (pl.atomAddr str1_1_offad3Atom.id) argsPtr valPtr sretFmtPtr .full val pa sa fmtPN fmtSN fmtStN))
    (hdealloc : ∀ fmtPtr cap pa sa, AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx (freeBlockBudgetSpec m.Heap m.Block fmtPtr cap pa sa deallocStN)) :
    AbiCallOk onExit (pl.atomAddr spqrMessageDeserializeAtom.id) ctx
      (messageDeserializeSpec m.Heap outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN (144 + Nat.max fmtStN deallocStN)) := by
  refine AbiCallOk.conseq
    (spec := messageDeserializeCt1AckByteSpec m.Heap outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN (144 + Nat.max fmtStN deallocStN))
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (spqr_message_deserialize_atom_ct1AckByte_ok m hpl outPtr remPtr dqRem epoch rem pa0 sa0 fmtPN fmtSN fmtStN deallocStN hcode hfmt hdealloc)
  dsimp only [messageDeserializeCt1AckByteSpec, messageDeserializeSpec]
  refine Carbon.sepExists_elim fun pa' => Carbon.sepExists_elim fun sa' => ?_
  refine Entails.trans ?_ (sepExists_intro (fun pa'' => ∃ₛ sa'', ⌜pa0 - fmtPN ≤ pa'' ∧ sa0 - fmtSN ≤ sa''⌝ ∗
    MessageDeserializeOutOwn outPtr .full (Message.deserialize spqrPolyApi epoch rem) ∗ ptsTo remPtr dqRem rem ∗ m.Heap pa'' sa'') pa')
  refine Entails.trans ?_ (sepExists_intro (fun sa'' => ⌜pa0 - fmtPN ≤ pa' ∧ sa0 - fmtSN ≤ sa''⌝ ∗
    MessageDeserializeOutOwn outPtr .full (Message.deserialize spqrPolyApi epoch rem) ∗ ptsTo remPtr dqRem rem ∗ m.Heap pa' sa'') sa')
  sep_rw [messageDeserializeOutOwnCt1AckByte_to_outOwn outPtr .full (Message.deserialize spqrPolyApi epoch rem)]
  sep_cancel

end LibsignalBinary.Proofs.Spqr.MsgDeserialize
