/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase
import LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase
import LibsignalBinary.Proofs.Cli.SpqrSendStateDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendStateDrop
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode2
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncode4

/-! # Top-Level SPQR State Encoding (`0x1004..0x18bc..0x123c`) (`Cli.SpqrSendStateEncode`)
Proves `JT2` dispatch at `0x19c4`, `V1State` field-3 framing (`0x1800..0x184c`), the `sretPtr`
result epilogue (`0x184c..0x18bc`), and the top-level `encode_state_ok` closure
(`SendEncodeAt1004` -> `SendExitPost`) in [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateEncode

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon.ABI.Rust (symBrTableUnitTac)
open Carbon.Pure (leBytes128_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open Carbon (MachineRegs SepProp SepPersistent Dfrac Entails RODataAtomLoaded emp ptsTo ptsToU64 ptsToUninit
  ptsTo_nil emp_sepConj sepConj_assoc sepConj_comm pers_dup StackBelow regsOwn Reaches ptsToUninit_add
  ptsTo_uninit_of_full bupd_frame_r sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_sepConj_right pure_sepConj_intro_left)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem PqRatchetState V1State VersionNegotiationPB ChainPB Send spqrDeps spqrHkdfWith send)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState encodeVarint encodeKey encodeMessage encodeOptMessage)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own OptVecU8Own vecNoneNicheWord)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx spqrSendCoinsAtom spqrSendCoinsJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn SpqrOptByteVecOwn OptChainPBOwn OptVersionNegotiationPBOwn reaches_pull_pure_4 reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn SendResultOwn SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets CliSpqrSendExtDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SimdCalleeSaved simdCalleeSaved_of_call
  SplitMsgKeyVecOwn SendExitPost SendDropStateAt18bc SendEncodeAt1004)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  bv64_cap_ne_len encodeVarint_len_pos uninit_split_at ratchet_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (bv64_ofNat_eq_zero_iff bv64_ofNat_ne_zero_iff)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (VecCapFacts prostMsgEncodeFixedTagCapSpec_frameX16
  prostMsgEncodeFixedTagCapSpec_frameX30 prostMsgEncodeDynTagCapSpec_frameX16 prostMsgEncodeDynTagCapSpec_frameX30 spqrByteVecCapOwn_close_byte)
open LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_block_no_refund_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDropBase (ctx_send_jt ct1Sampled_xor_lt_11_false)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDrop (send_drop_state_18bc_deps_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers
  liftSymOk liftAtomOk reaches_with_subAtom exit_subAtom encSub1388Atom encSub1388Atom_ok encSub19c4Atom encSub19c4Atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase (SpqrSendEncodeMidLenDeps EncodeSavedRegs encodeSavedRegs_step ctx_spqr_send_code)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode1 (V1Word0Tag Stage1Facts Stage2EpilogueFrame v1Word0Tag_add3_false v1Word0Tag_add2_iff step_len_and_alloc_1004_tag_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode2 (simdCalleeSaved_of_lowEq encodeSavedRegs_post_call2
  mov_strb_byte step_vn_encode_1388_to_15e8_ok step_chain_encode_15e8_to_1800_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode3 (V1ArmEncodeOk reaches_extract_pure v1_enc_ek_sent_ct1_recv_ok
  v1_enc_ct1_ack_ok v1_enc_ct1_received_ok v1_enc_no_header_recv_ok v1_enc_ct2_sampled_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode4 (v1_enc_header_sent_ok v1_enc_header_recv_ok v1_enc_keys_sampled_ok v1_enc_ek_recv_ct1_sampled_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5 (mkSpqrSendEncodeMidLenDeps spqrEncodeMaxPhysNeed spqrEncodeMaxSlotsNeed
  mallocPhysCost_le_spqrEncodeMaxPhysNeed mallocSlotsCost_le_spqrEncodeMaxSlotsNeed u64_pair_to_16 q128_pair_raw q128_pair_eq
  word64_readSlice_pair_0 word64_readSlice_pair_8 word64_pair_0 word64_pair_8 reaches_with_jt_19c4 reaches_drop_jt_19c4 v1_enc_keys_unsampled_ok v1_enc_ct1_sampled_ok)

export LibsignalBinary.Proofs.Cli.SpqrSendStateEncode5 (mkSpqrSendEncodeMidLenDeps
  spqrEncodeMaxPhysNeed spqrEncodeMaxSlotsNeed mallocPhysCost_le_spqrEncodeMaxPhysNeed mallocSlotsCost_le_spqrEncodeMaxSlotsNeed)

attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000
attribute [local simp] prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30 prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeFixedTagCapSpec_frameX16 prostMsgEncodeFixedTagCapSpec_frameX30 prostMsgEncodeDynTagCapSpec_frameX16 prostMsgEncodeDynTagCapSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 q128_pair_raw q128_pair_eq word64_readSlice_pair_0 word64_readSlice_pair_8 word64_pair_0 word64_pair_8

/-! ## 3. `JT2` Dispatch (`0x19c4`) & `V1State` Field-3 Framing (`0x1800..0x184c`) -/

private theorem reaches_exit_sub19c4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P Rest : SepProp} {pcSub : BitVec 64} (targetOff : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ CodeAtomLoaded encSub19c4Atom (shiftAtomPl pl spqrSendCoinsAtom.id encSub19c4Atom.id 0x19c4) ∗ Rest)
    (hpc : pcSub = pl.atomAddr spqrSendCoinsAtom.id + targetOff)
    (hk : Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + targetOff) Rest post) :
    Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (sepConj_elim_right _ _)) hk

set_option hygiene false in
local macro "mk_step_jt2" thmName:ident "," tagLit:term "," armOff:term : command => `(command|
  set_option maxHeartbeats 400000 in
  private theorem $thmName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx Rest : SepProp} [SepPersistent ctx] {rb0 rb rCur : MachineRegs} {sretPtr : BitVec 64} {post : BitVec 64 → SepProp}
      (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl) (hjt : ctx ⊢ RODataAtomLoaded spqrSendCoinsJtAtom pl)
      (hsp_al : (rb0.sp - 0x1f80#64).toNat % 16 = 0) (hs : EncodeSavedRegs rb0 rb rCur sretPtr)
      (htag : rCur.x20 = $tagLit) (hx25 : rCur.x25 = rb.x25)
      (hk : ∀ rArm : MachineRegs, EncodeSavedRegs rb0 rb rArm sretPtr → rArm.x25 = rb.x25 →
        Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + $armOff) (ctx ∗ regsOwn rArm ∗ Rest) post) :
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x19c4#64) (ctx ∗ regsOwn rCur ∗ Rest) post := by
    let sp := rb0.sp - 0x1f80#64; have hspC : rCur.sp = sp := hs.1; have _hsp_al := hsp_al
    (conv in regsOwn rCur => rw [show rCur = { rCur with sp := sp, x20 := $tagLit, x25 := rb.x25 } by cases rCur; subst hspC htag hx25; rfl])
    refine reaches_with_subAtom encSub19c4Atom 0x19c4 0 hcode encSub19c4Atom_ok rfl fun _ => ?_
    refine reaches_with_jt_19c4 (pl := pl)
      (by generalize CodeAtomLoaded encSub19c4Atom _ = subC
          (conv_lhs => rw [← sepConj_assoc, sepConj_comm subC ctx, pers_dup ctx]); sep_perm) hjt fun _ _ => ?_
    sym_steps to 0x01c; sym_br_table; sym_bind_regs rArm
    refine reaches_drop_jt_19c4 (pl := pl)
      (by generalize ptsTo ((shiftAtomPl pl spqrSendCoinsAtom.id encSub19c4Atom.id 0x19c4).atomAddr spqrSendCoinsJtAtom.id)
            .discarded spqrSendCoinsJtAtom.bytes = jtP; sep_frame; exact Entails.rfl) ?_
    refine reaches_exit_sub19c4 $armOff (by generalize CodeAtomLoaded encSub19c4Atom _ = subC; sep_frame; exact Entails.rfl)
      (by rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc]; rfl) ?_
    exact Reaches.mono_pre (by sep_perm) (hk rArm (encodeSavedRegs_step hs (hsp := hspC.symm)) rfl))

mk_step_jt2 step_jt2_0, 0x8000000000000000#64, 0x19ec#64
mk_step_jt2 step_jt2_1, 0x8000000000000001#64, 0x21a8#64
mk_step_jt2 step_jt2_2, 0x8000000000000002#64, 0x1f44#64
mk_step_jt2 step_jt2_3, 0x8000000000000003#64, 0x20b8#64
mk_step_jt2 step_jt2_4, 0x8000000000000004#64, 0x1e6c#64
mk_step_jt2 step_jt2_5, 0x8000000000000005#64, 0x2218#64
mk_step_jt2 step_jt2_6, 0x8000000000000006#64, 0x2258#64
mk_step_jt2 step_jt2_8, 0x8000000000000008#64, 0x2304#64
mk_step_jt2 step_jt2_9, 0x8000000000000009#64, 0x1ed8#64
mk_step_jt2 step_jt2_a, 0x800000000000000a#64, 0x22c4#64

set_option maxHeartbeats 400000 in
theorem step_v1_jt2_19c4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rCur : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat}
    (hlen_deps : SpqrSendEncodeMidLenDeps onExit pl ctx block)
    (is : V1State.InnerState) (bsHdr : List (BitVec 8)) (frame : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hs : EncodeSavedRegs rb0 rb rCur sretPtr) (htag : V1Word0Tag ⟨some is⟩ rCur.x20) (hx25 : rCur.x25 = rb.x25)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hstack : 176 ≤ calleeStack) (hcap31 : cap < 2 ^ 31)
    (hfit : bsHdr.length + (V1State.InnerState.encode is).length ≤ cap) :
    V1ArmEncodeOk onExit pl ctx block rb0 rb rCur sretPtr bufPtr cap calleeStack 0x19c4#64 is bsHdr frame post := by
  unfold V1ArmEncodeOk; intro sp hk
  have hcode := ctx_spqr_send_code hctx; have hjt := ctx_send_jt hctx
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have hsp_al : sp.toNat % 16 = 0 := by omega
  cases is with
  | keysUnsampled v =>
    exact step_jt2_0 hcode hjt hsp_al hs htag hx25 fun _ hsA hx25A =>
      v1_enc_keys_unsampled_ok v bsHdr frame hpl hctx hsA hx25A hsp0_al hsp0_bnd hstack hcap31 hfit hk
  | keysSampled v =>
    exact step_jt2_1 hcode hjt hsp_al hs htag hx25 fun _ hsA _ =>
      v1_enc_keys_sampled_ok v bsHdr frame hpl hctx hsA hsp0_al hsp0_bnd hstack hcap31 hfit hk
  | headerSent v =>
    exact step_jt2_2 hcode hjt hsp_al hs htag hx25 fun _ hsA hx25A =>
      v1_enc_header_sent_ok v bsHdr frame hpl hctx hlen_deps hsA hx25A hsp0_al hsp0_bnd hstack hcap31 hfit hk
  | ct1Received v =>
    exact step_jt2_3 hcode hjt hsp_al hs htag hx25 fun _ hsA _ =>
      v1_enc_ct1_received_ok v bsHdr frame hpl hctx hsA hsp0_al hsp0_bnd hstack hcap31 hfit hk
  | ekSentCt1Received v =>
    exact step_jt2_4 hcode hjt hsp_al hs htag hx25 fun _ hsA _ =>
      v1_enc_ek_sent_ct1_recv_ok v bsHdr frame hpl hctx hsA hsp0_al hsp0_bnd hstack hcap31 hfit hk
  | noHeaderReceived v =>
    exact step_jt2_5 hcode hjt hsp_al hs htag hx25 fun _ hsA _ =>
      v1_enc_no_header_recv_ok v bsHdr frame hpl hctx hsA hsp0_al hsp0_bnd hstack hcap31 hfit hk
  | headerReceived v =>
    exact step_jt2_6 hcode hjt hsp_al hs htag hx25 fun _ hsA _ =>
      v1_enc_header_recv_ok v bsHdr frame hpl hctx hsA hsp0_al hsp0_bnd hstack hcap31 hfit hk
  | ct1Sampled v =>
    have hw_or : rCur.x20 = vecNoneNicheWord ∨ ∃ c : Nat, c < 2 ^ 63 ∧ rCur.x20 = BitVec.ofNat 64 c := by
      have ht := htag; unfold V1Word0Tag at ht; dsimp only at ht
      cases huc : v.uc <;> simp only [huc] at ht
      · exact Or.inl ht
      · exact Or.inr ht
    have hspC : rCur.sp = sp := hs.1
    (conv in regsOwn rCur => rw [show rCur = { rCur with sp := sp, x25 := rb.x25 } by cases rCur; subst hspC hx25; rfl])
    refine reaches_with_subAtom encSub19c4Atom 0x19c4 0 hcode encSub19c4Atom_ok rfl fun _ => ?_
    refine reaches_with_jt_19c4 (pl := pl)
      (by generalize CodeAtomLoaded encSub19c4Atom _ = subC
          (conv_lhs => rw [← sepConj_assoc, sepConj_comm subC ctx, pers_dup ctx]); sep_perm) hjt fun _ _ => ?_
    sym_steps to 0x010
    have h2 : decide ((rCur.x20 ^^^ 0x8000000000000000#64) < 0xb#64) = false := by
      simpa [BitVec.ult, BitVec.lt_def] using ct1Sampled_xor_lt_11_false hw_or
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    sym_steps to 0x01c; sym_br_table; sym_bind_regs rArm
    refine reaches_drop_jt_19c4 (pl := pl)
      (by generalize ptsTo ((shiftAtomPl pl spqrSendCoinsAtom.id encSub19c4Atom.id 0x19c4).atomAddr spqrSendCoinsJtAtom.id)
            .discarded spqrSendCoinsJtAtom.bytes = jtP; sep_frame; exact Entails.rfl) ?_
    refine reaches_exit_sub19c4 0x2124#64 (by generalize CodeAtomLoaded encSub19c4Atom _ = subC; sep_frame; exact Entails.rfl)
      (by rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc]; rfl) ?_
    exact Reaches.mono_pre (by dsimp only [sp]; sep_perm)
      (v1_enc_ct1_sampled_ok (rArm := rArm) v bsHdr frame hpl hctx hlen_deps (encodeSavedRegs_step hs (hsp := hspC.symm)) htag rfl hsp0_al hsp0_bnd hstack hcap31 hfit hk)
  | ekReceivedCt1Sampled v =>
    exact step_jt2_8 hcode hjt hsp_al hs htag hx25 fun _ hsA _ =>
      v1_enc_ek_recv_ct1_sampled_ok v bsHdr frame hpl hctx hsA hsp0_al hsp0_bnd hstack hcap31 hfit hk
  | ct1Acknowledged v =>
    exact step_jt2_9 hcode hjt hsp_al hs htag hx25 fun _ hsA _ =>
      v1_enc_ct1_ack_ok v bsHdr frame hpl hctx hsA hsp0_al hsp0_bnd hstack hcap31 hfit hk
  | ct2Sampled v =>
    exact step_jt2_a hcode hjt hsp_al hs htag hx25 fun _ hsA _ =>
      v1_enc_ct2_sampled_ok v bsHdr frame hpl hctx hsA hsp0_al hsp0_bnd hstack hcap31 hfit hk

set_option maxHeartbeats 400000 in
theorem step_v1_encode_1800_to_184c_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rCur : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat}
    (hlen_deps : SpqrSendEncodeMidLenDeps onExit pl ctx block) (v1Pb' : V1State)
    (bsPre : List (BitVec 8)) (frame : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hs : EncodeSavedRegs rb0 rb rCur sretPtr) (htag : V1Word0Tag v1Pb' rCur.x20) (hx25 : rCur.x25 = rb.x25)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hstack : 176 ≤ calleeStack) (hcap31 : cap < 2 ^ 31)
    (hfit : bsPre.length + (encodeMessage V1State.encodeRaw 3#32 v1Pb').length ≤ cap)
    (hk : ∀ rEnd : MachineRegs, EncodeSavedRegs rb0 rb rEnd sretPtr → rEnd.x25 = rb.x25 →
      let sp := rb0.sp - 0x1f80#64
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x184c#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
          SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsPre ++ encodeMessage V1State.encodeRaw 3#32 v1Pb') ∗
          V1StatePBOwn block (sp + 0x12e0#64) .full v1Pb' ∗ frame) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1800#64)
      (ctx ∗ regsOwn rCur ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bsPre ∗
        V1StatePBOwn block (sp + 0x12e0#64) .full v1Pb' ∗ frame) post := by
  intro sp; have hcode := ctx_spqr_send_code hctx
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have _hsp_al : sp.toNat % 16 = 0 := by omega
  have hmsg_eq : encodeMessage V1State.encodeRaw 3#32 v1Pb' =
      [26#8] ++ (encodeVarint (BitVec.ofNat 64 v1Pb'.encodedLen) ++ V1State.encodeRaw v1Pb') := by
    have hk3 : encodeKey 3#32 .lengthDelimited = [26#8] := rfl
    have hrl : (V1State.encodeRaw v1Pb').length = v1Pb'.encodedLen := rfl
    dsimp only [encodeMessage]; rw [hk3, hrl, List.append_assoc]
  have _hv_pos := encodeVarint_len_pos (BitVec.ofNat 64 v1Pb'.encodedLen)
  have hbsPre_lt : bsPre.length < cap := by
    rw [hmsg_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega
  have hc0 : cap ≠ 0 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hv1_lt63 : v1Pb'.encodedLen < 2 ^ 63 := by
    change (V1State.encodeRaw v1Pb').length < 2 ^ 63
    rw [hmsg_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega
  refine reaches_with_subAtom encSub1388Atom 0x1388 0x478 hcode encSub1388Atom_ok (by decide) ?_
  intro plSub ctxSub _hcodeSub; have _ : SepPersistent ctxSub := inferInstance
  have hno_ven : ∀ id off, plSub.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
  have _hv4b0 := hno_ven encSub1388Atom.id 0x4b0; have _hv4b8 := hno_ven encSub1388Atom.id 0x4b8
  have hspC : rCur.sp = sp := hs.1
  (conv in regsOwn rCur => rw [show rCur = { rCur with sp := sp, x25 := rb.x25 } by cases rCur; subst hspC hx25; rfl])
  sym_steps to 0x47c; sym_branch hbr3
  · exfalso; rw [v1Word0Tag_add3_false htag] at hbr3; cases hbr3
  · sym_open_inv SpqrByteVecCapOwn as ⟨hv24, _, _, hbufNe, hbufBd⟩
    have hvf : VecCapFacts (sp + 0x590#64) bufPtr cap := ⟨hv24, hcap63, hbufNe, hbufBd⟩
    simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x48c; sym_branch hbeq0
    · exact False.elim (bv64_cap_ne_len hbsPre_lt hcap63 hbeq0)
    · rw [uninit_split_at bufPtr bsPre.length 1 cap (by omega) hbufBd]; sym_steps to 0x4b0
      rw [mov_strb_byte]; dsimp only [BitVec.truncate]
      refine Reaches.mono_pre (sepConj_mono_right ctxSub (by sep_rw [spqrByteVecCapOwn_close_byte bsPre 26#8 hvf (by omega)]; exact Entails.rfl)) ?_
      sym_call (liftAtomOk encSub1388Atom 0x1388 (hlen_deps.enc_v1 (sp + 0x12e0#64) .full v1Pb'))
      refine reaches_pull_pure_4 fun hx0_v1 => ?_; have hcs1 := hcs; (conv in regsOwn _ => rw [hx0_v1]); sym_steps to 0x4b8
      have _hfit_vv : bsPre.length + 1 + (encodeVarint (BitVec.ofNat 64 v1Pb'.encodedLen)).length ≤ cap := by
        rw [hmsg_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega
      sym_call (liftAtomOk encSub1388Atom 0x1388
        (ratchet_encode_varint_cap_atom_ok (BitVec.ofNat 64 v1Pb'.encodedLen) (sp + 0x590#64) bufPtr cap (bsPre ++ [26#8]) hctx))
      generalize hbsHdr_def : (bsPre ++ [26#8]) ++ encodeVarint (BitVec.ofNat 64 v1Pb'.encodedLen) = bsHdr
      sym_steps to 0x4c0; sym_bind_regs r4c
      have hs2 := encodeSavedRegs_post_call2 (r2 := r4c) hs hcs1 hcs
      sym_branch hbr2
      · rcases v1Pb' with ⟨optIs⟩
        cases optIs with
        | none =>
          exfalso; have := (v1Word0Tag_add2_iff htag).mpr rfl; simp [bne, this] at hbr2
        | some is =>
          refine exit_subAtom 0x19c4#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
          have hraw_is : V1State.encodeRaw ⟨some is⟩ = V1State.InnerState.encode is := rfl
          have hfit_is : bsHdr.length + (V1State.InnerState.encode is).length ≤ cap := by
            rw [← hbsHdr_def]; rw [hmsg_eq, hraw_is] at hfit; simp only [List.length_append] at hfit ⊢; omega
          refine Reaches.mono_pre (by dsimp only [sp]; sep_perm)
            (step_v1_jt2_19c4_ok (rCur := r4c) (bufPtr := bufPtr) hlen_deps is bsHdr frame hpl hctx hs2 htag rfl
              hsp0_al hsp0_bnd hstack hcap31 hfit_is fun rEnd hsEnd hx25End =>
                reaches_perm_from_2nd (hk rEnd hsEnd hx25End) ?_)
          have hbs_fin : bsHdr ++ V1State.InnerState.encode is = bsPre ++ encodeMessage V1State.encodeRaw 3#32 ⟨some is⟩ := by
            rw [← hbsHdr_def, hmsg_eq, hraw_is]; simp [List.append_assoc]
          rw [hbs_fin]; sep_perm
      · have his_none : v1Pb'.innerState = none := (v1Word0Tag_add2_iff htag).mp (by simpa [bne] using hbr2)
        have hraw_n : V1State.encodeRaw v1Pb' = [] := by rcases v1Pb' with ⟨_ | _⟩; rfl; cases his_none
        refine exit_subAtom 0x184c#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
        have hbs_fin : bsHdr = bsPre ++ encodeMessage V1State.encodeRaw 3#32 v1Pb' := by
          rw [← hbsHdr_def, hmsg_eq, hraw_n]; simp [List.append_assoc]
        exact Reaches.mono_pre (by rw [hbs_fin]; dsimp only [sp]; sep_perm) (hk r4c hs2 rfl)

private theorem arm_mat {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C P frame : SepProp}
    {post : BitVec 64 → SepProp} (addr : BitVec 64) (len : Nat)
    (hpull : P ⊢ ptsToUninit addr len ∗ frame := by sep_frame; exact Entails.rfl)
    (hk : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (C ∗ ptsTo addr .full bs ∗ frame) post) :
    Reaches onExit pc (C ∗ P) post :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_right C hpull) (by sep_perm))
    (Reaches.materialize_uninit (R := C ∗ frame) addr len fun bs h => Reaches.mono_pre (by sep_perm) (hk bs h))
private theorem arm_forget {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {bs : List (BitVec 8)}
    (p : BitVec 64) (n : Nat) (hlen : bs.length = n) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) (hperm : P ⊢ ptsTo p .full bs ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full p bs)) (bupd_frame_r _ R))) hk
private theorem arm_merge {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C P R : SepProp} (base p : BitVec 64) (m n : Nat)
    {post : BitVec 64 → SepProp} (hk : Reaches onExit pc (C ∗ ptsToUninit base (m + n) ∗ R) post)
    (hp : base + BitVec.ofNat 64 m = p := by bv_omega) (h : m + n ≤ 2 ^ 64 := by decide)
    (hperm : P ⊢ (ptsToUninit base m ∗ ptsToUninit p n) ∗ R := by sep_frame; exact Entails.rfl) : Reaches onExit pc (C ∗ P) post :=
  Reaches.mono_pre (sepConj_mono_right C (Entails.trans hperm (by subst hp; rw [← ptsToUninit_add h]; exact Entails.rfl))) hk
private theorem arm_absorb {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C P R : SepProp} {bs : List (BitVec 8)}
    (base p : BitVec 64) (m n : Nat) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (C ∗ ptsToUninit base (m + n) ∗ R) post) (hp : base + BitVec.ofNat 64 m = p := by bv_omega)
    (h : m + n ≤ 2 ^ 64 := by decide) (hperm : P ⊢ (ptsToUninit base m ∗ ptsTo p .full bs) ∗ R := by sep_frame; exact Entails.rfl)
    (hlen : bs.length = n := by first | assumption | simp) :
    Reaches onExit pc (C ∗ P) post :=
  arm_forget (R := C ∗ ptsToUninit base m ∗ R) p n hlen
    (Reaches.mono_pre (by sep_perm) (arm_merge (C := C) (P := ptsToUninit p n ∗ ptsToUninit base m ∗ R) base p m n hk hp h (by sep_perm)))
    (Entails.trans (sepConj_mono_right C hperm) (by sep_perm))

/-! ## 4. Result Epilogue (`0x184c..0x18bc`) & Top-Level `encode_state_ok` (`0x1004..0x123c`) -/

set_option maxHeartbeats 400000 in
theorem step_epilogue_184c_to_18bc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} {sretPtr stateHdrPtr nextPtr bufPtr : BitVec 64} {dqState dqTape : Dfrac}
    {stateBs tape : List (BitVec 8)} {physAvail slotsAvail physNeed slotsNeed physAfter slotsAfter calleeStack : Nat}
    {rb0 rb rStage1 rCur : MachineRegs} {newPb : PqRatchetState} {v1Pb' : V1State} {out : Send} {msgKey : List (BitVec 8)}
    {post : BitVec 64 → SepProp} (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx) (hstack_free : m.freeStackNeed ≤ calleeStack)
    (hs : EncodeSavedRegs rb0 rb rCur sretPtr) (hx25 : rCur.x25 = rb.x25)
    (hf : Stage1Facts F K sretPtr stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack
      rb0 rb rStage1 bufPtr physAfter slotsAfter newPb v1Pb' out msgKey)
    (hk : ∀ rDrop : MachineRegs,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x18bc#64)
        (ctx ∗ SendDropStateAt18bc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rDrop newPb) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x184c#64)
      (ctx ∗ regsOwn rCur ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x08 ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr out.state.length out.state ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x1260#64) .full newPb.versionNegotiation ∗
        OptChainPBOwn m.Block (sp + 0x1290#64) .full newPb.chain ∗ V1StatePBOwn m.Block (sp + 0x12e0#64) .full v1Pb' ∗
        Stage2EpilogueFrame pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape rb0 rb bufPtr physAfter slotsAfter out msgKey) post := by
  intro sp; have hcode := ctx_spqr_send_code hctx
  have hsp0_al := hf.sp0_al; have hsp0_bnd := hf.sp0_bnd; have hsret_bnd := hf.sret_bnd
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hsp_top : sp.toNat + 0x1f20 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
  have hne_st : out.state.length ≠ 0 := by have := hf.pos_len; omega
  have hsp_fold : rb0.sp - 0x1f80#64 = sp := rfl; dsimp only [Stage2EpilogueFrame]; rw [hsp_fold]
  have hpackPq : (OptVersionNegotiationPBOwn m.Block (sp + 0x1260#64) .full newPb.versionNegotiation ∗
      OptChainPBOwn m.Block (sp + 0x1290#64) .full newPb.chain ∗ V1StatePBOwn m.Block (sp + 0x12e0#64) .full v1Pb') ⊢
      PqRatchetStatePBOwn m.Block (sp + 0x1260#64) .full newPb := by
    unfold PqRatchetStatePBOwn OptPqRatchetInnerPBOwn; rw [hf.inner_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left (by dsimp [sp]; bv_omega) (by sep_perm)
  refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_rw [hpackPq]; exact Entails.rfl)) ?_
  have hsp1008 : ptsToUninit (sp + 0x1008#64) (0x1260 - 0x1008) =
      (ptsToUninit (sp + 0x1008#64) 0x58 ∗ ptsToUninit (sp + 0x1060#64) 16 ∗ ptsToUninit (sp + 0x1070#64) 8 ∗
        ptsToUninit (sp + 0x1078#64) 16 ∗ ptsToUninit (sp + 0x1088#64) 8 ∗ ptsToUninit (sp + 0x1090#64) 0x1d0) := by
    rw [show (0x1260 - 0x1008 : Nat) = 0x58 + (16 + (8 + (16 + (8 + 0x1d0)))) by decide,
      ptsToUninit_add (m := 0x58) (by decide), ptsToUninit_add (m := 16) (by decide),
      ptsToUninit_add (m := 8) (by decide), ptsToUninit_add (m := 16) (by decide), ptsToUninit_add (m := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsp13c0 : ptsToUninit (sp + 0x13c0#64) (0x1f20 - 0x13c0) =
      (ptsToUninit (sp + 0x13c0#64) 0x820 ∗ ptsToUninit (sp + 0x1be0#64) 16 ∗ ptsToUninit (sp + 0x1bf0#64) 0x330) := by
    rw [show (0x1f20 - 0x13c0 : Nat) = 0x820 + (16 + 0x330) by decide,
      ptsToUninit_add (m := 0x820) (by decide), ptsToUninit_add (m := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsret72 : ptsToUninit sretPtr 0x48 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 16 ∗ ptsToUninit (sretPtr + 0x20#64) 16 ∗ ptsToUninit (sretPtr + 0x30#64) 24) := by
    rw [show (0x48 : Nat) = 16 + (16 + (16 + 24)) by decide,
      ptsToUninit_add (m := 16) (by decide), ptsToUninit_add (m := 16) (by decide), ptsToUninit_add (m := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsp1008, hsp13c0, hsret72]
  refine reaches_with_subAtom encSub1388Atom 0x1388 0x4c4 hcode encSub1388Atom_ok (by decide) ?_
  intro plSub ctxSub _hcodeSub; have _ : SepPersistent ctxSub := inferInstance
  have hno_ven : ∀ id off, plSub.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
  have hspC : rCur.sp = sp := hs.1; have hx19C : rCur.x19 = sretPtr := hs.2.1
  have hx21C : rCur.x21 = rb.x21 := hs.2.2.1; have hx23C : rCur.x23 = rb.x23 := hs.2.2.2.1
  have hx28C : rCur.x28 = sp + 0x1060#64 := hs.2.2.2.2.1
  (conv in regsOwn rCur => rw [show rCur =
    { rCur with sp := sp, x19 := sretPtr, x21 := rb.x21, x23 := rb.x23, x25 := rb.x25, x28 := sp + 0x1060#64 } by
      cases rCur; subst hspC hx19C hx21C hx23C hx25 hx28C; rfl])
  dsimp only [SpqrByteVecCapOwn]; simp only [hne_st, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  sym_open_inv as ⟨_, _, hst63, hbufNe, hbufBd⟩
  generalize hstHdr : RustVecU8Own m.Block stateHdrPtr dqState stateBs = stHdrOwn
  dsimp only [SpqrByteVecOwn, RustVecU8Own]
  sym_open_inv as ⟨capMsg, bufMsg, _, hmsg_le, hcapMsg63, hbufMsgNe, hbufMsgBd⟩
  dsimp only [SplitMsgKeyVecOwn]
  sym_open_inv as ⟨capMk, bufMk, hmk_le, hcapMk63, hx22_mk, hbufMkNe, hbufMkBd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let capStBv := BitVec.ofNat 64 out.state.length
  let capMsgBv := BitVec.ofNat 64 capMsg; let lenMsgBv := BitVec.ofNat 64 out.msg.length
  refine Reaches.mono_pre (sepConj_mono_right ctxSub (by
    sep_rw [Entails.of_eq (u64_pair_to_16 (sp + 0x590#64) capStBv bufPtr (by dsimp [sp]; bv_omega)),
            Entails.of_eq (u64_pair_to_16 (sp + 0xff0#64) capMsgBv bufMsg (by dsimp [sp]; bv_omega))]
    exact Entails.rfl)) ?_
  refine arm_mat (sp + 0x1060#64) 16 (hk := fun _ _ => ?_)
  refine arm_mat (sp + 0x1070#64) 8 (hk := fun _ _ => ?_)
  refine arm_mat (sp + 0x1078#64) 16 (hk := fun _ _ => ?_)
  refine arm_mat (sp + 0x1088#64) 8 (hk := fun _ _ => ?_)
  refine arm_mat (sp + 0x1be0#64) 16 (hk := fun _ _ => ?_)
  refine arm_mat sretPtr 16 (hk := fun _ _ => ?_)
  refine arm_mat (sretPtr + 0x10#64) 16 (hk := fun _ _ => ?_)
  refine arm_mat (sretPtr + 0x20#64) 16 (hk := fun _ _ => ?_)
  sym_steps to 0x4e4; rw [leBytes128_append]
  refine Reaches.mono_pre (sepConj_mono_right ctxSub (by
    sep_rw [Entails.of_eq (u64_pair_to_16 (sp + 0x1078#64) capMsgBv bufMsg (by dsimp [sp]; bv_omega)).symm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)) ?_
  refine Reaches.mono_pre (sepConj_mono_right ctxSub (by
    sep_rw [Entails.of_eq (u64_pair_to_16 (sp + 0x1070#64) capStBv capMsgBv (by dsimp [sp]; bv_omega)),
            Entails.of_eq (u64_pair_to_16 (sp + 0x1080#64) bufMsg lenMsgBv (by dsimp [sp]; bv_omega))]
    exact Entails.rfl)) ?_
  sym_steps to 0x4fc; simp only [leBytes128_append]
  refine Reaches.mono_pre (sepConj_mono_right ctxSub (by
    sep_rw [Entails.of_eq (u64_pair_to_16 sretPtr capStBv bufPtr (by bv_omega)).symm,
            Entails.of_eq (u64_pair_to_16 (sretPtr + 0x10#64) capStBv capMsgBv (by bv_omega)).symm,
            Entails.of_eq (u64_pair_to_16 (sretPtr + 0x20#64) bufMsg lenMsgBv (by bv_omega)).symm]
    (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); exact Entails.rfl)) ?_
  have hpackSt : (ptsToU64 sretPtr .full capStBv ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
      ptsToU64 (sretPtr + 0x10#64) .full capStBv ∗ ptsTo bufPtr .full out.state ∗
      ptsToUninit (bufPtr + capStBv) (out.state.length - out.state.length) ∗
      m.Block bufPtr out.state.length) ⊢ SpqrByteVecOwn m.Block sretPtr .full out.state := by
    unfold SpqrByteVecOwn RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ out.state.length)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    simp only [hne_st, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨by bv_omega, Nat.le_refl _, hst63, hbufNe, hbufBd⟩ (by sep_perm)
  have hpackMsg : (ptsToU64 (sretPtr + 0x18#64) .full capMsgBv ∗ ptsToU64 (sretPtr + 0x20#64) .full bufMsg ∗
      ptsToU64 (sretPtr + 0x28#64) .full lenMsgBv ∗
      (if capMsg = 0 then emp else ptsTo bufMsg .full out.msg ∗
        ptsToUninit (bufMsg + lenMsgBv) (capMsg - out.msg.length) ∗ m.Block bufMsg capMsg)) ⊢
      SpqrByteVecOwn m.Block (sretPtr + 0x18#64) .full out.msg := by
    unfold SpqrByteVecOwn RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ capMsg)
    refine Entails.trans ?_ (sepExists_intro _ bufMsg)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨by bv_omega, hmsg_le, hcapMsg63, hbufMsgNe, hbufMsgBd⟩ (by sep_perm)
  refine Reaches.mono_pre (sepConj_mono_right ctxSub (by sep_rw [hpackSt, hpackMsg]; exact Entails.rfl)) ?_
  dsimp only [ptsToU64]; subst hstHdr
  refine arm_absorb (sp + 0xb0#64) (sp + 0x590#64) (0x590 - 0xb0) 16 ?_
  refine arm_absorb (sp + 0xb0#64) (sp + 0x5a0#64) (0x5a0 - 0xb0) 8 ?_
  refine arm_merge (sp + 0xb0#64) (sp + 0x5a8#64) (0x5a8 - 0xb0) (0xff0 - 0x5a8) ?_
  refine arm_absorb (sp + 0xb0#64) (sp + 0xff0#64) (0xff0 - 0xb0) 16 ?_
  refine arm_absorb (sp + 0xb0#64) (sp + 0x1000#64) (0x1000 - 0xb0) 8 ?_
  refine arm_merge (sp + 0xb0#64) (sp + 0x1008#64) (0x1008 - 0xb0) 0x58 ?_
  refine arm_absorb (sp + 0xb0#64) (sp + 0x1060#64) (0x1060 - 0xb0) 16 ?_
  refine arm_absorb (sp + 0xb0#64) (sp + 0x1070#64) (0x1070 - 0xb0) 16 ?_
  refine arm_absorb (sp + 0xb0#64) (sp + 0x1080#64) (0x1080 - 0xb0) 16 ?_
  refine arm_merge (sp + 0xb0#64) (sp + 0x1090#64) (0x1090 - 0xb0) 0x1d0 ?_
  refine arm_absorb (sp + 0x13c0#64) (sp + 0x1be0#64) 0x820 16 ?_
  refine arm_merge (sp + 0x13c0#64) (sp + 0x1bf0#64) 0x830 0x330 ?_
  rw [show (0x1090 - 0xb0) + 0x1d0 = 0x1260 - 0xb0 by decide, show 0x830 + 0x330 = 0x1f20 - 0x13c0 by decide]
  have hpackRes : (SpqrByteVecOwn m.Block sretPtr .full out.state ∗
      SpqrByteVecOwn m.Block (sretPtr + 0x18#64) .full out.msg ∗
      SpqrOptByteVecOwn m.Block (sretPtr + 0x30#64) .full out.key) ⊢
      SendResultOwn m.Block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 := by
    rw [hf.send_ok]; dsimp only [SendResultOwn]; exact pure_sepConj_intro_left hsret_bnd Entails.rfl
  sym_branch hcbz_mk
  · have hmk_nil : msgKey = [] := List.eq_nil_of_length_eq_zero
      ((bv64_ofNat_eq_zero_iff (n := msgKey.length) (by omega)).mp (by rw [hx22_mk] at hcbz_mk; simpa using hcbz_mk))
    have hkey_none : out.key = none := by rw [hf.key_eq, hmk_nil]; rfl
    have hsret24 : ptsToUninit (sretPtr + 0x30#64) 24 = (ptsToUninit (sretPtr + 0x30#64) 8 ∗ ptsToUninit (sretPtr + 0x38#64) 16) := by
      rw [ptsToUninit_add (m := 8) (n := 16) (by decide), BitVec.add_assoc]; rfl
    rw [hsret24]
    refine arm_mat (sretPtr + 0x30#64) 8 (hk := fun _ _ => ?_)
    refine arm_mat (sretPtr + 0x38#64) 16 (hk := fun srTail hsrTail => ?_)
    refine Reaches.mono_pre (sepConj_mono_right ctxSub (by
      sep_rw [Entails.of_eq (u64_pair_to_16 (sp + 0x20#64) rb.x20 (BitVec.ofNat 64 capMk) (by dsimp [sp]; bv_omega))]
      exact Entails.rfl)) ?_
    sym_steps to 0x524
    have hpackKeyNone : (ptsTo (sretPtr + 0x30#64) .full (leBytes64 (-1#64)) ∗ ptsTo (sretPtr + 0x38#64) .full srTail) ⊢
        SpqrOptByteVecOwn m.Block (sretPtr + 0x30#64) .full out.key := by
      rw [hkey_none]; unfold SpqrOptByteVecOwn OptVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ srTail)
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left ⟨by bv_omega, hsrTail⟩ (by dsimp [ptsToU64, vecNoneNicheWord]; sep_perm)
    refine Reaches.mono_pre (sepConj_mono_right ctxSub (by sep_rw [hpackKeyNone]; sep_rw [hpackRes]; exact Entails.rfl)) ?_
    sym_branch hcbz_cap
    · have hcap0 : capMk = 0 := (bv64_ofNat_eq_zero_iff (n := capMk) (by omega)).mp (by simpa using hcbz_cap)
      simp only [hcap0, ↓reduceIte]
      refine exit_subAtom 0x18bc#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
      refine arm_absorb sp (sp + 0x08#64) 8 8 ?_
      refine arm_absorb sp (sp + 0x10#64) 16 8 ?_
      refine arm_absorb sp (sp + 0x18#64) 24 8 ?_
      refine arm_absorb sp (sp + 0x20#64) 32 16 ?_
      refine arm_merge sp (sp + 0x30#64) 48 0x30 ?_
      rw [show 48 + 0x30 = 0x60 by decide]
      sym_bind_regs rD
      refine Reaches.mono_pre ?_ (hk rD)
      dsimp only [SendDropStateAt18bc]; rw [hsp_fold]
      rw [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ physAfter)
      rw [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
      refine sepConj_mono_right ctx ?_
      exact pure_sepConj_intro_left ⟨rfl, hsp0_al, hsp0_bnd,
        simdCalleeSaved_of_lowEq hs.2.2.2.2.2.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        hf.x21_20, hf.x25_iff, hf.pa_le, hf.sa_le⟩ (by (conv_rhs => rw [show rD.x23 = rb.x23 from rfl]); sep_perm)
    · have hcap_pos : 1 ≤ capMk := (bv64_ofNat_ne_zero_iff (n := capMk) (by omega)).mp (by simpa using hcbz_cap)
      have hcap_ne : capMk ≠ 0 := by omega
      have _hv530 := hno_ven encSub1388Atom.id 0x530
      simp only [hcap_ne, ↓reduceIte, hmk_nil, List.length_nil, Nat.sub_zero, BitVec.add_zero, ptsTo_nil, emp_sepConj]
      sym_steps to 0x530
      sym_call (liftSymOk encSub1388Atom 0x1388 (dealloc_block_no_refund_ok m deps hrt_ctx hm_ctx bufMk capMk physAfter slotsAfter))
      refine exit_subAtom 0x18bc#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
      refine arm_absorb sp (sp + 0x08#64) 8 8 ?_
      refine arm_absorb sp (sp + 0x10#64) 16 8 ?_
      refine arm_absorb sp (sp + 0x18#64) 24 8 ?_
      refine arm_absorb sp (sp + 0x20#64) 32 16 ?_
      refine arm_merge sp (sp + 0x30#64) 48 0x30 ?_
      rw [show 48 + 0x30 = 0x60 by decide]
      sym_bind_regs rD
      refine Reaches.mono_pre ?_ (hk rD)
      dsimp only [SendDropStateAt18bc]; rw [hsp_fold]
      rw [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ physAfter)
      rw [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
      refine sepConj_mono_right ctx ?_
      have hsimdD : SimdCalleeSaved rb0 rD := by
        refine simdCalleeSaved_of_lowEq (simdCalleeSaved_of_call ?_ hcs) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact simdCalleeSaved_of_lowEq hs.2.2.2.2.2.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact pure_sepConj_intro_left ⟨rfl, hsp0_al, hsp0_bnd, hsimdD,
        hf.x21_20, hf.x25_iff, hf.pa_le, hf.sa_le⟩ (by (conv_rhs => rw [show rD.x23 = rb.x23 from rfl]); sep_perm)
  · have hmk_pos : 1 ≤ msgKey.length := (bv64_ofNat_ne_zero_iff (n := msgKey.length) (by omega)).mp (by rw [hx22_mk] at hcbz_mk; simpa using hcbz_mk)
    have hmk_ne : msgKey.isEmpty = false := by cases msgKey with | nil => cases hmk_pos | cons _ _ => rfl
    have hkey_some : out.key = some msgKey := by rw [hf.key_eq, hmk_ne]; rfl
    have hcap_ne : capMk ≠ 0 := by omega
    have hsret24 : ptsToUninit (sretPtr + 0x30#64) 24 = (ptsToUninit (sretPtr + 0x30#64) 16 ∗ ptsToUninit (sretPtr + 0x40#64) 8) := by
      rw [ptsToUninit_add (m := 16) (n := 8) (by decide), BitVec.add_assoc]; rfl
    rw [hsret24]
    refine arm_mat (sretPtr + 0x30#64) 16 (hk := fun _ _ => ?_)
    refine arm_mat (sretPtr + 0x40#64) 8 (hk := fun _ _ => ?_)
    sym_steps to 0x514; sym_steps 1
    refine exit_subAtom 0x18bc#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) ?_
    refine Reaches.mono_pre (sepConj_mono_right ctx (by
      sep_rw [Entails.of_eq (u64_pair_to_16 (sretPtr + 0x30#64) (BitVec.ofNat 64 capMk) bufMk (by bv_omega)).symm]
      (try simp only [BitVec.add_assoc, BitVec.reduceAdd]); exact Entails.rfl)) ?_
    have hpackKeySome : (ptsToU64 (sretPtr + 0x30#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToU64 (sretPtr + 0x38#64) .full bufMk ∗ ptsTo (sretPtr + 0x40#64) .full (leBytes64 rb.x22) ∗
        (if capMk = 0 then emp else ptsTo bufMk .full msgKey ∗
          ptsToUninit (bufMk + BitVec.ofNat 64 msgKey.length) (capMk - msgKey.length) ∗ m.Block bufMk capMk)) ⊢
        SpqrOptByteVecOwn m.Block (sretPtr + 0x30#64) .full out.key := by
      rw [hkey_some, hx22_mk]; unfold SpqrOptByteVecOwn OptVecU8Own RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ capMk)
      refine Entails.trans ?_ (sepExists_intro _ bufMk)
      simp only [hcap_ne, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      exact pure_sepConj_intro_left ⟨by bv_omega, hmk_le, hcapMk63, hbufMkNe, hbufMkBd⟩ (by dsimp only [ptsToU64]; sep_perm)
    refine Reaches.mono_pre (sepConj_mono_right ctx (by sep_rw [hpackKeySome]; sep_rw [hpackRes]; exact Entails.rfl)) ?_
    refine arm_absorb sp (sp + 0x08#64) 8 8 ?_
    refine arm_absorb sp (sp + 0x10#64) 16 8 ?_
    refine arm_absorb sp (sp + 0x18#64) 24 8 ?_
    refine arm_absorb sp (sp + 0x20#64) 32 8 ?_
    refine arm_absorb sp (sp + 0x28#64) 40 8 ?_
    refine arm_merge sp (sp + 0x30#64) 48 0x30 ?_
    rw [show 48 + 0x30 = 0x60 by decide]
    sym_bind_regs rD
    refine Reaches.mono_pre ?_ (hk rD)
    dsimp only [SendDropStateAt18bc]; rw [hsp_fold]
    rw [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ physAfter)
    rw [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
    refine sepConj_mono_right ctx ?_
    exact pure_sepConj_intro_left ⟨rfl, hsp0_al, hsp0_bnd,
      simdCalleeSaved_of_lowEq hs.2.2.2.2.2.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hf.x21_20, hf.x25_iff, hf.pa_le, hf.sa_le⟩ (by (conv_rhs => rw [show rD.x23 = rb.x23 from rfl]); sep_perm)

theorem send_encode_to_drop_1004_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac} {stateBs tape : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack : Nat}
    {rb0 rb : MachineRegs} {newPb : PqRatchetState} {v1Pb' : V1State} {out : Send} {msgKey : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hphys : mallocPhysCost out.state.length ≤ encodePhysNeed) (hslots : mallocSlotsCost out.state.length ≤ encodeSlotsNeed)
    (hstack : Nat.max (Nat.max m.mallocStackNeed m.freeStackNeed) 176 ≤ calleeStack)
    (hk : ∀ rDrop : MachineRegs,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x18bc#64)
        (ctx ∗ SendDropStateAt18bc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rDrop newPb) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1004#64)
      (ctx ∗ SendEncodeAt1004 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
        calleeStack rb0 rb newPb v1Pb' out msgKey) post := by
  have hstack_le : m.mallocStackNeed ≤ calleeStack ∧ m.freeStackNeed ≤ calleeStack ∧ 176 ≤ calleeStack := by
    simpa only [Nat.max_le, and_assoc] using hstack
  have hlen_deps := mkSpqrSendEncodeMidLenDeps (onExit := onExit) m.Block hpl hctx
  let sp := rb0.sp - 0x1f80#64
  suffices h15e8 : ∀ (r15 : MachineRegs) (bufPtr : BitVec 64) (physAfter slotsAfter : Nat),
      Stage1Facts F K sretPtr stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack
        rb0 rb r15 bufPtr physAfter slotsAfter newPb v1Pb' out msgKey →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x15e8#64)
        (ctx ∗ regsOwn r15 ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x08 ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
          SpqrByteVecCapOwn (sp + 0x590#64) bufPtr out.state.length
            (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 newPb.versionNegotiation) ∗
          OptVersionNegotiationPBOwn m.Block (sp + 0x1260#64) .full newPb.versionNegotiation ∗
          OptChainPBOwn m.Block (sp + 0x1290#64) .full newPb.chain ∗ V1StatePBOwn m.Block (sp + 0x12e0#64) .full v1Pb' ∗
          Stage2EpilogueFrame pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
            stateBs tape rb0 rb bufPtr physAfter slotsAfter out msgKey) post by
    refine step_len_and_alloc_1004_tag_ok hpl hctx hrt_ctx hm_ctx deps hlen_deps hphys hslots (by simp only [Nat.max_le]; omega)
      (fun rA bufPtr pa sa hvn hf => ?_) (fun vn rA bufPtr pa sa hvn hx0 hf => ?_)
    · exact Reaches.mono_pre (by rw [hvn]; dsimp only [encodeOptMessage, sp]; exact Entails.rfl) (h15e8 rA bufPtr pa sa hf)
    · have hst_eq : encodeState newPb =
          encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 (some vn) ++
            encodeOptMessage ChainPB.encodeRaw 2#32 newPb.chain ++ encodeMessage V1State.encodeRaw 3#32 v1Pb' := by
        simp [encodeState, PqRatchetState.encode, PqRatchetState.encodeRaw, hvn, hf.inner_eq, PqRatchetState.Inner.encode]
      have hfit_vn : (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 (some vn)).length ≤ out.state.length := by
        rw [← hf.enc_eq, hst_eq]; simp only [List.length_append]; omega
      exact step_vn_encode_1388_to_15e8_ok vn _ hpl hctx hf.saved hx0 hf.sp0_al hf.sp0_bnd (by omega)
        hf.pos_len hf.len31 hfit_vn fun rNext hsNext hx20Next hx25Next =>
          Reaches.mono_pre (by rw [← hvn]; dsimp only [sp]; sep_perm)
            (h15e8 rNext bufPtr pa sa { hf with saved := hsNext, v1_tag := hx20Next ▸ hf.v1_tag, x25_eq := hx25Next })
  intro r15 bufPtr physAfter slotsAfter hf
  have hst_eq : out.state =
      (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 newPb.versionNegotiation ++
        encodeOptMessage ChainPB.encodeRaw 2#32 newPb.chain) ++ encodeMessage V1State.encodeRaw 3#32 v1Pb' := by
    rw [← hf.enc_eq]; simp [encodeState, PqRatchetState.encode, PqRatchetState.encodeRaw, hf.inner_eq, PqRatchetState.Inner.encode, List.append_assoc]
  have hfit_ch : (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 newPb.versionNegotiation).length +
      (encodeOptMessage ChainPB.encodeRaw 2#32 newPb.chain).length ≤ out.state.length := by
    rw [hst_eq]; simp only [List.length_append]; omega
  refine reaches_perm_from_2nd (step_chain_encode_15e8_to_1800_ok (bufPtr := bufPtr) hlen_deps newPb.chain
    (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 newPb.versionNegotiation)
    (ptsToUninit sp 0x08 ∗ OptVersionNegotiationPBOwn m.Block (sp + 0x1260#64) .full newPb.versionNegotiation ∗
      V1StatePBOwn m.Block (sp + 0x12e0#64) .full v1Pb' ∗
      Stage2EpilogueFrame pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape rb0 rb bufPtr physAfter slotsAfter out msgKey)
    hpl hctx hf.saved hf.x25_eq hf.x25_iff hf.sp0_al hf.sp0_bnd (by omega) hf.pos_len hf.len31 hfit_ch ?_) (by dsimp only [sp]; sep_perm)
  intro r18 hs18 hx20_18 hx25_18
  have hfit_v1 : (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 newPb.versionNegotiation ++
      encodeOptMessage ChainPB.encodeRaw 2#32 newPb.chain).length +
      (encodeMessage V1State.encodeRaw 3#32 v1Pb').length ≤ out.state.length := by
    rw [hst_eq]; simp only [List.length_append]; omega
  refine reaches_perm_from_2nd (step_v1_encode_1800_to_184c_ok (bufPtr := bufPtr) hlen_deps v1Pb'
    (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 newPb.versionNegotiation ++ encodeOptMessage ChainPB.encodeRaw 2#32 newPb.chain)
    (ptsToUninit sp 0x08 ∗ OptVersionNegotiationPBOwn m.Block (sp + 0x1260#64) .full newPb.versionNegotiation ∗
      OptChainPBOwn m.Block (sp + 0x1290#64) .full newPb.chain ∗
      Stage2EpilogueFrame pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape rb0 rb bufPtr physAfter slotsAfter out msgKey)
    hpl hctx hs18 (hx20_18 ▸ hf.v1_tag) hx25_18 hf.sp0_al hf.sp0_bnd (by omega) hf.len31 hfit_v1 ?_) (by dsimp only [sp]; sep_perm)
  intro r4c hs4c hx25_4c
  refine reaches_perm_from_2nd (step_epilogue_184c_to_18bc_ok deps hpl hctx hrt_ctx hm_ctx (by omega)
    hs4c hx25_4c hf hk) ?_
  rw [← hst_eq]; dsimp only [sp]; sep_perm

/-- Parameterized `0x1004..0x123c` state-encoding + drop + epilogue closure (`0-sorry`). -/
theorem send_encode_state_1004_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac} {stateBs tape : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack : Nat}
    {rb0 rb : MachineRegs} {newPb : PqRatchetState} {v1Pb' : V1State} {out : Send} {msgKey : List (BitVec 8)}
    (hphys : mallocPhysCost out.state.length ≤ encodePhysNeed) (hslots : mallocSlotsCost out.state.length ≤ encodeSlotsNeed)
    (hstack : Nat.max (Nat.max m.mallocStackNeed (64 + m.freeStackNeed)) 176 ≤ calleeStack) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1004#64)
      (ctx ∗ SendEncodeAt1004 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
        calleeStack rb0 rb newPb v1Pb' out msgKey)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  have hstack_le : m.mallocStackNeed ≤ calleeStack ∧ 64 + m.freeStackNeed ≤ calleeStack ∧ 176 ≤ calleeStack := by
    simpa only [Nat.max_le, and_assoc] using hstack
  exact send_encode_to_drop_1004_ok deps hpl hctx hrt_ctx hm_ctx hphys hslots (by simp only [Nat.max_le]; omega) fun rDrop =>
    send_drop_state_18bc_deps_ok m deps sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
      physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rDrop newPb hpl hctx hrt_ctx hm_ctx (by omega)

/-- Top-level `hencode` discharge for `SpqrSendChain.send_chain_0c00_ok` (`0-sorry`). -/
theorem encode_state_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac} {stateBs tape : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack : Nat} {rb0 : MachineRegs}
    (hout_le : ∀ out, (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 = .ok out → out.state.length ≤ 1360000)
    (hphys : spqrEncodeMaxPhysNeed ≤ encodePhysNeed) (hslots : spqrEncodeMaxSlotsNeed ≤ encodeSlotsNeed)
    (hstack : Nat.max (Nat.max m.mallocStackNeed (64 + m.freeStackNeed)) 176 ≤ calleeStack) :
    ∀ (rbE : MachineRegs) (newPb : PqRatchetState) (v1Pb' : V1State) (out : Send) (mk : List (BitVec 8)),
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1004#64)
        (ctx ∗ SendEncodeAt1004 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
          calleeStack rb0 rbE newPb v1Pb' out mk)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  intro rbE newPb v1Pb' out mk
  refine reaches_extract_pure (φ := out.state.length ≤ 1360000) ?_ fun hlen1360k =>
    send_encode_state_1004_ok (rb := rbE) (newPb := newPb) (v1Pb' := v1Pb') (out := out) (msgKey := mk)
      deps hpl hctx hrt_ctx hm_ctx
      (Nat.le_trans (mallocPhysCost_le_spqrEncodeMaxPhysNeed hlen1360k) hphys)
      (Nat.le_trans (mallocSlotsCost_le_spqrEncodeMaxSlotsNeed out.state.length) hslots) hstack
  dsimp only [SendEncodeAt1004]
  refine Entails.trans (by simp only [sepExists_sepConj_right]; exact Entails.rfl) ?_
  apply Carbon.sepExists_elim; intro pa
  apply Carbon.sepExists_elim; intro sa
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜rbE.sp = rb0.sp - 0x1f80#64 ∧ rb0.sp.toNat % 16 = 0 ∧ 0x1f80 + calleeStack ≤ rb0.sp.toNat ∧
      SimdCalleeSaved rb0 rbE ∧ rbE.x19 = sretPtr ∧
      rbE.x24 = (rb0.sp - 0x1f80#64) + 0x1260#64 ∧ rbE.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64 ∧
      rbE.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64 ∧ rbE.x29 = rb0.sp - 0x60#64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
      (rbE.x21 = vecNoneNicheWord ∨ rbE.x20 = 0#64) ∧ newPb.inner = some (.v1 v1Pb') ∧
      encodeState newPb = out.state ∧ out.state.length < 2 ^ 31 ∧ out.msg ≠ [] ∧
      out.key = (if mk.isEmpty then none else some mk) ∧
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 = .ok out ∧
      encodePhysNeed ≤ pa ∧ encodeSlotsNeed ≤ sa ∧
      physAvail - physNeed ≤ pa - encodePhysNeed ∧
      slotsAvail - slotsNeed ≤ sa - encodeSlotsNeed⌝ ∗ _) ?_
  apply Carbon.pure_sepConj_elim_left; intro hp
  refine pure_sepConj_intro_left (hout_le out hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ?_
  rw [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ pa)
  rw [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans (by generalize ctx = c; sep_frame; exact Entails.rfl) (sepConj_mono_right ctx ?_)
  exact pure_sepConj_intro_left hp Entails.rfl

end LibsignalBinary.Proofs.Cli.SpqrSendStateEncode
