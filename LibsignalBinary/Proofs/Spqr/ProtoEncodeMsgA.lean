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
public import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs
import GeneratedLean.VDec.SpqrEncChainParamsDecomp
import GeneratedLean.VDec.SpqrEncAuthDecomp
import GeneratedLean.VDec.SpqrEncEpochDirDecomp
import ProofLib.ABI.V2
import ProofLib.VDec.V2

/-!
# SPQR v1.6.0 `prost::encoding::message::encode` Leaf A (`LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA`)

Proves `0-sorry` pre-reserved `AbiCallOk` contracts for `ChainParams::encode`,
`Authenticator::encode`, and `EpochDirection::encode` via `ProofLib.VDec.V2`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU32 ptsToU64
  ptsToUninit sepExists_intro pure_sepConj_intro_left addPState subPState)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec CallSig FnSpecAt fnSpecAt_of_abiCallOk)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB ProtoAuthenticator AuthenticatorPB
  EpochDirectionPB)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType encodeVarint encodeKey encodeUint32Field
  encodeBytesField encodeMessage)
open CryptoVerification.SpqrV1.ProtoRepr (u32VarintFieldEncodedLen bytesFieldEncodedLen
  chainParamsPBEncodedLen authenticatorPBEncodedLen epochDirectionPBEncodedLen
  u32VarintFieldEncodedLen_le_six chainParamsPBEncodedLen_eq_proto
  authenticatorPBEncodedLen_eq_proto epochDirectionPBEncodedLen_eq_proto)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ProtoAuthenticatorOwn EpochDirectionPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (encodeVarintAtom msgEncChainParamsAtom
  msgEncAuthenticatorAtom msgEncEpochDirectionAtom veneer_none_of_all ProtoEncodePlacement
  ProtoEncodeCodeCtx SpqrByteVecCapOwn uninit_split_at prostEncodeVarintCapSpec
  prostMsgEncodeChainParamsCapSpec prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (encodeVarint_len_pos bv64_cap_ne_len
  prost_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (countLeadingZeros64_bitvec_eq_clz
  hw_u32_field_len_64 bv64_ofNat_add hw_bytes_field_len list_nil_of_bv64_len_eq_zero
  bv64_dst_bound bv64_len_toNat encodeKey_1_varint encodeKey_2_varint
  encodeKey_1_lenDelim encodeKey_2_lenDelim encodeKey_3_lenDelim encodeUint32Field_zero
  encodeUint32Field_ne_zero encodeBytesField_nil bytesField_split ctx_encode_varint ctx_msg_enc_cp
  ctx_msg_enc_auth ctx_msg_enc_dir VecCapFacts spqrByteVecCapOwn_close_byte
  spqrByteVecCapOwn_close_slice VecBody vecBody_of_pos TwoVecFrame twoVec_pack)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (
  liftFn_abiCallOk_liveVen_deadBlocks memcpyUninitV2Spec fnSpecAt_memcpyUninit
  ptsToU64_eq ofNat_add_one sub_eq_cap_ne_len sub_hi_false
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgV2Defs (
  uninit_len_toNat vecCap_open vecCap_close_u8 vecCap_close_slice
  encodeVarintV2Spec fnSpecAt_encodeVarint
  msgEncodeFixedV2Spec msgEncodeDyn1V2Spec chainParamsV2Spec
)
open GeneratedLean.VDec.SpqrEncChainParamsDecomp (spqrEncChainParamsMachCFG spqrEncChainParamsHints
  spqrEncChainParamsIR spqrEncChainParams_decompiled
  spqrEncChainParams_ir_0 spqrEncChainParams_ir_1 spqrEncChainParams_ir_2
  spqrEncChainParams_ir_3 spqrEncChainParams_ir_4 spqrEncChainParams_ir_5
  spqrEncChainParams_ir_6 spqrEncChainParams_ir_7 spqrEncChainParams_ir_8
  spqrEncChainParams_ir_9 spqrEncChainParams_ir_10)
open GeneratedLean.VDec.SpqrEncAuthDecomp (spqrEncAuthMachCFG spqrEncAuthHints
  spqrEncAuthIR spqrEncAuth_decompiled
  spqrEncAuth_ir_0 spqrEncAuth_ir_1 spqrEncAuth_ir_2 spqrEncAuth_ir_3 spqrEncAuth_ir_4
  spqrEncAuth_ir_5 spqrEncAuth_ir_6 spqrEncAuth_ir_7 spqrEncAuth_ir_8 spqrEncAuth_ir_9
  spqrEncAuth_ir_10 spqrEncAuth_ir_11 spqrEncAuth_ir_12 spqrEncAuth_ir_13 spqrEncAuth_ir_14)
open GeneratedLean.VDec.SpqrEncEpochDirDecomp (spqrEncEpochDirMachCFG spqrEncEpochDirHints
  spqrEncEpochDirIR spqrEncEpochDir_decompiled
  spqrEncEpochDir_ir_0 spqrEncEpochDir_ir_1 spqrEncEpochDir_ir_2 spqrEncEpochDir_ir_3
  spqrEncEpochDir_ir_4 spqrEncEpochDir_ir_5 spqrEncEpochDir_ir_6 spqrEncEpochDir_ir_7
  spqrEncEpochDir_ir_8 spqrEncEpochDir_ir_9 spqrEncEpochDir_ir_10 spqrEncEpochDir_ir_11
  spqrEncEpochDir_ir_12 spqrEncEpochDir_ir_13 spqrEncEpochDir_ir_14 spqrEncEpochDir_ir_15
  spqrEncEpochDir_ir_16 spqrEncEpochDir_ir_17 spqrEncEpochDir_ir_18)
open VDec.IR (BlockId Val)
open VDec.V2 (CallCfg wpBlock wpBlock_step)

/-! ## 1. Shared V2 Arithmetic, Frame & Callee Helpers -/

private theorem sh6_eq (v : BitVec 64) : v >>> (6 % 64) = v >>> 6 := rfl
private theorem sh3_eq (v : BitVec 32) : v <<< (3 % 32) = v <<< 3 := rfl
private theorem trunc32_zext64 (v : BitVec 32) : BitVec.truncate 32 (v.zeroExtend 64) = v := by
  bv_solve

private theorem hw_u32_ir {v : BitVec 32} (hne : v ≠ 0#32) :
    ((((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
       ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3) +
       73#64) >>> 6) + 1#64) =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := by
  simpa only [countLeadingZeros64_bitvec_eq_clz] using hw_u32_field_len_64 hne

private theorem hw_u32_or1_ir {v : BitVec 32} (hne : v ≠ 0#32) :
    ((((BitVec.ofNat 64 (Arm64.countLeadingZeros ((v ||| 1#32).zeroExtend 64)) ^^^ 63#64) +
       ((BitVec.ofNat 64 (Arm64.countLeadingZeros ((v ||| 1#32).zeroExtend 64)) ^^^ 63#64) <<< 3) +
       73#64) >>> 6) + 1#64) =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := by
  have h1 : (v ||| 1#32).zeroExtend 64 = v.zeroExtend 64 ||| 1#64 := by bv_solve
  rw [h1]; exact hw_u32_ir hne

private theorem hw_bytes_ir {bs : List (BitVec 8)} (hne : bs ≠ []) (hlt : bs.length < 2 ^ 63) :
    BitVec.ofNat 64 bs.length +
      (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) +
        ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) <<< 3) +
        73#64) >>> 6) + 1#64 =
      BitVec.ofNat 64 (bytesFieldEncodedLen bs) := by
  simpa only [countLeadingZeros64_bitvec_eq_clz] using hw_bytes_field_len hne hlt

private theorem tag_wire_eq (tag : BitVec 32) :
    ((2#32 ||| (tag <<< 3)).zeroExtend 64) =
      ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 := by
  dsimp only [WireType.toU32]; bv_solve

private theorem add_cs_false {a b : Nat} (hfit : a + b < 2 ^ 64)
    (h : ConditionHolds .CS (addPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true) : False := by
  simp [ConditionHolds, addPState, AtomSep.AddWithCarry, BitVec.msb_eq_decide] at h; omega

private theorem add_cc_zero_false {b : Nat}
    (h : ConditionHolds .CC (addPState 0#64 (BitVec.ofNat 64 b)) = false) : False := by
  simp [ConditionHolds, addPState, AtomSep.AddWithCarry, BitVec.msb_eq_decide] at h; omega

private def twoVecPts (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac)
    (cap1 cap2 : Nat) (v1 v2 : List (BitVec 8)) : SepProp :=
  ptsTo msgPtr dq (leBytes64 (BitVec.ofNat 64 cap1)) ∗
  ptsTo (msgPtr + 8#64) dq (leBytes64 bufPtr1) ∗
  ptsTo (msgPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 v1.length)) ∗
  VecBody block bufPtr1 dq cap1 v1 ∗
  ptsTo (msgPtr + 24#64) dq (leBytes64 (BitVec.ofNat 64 cap2)) ∗
  ptsTo (msgPtr + 32#64) dq (leBytes64 bufPtr2) ∗
  ptsTo (msgPtr + 40#64) dq (leBytes64 (BitVec.ofNat 64 v2.length)) ∗
  VecBody block bufPtr2 dq cap2 v2

private theorem twoVecPts_eq (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac)
    (cap1 cap2 : Nat) (v1 v2 : List (BitVec 8)) :
    twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 v1 v2 =
      TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 v1 v2 := rfl

private theorem ptsToU32_eq (p : BitVec 64) (dq : Dfrac) (w : BitVec 32) :
    ptsToU32 p dq w = ptsTo p dq (leBytes32 w) := rfl

/-! ## 2. `ChainParams::encode` (`spqrEncChainParams`) -/

private def deadCpBlocks : List BlockId := [11, 12]

private theorem cp_live_blks :
    ∀ b < 11, (spqrEncChainParamsIR.markDeadBlocks deadCpBlocks).blocks[b]? =
      spqrEncChainParamsIR.blocks[b]? := by
  intro b hb
  match b, hb with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
  | _ + 11, hb => omega

private theorem cp_blk4_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {p : ChainParamsPB} {vecPtr bufPtr : BitVec 64} {cap : Nat}
    {curBs outFull : List (BitVec 8)}
    (hvarint : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hooo_ne : p.maxOooKeys ≠ 0#32)
    (hfit_o : curBs.length + (encodeUint32Field 2#32 p.maxOooKeys).length ≤ cap)
    (hout_o : curBs ++ encodeUint32Field 2#32 p.maxOooKeys = outFull) :
    (□ ctx ∗ SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncChainParamsMachCFG.markDeadBlocks deadCpBlocks)
          spqrEncChainParamsHints 48 .sysv)
        (spqrEncChainParamsIR.markDeadBlocks deadCpBlocks) allocaBase
        (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
        4 [.i64 vecPtr, .i64 (p.maxOooKeys.zeroExtend 64)]
        (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap outFull) := by
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  have henc_o : encodeUint32Field 2#32 p.maxOooKeys =
      [0x10#8] ++ encodeVarint (p.maxOooKeys.zeroExtend 64) := by
    rw [encodeUint32Field_ne_zero 2#32 p.maxOooKeys hooo_ne, encodeKey_2_varint]
  have hvpos := encodeVarint_len_pos (p.maxOooKeys.zeroExtend 64)
  have hfit_1 : curBs.length + 1 + (encodeVarint (p.maxOooKeys.zeroExtend 64)).length ≤ cap := by
    rw [henc_o, List.length_append, List.length_singleton] at hfit_o; omega
  have hout' : (curBs ++ [0x10#8]) ++ encodeVarint (p.maxOooKeys.zeroExtend 64) = outFull := by
    rw [List.append_assoc, ← henc_o]; exact hout_o
  iStart as [#hctx hvec]
  iDestruct (vecCap_open (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
  iApply (wpBlock_step (cp_live_blks 4 (by omega)))
  dsimp only [spqrEncChainParams_ir_4]
  wp_steps
  wp_branch hceq
  · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq)
  iApply (wpBlock_step (cp_live_blks 5 (by omega)))
  dsimp only [spqrEncChainParams_ir_5]
  rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
  iDestruct hu as [hu1 huRest]
  wp_steps
  rw [ofNat_add_one]
  iDestruct (vecCap_close_u8 curBs 0x10#8 hvf (by omega))
    with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
  simp only [trunc32_zext64]
  wp_tail_call (encodeVarintV2Spec (p.maxOooKeys.zeroExtend 64) vecPtr bufPtr cap (curBs ++ [0x10#8]))
  iSplit
  · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
      (p.maxOooKeys.zeroExtend 64) vecPtr bufPtr cap (curBs ++ [0x10#8]) hvarint))
    iExact #hctx
  iSplitL [hvec]
  · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
  rw [show (spqrEncChainParamsIR.markDeadBlocks deadCpBlocks).allocas = [] from rfl]
  dsimp only [encodeVarintV2Spec, CallSpec.fn2]
  simp only [AtomSep.emp_sepConj]
  iIntros %rv hvec
  iModIntro; rw [hout']; iExact hvec

private theorem cp_blk3_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {p : ChainParamsPB} {vecPtr bufPtr : BitVec 64} {cap : Nat}
    {bs2 outFull : List (BitVec 8)} (rv : BitVec 64)
    (hvarint : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hj0 : p.maxJump = 0#32)
    (hfit_raw : bs2.length + (ChainParamsPB.encodeRaw p).length ≤ cap)
    (hout2 : bs2 ++ ChainParamsPB.encodeRaw p = outFull) :
    (□ ctx ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncChainParamsMachCFG.markDeadBlocks deadCpBlocks)
          spqrEncChainParamsHints 48 .sysv)
        (spqrEncChainParamsIR.markDeadBlocks deadCpBlocks) allocaBase
        (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
        3 [.i64 (p.maxOooKeys.zeroExtend 64), .i64 rv, .i64 vecPtr]
        (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap outFull) := by
  have hraw_j0 : ChainParamsPB.encodeRaw p = encodeUint32Field 2#32 p.maxOooKeys := by
    unfold ChainParamsPB.encodeRaw; rw [hj0, encodeUint32Field_zero, List.nil_append]
  iStart as [#hctx hvec]
  iApply (wpBlock_step (cp_live_blks 3 (by omega)))
  dsimp only [spqrEncChainParams_ir_3]
  wp_steps
  wp_branch hooo
  · have hooo0 : p.maxOooKeys = 0#32 := by simpa using hooo
    rw [hraw_j0, hooo0, encodeUint32Field_zero, List.append_nil] at hout2
    iApply (wpBlock_step (cp_live_blks 10 (by omega)))
    dsimp only [spqrEncChainParams_ir_10]
    wp_steps; wp_ret_raw; rw [hout2]; iExact hvec
  · iApply (cp_blk4_wp hvarint hvf (by simpa using hooo)
      (by rw [← hraw_j0]; exact hfit_raw) (by rw [← hraw_j0]; exact hout2))
    iFrame!

private theorem cp_blk8_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {p : ChainParamsPB} {vecPtr bufPtr : BitVec 64} {cap : Nat}
    {bs2 outFull : List (BitVec 8)}
    (hvarint : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hj_ne : p.maxJump ≠ 0#32)
    (hfit_raw : bs2.length + (ChainParamsPB.encodeRaw p).length ≤ cap)
    (hout2 : bs2 ++ ChainParamsPB.encodeRaw p = outFull) :
    (□ ctx ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncChainParamsMachCFG.markDeadBlocks deadCpBlocks)
          spqrEncChainParamsHints 48 .sysv)
        (spqrEncChainParamsIR.markDeadBlocks deadCpBlocks) allocaBase
        (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
        8 [.i64 vecPtr, .i64 (p.maxJump.zeroExtend 64), .i64 (p.maxOooKeys.zeroExtend 64)]
        (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap outFull) := by
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  have henc_j : encodeUint32Field 1#32 p.maxJump =
      [0x08#8] ++ encodeVarint (p.maxJump.zeroExtend 64) := by
    rw [encodeUint32Field_ne_zero 1#32 p.maxJump hj_ne, encodeKey_1_varint]
  have hraw_eq : ChainParamsPB.encodeRaw p =
      ([0x08#8] ++ encodeVarint (p.maxJump.zeroExtend 64)) ++ encodeUint32Field 2#32 p.maxOooKeys := by
    unfold ChainParamsPB.encodeRaw; rw [henc_j]
  have hvpos := encodeVarint_len_pos (p.maxJump.zeroExtend 64)
  have hfit_j : bs2.length + 1 + (encodeVarint (p.maxJump.zeroExtend 64)).length +
      (encodeUint32Field 2#32 p.maxOooKeys).length ≤ cap := by
    rw [hraw_eq] at hfit_raw; simp only [List.length_append, List.length_singleton] at hfit_raw; omega
  iStart as [#hctx hvec]
  iDestruct (vecCap_open (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
  iApply (wpBlock_step (cp_live_blks 8 (by omega)))
  dsimp only [spqrEncChainParams_ir_8]
  wp_steps
  wp_branch hceq
  · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq)
  iApply (wpBlock_step (cp_live_blks 9 (by omega)))
  dsimp only [spqrEncChainParams_ir_9]
  rw [uninit_split_at bufPtr bs2.length 1 cap (by omega) hbbd]
  iDestruct hu as [hu1 huRest]
  wp_steps
  rw [ofNat_add_one]
  iDestruct (vecCap_close_u8 bs2 0x08#8 hvf (by omega))
    with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
  simp only [trunc32_zext64]
  wp_call (encodeVarintV2Spec (p.maxJump.zeroExtend 64) vecPtr bufPtr cap (bs2 ++ [0x08#8]))
  iSplit
  · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
      (p.maxJump.zeroExtend 64) vecPtr bufPtr cap (bs2 ++ [0x08#8]) hvarint))
    iExact #hctx
  iSplitL [hvec]
  · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [BitVec.zeroExtend] at *; omega
  dsimp only [encodeVarintV2Spec, CallSpec.fn2]
  iIntros %rv hvec
  let bsAfterJ := (bs2 ++ [0x08#8]) ++ encodeVarint (p.maxJump.zeroExtend 64)
  have hout_after : bsAfterJ ++ encodeUint32Field 2#32 p.maxOooKeys = outFull := by
    dsimp only [bsAfterJ]
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc [0x08#8], ← hraw_eq, hout2]
  wp_steps
  wp_branch hooo
  · iApply (cp_blk4_wp hvarint hvf (by simpa using hooo)
      (by dsimp only [bsAfterJ]; simp only [List.length_append, List.length_singleton]; omega)
      hout_after)
    iFrame!
  · have hooo0 : p.maxOooKeys = 0#32 := by simpa using hooo
    rw [hooo0, encodeUint32Field_zero, List.append_nil] at hout_after
    iApply (wpBlock_step (cp_live_blks 10 (by omega)))
    dsimp only [spqrEncChainParams_ir_10]
    wp_steps; wp_ret_raw
    rw [show (bs2 ++ [0x08#8]) ++ encodeVarint (p.maxJump.zeroExtend 64) = outFull from hout_after]
    iExact hvec

/-! ## 3. `Authenticator::encode` (`spqrEncAuth`) -/

private def deadAuthBlocks : List BlockId := [16, 17, 18, 19, 20, 21, 22]

private theorem auth_live_blks :
    ∀ b < 15, (spqrEncAuthIR.markDeadBlocks deadAuthBlocks).blocks[b]? =
      spqrEncAuthIR.blocks[b]? := by
  intro b hb
  match b, hb with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ => rfl
  | _ + 15, hb => omega

private theorem auth_blk8_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {msgPtr vecPtr bufPtr bufPtr1 bufPtr2 : BitVec 64} {dq : Dfrac}
    {a : AuthenticatorPB} {cap cap1 cap2 : Nat} {curBs outFull : List (BitVec 8)}
    (rv : BitVec 64)
    (hvarint : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hmsg48 : msgPtr.toNat + 48 ≤ 2 ^ 64)
    (hp1 : msgPtr.toNat + 24 ≤ 2 ^ 64 ∧ a.rootKey.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
      bufPtr1 ≠ 0#64 ∧ bufPtr1.toNat + cap1 ≤ 2 ^ 64)
    (hp2 : (msgPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ a.macKey.length ≤ cap2 ∧ cap2 < 2 ^ 63 ∧
      bufPtr2 ≠ 0#64 ∧ bufPtr2.toNat + cap2 ≤ 2 ^ 64)
    (hfit_m : curBs.length + (encodeBytesField 2#32 a.macKey).length ≤ cap)
    (hout_m : curBs ++ encodeBytesField 2#32 a.macKey = outFull) :
    (□ ctx ∗ twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncAuthMachCFG.markDeadBlocks deadAuthBlocks)
          spqrEncAuthHints 48 .sysv)
        (spqrEncAuthIR.markDeadBlocks deadAuthBlocks) allocaBase
        (fun _ => ProtoAuthenticatorOwn block msgPtr dq a ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
        8 [.i64 (BitVec.ofNat 64 a.macKey.length), .i64 rv, .i64 vecPtr, .i64 msgPtr]
        (fun _ => ProtoAuthenticatorOwn block msgPtr dq a ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull) := by
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  rcases hp2 with ⟨hm24, hm_le, hm_63, hm_ne, hm_bd⟩
  have hp2 : (msgPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ a.macKey.length ≤ cap2 ∧ cap2 < 2 ^ 63 ∧
      bufPtr2 ≠ 0#64 ∧ bufPtr2.toNat + cap2 ≤ 2 ^ 64 := ⟨hm24, hm_le, hm_63, hm_ne, hm_bd⟩
  have hpack_auth : twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ⊢
      ProtoAuthenticatorOwn block msgPtr dq a := by
    rw [twoVecPts_eq]
    exact pure_sepConj_intro_left hmsg48
      (twoVec_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey hp1 hp2)
  iStart as [#hctx [htwo hvec]]
  iApply (wpBlock_step (auth_live_blks 8 (by omega)))
  dsimp only [spqrEncAuth_ir_8]
  wp_steps
  wp_branch hm
  · have hm0 : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hm)
    rw [hm0, encodeBytesField_nil, List.append_nil] at hout_m
    iApply (wpBlock_step (auth_live_blks 12 (by omega)))
    dsimp only [spqrEncAuth_ir_12]
    wp_steps; wp_ret_raw
    iDestruct (hpack_auth) with [htwo] as hauth
    rw [hout_m]; iFrame!
  · have hm_ne' : a.macKey ≠ [] := fun h => by simp [h] at hm
    rcases bytesField_split encodeKey_2_lenDelim hm_ne' (curBs := curBs) (rem := 0) (cap := cap)
      (by omega) with ⟨hm_pos, henc_m, hfit_s⟩
    iDestruct (vecCap_open (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    dsimp only [twoVecPts]
    iDestruct htwo as [hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]]
    iApply (wpBlock_step (auth_live_blks 9 (by omega)))
    dsimp only [spqrEncAuth_ir_9]
    wp_steps
    wp_branch hceq
    · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq)
    iApply (wpBlock_step (auth_live_blks 10 (by omega)))
    dsimp only [spqrEncAuth_ir_10]
    rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
    iDestruct hu as [hu1 huRest]
    wp_steps
    rw [ofNat_add_one]
    iDestruct (vecCap_close_u8 curBs 0x12#8 hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
    wp_call (encodeVarintV2Spec (BitVec.ofNat 64 a.macKey.length) vecPtr bufPtr cap (curBs ++ [0x12#8]))
    iSplit
    · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
        (BitVec.ofNat 64 a.macKey.length) vecPtr bufPtr cap (curBs ++ [0x12#8]) hvarint))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]
    iIntros %rv2 hvec
    let midBs := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 a.macKey.length)
    have hmid_len : midBs.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 a.macKey.length)).length := by
      dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
    iDestruct (vecCap_open (bs := midBs) (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    wp_steps
    wp_branch hhi
    · exact False.elim (sub_hi_false (by omega) hc63 hhi)
    have hbody2 := vecBody_of_pos block bufPtr2 dq cap2 a.macKey hm_pos hm_le
    rw [hbody2, uninit_split_at bufPtr midBs.length a.macKey.length cap (by omega) hbbd,
      uninit_len_toNat hm_le hm_63]
    iDestruct hu as [huSlice huRest]
    iDestruct hb2 as [hmData hmTail]
    iApply (wpBlock_step (auth_live_blks 11 (by omega)))
    dsimp only [spqrEncAuth_ir_11]
    wp_steps
    wp_call (memcpyUninitV2Spec dq a.macKey)
    iSplit
    · iApply (fnSpecAt_memcpyUninit (AbiCallOk.mono_ctx hmemcpy (memcpy_uninit_sym_ok dq a.macKey hsym_memcpy)))
      iExact #hctx
    iSplitL [huSlice hmData]
    · dsimp only [memcpyUninitV2Spec, CallSpec.fn3, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
      iFrame!
    dsimp only [memcpyUninitV2Spec, CallSpec.fn3]
    iIntros %rv3 [hDst [hmData _]]
    wp_steps; wp_jump
    iDestruct (vecCap_close_slice midBs a.macKey (by omega) hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hDst huRest] as hvec
    have hb2_back : (ptsTo bufPtr2 dq a.macKey ∗
        (if dq = .full then ptsToUninit (bufPtr2 + BitVec.ofNat 64 a.macKey.length) (cap2 - a.macKey.length) ∗
          block bufPtr2 cap2 else emp)) ⊢ VecBody block bufPtr2 dq cap2 a.macKey := by
      rw [hbody2]; exact Entails.rfl
    iDestruct (hb2_back) with [hmData hmTail] as hb2
    iApply (wpBlock_step (auth_live_blks 12 (by omega)))
    dsimp only [spqrEncAuth_ir_12]
    wp_steps; wp_ret_raw
    have hout_eq : midBs ++ a.macKey = outFull := by
      simp only [midBs, henc_m, List.append_assoc] at hout_m ⊢; exact hout_m
    rw [hout_eq]
    iSplitL [hc1 hp1W hl1 hb1 hc2 hp2W hl2 hb2]
    · iApply (hpack_auth); dsimp only [twoVecPts]; iFrame!
    · iExact hvec

private theorem auth_blk4_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {msgPtr vecPtr bufPtr bufPtr1 bufPtr2 : BitVec 64} {dq : Dfrac}
    {a : AuthenticatorPB} {cap cap1 cap2 : Nat} {bs : List (BitVec 8)}
    (hvarint : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hmsg48 : msgPtr.toNat + 48 ≤ 2 ^ 64)
    (hp1 : msgPtr.toNat + 24 ≤ 2 ^ 64 ∧ a.rootKey.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
      bufPtr1 ≠ 0#64 ∧ bufPtr1.toNat + cap1 ≤ 2 ^ 64)
    (hp2 : (msgPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ a.macKey.length ≤ cap2 ∧ cap2 < 2 ^ 63 ∧
      bufPtr2 ≠ 0#64 ∧ bufPtr2.toNat + cap2 ≤ 2 ^ 64)
    (hfit : bs.length + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length ≤ cap) :
    (□ ctx ∗ twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ [0x12#8])) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncAuthMachCFG.markDeadBlocks deadAuthBlocks)
          spqrEncAuthHints 48 .sysv)
        (spqrEncAuthIR.markDeadBlocks deadAuthBlocks) allocaBase
        (fun _ => ProtoAuthenticatorOwn block msgPtr dq a ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a))
        4 [.i64 vecPtr, .i64 (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length),
           .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length), .i64 msgPtr]
        (fun _ => ProtoAuthenticatorOwn block msgPtr dq a ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a)) := by
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  rcases hp1 with ⟨hr24, hr_le, hr_63, hr_ne, hr_bd⟩
  have hp1 : msgPtr.toNat + 24 ≤ 2 ^ 64 ∧ a.rootKey.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
      bufPtr1 ≠ 0#64 ∧ bufPtr1.toNat + cap1 ≤ 2 ^ 64 := ⟨hr24, hr_le, hr_63, hr_ne, hr_bd⟩
  have hmsg_eq : encodeMessage ProtoAuthenticator.encodeRaw 2#32 a =
      [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length) ++
        ProtoAuthenticator.encodeRaw a := by
    unfold encodeMessage; rw [encodeKey_2_lenDelim]
  have hraw_def : ProtoAuthenticator.encodeRaw a =
      encodeBytesField 1#32 a.rootKey ++ encodeBytesField 2#32 a.macKey := rfl
  have hmsg_len : (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length =
      1 + (encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)).length +
        (ProtoAuthenticator.encodeRaw a).length := by
    rw [hmsg_eq, List.length_append, List.length_append, List.length_singleton]
  let bs1 := bs ++ [0x12#8]
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)
  let outFull := bs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a
  iStart as [#hctx [htwo hvec]]
  iApply (wpBlock_step (auth_live_blks 4 (by omega)))
  dsimp only [spqrEncAuth_ir_4]
  wp_steps
  wp_call (encodeVarintV2Spec (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length) vecPtr bufPtr cap bs1)
  iSplit
  · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
      (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length) vecPtr bufPtr cap bs1 hvarint))
    iExact #hctx
  iSplitL [hvec]
  · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [bs1]; simp only [List.length_append, List.length_singleton]; omega
  dsimp only [encodeVarintV2Spec, CallSpec.fn2]
  iIntros %rv hvec
  wp_steps
  wp_branch hr
  · have hr0 : a.rootKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hr)
    have hraw_r0 : ProtoAuthenticator.encodeRaw a = encodeBytesField 2#32 a.macKey := by
      rw [hraw_def, hr0, encodeBytesField_nil, List.nil_append]
    iApply (auth_blk8_wp (curBs := bs2) (outFull := outFull) rv hvarint hmemcpy hsym_memcpy hvf hmsg48 hp1 hp2
      (by dsimp only [bs2, bs1]; rw [← hraw_r0]; simp only [List.length_append, List.length_singleton]; omega)
      (by dsimp only [bs2, bs1, outFull]; rw [← hraw_r0, hmsg_eq]; simp only [List.append_assoc]))
    iFrame!
  · have hr_ne' : a.rootKey ≠ [] := fun h => by simp [h] at hr
    have hraw_len : (ProtoAuthenticator.encodeRaw a).length =
        (encodeBytesField 1#32 a.rootKey).length + (encodeBytesField 2#32 a.macKey).length := by
      rw [hraw_def, List.length_append]
    rcases bytesField_split encodeKey_1_lenDelim hr_ne' (curBs := bs2)
      (rem := (encodeBytesField 2#32 a.macKey).length) (cap := cap)
      (by dsimp only [bs2, bs1]; simp only [List.length_append, List.length_singleton]; omega) with
      ⟨hr_pos, henc_r, hfit_s⟩
    have hbs2_lt : bs2.length < cap := by omega
    iDestruct (vecCap_open (bs := bs2) (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    dsimp only [twoVecPts]
    iDestruct htwo as [hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]]
    iApply (wpBlock_step (auth_live_blks 5 (by omega)))
    dsimp only [spqrEncAuth_ir_5]
    wp_steps
    wp_branch hceq
    · exact False.elim (sub_eq_cap_ne_len hbs2_lt hc63 hceq)
    iApply (wpBlock_step (auth_live_blks 6 (by omega)))
    dsimp only [spqrEncAuth_ir_6]
    rw [uninit_split_at bufPtr bs2.length 1 cap (by omega) hbbd]
    iDestruct hu as [hu1 huRest]
    wp_steps
    rw [ofNat_add_one]
    iDestruct (vecCap_close_u8 bs2 0x0a#8 hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
    wp_call (encodeVarintV2Spec (BitVec.ofNat 64 a.rootKey.length) vecPtr bufPtr cap (bs2 ++ [0x0a#8]))
    iSplit
    · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
        (BitVec.ofNat 64 a.rootKey.length) vecPtr bufPtr cap (bs2 ++ [0x0a#8]) hvarint))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]
    iIntros %rv2 hvec
    let midBs := (bs2 ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 a.rootKey.length)
    have hmid_len : midBs.length = bs2.length + 1 + (encodeVarint (BitVec.ofNat 64 a.rootKey.length)).length := by
      dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
    iDestruct (vecCap_open (bs := midBs) (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    wp_steps
    wp_branch hhi
    · exact False.elim (sub_hi_false (by omega) hc63 hhi)
    have hbody1 := vecBody_of_pos block bufPtr1 dq cap1 a.rootKey hr_pos hr_le
    rw [hbody1, uninit_split_at bufPtr midBs.length a.rootKey.length cap (by omega) hbbd,
      uninit_len_toNat hr_le hr_63]
    iDestruct hu as [huSlice huRest]
    iDestruct hb1 as [hrData hrTail]
    iApply (wpBlock_step (auth_live_blks 7 (by omega)))
    dsimp only [spqrEncAuth_ir_7]
    wp_steps
    wp_call (memcpyUninitV2Spec dq a.rootKey)
    iSplit
    · iApply (fnSpecAt_memcpyUninit (AbiCallOk.mono_ctx hmemcpy (memcpy_uninit_sym_ok dq a.rootKey hsym_memcpy)))
      iExact #hctx
    iSplitL [huSlice hrData]
    · dsimp only [memcpyUninitV2Spec, CallSpec.fn3, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
      iFrame!
    dsimp only [memcpyUninitV2Spec, CallSpec.fn3]
    iIntros %rv3 [hDst [hrData _]]
    wp_steps; wp_jump
    iDestruct (vecCap_close_slice midBs a.rootKey (by omega) hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hDst huRest] as hvec
    have hb1_back : (ptsTo bufPtr1 dq a.rootKey ∗
        (if dq = .full then ptsToUninit (bufPtr1 + BitVec.ofNat 64 a.rootKey.length) (cap1 - a.rootKey.length) ∗
          block bufPtr1 cap1 else emp)) ⊢ VecBody block bufPtr1 dq cap1 a.rootKey := by
      rw [hbody1]; exact Entails.rfl
    iDestruct (hb1_back) with [hrData hrTail] as hb1
    iApply (auth_blk8_wp (curBs := midBs ++ a.rootKey) (outFull := outFull) rv3 hvarint hmemcpy hsym_memcpy hvf hmsg48 hp1 hp2
      (by rw [List.length_append, hmid_len]; omega)
      (by dsimp only [midBs, bs2, bs1, outFull]; rw [hmsg_eq, hraw_def, henc_r]; simp only [List.append_assoc]))
    dsimp only [twoVecPts]; iFrame!

/-! ## 4. `EpochDirection::encode` (`spqrEncEpochDir`) -/

private def deadDirBlocks : List BlockId := [20, 21, 22, 23, 24, 25, 26]

private theorem dir_live_blks :
    ∀ b < 19, (spqrEncEpochDirIR.markDeadBlocks deadDirBlocks).blocks[b]? =
      spqrEncEpochDirIR.blocks[b]? := by
  intro b hb
  match b, hb with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ => rfl
  | _ + 19, hb => omega

private def dirFramePts (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac) (cap1 cap2 : Nat)
    (ed : EpochDirectionPB) (pad : List (BitVec 8)) : SepProp :=
  twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed.next ed.prev ∗
  ptsTo (msgPtr + 48#64) dq (leBytes32 ed.ctr) ∗
  ptsTo (msgPtr + 52#64) dq pad

private theorem dirFramePts_pack (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac) (cap1 cap2 : Nat)
    (ed : EpochDirectionPB) (pad : List (BitVec 8))
    (hpad : msgPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hp1 : msgPtr.toNat + 24 ≤ 2 ^ 64 ∧ ed.next.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
      bufPtr1 ≠ 0#64 ∧ bufPtr1.toNat + cap1 ≤ 2 ^ 64)
    (hp2 : (msgPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ ed.prev.length ≤ cap2 ∧ cap2 < 2 ^ 63 ∧
      bufPtr2 ≠ 0#64 ∧ bufPtr2.toNat + cap2 ≤ 2 ^ 64) :
    dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ⊢
      EpochDirectionPBOwn block msgPtr dq ed := by
  dsimp only [dirFramePts, EpochDirectionPBOwn]
  rw [twoVecPts_eq, ← ptsToU32_eq]
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left hpad ?_
  exact Entails.trans
    (AtomSep.sepConj_mono_left _ (twoVec_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed.next ed.prev hp1 hp2))
    (by sep_perm)

private theorem dir_blk11_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {msgPtr vecPtr bufPtr bufPtr1 bufPtr2 : BitVec 64} {dq : Dfrac}
    {ed : EpochDirectionPB} {pad curBs outFull : List (BitVec 8)} {cap cap1 cap2 : Nat}
    (rv : BitVec 64)
    (hvarint : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hpad : msgPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hp1 : msgPtr.toNat + 24 ≤ 2 ^ 64 ∧ ed.next.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
      bufPtr1 ≠ 0#64 ∧ bufPtr1.toNat + cap1 ≤ 2 ^ 64)
    (hp2 : (msgPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ ed.prev.length ≤ cap2 ∧ cap2 < 2 ^ 63 ∧
      bufPtr2 ≠ 0#64 ∧ bufPtr2.toNat + cap2 ≤ 2 ^ 64)
    (hfit_p : curBs.length + (encodeBytesField 3#32 ed.prev).length ≤ cap)
    (hout_p : curBs ++ encodeBytesField 3#32 ed.prev = outFull) :
    (□ ctx ∗ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncEpochDirMachCFG.markDeadBlocks deadDirBlocks)
          spqrEncEpochDirHints 48 .sysv)
        (spqrEncEpochDirIR.markDeadBlocks deadDirBlocks) allocaBase
        (fun _ => EpochDirectionPBOwn block msgPtr dq ed ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
        11 [.i64 (BitVec.ofNat 64 ed.prev.length), .i64 rv, .i64 vecPtr, .i64 msgPtr]
        (fun _ => EpochDirectionPBOwn block msgPtr dq ed ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull) := by
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  rcases hp2 with ⟨hp24, hp_le, hp_63, hp_ne, hp_bd⟩
  have hp2 : (msgPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ ed.prev.length ≤ cap2 ∧ cap2 < 2 ^ 63 ∧
      bufPtr2 ≠ 0#64 ∧ bufPtr2.toNat + cap2 ≤ 2 ^ 64 := ⟨hp24, hp_le, hp_63, hp_ne, hp_bd⟩
  have hpack := dirFramePts_pack block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad hpad hp1 hp2
  iStart as [#hctx [hdir hvec]]
  iApply (wpBlock_step (dir_live_blks 11 (by omega)))
  dsimp only [spqrEncEpochDir_ir_11]
  wp_steps
  wp_branch hp
  · have hp0 : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hp)
    rw [hp0, encodeBytesField_nil, List.append_nil] at hout_p
    iApply (wpBlock_step (dir_live_blks 15 (by omega)))
    dsimp only [spqrEncEpochDir_ir_15]
    wp_steps; wp_ret_raw
    iDestruct (hpack) with [hdir] as hed
    rw [hout_p]; iFrame!
  · have hp_ne' : ed.prev ≠ [] := fun h => by simp [h] at hp
    rcases bytesField_split encodeKey_3_lenDelim hp_ne' (curBs := curBs) (rem := 0) (cap := cap)
      (by omega) with ⟨hp_pos, henc_p, hfit_s⟩
    iDestruct (vecCap_open (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    dsimp only [dirFramePts, twoVecPts]
    iDestruct hdir as [[hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]] [hctr hpadW]]
    iApply (wpBlock_step (dir_live_blks 12 (by omega)))
    dsimp only [spqrEncEpochDir_ir_12]
    wp_steps
    wp_branch hceq
    · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq)
    iApply (wpBlock_step (dir_live_blks 13 (by omega)))
    dsimp only [spqrEncEpochDir_ir_13]
    rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
    iDestruct hu as [hu1 huRest]
    wp_steps
    rw [ofNat_add_one]
    iDestruct (vecCap_close_u8 curBs 0x1a#8 hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
    wp_call (encodeVarintV2Spec (BitVec.ofNat 64 ed.prev.length) vecPtr bufPtr cap (curBs ++ [0x1a#8]))
    iSplit
    · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
        (BitVec.ofNat 64 ed.prev.length) vecPtr bufPtr cap (curBs ++ [0x1a#8]) hvarint))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]
    iIntros %rv2 hvec
    let midBs := (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 ed.prev.length)
    have hmid_len : midBs.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 ed.prev.length)).length := by
      dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
    iDestruct (vecCap_open (bs := midBs) (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    wp_steps
    wp_branch hhi
    · exact False.elim (sub_hi_false (by omega) hc63 hhi)
    have hbody2 := vecBody_of_pos block bufPtr2 dq cap2 ed.prev hp_pos hp_le
    rw [hbody2, uninit_split_at bufPtr midBs.length ed.prev.length cap (by omega) hbbd,
      uninit_len_toNat hp_le hp_63]
    iDestruct hu as [huSlice huRest]
    iDestruct hb2 as [hpData hpTail]
    iApply (wpBlock_step (dir_live_blks 14 (by omega)))
    dsimp only [spqrEncEpochDir_ir_14]
    wp_steps
    wp_call (memcpyUninitV2Spec dq ed.prev)
    iSplit
    · iApply (fnSpecAt_memcpyUninit (AbiCallOk.mono_ctx hmemcpy (memcpy_uninit_sym_ok dq ed.prev hsym_memcpy)))
      iExact #hctx
    iSplitL [huSlice hpData]
    · dsimp only [memcpyUninitV2Spec, CallSpec.fn3, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
      iFrame!
    dsimp only [memcpyUninitV2Spec, CallSpec.fn3]
    iIntros %rv3 [hDst [hpData _]]
    wp_steps; wp_jump
    iDestruct (vecCap_close_slice midBs ed.prev (by omega) hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hDst huRest] as hvec
    have hb2_back : (ptsTo bufPtr2 dq ed.prev ∗
        (if dq = .full then ptsToUninit (bufPtr2 + BitVec.ofNat 64 ed.prev.length) (cap2 - ed.prev.length) ∗
          block bufPtr2 cap2 else emp)) ⊢ VecBody block bufPtr2 dq cap2 ed.prev := by
      rw [hbody2]; exact Entails.rfl
    iDestruct (hb2_back) with [hpData hpTail] as hb2
    iApply (wpBlock_step (dir_live_blks 15 (by omega)))
    dsimp only [spqrEncEpochDir_ir_15]
    wp_steps; wp_ret_raw
    have hout_eq : midBs ++ ed.prev = outFull := by
      simp only [midBs, henc_p, List.append_assoc] at hout_p ⊢; exact hout_p
    rw [hout_eq]
    iSplitL [hc1 hp1W hl1 hb1 hc2 hp2W hl2 hb2 hctr hpadW]
    · iApply (hpack); dsimp only [dirFramePts, twoVecPts]; iFrame!
    · iExact hvec

private theorem dir_blk7_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {msgPtr vecPtr bufPtr bufPtr1 bufPtr2 : BitVec 64} {dq : Dfrac}
    {ed : EpochDirectionPB} {pad curBs outFull : List (BitVec 8)} {cap cap1 cap2 : Nat}
    (rv : BitVec 64)
    (hvarint : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hpad : msgPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hp1 : msgPtr.toNat + 24 ≤ 2 ^ 64 ∧ ed.next.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
      bufPtr1 ≠ 0#64 ∧ bufPtr1.toNat + cap1 ≤ 2 ^ 64)
    (hp2 : (msgPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ ed.prev.length ≤ cap2 ∧ cap2 < 2 ^ 63 ∧
      bufPtr2 ≠ 0#64 ∧ bufPtr2.toNat + cap2 ≤ 2 ^ 64)
    (hfit_np : curBs.length + (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length ≤ cap)
    (hout_np : curBs ++ encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev = outFull) :
    (□ ctx ∗ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap curBs) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncEpochDirMachCFG.markDeadBlocks deadDirBlocks)
          spqrEncEpochDirHints 48 .sysv)
        (spqrEncEpochDirIR.markDeadBlocks deadDirBlocks) allocaBase
        (fun _ => EpochDirectionPBOwn block msgPtr dq ed ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull)
        7 [.i64 (BitVec.ofNat 64 ed.next.length), .i64 (BitVec.ofNat 64 ed.prev.length),
           .i64 vecPtr, .i64 msgPtr, .i64 rv]
        (fun _ => EpochDirectionPBOwn block msgPtr dq ed ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull) := by
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  rcases hp1 with ⟨hn24, hn_le, hn_63, hn_ne, hn_bd⟩
  have hp1 : msgPtr.toNat + 24 ≤ 2 ^ 64 ∧ ed.next.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
      bufPtr1 ≠ 0#64 ∧ bufPtr1.toNat + cap1 ≤ 2 ^ 64 := ⟨hn24, hn_le, hn_63, hn_ne, hn_bd⟩
  iStart as [#hctx [hdir hvec]]
  iApply (wpBlock_step (dir_live_blks 7 (by omega)))
  dsimp only [spqrEncEpochDir_ir_7]
  wp_steps
  wp_branch hn
  · have hn0 : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hn)
    rw [hn0, encodeBytesField_nil, List.append_nil] at hout_np
    iApply (dir_blk11_wp rv hvarint hmemcpy hsym_memcpy hvf hpad hp1 hp2
      (by rw [hn0, encodeBytesField_nil] at hfit_np; simpa using hfit_np) hout_np)
    iFrame!
  · have hn_ne' : ed.next ≠ [] := fun h => by simp [h] at hn
    rcases bytesField_split encodeKey_2_lenDelim hn_ne' (curBs := curBs)
      (rem := (encodeBytesField 3#32 ed.prev).length) (cap := cap) (by omega) with
      ⟨hn_pos, henc_n, hfit_s⟩
    iDestruct (vecCap_open (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    dsimp only [dirFramePts, twoVecPts]
    iDestruct hdir as [[hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]] [hctr hpadW]]
    iApply (wpBlock_step (dir_live_blks 8 (by omega)))
    dsimp only [spqrEncEpochDir_ir_8]
    wp_steps
    wp_branch hceq
    · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq)
    iApply (wpBlock_step (dir_live_blks 9 (by omega)))
    dsimp only [spqrEncEpochDir_ir_9]
    rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbbd]
    iDestruct hu as [hu1 huRest]
    wp_steps
    rw [ofNat_add_one]
    iDestruct (vecCap_close_u8 curBs 0x12#8 hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
    wp_call (encodeVarintV2Spec (BitVec.ofNat 64 ed.next.length) vecPtr bufPtr cap (curBs ++ [0x12#8]))
    iSplit
    · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
        (BitVec.ofNat 64 ed.next.length) vecPtr bufPtr cap (curBs ++ [0x12#8]) hvarint))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]
    iIntros %rv2 hvec
    let midBs := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 ed.next.length)
    have hmid_len : midBs.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 ed.next.length)).length := by
      dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
    iDestruct (vecCap_open (bs := midBs) (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    wp_steps
    wp_branch hhi
    · exact False.elim (sub_hi_false (by omega) hc63 hhi)
    have hbody1 := vecBody_of_pos block bufPtr1 dq cap1 ed.next hn_pos hn_le
    rw [hbody1, uninit_split_at bufPtr midBs.length ed.next.length cap (by omega) hbbd,
      uninit_len_toNat hn_le hn_63]
    iDestruct hu as [huSlice huRest]
    iDestruct hb1 as [hnData hnTail]
    iApply (wpBlock_step (dir_live_blks 10 (by omega)))
    dsimp only [spqrEncEpochDir_ir_10]
    wp_steps
    wp_call (memcpyUninitV2Spec dq ed.next)
    iSplit
    · iApply (fnSpecAt_memcpyUninit (AbiCallOk.mono_ctx hmemcpy (memcpy_uninit_sym_ok dq ed.next hsym_memcpy)))
      iExact #hctx
    iSplitL [huSlice hnData]
    · dsimp only [memcpyUninitV2Spec, CallSpec.fn3, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
      iFrame!
    dsimp only [memcpyUninitV2Spec, CallSpec.fn3]
    iIntros %rv3 [hDst [hnData _]]
    wp_steps; wp_jump
    iDestruct (vecCap_close_slice midBs ed.next (by omega) hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hDst huRest] as hvec
    have hb1_back : (ptsTo bufPtr1 dq ed.next ∗
        (if dq = .full then ptsToUninit (bufPtr1 + BitVec.ofNat 64 ed.next.length) (cap1 - ed.next.length) ∗
          block bufPtr1 cap1 else emp)) ⊢ VecBody block bufPtr1 dq cap1 ed.next := by
      rw [hbody1]; exact Entails.rfl
    iDestruct (hb1_back) with [hnData hnTail] as hb1
    iApply (dir_blk11_wp (curBs := midBs ++ ed.next) (outFull := outFull) rv3 hvarint hmemcpy hsym_memcpy hvf hpad hp1 hp2
      (by rw [List.length_append, hmid_len]; omega)
      (by simp only [midBs, henc_n, List.append_assoc] at hout_np ⊢; exact hout_np))
    dsimp only [dirFramePts, twoVecPts]; iFrame!

private theorem dir_blk4_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {tag : BitVec 32} {msgPtr vecPtr bufPtr bufPtr1 bufPtr2 : BitVec 64} {dq : Dfrac}
    {ed : EpochDirectionPB} {pad bs : List (BitVec 8)} {cap cap1 cap2 : Nat}
    (hvarint : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hpad : msgPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hp1 : msgPtr.toNat + 24 ≤ 2 ^ 64 ∧ ed.next.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
      bufPtr1 ≠ 0#64 ∧ bufPtr1.toNat + cap1 ≤ 2 ^ 64)
    (hp2 : (msgPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ ed.prev.length ≤ cap2 ∧ cap2 < 2 ^ 63 ∧
      bufPtr2 ≠ 0#64 ∧ bufPtr2.toNat + cap2 ≤ 2 ^ 64)
    (hfit : bs.length + (encodeMessage EpochDirectionPB.encodeRaw tag ed).length ≤ cap) :
    (□ ctx ∗ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeKey tag .lengthDelimited)) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncEpochDirMachCFG.markDeadBlocks deadDirBlocks)
          spqrEncEpochDirHints 48 .sysv)
        (spqrEncEpochDirIR.markDeadBlocks deadDirBlocks) allocaBase
        (fun _ => EpochDirectionPBOwn block msgPtr dq ed ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed))
        4 [.i64 vecPtr, .i64 (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length),
           .i64 (ed.ctr.zeroExtend 64), .i64 (BitVec.ofNat 64 ed.next.length),
           .i64 (BitVec.ofNat 64 ed.prev.length), .i64 msgPtr]
        (fun _ => EpochDirectionPBOwn block msgPtr dq ed ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed)) := by
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  have hmsg_eq : encodeMessage EpochDirectionPB.encodeRaw tag ed =
      encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length) ++
        EpochDirectionPB.encodeRaw ed := rfl
  have hraw_def : EpochDirectionPB.encodeRaw ed =
      encodeUint32Field 1#32 ed.ctr ++ encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev := rfl
  have hmsg_len : (encodeMessage EpochDirectionPB.encodeRaw tag ed).length =
      (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length)).length +
        (EpochDirectionPB.encodeRaw ed).length := by rw [hmsg_eq, List.length_append, List.length_append]
  let bs1 := bs ++ encodeKey tag .lengthDelimited
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length)
  let outFull := bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed
  iStart as [#hctx [hdir hvec]]
  iApply (wpBlock_step (dir_live_blks 4 (by omega)))
  dsimp only [spqrEncEpochDir_ir_4]
  wp_steps
  wp_call (encodeVarintV2Spec (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length) vecPtr bufPtr cap bs1)
  iSplit
  · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
      (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length) vecPtr bufPtr cap bs1 hvarint))
    iExact #hctx
  iSplitL [hvec]
  · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    dsimp only [bs1]; rw [List.length_append]; omega
  dsimp only [encodeVarintV2Spec, CallSpec.fn2]
  iIntros %rv hvec
  wp_steps
  wp_branch hc
  · have hc0 : ed.ctr = 0#32 := by simpa using hc
    have hraw_c0 : EpochDirectionPB.encodeRaw ed =
        encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev := by
      rw [hraw_def, hc0, encodeUint32Field_zero, List.nil_append]
    have hraw_c0_len : (EpochDirectionPB.encodeRaw ed).length =
        (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length := by
      rw [hraw_c0, List.length_append]
    iApply (dir_blk7_wp (curBs := bs2) (outFull := outFull) rv hvarint hmemcpy hsym_memcpy hvf hpad hp1 hp2
      (by dsimp only [bs2, bs1]; rw [List.length_append, List.length_append]; omega)
      (by dsimp only [bs2, bs1, outFull]; rw [hmsg_eq, hraw_c0]; simp only [List.append_assoc]))
    iFrame!
  · have hc_ne : ed.ctr ≠ 0#32 := by simpa using hc
    have henc_c : encodeUint32Field 1#32 ed.ctr = [0x08#8] ++ encodeVarint (ed.ctr.zeroExtend 64) := by
      rw [encodeUint32Field_ne_zero 1#32 ed.ctr hc_ne, encodeKey_1_varint]
    have hraw_c : EpochDirectionPB.encodeRaw ed =
        ([0x08#8] ++ encodeVarint (ed.ctr.zeroExtend 64)) ++
          encodeBytesField 2#32 ed.next ++ encodeBytesField 3#32 ed.prev := by
      rw [hraw_def, henc_c]
    have hraw_c_len : (EpochDirectionPB.encodeRaw ed).length =
        1 + (encodeVarint (ed.ctr.zeroExtend 64)).length +
          (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length := by
      rw [hraw_c]; simp only [List.length_append, List.length_singleton]
    have hvpos_c := encodeVarint_len_pos (ed.ctr.zeroExtend 64)
    have hfit_c : bs2.length + 1 + (encodeVarint (ed.ctr.zeroExtend 64)).length +
        (encodeBytesField 2#32 ed.next).length + (encodeBytesField 3#32 ed.prev).length ≤ cap := by
      dsimp only [bs2, bs1]; simp only [List.length_append]; omega
    have hbs2_lt : bs2.length < cap := by omega
    iDestruct (vecCap_open (bs := bs2) (by omega)) with [hvec] as [_ [hvCap [hvBuf [hvLen [hbuf hu]]]]]
    iApply (wpBlock_step (dir_live_blks 5 (by omega)))
    dsimp only [spqrEncEpochDir_ir_5]
    wp_steps
    wp_branch hceq
    · exact False.elim (sub_eq_cap_ne_len hbs2_lt hc63 hceq)
    iApply (wpBlock_step (dir_live_blks 6 (by omega)))
    dsimp only [spqrEncEpochDir_ir_6]
    rw [uninit_split_at bufPtr bs2.length 1 cap (by omega) hbbd]
    iDestruct hu as [hu1 huRest]
    wp_steps
    rw [ofNat_add_one]
    iDestruct (vecCap_close_u8 bs2 0x08#8 hvf (by omega))
      with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
    wp_call (encodeVarintV2Spec (ed.ctr.zeroExtend 64) vecPtr bufPtr cap (bs2 ++ [0x08#8]))
    iSplit
    · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok
        (ed.ctr.zeroExtend 64) vecPtr bufPtr cap (bs2 ++ [0x08#8]) hvarint))
      iExact #hctx
    iSplitL [hvec]
    · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
      dsimp only [BitVec.zeroExtend] at *; omega
    dsimp only [encodeVarintV2Spec, CallSpec.fn2]
    iIntros %rv2 hvec
    wp_steps; wp_jump
    iApply (dir_blk7_wp (curBs := (bs2 ++ [0x08#8]) ++ encodeVarint (ed.ctr.zeroExtend 64)) (outFull := outFull)
      rv2 hvarint hmemcpy hsym_memcpy hvf hpad hp1 hp2
      (by simp only [List.length_append, List.length_singleton]; omega)
      (by dsimp only [bs2, bs1, outFull]; rw [hmsg_eq, hraw_c]; simp only [List.append_assoc]))
    iFrame!

private theorem dir_blk17_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {tag : BitVec 32} {msgPtr vecPtr bufPtr bufPtr1 bufPtr2 : BitVec 64} {dq : Dfrac}
    {ed : EpochDirectionPB} {pad bs : List (BitVec 8)} {cap cap1 cap2 : Nat}
    (hvarint : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hpad : msgPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hp1 : msgPtr.toNat + 24 ≤ 2 ^ 64 ∧ ed.next.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
      bufPtr1 ≠ 0#64 ∧ bufPtr1.toNat + cap1 ≤ 2 ^ 64)
    (hp2 : (msgPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ ed.prev.length ≤ cap2 ∧ cap2 < 2 ^ 63 ∧
      bufPtr2 ≠ 0#64 ∧ bufPtr2.toNat + cap2 ≤ 2 ^ 64)
    (hfit : bs.length + (encodeMessage EpochDirectionPB.encodeRaw tag ed).length ≤ cap)
    (hn0 : ed.next = []) :
    (□ ctx ∗ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeKey tag .lengthDelimited)) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncEpochDirMachCFG.markDeadBlocks deadDirBlocks)
          spqrEncEpochDirHints 48 .sysv)
        (spqrEncEpochDirIR.markDeadBlocks deadDirBlocks) allocaBase
        (fun _ => EpochDirectionPBOwn block msgPtr dq ed ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed))
        17 [.i64 msgPtr, .i64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr)),
            .i64 vecPtr, .i64 (ed.ctr.zeroExtend 64), .i64 0#64]
        (fun _ => EpochDirectionPBOwn block msgPtr dq ed ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed)) := by
  have hraw_len_eq := epochDirectionPBEncodedLen_eq_proto ed
  change (EpochDirectionPB.encodeRaw ed).length = epochDirectionPBEncodedLen ed at hraw_len_eq
  have hmsg_eq : encodeMessage EpochDirectionPB.encodeRaw tag ed =
      encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length) ++
        EpochDirectionPB.encodeRaw ed := rfl
  have hc63 : cap < 2 ^ 63 := hvf.2.1
  have hraw_lt64 : epochDirectionPBEncodedLen ed < 2 ^ 64 := by
    have : (EpochDirectionPB.encodeRaw ed).length < 2 ^ 63 := by
      rw [hmsg_eq, List.length_append, List.length_append] at hfit; omega
    rw [hraw_len_eq] at this; omega
  have hp_lt63 : ed.prev.length < 2 ^ 63 := by omega
  iStart as [#hctx [hdir hvec]]
  dsimp only [dirFramePts, twoVecPts]
  iDestruct hdir as [[hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]] [hctr hpadW]]
  iApply (wpBlock_step (dir_live_blks 17 (by omega)))
  dsimp only [spqrEncEpochDir_ir_17]
  wp_steps
  wp_branch hp
  · have hp_ne : ed.prev ≠ [] := fun h => by simp [h] at hp
    iApply (wpBlock_step (dir_live_blks 3 (by omega)))
    dsimp only [spqrEncEpochDir_ir_3]
    wp_steps
    rw [sh6_eq, hw_bytes_ir hp_ne hp_lt63, BitVec.zero_add]
    wp_branch hov
    · exact False.elim (add_cs_false (by unfold epochDirectionPBEncodedLen at hraw_lt64; omega) hov)
    rw [show BitVec.ofNat 64 (bytesFieldEncodedLen ed.prev) +
          BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr) =
        BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length by
      rw [bv64_ofNat_add (by unfold epochDirectionPBEncodedLen at hraw_lt64; omega), hraw_len_eq]
      unfold epochDirectionPBEncodedLen; simp [hn0, bytesFieldEncodedLen, Nat.add_comm]]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 ed.next.length by simp [hn0]]
    iApply (dir_blk4_wp hvarint hmemcpy hsym_memcpy hvf hpad hp1 hp2 hfit)
    dsimp only [dirFramePts, twoVecPts]; iFrame!
  · have hp0 : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hp)
    iApply (wpBlock_step (dir_live_blks 18 (by omega)))
    dsimp only [spqrEncEpochDir_ir_18]
    wp_steps
    rw [BitVec.zero_add]
    wp_branch hcc
    · rw [show (0#64 : BitVec 64) + BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr) =
          BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length by
        rw [BitVec.zero_add, hraw_len_eq]; unfold epochDirectionPBEncodedLen; simp [hn0, hp0, bytesFieldEncodedLen]]
      rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 ed.next.length by simp [hn0]]
      iApply (dir_blk4_wp hvarint hmemcpy hsym_memcpy hvf hpad hp1 hp2 hfit)
      dsimp only [dirFramePts, twoVecPts]; iFrame!
    · exact False.elim (add_cc_zero_false hcc)

private theorem dir_blk2_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {tag : BitVec 32} {msgPtr vecPtr bufPtr bufPtr1 bufPtr2 : BitVec 64} {dq : Dfrac}
    {ed : EpochDirectionPB} {pad bs : List (BitVec 8)} {cap cap1 cap2 : Nat}
    (hvarint : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hvf : VecCapFacts vecPtr bufPtr cap)
    (hpad : msgPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4)
    (hp1 : msgPtr.toNat + 24 ≤ 2 ^ 64 ∧ ed.next.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
      bufPtr1 ≠ 0#64 ∧ bufPtr1.toNat + cap1 ≤ 2 ^ 64)
    (hp2 : (msgPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ ed.prev.length ≤ cap2 ∧ cap2 < 2 ^ 63 ∧
      bufPtr2 ≠ 0#64 ∧ bufPtr2.toNat + cap2 ≤ 2 ^ 64)
    (hfit : bs.length + (encodeMessage EpochDirectionPB.encodeRaw tag ed).length ≤ cap)
    (hn_ne : ed.next ≠ []) :
    (□ ctx ∗ dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeKey tag .lengthDelimited)) ⊢
      wpBlock onExit
        (CallCfg.ofFn pl (spqrEncEpochDirMachCFG.markDeadBlocks deadDirBlocks)
          spqrEncEpochDirHints 48 .sysv)
        (spqrEncEpochDirIR.markDeadBlocks deadDirBlocks) allocaBase
        (fun _ => EpochDirectionPBOwn block msgPtr dq ed ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed))
        2 [.i64 (BitVec.ofNat 64 ed.next.length), .i64 msgPtr,
           .i64 (BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr)),
           .i64 vecPtr, .i64 (ed.ctr.zeroExtend 64)]
        (fun _ => EpochDirectionPBOwn block msgPtr dq ed ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed)) := by
  have hraw_len_eq := epochDirectionPBEncodedLen_eq_proto ed
  change (EpochDirectionPB.encodeRaw ed).length = epochDirectionPBEncodedLen ed at hraw_len_eq
  have hmsg_eq : encodeMessage EpochDirectionPB.encodeRaw tag ed =
      encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length) ++
        EpochDirectionPB.encodeRaw ed := rfl
  have hc63 : cap < 2 ^ 63 := hvf.2.1
  have hraw_lt64 : epochDirectionPBEncodedLen ed < 2 ^ 64 := by
    have : (EpochDirectionPB.encodeRaw ed).length < 2 ^ 63 := by
      rw [hmsg_eq, List.length_append, List.length_append] at hfit; omega
    rw [hraw_len_eq] at this; omega
  have hn_lt63 : ed.next.length < 2 ^ 63 := by omega
  have hp_lt63 : ed.prev.length < 2 ^ 63 := by omega
  iStart as [#hctx [hdir hvec]]
  dsimp only [dirFramePts, twoVecPts]
  iDestruct hdir as [[hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]] [hctr hpadW]]
  iApply (wpBlock_step (dir_live_blks 2 (by omega)))
  dsimp only [spqrEncEpochDir_ir_2]
  wp_steps
  rw [sh6_eq, BitVec.ofNat_add 1 (u32VarintFieldEncodedLen ed.ctr), ← BitVec.add_assoc,
    show BitVec.ofNat 64 1 = 1#64 from rfl, hw_bytes_ir hn_ne hn_lt63]
  have hcn : BitVec.ofNat 64 (bytesFieldEncodedLen ed.next) +
      BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr) =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next) := by
    rw [bv64_ofNat_add (by unfold epochDirectionPBEncodedLen at hraw_lt64; omega), Nat.add_comm]
  rw [hcn]
  wp_branch hp
  · have hp0 : ed.prev = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hp)
    iApply (wpBlock_step (dir_live_blks 18 (by omega)))
    dsimp only [spqrEncEpochDir_ir_18]
    wp_steps
    wp_branch hcc
    · rw [show (0#64 : BitVec 64) + BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next) =
          BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length by
        rw [BitVec.zero_add, hraw_len_eq]; unfold epochDirectionPBEncodedLen; simp [hp0, bytesFieldEncodedLen]]
      iApply (dir_blk4_wp hvarint hmemcpy hsym_memcpy hvf hpad hp1 hp2 hfit)
      dsimp only [dirFramePts, twoVecPts]; iFrame!
    · exact False.elim (add_cc_zero_false hcc)
  · have hp_ne : ed.prev ≠ [] := fun h => by simp [h] at hp
    iApply (wpBlock_step (dir_live_blks 3 (by omega)))
    dsimp only [spqrEncEpochDir_ir_3]
    wp_steps
    rw [sh6_eq, hw_bytes_ir hp_ne hp_lt63]
    wp_branch hov
    · exact False.elim (add_cs_false (by unfold epochDirectionPBEncodedLen at hraw_lt64; omega) hov)
    rw [show BitVec.ofNat 64 ed.prev.length +
          (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ed.prev.length ||| 1#64)) ^^^ 63#64) +
            ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 ed.prev.length ||| 1#64)) ^^^ 63#64) <<< 3) +
            73#64) >>> 6) +
          BitVec.ofNat 64 (1 + (u32VarintFieldEncodedLen ed.ctr + bytesFieldEncodedLen ed.next)) =
        BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length by
      rw [BitVec.ofNat_add 1, ← BitVec.add_assoc, show BitVec.ofNat 64 1 = 1#64 from rfl,
        hw_bytes_ir hp_ne hp_lt63, bv64_ofNat_add (by unfold epochDirectionPBEncodedLen at hraw_lt64; omega), hraw_len_eq]
      congr 1; unfold epochDirectionPBEncodedLen; omega]
    iApply (dir_blk4_wp hvarint hmemcpy hsym_memcpy hvf hpad hp1 hp2 hfit)
    dsimp only [dirFramePts, twoVecPts]; iFrame!

/-! ## 5. Public Pre-Reserved `AbiCallOk` Contracts -/

public section

/-- Pre-reserved `prost::encoding::message::encode<ChainParams, Vec<u8>>`. -/
theorem prost_msg_encode_chain_params_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (tag : BitVec 32) (p : ChainParamsPB) (vecPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr msgEncChainParamsAtom.id) ctx
      (prostMsgEncodeChainParamsCapSpec tag p vecPtr bufPtr cap bs) := by
  have hcode := ctx_msg_enc_cp hctx
  have hvarint := ctx_encode_varint hctx
  have hven : ∀ off ∈ (spqrEncChainParamsMachCFG.markDeadBlocks deadCpBlocks).liveCallOffsets,
      pl.veneerAt msgEncChainParamsAtom.id off = none := fun off hoff => by
    have hmem : off ∈ LibsignalBinary.Proofs.Spqr.ProtoVarintBase.msgEncChainParamsOffs := by
      revert off hoff; decide +kernel
    exact veneer_none_of_all hpl.ven_msg_enc_cp hmem
  refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (liftFn_abiCallOk_liveVen_deadBlocks msgEncChainParamsAtom spqrEncChainParamsMachCFG
      spqrEncChainParamsHints spqrEncChainParamsIR (chainParamsV2Spec tag p vecPtr bufPtr cap bs)
      deadCpBlocks 48 hcode hven spqrEncChainParams_decompiled ?_
      (hstack := rfl)
      (hnoGot := by decide +kernel)
      (hentry0 := by decide +kernel)
      (hchkShape := by dsimp only [chainParamsV2Spec, CallSpec.fn4, CallSig.c]; decide +kernel)
      (hstrong := by decide +kernel))
  intro ab args hm
  dsimp only [chainParamsV2Spec, CallSpec.fn4, CallSig.c] at hm ⊢
  rw [show AtomSep.ABI.V2.RegLoc.gprs 4 = [.x 0, .x 1, .x 2, .x 3] from rfl] at hm
  obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ x0 x1 x2 x3, args = [.i64 x0, .i64 x1, .i64 x2, .i64 x3] := by
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
    · exact False.elim hm
    · exact False.elim hm.2
    · exact False.elim hm.2.2
    · exact False.elim hm.2.2.2
    · rcases v0 with _ | x0 | _ | _ <;> try exact False.elim hm.1
      rcases v1 with _ | x1 | _ | _ <;> try exact False.elim hm.2.1
      rcases v2 with _ | x2 | _ | _ <;> try exact False.elim hm.2.2.1
      rcases v3 with _ | x3 | _ | _ <;> try exact False.elim hm.2.2.2.1
      exact ⟨x0, x1, x2, x3, rfl⟩
    · exact False.elim hm.2.2.2.2
  rw [show (spqrEncChainParamsIR.markDeadBlocks deadCpBlocks).allocas = [] from rfl,
    show (spqrEncChainParamsIR.markDeadBlocks deadCpBlocks).entry = 0 from rfl]
  dsimp only [VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map, CallSpec.listGetD,
    CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64, VDec.IR.allocasUninit]
  rw [show (fun retVals : List Val =>
        SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ChainParamsPB.encodeRaw tag p) ∗ emp) =
      (fun _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ChainParamsPB.encodeRaw tag p))
      by funext _; exact AtomSep.sepConj_emp _]
  simp only [AtomSep.sepConj_emp]
  iStart as [#hctx [%hp hvec]]
  rcases hp with ⟨hx0, hx1, hx2, hx3, htag1, htag29, hfit⟩; subst x3
  iDestruct (show SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
      ⌜VecCapFacts vecPtr bufPtr cap ∧ bs.length ≤ cap⌝ ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs by
    unfold SpqrByteVecCapOwn
    iStart as [%hv hbody]
    rcases hv with ⟨h1, h2, h3, h4, h5⟩
    iFrame!
    exact ⟨⟨h1, h3, h4, h5⟩, h2⟩) with [hvec] as [%hpv hvec]
  rcases hpv with ⟨hvf, hle0⟩
  have hmsg_eq : encodeMessage ChainParamsPB.encodeRaw tag p =
      encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) ++
        ChainParamsPB.encodeRaw p := rfl
  have hmsg_len : (encodeMessage ChainParamsPB.encodeRaw tag p).length =
      (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length)).length +
        (ChainParamsPB.encodeRaw p).length := by rw [hmsg_eq, List.length_append, List.length_append]
  have hraw_len_eq := chainParamsPBEncodedLen_eq_proto p
  change (ChainParamsPB.encodeRaw p).length = chainParamsPBEncodedLen p at hraw_len_eq
  have hul_j := u32VarintFieldEncodedLen_le_six p.maxJump
  have hul_o := u32VarintFieldEncodedLen_le_six p.maxOooKeys
  let bs1 := bs ++ encodeKey tag .lengthDelimited
  let bs2 := bs1 ++ encodeVarint (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length)
  let outFull := bs ++ encodeMessage ChainParamsPB.encodeRaw tag p
  have hout2 : bs2 ++ ChainParamsPB.encodeRaw p = outFull := by
    dsimp only [bs2, bs1, outFull]; rw [hmsg_eq, List.append_assoc, List.append_assoc, List.append_assoc]
  have hfit_raw : bs2.length + (ChainParamsPB.encodeRaw p).length ≤ cap := by
    dsimp only [bs2, bs1]; rw [List.length_append, List.length_append]; rw [hmsg_len] at hfit; omega
  iApply (wpBlock_step (cp_live_blks 0 (by omega)))
  dsimp only [spqrEncChainParams_ir_0]
  wp_steps
  rw [hx0, hx1, hx2, sh3_eq, tag_wire_eq]
  wp_call (encodeVarintV2Spec (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64) vecPtr bufPtr cap bs)
  iSplit
  · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok _ vecPtr bufPtr cap bs hvarint))
    iExact #hctx
  iSplitL [hvec]
  · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    rw [show BitVec.setWidth 64 (tag <<< 3) ||| BitVec.setWidth 64 WireType.lengthDelimited.toU32 =
        (tag <<< 3 ||| WireType.lengthDelimited.toU32).zeroExtend 64 by bv_solve]
    rw [hmsg_len] at hfit; unfold encodeKey at hfit; omega
  dsimp only [encodeVarintV2Spec, CallSpec.fn2]
  iIntros %rv hvec
  wp_steps
  wp_branch hj
  · have hj0 : p.maxJump = 0#32 := by simpa using hj
    iApply (wpBlock_step (cp_live_blks 6 (by omega)))
    dsimp only [spqrEncChainParams_ir_6]
    wp_steps
    wp_branch ho
    · have ho_ne : p.maxOooKeys ≠ 0#32 := by simpa using ho
      iApply (wpBlock_step (cp_live_blks 2 (by omega)))
      dsimp only [spqrEncChainParams_ir_2]
      wp_steps
      simp only [trunc32_zext64]; rw [hw_u32_or1_ir ho_ne]
      have hlen : BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxOooKeys) =
          BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length := by
        rw [hraw_len_eq]; unfold chainParamsPBEncodedLen; simp [hj0, u32VarintFieldEncodedLen]
      rw [hlen]
      wp_call (encodeVarintV2Spec (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) vecPtr bufPtr cap bs1)
      iSplit
      · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok _ vecPtr bufPtr cap bs1 hvarint))
        iExact #hctx
      iSplitL [hvec]
      · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
        dsimp only [bs1]; rw [List.length_append]; rw [hmsg_len] at hfit; omega
      dsimp only [encodeVarintV2Spec, CallSpec.fn2]
      iIntros %rv2 hvec
      wp_steps
      wp_branch hj'
      · exfalso; simp [hj0] at hj'
      · iApply (cp_blk3_wp rv2 hvarint hvf hj0 hfit_raw hout2); iFrame!
    · have ho0 : p.maxOooKeys = 0#32 := by simpa using ho
      iApply (wpBlock_step (cp_live_blks 7 (by omega)))
      dsimp only [spqrEncChainParams_ir_7]
      wp_steps
      have hlen0 : (0#64 : BitVec 64) = BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length := by
        rw [hraw_len_eq]; unfold chainParamsPBEncodedLen; simp [hj0, ho0, u32VarintFieldEncodedLen]
      rw [hlen0]
      wp_call (encodeVarintV2Spec (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) vecPtr bufPtr cap bs1)
      iSplit
      · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok _ vecPtr bufPtr cap bs1 hvarint))
        iExact #hctx
      iSplitL [hvec]
      · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
        dsimp only [bs1]; rw [List.length_append]; rw [hmsg_len] at hfit; omega
      dsimp only [encodeVarintV2Spec, CallSpec.fn2]
      iIntros %rv2 hvec
      wp_steps
      wp_branch hj'
      · iApply (cp_blk3_wp rv2 hvarint hvf hj0 hfit_raw hout2); iFrame!
      · exfalso; simp [hj0] at hj'
  · have hj_ne : p.maxJump ≠ 0#32 := by simpa using hj
    iApply (wpBlock_step (cp_live_blks 1 (by omega)))
    dsimp only [spqrEncChainParams_ir_1]
    wp_steps
    simp only [trunc32_zext64]; rw [hw_u32_or1_ir hj_ne]
    wp_branch ho
    · have ho0 : p.maxOooKeys = 0#32 := by simpa using ho
      iApply (wpBlock_step (cp_live_blks 7 (by omega)))
      dsimp only [spqrEncChainParams_ir_7]
      wp_steps
      have hlen : BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump) =
          BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length := by
        rw [hraw_len_eq]; unfold chainParamsPBEncodedLen; simp [ho0, u32VarintFieldEncodedLen]
      rw [hlen, BitVec.zero_add]
      wp_call (encodeVarintV2Spec (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) vecPtr bufPtr cap bs1)
      iSplit
      · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok _ vecPtr bufPtr cap bs1 hvarint))
        iExact #hctx
      iSplitL [hvec]
      · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
        dsimp only [bs1]; rw [List.length_append]; rw [hmsg_len] at hfit; omega
      dsimp only [encodeVarintV2Spec, CallSpec.fn2]
      iIntros %rv2 hvec
      wp_steps
      wp_branch hj'
      · exfalso; exact hj_ne (by simpa using hj')
      · iApply (cp_blk8_wp hvarint hvf hj_ne hfit_raw hout2); iFrame!
    · have ho_ne : p.maxOooKeys ≠ 0#32 := by simpa using ho
      iApply (wpBlock_step (cp_live_blks 2 (by omega)))
      dsimp only [spqrEncChainParams_ir_2]
      wp_steps
      simp only [trunc32_zext64]
      rw [show (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.zeroExtend 64 (p.maxOooKeys ||| 1#32))) ^^^ 63#64) +
            ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.zeroExtend 64 (p.maxOooKeys ||| 1#32))) ^^^ 63#64) <<< 3) +
            73#64) >>> 6) +
          BitVec.ofNat 64 (1 + u32VarintFieldEncodedLen p.maxJump) =
        BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length by
        rw [BitVec.ofNat_add 1, ← BitVec.add_assoc, show BitVec.ofNat 64 1 = 1#64 from rfl,
          hw_u32_or1_ir ho_ne, bv64_ofNat_add (by omega), hraw_len_eq]
        unfold chainParamsPBEncodedLen; rw [Nat.add_comm]]
      wp_call (encodeVarintV2Spec (BitVec.ofNat 64 (ChainParamsPB.encodeRaw p).length) vecPtr bufPtr cap bs1)
      iSplit
      · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok _ vecPtr bufPtr cap bs1 hvarint))
        iExact #hctx
      iSplitL [hvec]
      · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
        dsimp only [bs1]; rw [List.length_append]; rw [hmsg_len] at hfit; omega
      dsimp only [encodeVarintV2Spec, CallSpec.fn2]
      iIntros %rv2 hvec
      wp_steps
      wp_branch hj'
      · iApply (cp_blk8_wp hvarint hvf hj_ne hfit_raw hout2); iFrame!
      · exfalso; exact hj_ne (by simpa using hj')

/-- Pre-reserved `prost::encoding::message::encode<Authenticator, Vec<u8>>` (hardcoded tag `2`). -/
theorem prost_msg_encode_authenticator_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (a : AuthenticatorPB) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncAuthenticatorAtom.id) ctx
      (prostMsgEncodeFixedTagCapSpec msgPtr vecPtr bufPtr
        (ProtoAuthenticatorOwn block msgPtr dq a)
        (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap bs 112) := by
  have hcode := ctx_msg_enc_auth hctx
  have hvarint := ctx_encode_varint hctx
  have hven : ∀ off ∈ (spqrEncAuthMachCFG.markDeadBlocks deadAuthBlocks).liveCallOffsets,
      pl.veneerAt msgEncAuthenticatorAtom.id off = none := fun off hoff => by
    have hmem : off ∈ LibsignalBinary.Proofs.Spqr.ProtoVarintBase.msgEncAuthenticatorOffs := by
      revert off hoff; decide +kernel
    exact veneer_none_of_all hpl.ven_msg_enc_auth hmem
  refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (liftFn_abiCallOk_liveVen_deadBlocks msgEncAuthenticatorAtom spqrEncAuthMachCFG
      spqrEncAuthHints spqrEncAuthIR
        (msgEncodeFixedV2Spec msgPtr vecPtr bufPtr (ProtoAuthenticatorOwn block msgPtr dq a)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a) cap bs 112)
      deadAuthBlocks 48 hcode hven spqrEncAuth_decompiled ?_
      (hstack := rfl)
      (hnoGot := by decide +kernel)
      (hentry0 := by decide +kernel)
      (hchkShape := by dsimp only [msgEncodeFixedV2Spec, CallSpec.fn2, CallSig.c]; decide +kernel)
      (hstrong := by decide +kernel))
  intro ab args hm
  dsimp only [msgEncodeFixedV2Spec, CallSpec.fn2, CallSig.c] at hm ⊢
  rw [show AtomSep.ABI.V2.RegLoc.gprs 2 = [.x 0, .x 1] from rfl] at hm
  obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, args = [.i64 x0, .i64 x1] := by
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · exact False.elim hm
    · exact False.elim hm.2
    · rcases v0 with _ | x0 | _ | _ <;> try exact False.elim hm.1
      rcases v1 with _ | x1 | _ | _ <;> try exact False.elim hm.2.1
      exact ⟨x0, x1, rfl⟩
    · exact False.elim hm.2.2
  rw [show (spqrEncAuthIR.markDeadBlocks deadAuthBlocks).allocas = [] from rfl,
    show (spqrEncAuthIR.markDeadBlocks deadAuthBlocks).entry = 0 from rfl]
  dsimp only [VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map, CallSpec.listGetD,
    CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64, VDec.IR.allocasUninit]
  rw [show (fun retVals : List Val =>
        (ProtoAuthenticatorOwn block msgPtr dq a ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a)) ∗ emp) =
      (fun _ => ProtoAuthenticatorOwn block msgPtr dq a ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 a))
      by funext _; exact AtomSep.sepConj_emp _]
  simp only [AtomSep.sepConj_emp]
  iStart as [#hctx [%hp [hauth hvec]]]
  rcases hp with ⟨hx0, hx1, hfit⟩; subst x0 x1
  have hmsg_eq : encodeMessage ProtoAuthenticator.encodeRaw 2#32 a =
      [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length) ++
        ProtoAuthenticator.encodeRaw a := by
    unfold encodeMessage; rw [encodeKey_2_lenDelim]
  have hmsg_len : (encodeMessage ProtoAuthenticator.encodeRaw 2#32 a).length =
      1 + (encodeVarint (BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length)).length +
        (ProtoAuthenticator.encodeRaw a).length := by
    rw [hmsg_eq, List.length_append, List.length_append, List.length_singleton]
  have hraw_len_eq := authenticatorPBEncodedLen_eq_proto a
  change (ProtoAuthenticator.encodeRaw a).length = authenticatorPBEncodedLen a at hraw_len_eq
  iDestruct (vecCap_open (by omega)) with [hvec] as [%hpv [hvCap [hvBuf [hvLen [hbuf hu]]]]]
  rcases hpv with ⟨hvf, hle0⟩
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩
  have hvf : VecCapFacts vecPtr bufPtr cap := ⟨hv24, hc63, hbne, hbbd⟩
  iDestruct (show ProtoAuthenticatorOwn block msgPtr dq a ⊢
      ∃ₛ cap1 : Nat, ∃ₛ bufPtr1 : BitVec 64, ∃ₛ cap2 : Nat, ∃ₛ bufPtr2 : BitVec 64,
        ⌜msgPtr.toNat + 48 ≤ 2 ^ 64 ∧
          (msgPtr.toNat + 24 ≤ 2 ^ 64 ∧ a.rootKey.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
            bufPtr1 ≠ 0#64 ∧ bufPtr1.toNat + cap1 ≤ 2 ^ 64) ∧
          ((msgPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ a.macKey.length ≤ cap2 ∧ cap2 < 2 ^ 63 ∧
            bufPtr2 ≠ 0#64 ∧ bufPtr2.toNat + cap2 ≤ 2 ^ 64)⌝ ∗
        twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey by
    unfold ProtoAuthenticatorOwn SpqrByteVecOwn
    iStart as [%hmsg48 [hrk hmk]]
    iDestruct hrk as ⟨%c1, %b1, %hp1, hc1, hp1W, hl1, hb1⟩
    iDestruct hmk as ⟨%c2, %b2, %hp2, hc2, hp2W, hl2, hb2⟩
    have hoff32 : msgPtr + 24#64 + 8#64 = msgPtr + 32#64 := by bv_solve
    have hoff40 : msgPtr + 24#64 + 16#64 = msgPtr + 40#64 := by bv_solve
    rw [hoff32, hoff40]; simp only [ptsToU64_eq]
    iExists c1; iExists b1; iExists c2; iExists b2
    dsimp only [twoVecPts, VecBody]; iFrame!)
    with [hauth] as ⟨%cap1, %bufPtr1, %cap2, %bufPtr2, %hauthP, htv⟩
  rcases hauthP with ⟨hmsg48, hp1, hp2⟩
  iDestruct (show twoVecPts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 a.rootKey a.macKey ⊢
      ptsTo msgPtr dq (leBytes64 (BitVec.ofNat 64 cap1)) ∗
      ptsTo (msgPtr + 8#64) dq (leBytes64 bufPtr1) ∗
      ptsTo (msgPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ∗
      VecBody block bufPtr1 dq cap1 a.rootKey ∗
      ptsTo (msgPtr + 24#64) dq (leBytes64 (BitVec.ofNat 64 cap2)) ∗
      ptsTo (msgPtr + 32#64) dq (leBytes64 bufPtr2) ∗
      ptsTo (msgPtr + 40#64) dq (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      VecBody block bufPtr2 dq cap2 a.macKey from Entails.rfl)
    with [htv] as [hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]]
  have hr_lt63 : a.rootKey.length < 2 ^ 63 := by omega
  have hm_lt63 : a.macKey.length < 2 ^ 63 := by omega
  have hraw_lt64 : bytesFieldEncodedLen a.rootKey + bytesFieldEncodedLen a.macKey < 2 ^ 64 := by
    have : (ProtoAuthenticator.encodeRaw a).length < 2 ^ 63 := by omega
    rw [hraw_len_eq] at this; unfold authenticatorPBEncodedLen at this; omega
  iApply (wpBlock_step (auth_live_blks 0 (by omega)))
  dsimp only [spqrEncAuth_ir_0]
  wp_steps
  wp_branch hceq
  · exact False.elim (sub_eq_cap_ne_len (by omega) hc63 hceq)
  iApply (wpBlock_step (auth_live_blks 1 (by omega)))
  dsimp only [spqrEncAuth_ir_1]
  rw [uninit_split_at bufPtr bs.length 1 cap (by omega) hbbd]
  iDestruct hu as [hu1 huRest]
  wp_steps
  rw [ofNat_add_one]
  iDestruct (vecCap_close_u8 bs 0x12#8 hvf (by omega))
    with [hvCap hvBuf hvLen hbuf hu1 huRest] as hvec
  wp_branch hr
  · have hr0 : a.rootKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hr)
    iApply (wpBlock_step (auth_live_blks 13 (by omega)))
    dsimp only [spqrEncAuth_ir_13]
    wp_steps
    wp_branch hm
    · have hm_ne : a.macKey ≠ [] := fun h => by simp [h] at hm
      iApply (wpBlock_step (auth_live_blks 3 (by omega)))
      dsimp only [spqrEncAuth_ir_3]
      wp_steps
      rw [sh6_eq, hw_bytes_ir hm_ne hm_lt63]
      wp_branch hov
      · exact False.elim (add_cs_false (a := bytesFieldEncodedLen a.macKey) (b := 0) (by omega) hov)
      rw [show BitVec.ofNat 64 (bytesFieldEncodedLen a.macKey) =
          BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length by
        rw [hraw_len_eq]; unfold authenticatorPBEncodedLen; simp [hr0, bytesFieldEncodedLen]]
      iApply (auth_blk4_wp hvarint hmemcpy hsym_memcpy hvf hmsg48 hp1 hp2 hfit)
      dsimp only [twoVecPts, VecBody]; iFrame!
    · have hm0 : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hm)
      iApply (wpBlock_step (auth_live_blks 14 (by omega)))
      dsimp only [spqrEncAuth_ir_14]
      wp_steps
      wp_branch hcc
      · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length by
          rw [hraw_len_eq]; unfold authenticatorPBEncodedLen; simp [hr0, hm0, bytesFieldEncodedLen]]
        iApply (auth_blk4_wp hvarint hmemcpy hsym_memcpy hvf hmsg48 hp1 hp2 hfit)
        dsimp only [twoVecPts, VecBody]; iFrame!
      · exfalso; simp [ConditionHolds, addPState, AtomSep.AddWithCarry] at hcc
  · have hr_ne : a.rootKey ≠ [] := fun h => by simp [h] at hr
    iApply (wpBlock_step (auth_live_blks 2 (by omega)))
    dsimp only [spqrEncAuth_ir_2]
    wp_steps
    rw [sh6_eq, hw_bytes_ir hr_ne hr_lt63]
    wp_branch hm
    · have hm0 : a.macKey = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hm)
      iApply (wpBlock_step (auth_live_blks 14 (by omega)))
      dsimp only [spqrEncAuth_ir_14]
      wp_steps
      wp_branch hcc
      · rw [show (0#64 : BitVec 64) + BitVec.ofNat 64 (bytesFieldEncodedLen a.rootKey) =
            BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length by
          rw [BitVec.zero_add, hraw_len_eq]; unfold authenticatorPBEncodedLen; simp [hm0, bytesFieldEncodedLen]]
        iApply (auth_blk4_wp hvarint hmemcpy hsym_memcpy hvf hmsg48 hp1 hp2 hfit)
        dsimp only [twoVecPts, VecBody]; iFrame!
      · exact False.elim (add_cc_zero_false hcc)
    · have hm_ne : a.macKey ≠ [] := fun h => by simp [h] at hm
      iApply (wpBlock_step (auth_live_blks 3 (by omega)))
      dsimp only [spqrEncAuth_ir_3]
      wp_steps
      rw [sh6_eq, hw_bytes_ir hm_ne hm_lt63]
      wp_branch hov
      · exact False.elim (add_cs_false (by omega) hov)
      rw [show BitVec.ofNat 64 a.macKey.length +
            (((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 a.macKey.length ||| 1#64)) ^^^ 63#64) +
              ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 a.macKey.length ||| 1#64)) ^^^ 63#64) <<< 3) +
              73#64) >>> 6) +
            BitVec.ofNat 64 (1 + bytesFieldEncodedLen a.rootKey) =
          BitVec.ofNat 64 (ProtoAuthenticator.encodeRaw a).length by
        rw [BitVec.ofNat_add 1, ← BitVec.add_assoc, show BitVec.ofNat 64 1 = 1#64 from rfl,
          hw_bytes_ir hm_ne hm_lt63, bv64_ofNat_add (by omega), hraw_len_eq]
        unfold authenticatorPBEncodedLen; rw [Nat.add_comm]]
      iApply (auth_blk4_wp hvarint hmemcpy hsym_memcpy hvf hmsg48 hp1 hp2 hfit)
      dsimp only [twoVecPts, VecBody]; iFrame!

/-- Pre-reserved `prost::encoding::message::encode<EpochDirection, Vec<u8>>` (dynamic tag). -/
theorem prost_msg_encode_epoch_direction_cap_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (tag : BitVec 32) (msgPtr vecPtr bufPtr : BitVec 64)
    (dq : Dfrac) (ed : EpochDirectionPB) (cap : Nat) (bs : List (BitVec 8))
    (hpl : ProtoEncodePlacement pl) (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) (hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl) :
    AbiCallOk onExit (pl.atomAddr msgEncEpochDirectionAtom.id) ctx
      (prostMsgEncodeDynTagCapSpec tag msgPtr vecPtr bufPtr
        (EpochDirectionPBOwn block msgPtr dq ed)
        (encodeMessage EpochDirectionPB.encodeRaw tag ed) cap bs 112) := by
  have hcode := ctx_msg_enc_dir hctx
  have hvarint := ctx_encode_varint hctx
  have hven : ∀ off ∈ (spqrEncEpochDirMachCFG.markDeadBlocks deadDirBlocks).liveCallOffsets,
      pl.veneerAt msgEncEpochDirectionAtom.id off = none := fun off hoff => by
    have hmem : off ∈ LibsignalBinary.Proofs.Spqr.ProtoVarintBase.msgEncEpochDirOffs := by
      revert off hoff; decide +kernel
    exact veneer_none_of_all hpl.ven_msg_enc_dir hmem
  refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (liftFn_abiCallOk_liveVen_deadBlocks msgEncEpochDirectionAtom spqrEncEpochDirMachCFG
      spqrEncEpochDirHints spqrEncEpochDirIR
        (msgEncodeDyn1V2Spec tag msgPtr vecPtr bufPtr (EpochDirectionPBOwn block msgPtr dq ed)
          (encodeMessage EpochDirectionPB.encodeRaw tag ed) cap bs 112)
      deadDirBlocks 48 hcode hven spqrEncEpochDir_decompiled ?_
      (hstack := rfl)
      (hnoGot := by decide +kernel)
      (hentry0 := by decide +kernel)
      (hchkShape := by dsimp only [msgEncodeDyn1V2Spec, CallSpec.fn3, CallSig.c]; decide +kernel)
      (hstrong := by decide +kernel))
  intro ab args hm
  dsimp only [msgEncodeDyn1V2Spec, CallSpec.fn3, CallSig.c] at hm ⊢
  rw [show AtomSep.ABI.V2.RegLoc.gprs 3 = [.x 0, .x 1, .x 2] from rfl] at hm
  obtain ⟨x0, x1, x2, rfl⟩ : ∃ x0 x1 x2, args = [.i64 x0, .i64 x1, .i64 x2] := by
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
    · exact False.elim hm
    · exact False.elim hm.2
    · exact False.elim hm.2.2
    · rcases v0 with _ | x0 | _ | _ <;> try exact False.elim hm.1
      rcases v1 with _ | x1 | _ | _ <;> try exact False.elim hm.2.1
      rcases v2 with _ | x2 | _ | _ <;> try exact False.elim hm.2.2.1
      exact ⟨x0, x1, x2, rfl⟩
    · exact False.elim hm.2.2.2
  rw [show (spqrEncEpochDirIR.markDeadBlocks deadDirBlocks).allocas = [] from rfl,
    show (spqrEncEpochDirIR.markDeadBlocks deadDirBlocks).entry = 0 from rfl]
  dsimp only [VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map, CallSpec.listGetD,
    CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64, VDec.IR.allocasUninit]
  rw [show (fun retVals : List Val =>
        (EpochDirectionPBOwn block msgPtr dq ed ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed)) ∗ emp) =
      (fun _ => EpochDirectionPBOwn block msgPtr dq ed ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeMessage EpochDirectionPB.encodeRaw tag ed))
      by funext _; exact AtomSep.sepConj_emp _]
  simp only [AtomSep.sepConj_emp]
  iStart as [#hctx [%hp [hed hvec]]]
  rcases hp with ⟨hx0, hx1, hx2, htag1, htag29, hfit⟩; subst x1 x2
  iDestruct (show SpqrByteVecCapOwn vecPtr bufPtr cap bs ⊢
      ⌜VecCapFacts vecPtr bufPtr cap ∧ bs.length ≤ cap⌝ ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs by
    unfold SpqrByteVecCapOwn
    iStart as [%hv hbody]
    rcases hv with ⟨h1, h2, h3, h4, h5⟩
    iFrame!
    exact ⟨⟨h1, h3, h4, h5⟩, h2⟩) with [hvec] as [%hpv hvec]
  rcases hpv with ⟨hvf, hle0⟩
  iDestruct (show EpochDirectionPBOwn block msgPtr dq ed ⊢
      ∃ₛ pad : List (BitVec 8), ∃ₛ cap1 : Nat, ∃ₛ bufPtr1 : BitVec 64, ∃ₛ cap2 : Nat, ∃ₛ bufPtr2 : BitVec 64,
        ⌜(msgPtr.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4) ∧
          (msgPtr.toNat + 24 ≤ 2 ^ 64 ∧ ed.next.length ≤ cap1 ∧ cap1 < 2 ^ 63 ∧
            bufPtr1 ≠ 0#64 ∧ bufPtr1.toNat + cap1 ≤ 2 ^ 64) ∧
          ((msgPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ ed.prev.length ≤ cap2 ∧ cap2 < 2 ^ 63 ∧
            bufPtr2 ≠ 0#64 ∧ bufPtr2.toNat + cap2 ≤ 2 ^ 64)⌝ ∗
        dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad by
    unfold EpochDirectionPBOwn SpqrByteVecOwn
    iStart as ⟨%pad, %hpad, hnext, hprev, hctr, hpadW⟩
    iDestruct hnext as ⟨%c1, %b1, %hp1, hc1, hp1W, hl1, hb1⟩
    iDestruct hprev as ⟨%c2, %b2, %hp2, hc2, hp2W, hl2, hb2⟩
    have hoff32 : msgPtr + 24#64 + 8#64 = msgPtr + 32#64 := by bv_solve
    have hoff40 : msgPtr + 24#64 + 16#64 = msgPtr + 40#64 := by bv_solve
    rw [hoff32, hoff40, ptsToU32_eq]; simp only [ptsToU64_eq]
    iExists pad; iExists c1; iExists b1; iExists c2; iExists b2
    dsimp only [dirFramePts, twoVecPts, VecBody]; iFrame!)
    with [hed] as ⟨%pad, %cap1, %bufPtr1, %cap2, %bufPtr2, %hedP, hdir⟩
  rcases hedP with ⟨hpad, hp1, hp2⟩
  iDestruct (show dirFramePts block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 ed pad ⊢
      (ptsTo msgPtr dq (leBytes64 (BitVec.ofNat 64 cap1)) ∗
       ptsTo (msgPtr + 8#64) dq (leBytes64 bufPtr1) ∗
       ptsTo (msgPtr + 16#64) dq (leBytes64 (BitVec.ofNat 64 ed.next.length)) ∗
       VecBody block bufPtr1 dq cap1 ed.next ∗
       ptsTo (msgPtr + 24#64) dq (leBytes64 (BitVec.ofNat 64 cap2)) ∗
       ptsTo (msgPtr + 32#64) dq (leBytes64 bufPtr2) ∗
       ptsTo (msgPtr + 40#64) dq (leBytes64 (BitVec.ofNat 64 ed.prev.length)) ∗
       VecBody block bufPtr2 dq cap2 ed.prev) ∗
      ptsTo (msgPtr + 48#64) dq (leBytes32 ed.ctr) ∗
      ptsTo (msgPtr + 52#64) dq pad from Entails.rfl)
    with [hdir] as [[hc1 [hp1W [hl1 [hb1 [hc2 [hp2W [hl2 hb2]]]]]]] [hctr hpadW]]
  have hmsg_eq : encodeMessage EpochDirectionPB.encodeRaw tag ed =
      encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length) ++
        EpochDirectionPB.encodeRaw ed := rfl
  have hmsg_len : (encodeMessage EpochDirectionPB.encodeRaw tag ed).length =
      (encodeKey tag .lengthDelimited).length +
        (encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw ed).length)).length +
        (EpochDirectionPB.encodeRaw ed).length := by rw [hmsg_eq, List.length_append, List.length_append]
  iApply (wpBlock_step (dir_live_blks 0 (by omega)))
  dsimp only [spqrEncEpochDir_ir_0]
  wp_steps
  rw [hx0, sh3_eq, tag_wire_eq]
  wp_call (encodeVarintV2Spec (((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64) vecPtr bufPtr cap bs)
  iSplit
  · iApply (fnSpecAt_encodeVarint (prost_encode_varint_cap_atom_ok _ vecPtr bufPtr cap bs hvarint))
    iExact #hctx
  iSplitL [hvec]
  · dsimp only [encodeVarintV2Spec, CallSpec.fn2]; iFrame!
    rw [show BitVec.setWidth 64 (tag <<< 3) ||| BitVec.setWidth 64 WireType.lengthDelimited.toU32 =
        (tag <<< 3 ||| WireType.lengthDelimited.toU32).zeroExtend 64 by bv_solve]
    rw [hmsg_len] at hfit; unfold encodeKey at hfit; omega
  dsimp only [encodeVarintV2Spec, CallSpec.fn2]
  iIntros %rv hvec
  wp_steps
  wp_branch hc
  · have hc0 : ed.ctr = 0#32 := by simpa using hc
    iApply (wpBlock_step (dir_live_blks 16 (by omega)))
    dsimp only [spqrEncEpochDir_ir_16]
    wp_steps
    have h0 : (0#64 : BitVec 64) = BitVec.ofNat 64 (u32VarintFieldEncodedLen ed.ctr) := by
      simp [hc0, u32VarintFieldEncodedLen]
    wp_branch hn
    · rw [h0]
      iApply (dir_blk2_wp hvarint hmemcpy hsym_memcpy hvf hpad hp1 hp2 hfit (fun h => by simp [h] at hn))
      dsimp only [dirFramePts, twoVecPts, VecBody]; unfold encodeKey; iFrame!
    · have hn0 : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hn)
      rw [h0, show BitVec.ofNat 64 ed.next.length = 0#64 by simp [hn0]]
      iApply (dir_blk17_wp hvarint hmemcpy hsym_memcpy hvf hpad hp1 hp2 hfit hn0)
      dsimp only [dirFramePts, twoVecPts, VecBody]; unfold encodeKey
      rw [show BitVec.ofNat 64 ed.next.length = 0#64 by simp [hn0]]; iFrame!
  · have hc_ne : ed.ctr ≠ 0#32 := by simpa using hc
    iApply (wpBlock_step (dir_live_blks 1 (by omega)))
    dsimp only [spqrEncEpochDir_ir_1]
    wp_steps
    rw [sh6_eq, hw_u32_ir hc_ne]
    wp_branch hn
    · have hn0 : ed.next = [] := list_nil_of_bv64_len_eq_zero (by omega) (by simpa using hn)
      rw [show BitVec.ofNat 64 ed.next.length = 0#64 by simp [hn0]]
      iApply (dir_blk17_wp hvarint hmemcpy hsym_memcpy hvf hpad hp1 hp2 hfit hn0)
      dsimp only [dirFramePts, twoVecPts, VecBody]; unfold encodeKey
      rw [show BitVec.ofNat 64 ed.next.length = 0#64 by simp [hn0]]; iFrame!
    · iApply (dir_blk2_wp hvarint hmemcpy hsym_memcpy hvf hpad hp1 hp2 hfit (fun h => by simp [h] at hn))
      dsimp only [dirFramePts, twoVecPts, VecBody]; unfold encodeKey; iFrame!

end
end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgA
