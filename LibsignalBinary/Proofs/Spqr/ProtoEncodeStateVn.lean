/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainBase

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` Stage 1 `VersionNegotiation` (`ProtoEncodeStateVn`)

Proves Stage 1 `VersionNegotiation` encoding (`+0x244..+0x4bc`, including `auth_key` spill/restore
and `direction`/`min_version`/`chain_params` field encoding) for `PqRatchetState::encode_to_vec` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVn

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs ptsTo ptsToU32 ptsToU64 ptsToUninit
  Reaches StackBelow regsOwn sepConj_mono_left bupd_frame_r)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB VersionNegotiationPB)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeInt32Field encodeBytesField
  encodeMessage encodeOptMessage)
open CryptoVerification.SpqrV1.ProtoRepr (u32VarintFieldEncodedLen i32VarintFieldEncodedLen
  bytesFieldEncodedLen optChainParamsPBFieldEncodedLen optChainParamsPBFieldEncodedLen_some)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn OptChainParamsPBOwn VersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (pqRatchetEncodeToVecAtom veneer_none_of_all
  SpqrByteVecCapOwn prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeChainParamsCapSpec_frameX16 prostMsgEncodeChainParamsCapSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (bv64_cap_ne_len)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (ubfm_lsr6 u32_field_nonzero bytes_field_zero
  bytes_field_nonzero ofNat_add_comm_eq)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (countLeadingZeros64_bitvec_eq_clz VecCapFacts
  VecHdrFacts VecBody vecBody_of_pos spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice
  bv64_rem_lt_false bv64_dst_bound bv64_len_toNat list_nil_of_bv64_len_eq_zero encodeBytesField_nil
  bytesField_split encodeKey_2_varint encodeKey_1_lenDelim)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (prost_msg_encode_chain_params_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (StateEncEnv encodeKey_3_varint
  encodeInt32Field_zero sext32_trunc32 i32Field_split hw_i32_field_len_64 hw_u32_maxjump_len_64
  encodeMessage_len_ge_two spqrByteVecCapOwn_open_byte spqrByteVecCapOwn_open_slice SavedRegs144
  StateScratchSaved)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainBase (uninit_len_toNat add_off_al4
  split_sp0_24 forget_sp0_spills reaches_focus_left savedRegs144_of_sp savedRegs144_norm
  reaches_perm_tail reaches_perm_head1 optCp_none_pack optCp_some_pack vn_pack vn_sum_eq)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostMsgEncodeChainParamsCapSpec_frameX16 prostMsgEncodeChainParamsCapSpec_frameX30

private theorem add_off_al8 {base : BitVec 64} (off : BitVec 64)
    (hbnd : base.toNat + off.toNat < 2 ^ 64) (hb : base.toNat % 8 = 0)
    (ho : off.toNat % 8 = 0 := by decide) : (base + off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (b := 2 ^ 64) hbnd]; omega

set_option maxHeartbeats 300000 in
private theorem vn_scalars_440_to_4bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    (selfPtr outVecPtr bufPtr chainWord0 innerWord0 : BitVec 64) (dq : Dfrac)
    (vn : VersionNegotiationPB) (cap extraStack rem : Nat) (curBs : List (BitVec 8)) (rb r0 : MachineRegs)
    (vnPre Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hbnd48 : selfPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hextra : 96 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (encodeInt32Field 2#32 vn.direction).length + (encodeInt32Field 3#32 vn.minVersion).length +
      (encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams).length + rem ≤ cap)
    (hs0 : SavedRegs144 rb r0) (hx19 : r0.x19 = chainWord0) (hx20 : r0.x20 = selfPtr)
    (hx21 : r0.x21 = selfPtr + 0x80#64) (hx22 : r0.x22 = selfPtr + 0x30#64)
    (hx23 : r0.x23 = vn.minVersion.signExtend 64) (hx24 : r0.x24 = vn.direction.signExtend 64)
    (hx26 : r0.x26.truncate 32 = match vn.chainParams with | none => 0#32 | some _ => 1#32)
    (hx27 : r0.x27 = outVecPtr) (hx28 : r0.x28 = innerWord0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = chainWord0 → rEnd.x20 = selfPtr → rEnd.x21 = selfPtr + 0x80#64 →
      rEnd.x22 = selfPtr + 0x30#64 → rEnd.x27 = outVecPtr → rEnd.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x4bc#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ encodeInt32Field 2#32 vn.direction ++ encodeInt32Field 3#32 vn.minVersion ++
              encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams) ∗
          OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnPre ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x440#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnPre ∗ Frame) post := by
  have hcode := env.code_self; have hv470 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x470)
  have hv4a4 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x4a4)
  have hv4b8 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x4b8)
  let vecPtr := rb.sp - 144#64 + 0x18#64
  have hsp0_al8 : (rb.sp - 144#64).toNat % 8 = 0 := by omega
  have _ := add_off_al8 0x18#64 (by change (rb.sp - 144#64).toNat + 24 < _; omega) hsp0_al8
  have _ := add_off_al8 0x20#64 (by change (rb.sp - 144#64).toNat + 32 < _; omega) hsp0_al8
  have _ := add_off_al8 0x28#64 (by change (rb.sp - 144#64).toNat + 40 < _; omega) hsp0_al8
  have ha20 : vecPtr + 8#64 = rb.sp - 144#64 + 0x20#64 := by dsimp [vecPtr]; rw [BitVec.add_assoc]; rfl
  have ha28 : vecPtr + 16#64 = rb.sp - 144#64 + 0x28#64 := by dsimp [vecPtr]; rw [BitVec.add_assoc]; rfl
  suffices h474 : ∀ (bs1 : List (BitVec 8)) (r1 : MachineRegs),
      bs1 = curBs ++ encodeInt32Field 2#32 vn.direction → SavedRegs144 rb r1 →
      r1.x19 = chainWord0 → r1.x20 = selfPtr → r1.x21 = selfPtr + 0x80#64 → r1.x22 = selfPtr + 0x30#64 →
      r1.x23 = vn.minVersion.signExtend 64 →
      r1.x26.truncate 32 = (match vn.chainParams with | none => 0#32 | some _ => 1#32) →
      r1.x27 = outVecPtr → r1.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x474#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow (rb.sp - 144#64) extraStack ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs1 ∗
          OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnPre ∗ Frame) post by
    let r0' : MachineRegs :=
      { r0 with sp := rb.sp - 144#64, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64, x22 := selfPtr + 0x30#64,
                x23 := vn.minVersion.signExtend 64, x24 := vn.direction.signExtend 64, x27 := outVecPtr, x28 := innerWord0 }
    have hr0 : r0 = r0' := by
      have hsp := hs0.1; cases r0; dsimp [r0'] at hsp hx19 hx20 hx21 hx22 hx23 hx24 hx27 hx28 ⊢
      subst hsp hx19 hx20 hx21 hx22 hx23 hx24 hx27 hx28; rfl
    conv => arg 3; arg 2; arg 1; rw [hr0]
    dsimp only [r0']; sym_branch hdir
    · rw [sext32_trunc32] at hdir
      exact h474 _ _ (by rw [beq_iff_eq.mp hdir, encodeInt32Field_zero, List.append_nil]) (savedRegs144_of_sp hs0) rfl rfl rfl rfl rfl hx26 rfl rfl
    · rw [sext32_trunc32] at hdir
      rcases i32Field_split encodeKey_2_varint (beq_eq_false_iff_ne.mp hdir) (curBs := curBs)
        (rem := (encodeInt32Field 3#32 vn.minVersion).length + (encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams).length + rem)
        (cap := cap) (by omega) with ⟨henc_d, hfit_d⟩
      sep_rw [spqrByteVecCapOwn_open_byte curBs hvf (by omega)]; rw [ha20, ha28]; sym_steps; sym_branch hcap_eq
      · exfalso; exact bv64_cap_ne_len (by omega) hvf.2.1 hcap_eq
      · sym_steps; rw [← ha20, ← ha28]; sep_rw [spqrByteVecCapOwn_close_byte curBs 0x10#8 hvf (by omega)]
        sym_call (env.enc_varint_ok (vn.direction.signExtend 64) vecPtr bufPtr cap (curBs ++ [0x10#8]))
        exact reaches_perm_tail (h474 _ _ (by rw [henc_d, ← List.append_assoc]) (savedRegs144_norm hs0 hcs) rfl rfl rfl rfl rfl hx26 rfl rfl) (by sep_perm)
  intro bs1 r1 hbs1 hs1 h19_1 h20_1 h21_1 h22_1 h23_1 h26_1 h27_1 h28_1
  have hbs1_len : bs1.length = curBs.length + (encodeInt32Field 2#32 vn.direction).length := by rw [hbs1, List.length_append]
  suffices h4a8 : ∀ (bs2 : List (BitVec 8)) (r2 : MachineRegs),
      bs2 = bs1 ++ encodeInt32Field 3#32 vn.minVersion → SavedRegs144 rb r2 →
      r2.x19 = chainWord0 → r2.x20 = selfPtr → r2.x21 = selfPtr + 0x80#64 → r2.x22 = selfPtr + 0x30#64 →
      r2.x26.truncate 32 = (match vn.chainParams with | none => 0#32 | some _ => 1#32) →
      r2.x27 = outVecPtr → r2.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x4a8#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow (rb.sp - 144#64) extraStack ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2 ∗
          OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnPre ∗ Frame) post by
    let r1' : MachineRegs :=
      { r1 with sp := rb.sp - 144#64, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64,
                x22 := selfPtr + 0x30#64, x23 := vn.minVersion.signExtend 64, x27 := outVecPtr, x28 := innerWord0 }
    have hr1 : r1 = r1' := by
      have hsp := hs1.1; cases r1; dsimp [r1'] at hsp h19_1 h20_1 h21_1 h22_1 h23_1 h27_1 h28_1 ⊢
      subst hsp h19_1 h20_1 h21_1 h22_1 h23_1 h27_1 h28_1; rfl
    conv => arg 3; arg 2; arg 1; rw [hr1]
    dsimp only [r1']; sym_branch hmv
    · rw [sext32_trunc32] at hmv
      exact h4a8 _ _ (by rw [beq_iff_eq.mp hmv, encodeInt32Field_zero, List.append_nil]) (savedRegs144_of_sp hs1) rfl rfl rfl rfl h26_1 rfl rfl
    · rw [sext32_trunc32] at hmv
      rcases i32Field_split encodeKey_3_varint (beq_eq_false_iff_ne.mp hmv) (curBs := bs1)
        (rem := (encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams).length + rem) (cap := cap) (by omega) with ⟨henc_m, hfit_m⟩
      sep_rw [spqrByteVecCapOwn_open_byte bs1 hvf (by omega)]; rw [ha20, ha28]; sym_steps; sym_branch hcap_eq
      · exfalso; exact bv64_cap_ne_len (by omega) hvf.2.1 hcap_eq
      · sym_steps; rw [← ha20, ← ha28]; sep_rw [spqrByteVecCapOwn_close_byte bs1 0x18#8 hvf (by omega)]
        sym_call (env.enc_varint_ok (vn.minVersion.signExtend 64) vecPtr bufPtr cap (bs1 ++ [0x18#8]))
        exact reaches_perm_tail (h4a8 _ _ (by rw [henc_m, ← List.append_assoc]) (savedRegs144_norm hs1 hcs) rfl rfl rfl rfl h26_1 rfl rfl) (by sep_perm)
  intro bs2 r2 hbs2 hs2 h19_2 h20_2 h21_2 h22_2 h26_2 h27_2 h28_2
  have hbs2_len : bs2.length = curBs.length + (encodeInt32Field 2#32 vn.direction).length +
      (encodeInt32Field 3#32 vn.minVersion).length := by rw [hbs2, List.length_append, hbs1_len, Nat.add_assoc]
  let r2' : MachineRegs :=
    { r2 with sp := rb.sp - 144#64, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64,
              x22 := selfPtr + 0x30#64, x27 := outVecPtr, x28 := innerWord0 }
  have hr2 : r2 = r2' := by
    have hsp := hs2.1; cases r2; dsimp [r2'] at hsp h19_2 h20_2 h21_2 h22_2 h27_2 h28_2 ⊢
    subst hsp h19_2 h20_2 h21_2 h22_2 h27_2 h28_2; rfl
  conv => arg 3; arg 2; arg 1; rw [hr2]
  cases hcp : vn.chainParams with
  | none =>
    (try rw [hcp] at h26_2); dsimp only [r2']; sym_branch hcbz
    · have htot_none : bs2 = curBs ++ encodeInt32Field 2#32 vn.direction ++
          encodeInt32Field 3#32 vn.minVersion ++ encodeOptMessage ChainParamsPB.encodeRaw 4#32 none := by
        rw [hbs2, hbs1]; dsimp [encodeOptMessage]; rw [List.append_nil]
      rw [htot_none]
      exact reaches_perm_tail (hk _ (savedRegs144_of_sp hs2) rfl rfl rfl rfl rfl rfl) (by rw [hcp]; exact Entails.rfl)
    · exfalso; rw [h26_2] at hcbz; exact Bool.noConfusion hcbz
  | some cp =>
    (try rw [hcp] at h26_2); (try rw [hcp] at hfit); dsimp only [encodeOptMessage] at hfit
    have _ := add_off_al4 0x1c#64 (by change selfPtr.toNat + 28 < _; omega) hself_al
    have _ := add_off_al4 0x20#64 (by change selfPtr.toNat + 32 < _; omega) hself_al
    refine reaches_focus_left (OptChainParamsPBOwn (selfPtr + 0x18#64) dq (some cp)) (by sep_frame; exact Entails.rfl) ?_
    dsimp only [OptChainParamsPBOwn]; rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hcp_bnd => ?_
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ctx ∗ regsOwn r2' ∗ StackBelow (rb.sp - 144#64) extraStack ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs2 ∗
      ptsToU32 (selfPtr + 0x18#64) dq 1#32 ∗ ptsToU32 ((selfPtr + 0x18#64) + 4#64) dq cp.maxJump ∗
      ptsToU32 ((selfPtr + 0x18#64) + 8#64) dq cp.maxOooKeys ∗ vnPre ∗ Frame) ?_
    dsimp only [r2']
    have ha1c : (selfPtr + 0x18#64) + 4#64 = selfPtr + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
    have ha20' : (selfPtr + 0x18#64) + 8#64 = selfPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha1c, ha20']; sym_branch hcbz
    · exfalso; rw [h26_2] at hcbz; exact Bool.noConfusion hcbz
    · sym_steps
      sym_call (prost_msg_encode_chain_params_ok 4#32 cp vecPtr bufPtr cap bs2 env.hpl env.hctx)
      have htot_cp : bs2 ++ encodeMessage ChainParamsPB.encodeRaw 4#32 cp =
          curBs ++ encodeInt32Field 2#32 vn.direction ++ encodeInt32Field 3#32 vn.minVersion ++
            encodeOptMessage ChainParamsPB.encodeRaw 4#32 (some cp) := by
        rw [hbs2, hbs1]; rfl
      rw [htot_cp]
      sep_rw [optCp_some_pack selfPtr 0x18#64 0x1c#64 0x20#64 dq cp ha1c ha20' hcp_bnd]
      exact reaches_perm_head1 (hk _ (savedRegs144_norm hs2 hcs) rfl rfl rfl rfl rfl rfl) (by rw [hcp]; sep_perm)

private theorem vn_authkey_3cc_to_440 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr akBuf chainWord0 innerWord0 : BitVec 64) (dq : Dfrac)
    (vn : VersionNegotiationPB) (akCap cap extraStack rem : Nat) (hdrBs : List (BitVec 8))
    (rb rK : MachineRegs) (vnTail Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 144 + extraStack ≤ rb.sp.toNat)
    (hextra : 96 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hak_hdr : VecHdrFacts selfPtr akBuf akCap vn.authKey) (hak_ne : vn.authKey ≠ [])
    (hfit : hdrBs.length + (encodeBytesField 1#32 vn.authKey).length + rem ≤ cap)
    (hsK : SavedRegs144 rb rK) (h19K : rK.x19 = chainWord0) (h20K : rK.x20 = selfPtr)
    (h21K : rK.x21 = selfPtr + 0x80#64) (h22K : rK.x22 = selfPtr + 0x30#64)
    (h23K : rK.x23 = vn.minVersion.signExtend 64) (h24K : rK.x24 = vn.direction.signExtend 64)
    (h25K : rK.x25 = BitVec.ofNat 64 vn.authKey.length)
    (h26K : rK.x26.truncate 32 = match vn.chainParams with | none => 0#32 | some _ => 1#32)
    (h27K : rK.x27 = outVecPtr) (h28K : rK.x28 = innerWord0)
    (hk : ∀ rZ : MachineRegs, SavedRegs144 rb rZ → rZ.x19 = chainWord0 → rZ.x20 = selfPtr →
      rZ.x21 = selfPtr + 0x80#64 → rZ.x22 = selfPtr + 0x30#64 →
      rZ.x23 = vn.minVersion.signExtend 64 → rZ.x24 = vn.direction.signExtend 64 →
      rZ.x26.truncate 32 = (match vn.chainParams with | none => 0#32 | some _ => 1#32) →
      rZ.x27 = outVecPtr → rZ.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x440#64)
        (ctx ∗ regsOwn rZ ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap (hdrBs ++ encodeBytesField 1#32 vn.authKey) ∗
          (ptsToU64 selfPtr dq (BitVec.ofNat 64 akCap) ∗ ptsToU64 (selfPtr + 8#64) dq akBuf ∗
            ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
            VecBody block akBuf dq akCap vn.authKey ∗ vnTail) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x3cc#64)
      (ctx ∗ regsOwn rK ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap hdrBs ∗
        (ptsToU64 selfPtr dq (BitVec.ofNat 64 akCap) ∗ ptsToU64 (selfPtr + 8#64) dq akBuf ∗
          ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
          VecBody block akBuf dq akCap vn.authKey ∗ vnTail) ∗ Frame) post := by
  have hcode := env.code_self; have hv404 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x404)
  have hv42c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x42c)
  let vecPtr := rb.sp - 144#64 + 0x18#64
  have hsp0_val : (rb.sp - 144#64).toNat = rb.sp.toNat - 144 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 144 ≤ rb.sp.toNat; omega)
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := by rw [hsp0_val]; omega
  have hsp0_al8 : (rb.sp - 144#64).toNat % 8 = 0 := by rw [hsp0_val]; omega
  have hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64 := by have := rb.sp.isLt; omega
  have _ := add_off_al4 0x0c#64 (by change (rb.sp - 144#64).toNat + 12 < _; omega) hsp0_al8
  have _ := add_off_al8 0x10#64 (by change (rb.sp - 144#64).toNat + 16 < _; omega) hsp0_al8
  have _ := add_off_al8 0x18#64 (by change (rb.sp - 144#64).toNat + 24 < _; omega) hsp0_al8
  have _ := add_off_al8 0x20#64 (by change (rb.sp - 144#64).toNat + 32 < _; omega) hsp0_al8
  have _ := add_off_al8 0x28#64 (by change (rb.sp - 144#64).toNat + 40 < _; omega) hsp0_al8
  have ha20 : vecPtr + 8#64 = rb.sp - 144#64 + 0x20#64 := by dsimp [vecPtr]; rw [BitVec.add_assoc]; rfl
  have ha28 : vecPtr + 16#64 = rb.sp - 144#64 + 0x28#64 := by dsimp [vecPtr]; rw [BitVec.add_assoc]; rfl
  let rK' : MachineRegs :=
    { rK with sp := rb.sp - 144#64, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64,
              x22 := selfPtr + 0x30#64, x23 := vn.minVersion.signExtend 64, x24 := vn.direction.signExtend 64,
              x25 := BitVec.ofNat 64 vn.authKey.length, x27 := outVecPtr, x28 := innerWord0 }
  have hrK : rK = rK' := by
    have hspK := hsK.1; cases rK; dsimp [rK'] at hspK h19K h20K h21K h22K h23K h24K h25K h27K h28K ⊢
    subst hspK h19K h20K h21K h22K h23K h24K h25K h27K h28K; rfl
  conv => arg 3; arg 2; arg 1; rw [hrK]
  dsimp only [rK']
  rcases bytesField_split encodeKey_1_lenDelim hak_ne (curBs := hdrBs) (rem := rem) (cap := cap) hfit with ⟨hak_pos, henc_ak, hfit_ak⟩
  rcases id hak_hdr with ⟨_, hak_le, hak_63, _, _⟩
  sep_rw [spqrByteVecCapOwn_open_byte hdrBs hvf (by omega)]
  dsimp only [StateScratchSaved]; rw [split_sp0_24 (rb.sp - 144#64), ha20, ha28]; sym_steps; sym_branch hcap_eq
  · exfalso; exact bv64_cap_ne_len (by omega) hvf.2.1 hcap_eq
  · sym_steps; rw [← ha20, ← ha28]; sep_rw [spqrByteVecCapOwn_close_byte hdrBs 0x0a#8 hvf (by omega)]
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 vn.authKey.length) vecPtr bufPtr cap (hdrBs ++ [0x0a#8]))
    have hs1 : SavedRegs144 rb { rK with sp := rb.sp - 144#64, simd := rb_ret.simd } := savedRegs144_norm hsK hcs
    let midBs := (hdrBs ++ [0x0a#8]) ++ encodeVarint (BitVec.ofNat 64 vn.authKey.length)
    have hmid_len : midBs.length = hdrBs.length + 1 + (encodeVarint (BitVec.ofNat 64 vn.authKey.length)).length := by
      dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
    sep_rw [spqrByteVecCapOwn_open_slice midBs vn.authKey.length hvf (by omega) (by omega)]
    have hbody := vecBody_of_pos block akBuf dq akCap vn.authKey hak_pos hak_le
    rw [hbody, ha20, ha28]; sym_steps; sym_branch hhi
    · exfalso; exact bv64_rem_lt_false (used := midBs.length) (n := vn.authKey.length) (by omega) hvf.2.1 (by simpa using hhi)
    · sym_steps; have hlen_nat := bv64_len_toNat hak_le hak_63
      have _ := bv64_dst_bound (used := midBs.length) hak_pos (by omega) hvf.2.1 hvf.2.2.2
      have _ : akBuf.toNat + (BitVec.ofNat 64 vn.authKey.length).toNat ≤ 2 ^ 64 := by rw [hlen_nat]; omega
      rw [uninit_len_toNat hak_le hak_63]; sym_call (env.memcpy_ok dq vn.authKey)
      have hs2 : SavedRegs144 rb { rK with sp := rb.sp - 144#64, simd := rb_ret.simd } := savedRegs144_norm hs1 hcs
      sym_steps; rw [← ha20, ← ha28]; sep_rw [spqrByteVecCapOwn_close_slice midBs vn.authKey (by omega) hvf (by omega)]
      sep_rw [Entails.of_eq hbody.symm]
      refine reaches_focus_left
        (ptsToUninit (rb.sp - 144#64) 12 ∗ ptsTo ((rb.sp - 144#64) + 0x0c#64) .full (leBytes32 (rK.x26.truncate 32)) ∗
          ptsTo ((rb.sp - 144#64) + 0x10#64) .full (leBytes64 outVecPtr))
        (by sep_frame; exact Entails.rfl)
        (Reaches.bupd_left
          (Entails.trans (sepConj_mono_left _ (forget_sp0_spills (rb.sp - 144#64) (rK.x26.truncate 32) outVecPtr)) (bupd_frame_r _ _)) ?_)
      have hmid_ak : midBs ++ vn.authKey = hdrBs ++ encodeBytesField 1#32 vn.authKey := by
        dsimp only [midBs]; rw [henc_ak]; simp [List.append_assoc]
      rw [hmid_ak, ← Carbon.sepConj_assoc, ← Carbon.sepConj_assoc]
      exact reaches_perm_head1 (hk _ (savedRegs144_of_sp hs2) rfl rfl rfl rfl rfl rfl (by simp [h26K]) rfl rfl)
        (by dsimp only [StateScratchSaved]; sep_perm)

private theorem vn_cp_some_2d0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    (selfPtr outVecPtr bufPtr chainWord0 innerWord0 : BitVec 64) (dq : Dfrac)
    (vn : VersionNegotiationPB) (cp : ChainParamsPB) (cap extraStack : Nat)
    (rb rM : MachineRegs) (vnRest Frame : SepProp) {post : BitVec 64 → SepProp}
    (hself_al : selfPtr.toNat % 8 = 0) (hbnd48 : selfPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hcp_bnd : (selfPtr + 0x18#64).toNat + 12 ≤ 2 ^ 64) (hcp_eq : vn.chainParams = some cp)
    (hsM : SavedRegs144 rb rM) (h19M : rM.x19 = chainWord0) (h20M : rM.x20 = selfPtr)
    (h21M : rM.x21 = selfPtr + 0x80#64) (h22M : rM.x22 = selfPtr + 0x30#64)
    (h23M : rM.x23 = vn.minVersion.signExtend 64) (h24M : rM.x24 = vn.direction.signExtend 64)
    (h25M : rM.x25 = BitVec.ofNat 64 vn.authKey.length) (h26M : rM.x26.truncate 32 = 1#32)
    (h27M : rM.x27 = outVecPtr) (h28M : rM.x28 = innerWord0)
    (h8M : rM.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey))
    (h9M : rM.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction))
    (h10M : rM.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion))
    (h3b0 : ∀ rB : MachineRegs, SavedRegs144 rb rB → rB.x19 = chainWord0 → rB.x20 = selfPtr →
      rB.x21 = selfPtr + 0x80#64 → rB.x22 = selfPtr + 0x30#64 → rB.x23 = vn.minVersion.signExtend 64 →
      rB.x24 = vn.direction.signExtend 64 → rB.x25 = BitVec.ofNat 64 vn.authKey.length →
      rB.x26.truncate 32 = 1#32 → rB.x27 = outVecPtr → rB.x28 = innerWord0 →
      rB.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
      rB.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) →
      rB.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) →
      rB.x12 + rB.x11 = BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen vn.chainParams) →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x3b0#64)
        (ctx ∗ regsOwn rB ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap [0x0a#8] ∗
          OptChainParamsPBOwn (selfPtr + 0x18#64) dq (some cp) ∗ vnRest ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x2d0#64)
      (ctx ∗ regsOwn rM ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap [0x0a#8] ∗
        ptsToU32 (selfPtr + 0x18#64) dq 1#32 ∗ ptsToU32 (selfPtr + 0x1c#64) dq cp.maxJump ∗
        ptsToU32 (selfPtr + 0x20#64) dq cp.maxOooKeys ∗ vnRest ∗ Frame) post := by
  have hcode := env.code_self
  have _ := add_off_al4 0x1c#64 (by change selfPtr.toNat + 28 < _; omega) hself_al
  have _ := add_off_al4 0x20#64 (by change selfPtr.toNat + 32 < _; omega) hself_al
  have ha1c : (selfPtr + 0x18#64) + 4#64 = selfPtr + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
  have ha20' : (selfPtr + 0x18#64) + 8#64 = selfPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have hcp_some := optChainParamsPBFieldEncodedLen_some cp
  dsimp only [CryptoVerification.SpqrV1.ProtoRepr.chainParamsPBEncodedLen] at hcp_some
  let sp0 := rb.sp - 144#64
  let rM' : MachineRegs :=
    { rM with sp := sp0, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64, x22 := selfPtr + 0x30#64,
              x23 := vn.minVersion.signExtend 64, x24 := vn.direction.signExtend 64,
              x25 := BitVec.ofNat 64 vn.authKey.length, x27 := outVecPtr, x28 := innerWord0,
              x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey),
              x9 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction),
              x10 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) }
  have hrM : rM = rM' := by
    have hspM := hsM.1; cases rM; dsimp [sp0, rM'] at hspM h19M h20M h21M h22M h23M h24M h25M h27M h28M h8M h9M h10M ⊢
    subst hspM h19M h20M h21M h22M h23M h24M h25M h27M h28M h8M h9M h10M; rfl
  conv => arg 3; arg 2; arg 1; rw [hrM]
  dsimp only [rM']; sym_steps to 0x2d4
  sym_branch hmj <;> sym_steps <;> sym_branch hmo <;> sym_steps to 0x3b0
  · sep_rw [optCp_some_pack selfPtr 0x18#64 0x1c#64 0x20#64 dq cp ha1c ha20' hcp_bnd]
    refine reaches_perm_head1 (h3b0 _ (savedRegs144_of_sp hsM) rfl rfl rfl rfl rfl rfl rfl h26M rfl rfl rfl rfl rfl ?_) (by sep_perm)
    dsimp only; rw [hcp_eq, hcp_some, beq_iff_eq.mp hmj, show u32VarintFieldEncodedLen 0#32 = 0 from rfl, Nat.zero_add,
      u32_field_nonzero (Bool.eq_false_iff.mpr (by simpa using hmo)),
      show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = BitVec.ofNat 64 2 from rfl, ofNat_add_comm_eq]
  · sep_rw [optCp_some_pack selfPtr 0x18#64 0x1c#64 0x20#64 dq cp ha1c ha20' hcp_bnd]
    refine reaches_perm_head1 (h3b0 _ (savedRegs144_of_sp hsM) rfl rfl rfl rfl rfl rfl rfl h26M rfl rfl rfl rfl rfl ?_) (by sep_perm)
    rw [hcp_eq, hcp_some, beq_iff_eq.mp hmj, show cp.maxOooKeys = 0#32 by simpa using hmo]; rfl
  · sep_rw [optCp_some_pack selfPtr 0x18#64 0x1c#64 0x20#64 dq cp ha1c ha20' hcp_bnd]
    refine reaches_perm_head1 (h3b0 _ (savedRegs144_of_sp hsM) rfl rfl rfl rfl rfl rfl rfl h26M rfl rfl rfl rfl rfl ?_) (by sep_perm)
    dsimp only; rw [countLeadingZeros64_bitvec_eq_clz, ubfm_lsr6, hcp_eq, hcp_some,
      hw_u32_maxjump_len_64 (beq_eq_false_iff_ne.mp hmj), beq_iff_eq.mp hmo,
      show u32VarintFieldEncodedLen 0#32 = 0 from rfl, Nat.add_zero, BitVec.zero_add]
  · sep_rw [optCp_some_pack selfPtr 0x18#64 0x1c#64 0x20#64 dq cp ha1c ha20' hcp_bnd]
    refine reaches_perm_head1 (h3b0 _ (savedRegs144_of_sp hsM) rfl rfl rfl rfl rfl rfl rfl h26M rfl rfl rfl rfl rfl ?_) (by sep_perm)
    dsimp only; rw [u32_field_nonzero hmo, countLeadingZeros64_bitvec_eq_clz, ubfm_lsr6,
      hw_u32_maxjump_len_64 (beq_eq_false_iff_ne.mp hmj), hcp_eq, hcp_some, ofNat_add_comm_eq, Nat.add_assoc]

private theorem vn_cp_enc_2c4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    (selfPtr outVecPtr bufPtr chainWord0 innerWord0 off : BitVec 64) (dq : Dfrac)
    (vn : VersionNegotiationPB) (cap extraStack : Nat) (rb rC : MachineRegs) (vnRest Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (_hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hbnd48 : selfPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hextra : 96 ≤ extraStack) (_hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit_var : ([0x0a#8] : List (BitVec 8)).length +
      (encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)).length ≤ cap)
    (hoff : off = 0x2c4#64 ∨ off = 0x37c#64) (hsC : SavedRegs144 rb rC)
    (h19 : rC.x19 = chainWord0) (h20 : rC.x20 = selfPtr) (h21 : rC.x21 = selfPtr + 0x80#64)
    (h22 : rC.x22 = selfPtr + 0x30#64) (h23 : rC.x23 = vn.minVersion.signExtend 64)
    (h24 : rC.x24 = vn.direction.signExtend 64) (h25 : rC.x25 = BitVec.ofNat 64 vn.authKey.length)
    (h27 : rC.x27 = outVecPtr) (h28 : rC.x28 = innerWord0)
    (h8 : rC.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey))
    (h9 : rC.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction))
    (h10 : rC.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion))
    (hk : ∀ (offL : BitVec 64) (rL : MachineRegs),
      (offL = 0x39c#64 ∨ offL = 0x3c8#64) → SavedRegs144 rb rL →
      rL.x19 = chainWord0 → rL.x20 = selfPtr → rL.x21 = selfPtr + 0x80#64 → rL.x22 = selfPtr + 0x30#64 →
      rL.x23 = vn.minVersion.signExtend 64 → rL.x24 = vn.direction.signExtend 64 →
      rL.x25 = BitVec.ofNat 64 vn.authKey.length →
      rL.x26.truncate 32 = (match vn.chainParams with | none => 0#32 | some _ => 1#32) →
      rL.x27 = outVecPtr → rL.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + offL)
        (ctx ∗ regsOwn rL ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            ([0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)) ∗
          OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + off)
      (ctx ∗ regsOwn rC ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap [0x0a#8] ∗
        OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame) post := by
  have hcode := env.code_self
  have hv398 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x398)
  have hv3c4 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x3c4)
  let sp0 := rb.sp - 144#64; let vecPtr := sp0 + 0x18#64
  have _ := add_off_al4 0x18#64 (by change selfPtr.toNat + 24 < _; omega) hself_al
  let rC' : MachineRegs :=
    { rC with sp := sp0, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64, x22 := selfPtr + 0x30#64,
              x23 := vn.minVersion.signExtend 64, x24 := vn.direction.signExtend 64,
              x25 := BitVec.ofNat 64 vn.authKey.length, x27 := outVecPtr, x28 := innerWord0,
              x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey),
              x9 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction),
              x10 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) }
  have hrC : rC = rC' := by
    have hspC := hsC.1; cases rC; dsimp [sp0, rC'] at hspC h19 h20 h21 h22 h23 h24 h25 h27 h28 h8 h9 h10 ⊢
    subst hspC h19 h20 h21 h22 h23 h24 h25 h27 h28 h8 h9 h10; rfl
  conv => arg 3; arg 2; arg 1; rw [hrC]
  cases hcp : vn.chainParams with
  | none =>
    refine reaches_focus_left (OptChainParamsPBOwn (selfPtr + 0x18#64) dq none) (by sep_frame; exact Entails.rfl) ?_
    dsimp only [OptChainParamsPBOwn]; rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun t => ?_
    rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun htp => ?_
    refine Reaches.mono_pre (by sep_perm : _ ⊢ ctx ∗ regsOwn rC' ∗ StackBelow sp0 extraStack ∗ StateScratchSaved sp0 rb ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap [0x0a#8] ∗ ptsToU32 (selfPtr + 0x18#64) dq 0#32 ∗ ptsTo ((selfPtr + 0x18#64) + 4#64) dq t ∗ vnRest ∗ Frame) ?_
    suffices h388 : ∀ rN : MachineRegs, SavedRegs144 rb rN → rN.x19 = chainWord0 → rN.x20 = selfPtr →
        rN.x21 = selfPtr + 0x80#64 → rN.x22 = selfPtr + 0x30#64 → rN.x23 = vn.minVersion.signExtend 64 →
        rN.x24 = vn.direction.signExtend 64 → rN.x25 = BitVec.ofNat 64 vn.authKey.length → rN.x26.truncate 32 = 0#32 →
        rN.x27 = outVecPtr → rN.x28 = innerWord0 → rN.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
        rN.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) → rN.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) →
        Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x388#64)
          (ctx ∗ regsOwn rN ∗ StackBelow sp0 extraStack ∗ StateScratchSaved sp0 rb ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap [0x0a#8] ∗ OptChainParamsPBOwn (selfPtr + 0x18#64) dq none ∗ vnRest ∗ Frame) post by
      dsimp only [rC']; rcases hoff with rfl | rfl <;> sym_steps to 0x388 <;>
        (sep_rw [optCp_none_pack (selfPtr + 0x18#64) dq t htp]
         exact reaches_perm_head1 (h388 _ (savedRegs144_of_sp hsC) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm))
    intro rN hsN h19N h20N h21N h22N h23N h24N h25N h26N h27N h28N h8N h9N h10N
    let rN' : MachineRegs :=
      { rN with sp := sp0, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64, x22 := selfPtr + 0x30#64,
                x23 := vn.minVersion.signExtend 64, x24 := vn.direction.signExtend 64,
                x25 := BitVec.ofNat 64 vn.authKey.length, x27 := outVecPtr, x28 := innerWord0,
                x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey),
                x9 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction),
                x10 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) }
    have hrN : rN = rN' := by
      have hspN := hsN.1; cases rN; dsimp [sp0, rN'] at hspN h19N h20N h21N h22N h23N h24N h25N h27N h28N h8N h9N h10N ⊢
      subst hspN h19N h20N h21N h22N h23N h24N h25N h27N h28N h8N h9N h10N; rfl
    conv => arg 3; arg 2; arg 1; rw [hrN]
    dsimp only [rN']
    have hsum0 : BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) +
        BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey + i32VarintFieldEncodedLen vn.minVersion) =
        BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length := by
      rw [BitVec.ofNat_add (bytesFieldEncodedLen vn.authKey), ← BitVec.add_assoc]
      have hs := vn_sum_eq vn; rw [hcp] at hs
      change _ + _ + (_ + 0#64) = _ at hs; rw [BitVec.add_zero] at hs; exact hs
    sym_steps; (conv in regsOwn _ => rw [hsum0])
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length) vecPtr bufPtr cap [0x0a#8])
    exact reaches_perm_tail (hk 0x39c#64 _ (Or.inl rfl) (savedRegs144_norm hsN hcs) rfl rfl rfl rfl rfl rfl rfl (by simpa [hcp] using h26N) rfl rfl) (by rw [hcp]; sep_perm)
  | some cp =>
    refine reaches_focus_left (OptChainParamsPBOwn (selfPtr + 0x18#64) dq (some cp)) (by sep_frame; exact Entails.rfl) ?_
    dsimp only [OptChainParamsPBOwn]; rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hcp_bnd => ?_
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ctx ∗ regsOwn rC' ∗ StackBelow sp0 extraStack ∗ StateScratchSaved sp0 rb ∗
      SpqrByteVecCapOwn vecPtr bufPtr cap [0x0a#8] ∗
      ptsToU32 (selfPtr + 0x18#64) dq 1#32 ∗ ptsToU32 ((selfPtr + 0x18#64) + 4#64) dq cp.maxJump ∗
      ptsToU32 ((selfPtr + 0x18#64) + 8#64) dq cp.maxOooKeys ∗ vnRest ∗ Frame) ?_
    have ha1c : (selfPtr + 0x18#64) + 4#64 = selfPtr + 0x1c#64 := by rw [BitVec.add_assoc]; rfl
    have ha20' : (selfPtr + 0x18#64) + 8#64 = selfPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha1c, ha20']
    suffices h3b0 : ∀ rB : MachineRegs, SavedRegs144 rb rB →
        rB.x19 = chainWord0 → rB.x20 = selfPtr → rB.x21 = selfPtr + 0x80#64 →
        rB.x22 = selfPtr + 0x30#64 → rB.x23 = vn.minVersion.signExtend 64 →
        rB.x24 = vn.direction.signExtend 64 → rB.x25 = BitVec.ofNat 64 vn.authKey.length →
        rB.x26.truncate 32 = 1#32 → rB.x27 = outVecPtr → rB.x28 = innerWord0 →
        rB.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
        rB.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) →
        rB.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) →
        rB.x12 + rB.x11 = BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen vn.chainParams) →
        Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x3b0#64)
          (ctx ∗ regsOwn rB ∗ StackBelow sp0 extraStack ∗ StateScratchSaved sp0 rb ∗
            SpqrByteVecCapOwn vecPtr bufPtr cap [0x0a#8] ∗
            OptChainParamsPBOwn (selfPtr + 0x18#64) dq (some cp) ∗ vnRest ∗ Frame) post by
      dsimp only [rC']
      rcases hoff with rfl | rfl <;> sym_steps to 0x2d0 <;>
        exact reaches_perm_tail (vn_cp_some_2d0 env selfPtr outVecPtr bufPtr chainWord0 innerWord0 dq vn cp cap extraStack
          rb _ vnRest Frame hself_al hbnd48 hcp_bnd hcp (savedRegs144_of_sp hsC)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h3b0) (by sep_perm)
    intro rB hsB h19B h20B h21B h22B h23B h24B h25B h26B h27B h28B h8B h9B h10B h1112B
    let rB' : MachineRegs :=
      { rB with sp := sp0, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64, x22 := selfPtr + 0x30#64,
                x23 := vn.minVersion.signExtend 64, x24 := vn.direction.signExtend 64,
                x25 := BitVec.ofNat 64 vn.authKey.length, x27 := outVecPtr, x28 := innerWord0,
                x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey),
                x9 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction),
                x10 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) }
    have hrB : rB = rB' := by
      have hspB := hsB.1; cases rB; dsimp [sp0, rB'] at hspB h19B h20B h21B h22B h23B h24B h25B h27B h28B h8B h9B h10B ⊢
      subst hspB h19B h20B h21B h22B h23B h24B h25B h27B h28B h8B h9B h10B; rfl
    conv => arg 3; arg 2; arg 1; rw [hrB]
    dsimp only [rB']; sym_steps
    have hsum_cp : BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) + BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) +
        (BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) + (rB.x12 + rB.x11)) =
        BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length := by rw [h1112B]; exact vn_sum_eq vn
    (conv in regsOwn _ => rw [hsum_cp])
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length) vecPtr bufPtr cap [0x0a#8])
    exact reaches_perm_tail (hk 0x3c8#64 _ (Or.inr rfl) (savedRegs144_norm hsB hcs) rfl rfl rfl rfl rfl rfl rfl (by simpa [hcp] using h26B) rfl rfl) (by rw [hcp]; sep_perm)

set_option maxHeartbeats 300000 in
private theorem vn_len_25c_to_cp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx) {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr akBuf chainWord0 innerWord0 : BitVec 64) (dq : Dfrac)
    (vn : VersionNegotiationPB) (pad : List (BitVec 8)) (akCap cap extraStack : Nat)
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hself_al : selfPtr.toNat % 8 = 0) (hbnd48 : selfPtr.toNat + 48 ≤ 2 ^ 64)
    (hak_63 : vn.authKey.length < 2 ^ 63) (hs0 : SavedRegs144 rb r0)
    (h19 : r0.x19 = chainWord0) (h20 : r0.x20 = selfPtr) (h21 : r0.x21 = selfPtr + 0x80#64)
    (h22 : r0.x22 = selfPtr + 0x30#64) (h25 : r0.x25 = BitVec.ofNat 64 vn.authKey.length)
    (h27 : r0.x27 = outVecPtr) (h28 : r0.x28 = innerWord0)
    (hcp_e : ∀ (off : BitVec 64) (rC : MachineRegs), (off = 0x2c4#64 ∨ off = 0x37c#64) → SavedRegs144 rb rC →
      rC.x19 = chainWord0 → rC.x20 = selfPtr → rC.x21 = selfPtr + 0x80#64 → rC.x22 = selfPtr + 0x30#64 →
      rC.x23 = vn.minVersion.signExtend 64 → rC.x24 = vn.direction.signExtend 64 →
      rC.x25 = BitVec.ofNat 64 vn.authKey.length → rC.x27 = outVecPtr → rC.x28 = innerWord0 →
      rC.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
      rC.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) →
      rC.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + off)
        (ctx ∗ regsOwn rC ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap [0x0a#8] ∗
          OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗
          (ptsToU64 selfPtr dq (BitVec.ofNat 64 akCap) ∗ ptsToU64 (selfPtr + 8#64) dq akBuf ∗
            ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
            VecBody block akBuf dq akCap vn.authKey ∗ ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗
            ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗ ptsTo (selfPtr + 0x2c#64) dq pad) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x25c#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap [0x0a#8] ∗
        OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗
        (ptsToU64 selfPtr dq (BitVec.ofNat 64 akCap) ∗ ptsToU64 (selfPtr + 8#64) dq akBuf ∗
          ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
          VecBody block akBuf dq akCap vn.authKey ∗ ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗
          ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗ ptsTo (selfPtr + 0x2c#64) dq pad) ∗ Frame) post := by
  have hcode := env.code_self
  have _ := add_off_al4 0x24#64 (by change selfPtr.toNat + 36 < _; omega) hself_al
  have _ := add_off_al4 0x28#64 (by change selfPtr.toNat + 40 < _; omega) hself_al
  let vnRest := ptsToU64 selfPtr dq (BitVec.ofNat 64 akCap) ∗ ptsToU64 (selfPtr + 8#64) dq akBuf ∗
    ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
    VecBody block akBuf dq akCap vn.authKey ∗ ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗
    ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗ ptsTo (selfPtr + 0x2c#64) dq pad
  let r0' : MachineRegs :=
    { r0 with sp := rb.sp - 144#64, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64,
              x22 := selfPtr + 0x30#64, x25 := BitVec.ofNat 64 vn.authKey.length, x27 := outVecPtr, x28 := innerWord0 }
  have hr0 : r0 = r0' := by
    have hsp := hs0.1; cases r0; dsimp [r0'] at hsp h19 h20 h21 h22 h25 h27 h28 ⊢
    subst hsp h19 h20 h21 h22 h25 h27 h28; rfl
  conv => arg 3; arg 2; arg 1; rw [hr0]
  dsimp only [r0']
  have hperm : (ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗ ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗
      StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
      SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap [0x0a#8] ∗
      OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ ptsToU64 selfPtr dq (BitVec.ofNat 64 akCap) ∗
      ptsToU64 (selfPtr + 8#64) dq akBuf ∗ ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
      VecBody block akBuf dq akCap vn.authKey ∗ ptsTo (selfPtr + 0x2c#64) dq pad ∗ Frame) ⊢
      StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap [0x0a#8] ∗
        OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame := by
    dsimp only [vnRest]; sep_perm
  suffices h27c : ∀ rA : MachineRegs, SavedRegs144 rb rA → rA.x19 = chainWord0 → rA.x20 = selfPtr →
      rA.x21 = selfPtr + 0x80#64 → rA.x22 = selfPtr + 0x30#64 → rA.x25 = BitVec.ofNat 64 vn.authKey.length →
      rA.x27 = outVecPtr → rA.x28 = innerWord0 → rA.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x27c#64)
        (ctx ∗ regsOwn rA ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap [0x0a#8] ∗
          OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame) post by
    sym_branch hak
    · have hx8z : 0#64 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) :=
        (beq_iff_eq.mp hak).symm.trans (bytes_field_zero hak_63 hak)
      sym_steps; sym_branch hdir
      · rw [sext32_trunc32] at hdir; have hdne : vn.direction ≠ 0#32 := by simpa using hdir
        sym_steps; sym_branch hmv
        · rw [sext32_trunc32] at hmv; sym_steps to 0x37c
          exact reaches_perm_tail (hcp_e 0x37c#64 _ (Or.inr rfl) (savedRegs144_of_sp hs0) rfl rfl rfl rfl rfl rfl rfl rfl rfl
            hx8z (by dsimp only; rw [ubfm_lsr6, countLeadingZeros64_bitvec_eq_clz]; exact hw_i32_field_len_64 hdne)
            (by rw [beq_iff_eq.mp hmv]; rfl)) hperm
        · rw [sext32_trunc32] at hmv; sym_steps to 0x2c4
          exact reaches_perm_tail (hcp_e 0x2c4#64 _ (Or.inl rfl) (savedRegs144_of_sp hs0) rfl rfl rfl rfl rfl rfl rfl rfl rfl
            hx8z (by dsimp only; rw [ubfm_lsr6, countLeadingZeros64_bitvec_eq_clz]; exact hw_i32_field_len_64 hdne)
            (by dsimp only; rw [countLeadingZeros64_bitvec_eq_clz]; exact hw_i32_field_len_64 (beq_eq_false_iff_ne.mp hmv))) hperm
      · rw [sext32_trunc32] at hdir; have hd0 : vn.direction = 0#32 := by simpa using hdir
        sym_steps; sym_branch hmv
        · rw [sext32_trunc32] at hmv; sym_steps to 0x2c4
          exact reaches_perm_tail (hcp_e 0x2c4#64 _ (Or.inl rfl) (savedRegs144_of_sp hs0) rfl rfl rfl rfl rfl rfl rfl rfl rfl
            hx8z (by rw [hd0]; rfl) (by dsimp only; rw [countLeadingZeros64_bitvec_eq_clz]; exact hw_i32_field_len_64 (by simpa using hmv))) hperm
        · rw [sext32_trunc32] at hmv; sym_steps to 0x37c
          exact reaches_perm_tail (hcp_e 0x37c#64 _ (Or.inr rfl) (savedRegs144_of_sp hs0) rfl rfl rfl rfl rfl rfl rfl rfl rfl
            hx8z (by rw [hd0]; rfl) (by rw [show vn.minVersion = 0#32 by simpa using hmv]; rfl)) hperm
    · sym_steps to 0x27c
      exact reaches_perm_tail (h27c _ (savedRegs144_of_sp hs0) rfl rfl rfl rfl rfl rfl rfl (by dsimp only; exact bytes_field_nonzero hak))
        (by dsimp only [vnRest]; sep_perm)
  intro rA hsA h19A h20A h21A h22A h25A h27A h28A h8A
  let rA' : MachineRegs :=
    { rA with sp := rb.sp - 144#64, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64,
              x22 := selfPtr + 0x30#64, x25 := BitVec.ofNat 64 vn.authKey.length, x27 := outVecPtr,
              x28 := innerWord0, x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) }
  have hrA : rA = rA' := by
    have hspA := hsA.1; cases rA; dsimp [rA'] at hspA h19A h20A h21A h22A h25A h27A h28A h8A ⊢
    subst hspA h19A h20A h21A h22A h25A h27A h28A h8A; rfl
  conv => arg 3; arg 2; arg 1; rw [hrA]
  dsimp only [rA', vnRest]; sym_steps; sym_branch hdir
  · rw [sext32_trunc32] at hdir; have hd0 : vn.direction = 0#32 := beq_iff_eq.mp hdir
    sym_steps; sym_branch hmv
    · rw [sext32_trunc32] at hmv; sym_steps to 0x2c4
      exact reaches_perm_tail (hcp_e 0x2c4#64 _ (Or.inl rfl) (savedRegs144_of_sp hsA) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by rw [hd0]; rfl) (by dsimp only; rw [countLeadingZeros64_bitvec_eq_clz]; exact hw_i32_field_len_64 (by simpa using hmv))) hperm
    · rw [sext32_trunc32] at hmv; sym_steps to 0x37c
      exact reaches_perm_tail (hcp_e 0x37c#64 _ (Or.inr rfl) (savedRegs144_of_sp hsA) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by rw [hd0]; rfl) (by rw [show vn.minVersion = 0#32 by simpa using hmv]; rfl)) hperm
  · rw [sext32_trunc32] at hdir; have hdne : vn.direction ≠ 0#32 := beq_eq_false_iff_ne.mp hdir
    sym_steps; sym_branch hmv
    · rw [sext32_trunc32] at hmv; sym_steps to 0x37c
      exact reaches_perm_tail (hcp_e 0x37c#64 _ (Or.inr rfl) (savedRegs144_of_sp hsA) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by dsimp only; rw [ubfm_lsr6, countLeadingZeros64_bitvec_eq_clz]; exact hw_i32_field_len_64 hdne) (by rw [beq_iff_eq.mp hmv]; rfl)) hperm
    · rw [sext32_trunc32] at hmv; sym_steps to 0x2c4
      exact reaches_perm_tail (hcp_e 0x2c4#64 _ (Or.inl rfl) (savedRegs144_of_sp hsA) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by dsimp only; rw [ubfm_lsr6, countLeadingZeros64_bitvec_eq_clz]; exact hw_i32_field_len_64 hdne)
        (by dsimp only; rw [countLeadingZeros64_bitvec_eq_clz]; exact hw_i32_field_len_64 (beq_eq_false_iff_ne.mp hmv))) hperm

theorem state_vn_244_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr chainWord0 innerWord0 : BitVec 64) (dq : Dfrac)
    (vn : VersionNegotiationPB) (cap extraStack rem : Nat)
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 144 + extraStack ≤ rb.sp.toNat)
    (hself_al : selfPtr.toNat % 8 = 0) (hextra : 96 ≤ extraStack)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length + rem ≤ cap)
    (hs0 : SavedRegs144 rb r0) (hx0 : r0.x0 = bufPtr) (hx19 : r0.x19 = chainWord0)
    (hx20 : r0.x20 = selfPtr) (hx21 : r0.x21 = selfPtr + 0x80#64) (hx22 : r0.x22 = selfPtr + 0x30#64)
    (hx27 : r0.x27 = outVecPtr) (hx28 : r0.x28 = innerWord0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x19 = chainWord0 → rEnd.x20 = selfPtr → rEnd.x21 = selfPtr + 0x80#64 →
      rEnd.x22 = selfPtr + 0x30#64 → rEnd.x27 = outVecPtr → rEnd.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x4bc#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn) ∗
          VersionNegotiationPBOwn block selfPtr dq vn ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x244#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap [] ∗
        VersionNegotiationPBOwn block selfPtr dq vn ∗ Frame) post := by
  have hcode := env.code_self
  have hsp0_val : (rb.sp - 144#64).toNat = rb.sp.toNat - 144 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 144 ≤ rb.sp.toNat; omega)
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := by rw [hsp0_val]; omega
  have hsp0_al8 : (rb.sp - 144#64).toNat % 8 = 0 := by rw [hsp0_val]; omega
  have hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64 := by have := rb.sp.isLt; omega
  have _ := add_off_al8 0x18#64 (by change (rb.sp - 144#64).toNat + 24 < _; omega) hsp0_al8
  have _ := add_off_al8 0x20#64 (by change (rb.sp - 144#64).toNat + 32 < _; omega) hsp0_al8
  have _ := add_off_al8 0x28#64 (by change (rb.sp - 144#64).toNat + 40 < _; omega) hsp0_al8
  have ha20 : (rb.sp - 144#64 + 0x18#64) + 8#64 = rb.sp - 144#64 + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have ha28 : (rb.sp - 144#64 + 0x18#64) + 16#64 = rb.sp - 144#64 + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  have hmsg_eq : encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn =
      [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length) ++
      VersionNegotiationPB.encodeRaw vn := by unfold encodeMessage; rw [encodeKey_1_lenDelim]
  have hraw_eq : VersionNegotiationPB.encodeRaw vn =
      encodeBytesField 1#32 vn.authKey ++ encodeInt32Field 2#32 vn.direction ++
      encodeInt32Field 3#32 vn.minVersion ++ encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams := rfl
  have hge2 := encodeMessage_len_ge_two VersionNegotiationPB.encodeRaw 1#32 vn ⟨by decide, by decide⟩
  have hpos_cap : 1 ≤ cap := by omega
  refine reaches_focus_left (VersionNegotiationPBOwn block selfPtr dq vn) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [VersionNegotiationPBOwn]; rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun pad => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun ⟨hbnd48, hpad⟩ => ?_
  refine reaches_focus_left (SpqrByteVecOwn block selfPtr dq vn.authKey) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [SpqrByteVecOwn]; rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun akCap => ?_
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun akBuf => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hak_hdr => ?_
  have hak_63 : vn.authKey.length < 2 ^ 63 := by have := hak_hdr.2.1; have := hak_hdr.2.2.1; omega
  have _ := add_off_al4 0x24#64 (by change selfPtr.toNat + 36 < _; omega) hself_al
  have _ := add_off_al4 0x28#64 (by change selfPtr.toNat + 40 < _; omega) hself_al
  let vnRest := ptsToU64 selfPtr dq (BitVec.ofNat 64 akCap) ∗ ptsToU64 (selfPtr + 8#64) dq akBuf ∗
    ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
    VecBody block akBuf dq akCap vn.authKey ∗ ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗
    ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗ ptsTo (selfPtr + 0x2c#64) dq pad
  refine Reaches.mono_pre (by dsimp only [vnRest, VecBody]; sep_perm :
    _ ⊢ ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
      SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap [] ∗
      OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame) ?_
  let r0' : MachineRegs :=
    { r0 with sp := rb.sp - 144#64, x0 := bufPtr, x19 := chainWord0, x20 := selfPtr,
              x21 := selfPtr + 0x80#64, x22 := selfPtr + 0x30#64, x27 := outVecPtr, x28 := innerWord0 }
  have hr0 : r0 = r0' := by
    have hsp0_r := hs0.1; cases r0; dsimp [r0'] at hsp0_r hx0 hx19 hx20 hx21 hx22 hx27 hx28 ⊢
    subst hsp0_r hx0 hx19 hx20 hx21 hx22 hx27 hx28; rfl
  conv => arg 3; arg 2; arg 1; rw [hr0]
  dsimp only [r0']; sep_rw [spqrByteVecCapOwn_open_byte [] hvf hpos_cap]
  dsimp only [List.length_nil, vnRest]; rw [BitVec.add_zero, ha20, ha28]; sym_steps; rw [← ha20, ← ha28]
  have hclose0 := spqrByteVecCapOwn_close_byte (vecPtr := rb.sp - 144#64 + 0x18#64) (bufPtr := bufPtr) (cap := cap) [] 0x0a#8 hvf hpos_cap
  dsimp only [List.nil_append, List.length_nil] at hclose0; rw [BitVec.add_zero] at hclose0; sep_rw [hclose0]
  let hdrBs := [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)
  have hm : encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn = hdrBs ++ VersionNegotiationPB.encodeRaw vn := hmsg_eq
  have hfit_raw : hdrBs.length + (encodeBytesField 1#32 vn.authKey).length +
      (encodeInt32Field 2#32 vn.direction).length + (encodeInt32Field 3#32 vn.minVersion).length +
      (encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams).length + rem ≤ cap := by
    rw [hm, List.length_append, hraw_eq] at hfit; simp only [List.length_append] at hfit; omega
  have hfit_var : ([0x0a#8] : List (BitVec 8)).length +
      (encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)).length ≤ cap := by
    rw [hmsg_eq, List.length_append, List.length_append] at hfit; omega
  suffices hpost : ∀ (off : BitVec 64) (rL : MachineRegs),
      (off = 0x39c#64 ∨ off = 0x3c8#64) → SavedRegs144 rb rL →
      rL.x19 = chainWord0 → rL.x20 = selfPtr → rL.x21 = selfPtr + 0x80#64 →
      rL.x22 = selfPtr + 0x30#64 → rL.x23 = vn.minVersion.signExtend 64 →
      rL.x24 = vn.direction.signExtend 64 → rL.x25 = BitVec.ofNat 64 vn.authKey.length →
      rL.x26.truncate 32 = (match vn.chainParams with | none => 0#32 | some _ => 1#32) →
      rL.x27 = outVecPtr → rL.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + off)
        (ctx ∗ regsOwn rL ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap hdrBs ∗
          OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame) post by
    exact reaches_perm_head1
      (vn_len_25c_to_cp env selfPtr outVecPtr bufPtr akBuf chainWord0 innerWord0 dq vn pad akCap cap extraStack
        rb _ Frame hself_al hbnd48 hak_63 (savedRegs144_of_sp hs0) rfl rfl rfl rfl rfl rfl rfl
        fun off rC hoff hsC h19 h20 h21 h22 h23 h24 h25 h27 h28 h8 h9 h10 =>
          vn_cp_enc_2c4 env selfPtr outVecPtr bufPtr chainWord0 innerWord0 off dq vn cap extraStack
            rb rC vnRest Frame hsp0_al hsp0_bnd hself_al hbnd48 hextra hvf hfit_var hoff hsC
            h19 h20 h21 h22 h23 h24 h25 h27 h28 h8 h9 h10 hpost) (by sep_perm)
  intro off rL hoff hsL h19L h20L h21L h22L h23L h24L h25L h26L h27L h28L
  let rL' : MachineRegs :=
    { rL with sp := rb.sp - 144#64, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64,
              x22 := selfPtr + 0x30#64, x23 := vn.minVersion.signExtend 64, x24 := vn.direction.signExtend 64,
              x25 := BitVec.ofNat 64 vn.authKey.length, x27 := outVecPtr, x28 := innerWord0 }
  have hrL : rL = rL' := by
    have hspL := hsL.1; cases rL; dsimp [rL'] at hspL h19L h20L h21L h22L h23L h24L h25L h27L h28L ⊢
    subst hspL h19L h20L h21L h22L h23L h24L h25L h27L h28L; rfl
  conv => arg 3; arg 2; arg 1; rw [hrL]
  dsimp only [rL']
  suffices h440 : ∀ rZ : MachineRegs, SavedRegs144 rb rZ → rZ.x19 = chainWord0 → rZ.x20 = selfPtr →
      rZ.x21 = selfPtr + 0x80#64 → rZ.x22 = selfPtr + 0x30#64 → rZ.x23 = vn.minVersion.signExtend 64 →
      rZ.x24 = vn.direction.signExtend 64 → rZ.x26.truncate 32 = (match vn.chainParams with | none => 0#32 | some _ => 1#32) →
      rZ.x27 = outVecPtr → rZ.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x440#64)
        (ctx ∗ regsOwn rZ ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap (hdrBs ++ encodeBytesField 1#32 vn.authKey) ∗
          OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame) post by
    have hdo_ak : vn.authKey ≠ [] → ∀ rK : MachineRegs, SavedRegs144 rb rK → rK.x19 = chainWord0 →
        rK.x20 = selfPtr → rK.x21 = selfPtr + 0x80#64 → rK.x22 = selfPtr + 0x30#64 →
        rK.x23 = vn.minVersion.signExtend 64 → rK.x24 = vn.direction.signExtend 64 →
        rK.x25 = BitVec.ofNat 64 vn.authKey.length → rK.x26.truncate 32 = (match vn.chainParams with | none => 0#32 | some _ => 1#32) →
        rK.x27 = outVecPtr → rK.x28 = innerWord0 →
        Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x3cc#64)
          (ctx ∗ regsOwn rK ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
            SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap hdrBs ∗ OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ vnRest ∗ Frame) post := by
      intro hak_ne rK hsK h19K h20K h21K h22K h23K h24K h25K h26K h27K h28K
      exact reaches_perm_tail (vn_authkey_3cc_to_440 env (block := block) selfPtr outVecPtr bufPtr akBuf chainWord0 innerWord0 dq vn akCap cap extraStack
        ((encodeInt32Field 2#32 vn.direction).length + (encodeInt32Field 3#32 vn.minVersion).length + (encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams).length + rem)
        hdrBs rb rK (ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗ ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗ ptsTo (selfPtr + 0x2c#64) dq pad)
        (OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗ Frame) hsp hsp_bound hextra hvf hak_hdr hak_ne (by omega)
        hsK h19K h20K h21K h22K h23K h24K h25K h26K h27K h28K fun rZ hsZ h19Z h20Z h21Z h22Z h23Z h24Z h26Z h27Z h28Z =>
          reaches_perm_tail (h440 rZ hsZ h19Z h20Z h21Z h22Z h23Z h24Z h26Z h27Z h28Z) (by dsimp only [vnRest]; sep_perm)) (by dsimp only [vnRest]; sep_perm)
    rcases hoff with rfl | rfl
    · sym_branch hcbnz
      · exact hdo_ak (fun h => by simp [h] at hcbnz) _ (savedRegs144_of_sp hsL) rfl rfl rfl rfl rfl rfl rfl h26L rfl rfl
      · sym_steps; have hnil := list_nil_of_bv64_len_eq_zero (Nat.lt_trans hak_63 (by decide)) (by simpa using hcbnz)
        exact reaches_perm_tail (h440 _ (savedRegs144_of_sp hsL) rfl rfl rfl rfl rfl rfl h26L rfl rfl) (by rw [hnil, encodeBytesField_nil, List.append_nil]; exact Entails.rfl)
    · sym_branch hcbz
      · have hnil := list_nil_of_bv64_len_eq_zero (Nat.lt_trans hak_63 (by decide)) hcbz
        exact reaches_perm_tail (h440 _ (savedRegs144_of_sp hsL) rfl rfl rfl rfl rfl rfl h26L rfl rfl) (by rw [hnil, encodeBytesField_nil, List.append_nil]; exact Entails.rfl)
      · exact hdo_ak (fun h => by simp [h] at hcbz) _ (savedRegs144_of_sp hsL) rfl rfl rfl rfl rfl rfl rfl h26L rfl rfl
  intro rZ hsZ h19Z h20Z h21Z h22Z h23Z h24Z h26Z h27Z h28Z
  refine reaches_perm_tail (vn_scalars_440_to_4bc env selfPtr outVecPtr bufPtr chainWord0 innerWord0 dq vn cap extraStack rem
    (hdrBs ++ encodeBytesField 1#32 vn.authKey) rb rZ (StateScratchSaved (rb.sp - 144#64) rb ∗ vnRest) Frame hsp0_al hsp0_bnd hself_al hbnd48 hextra hvf (by rw [List.length_append]; omega)
    hsZ h19Z h20Z h21Z h22Z h23Z h24Z h26Z h27Z h28Z fun rEnd hsE h19E h20E h21E h22E h27E h28E => ?_) (by sep_perm)
  have htot : (hdrBs ++ encodeBytesField 1#32 vn.authKey) ++ encodeInt32Field 2#32 vn.direction ++
      encodeInt32Field 3#32 vn.minVersion ++ encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams =
      encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn := by rw [hm, hraw_eq]; simp only [List.append_assoc]
  rw [htot]; dsimp only [vnRest]
  refine Reaches.mono_pre ?_ (hk rEnd hsE h19E h20E h21E h22E h27E h28E)
  refine Entails.trans (by sep_perm : _ ⊢
    (OptChainParamsPBOwn (selfPtr + 0x18#64) dq vn.chainParams ∗
      (ptsToU64 selfPtr dq (BitVec.ofNat 64 akCap) ∗ ptsToU64 (selfPtr + 8#64) dq akBuf ∗
        ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 vn.authKey.length) ∗
        VecBody block akBuf dq akCap vn.authKey ∗ ptsToU32 (selfPtr + 0x24#64) dq vn.direction ∗
        ptsToU32 (selfPtr + 0x28#64) dq vn.minVersion ∗ ptsTo (selfPtr + 0x2c#64) dq pad)) ∗
    (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗ StateScratchSaved (rb.sp - 144#64) rb ∗
      SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn) ∗ Frame)) ?_
  exact Entails.trans (sepConj_mono_left _ (vn_pack block selfPtr akBuf dq akCap vn pad ⟨hbnd48, hpad⟩ hak_hdr)) (by sep_perm)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVn
