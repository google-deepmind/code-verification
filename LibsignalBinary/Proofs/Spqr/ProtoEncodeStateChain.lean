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
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainLoop

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` Stage 2 `Chain` (`ProtoEncodeStateChain`)

Proves `chain_tail_610_to_6cc` (`+0x610..+0x6cc`) and Stage 2 `OptChainPBOwn` contract
(`state_chain_4bc_ok`, `+0x4bc..+0x6cc`) for `PqRatchetState::encode_to_vec` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChain

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs emp ptsToU32 ptsToU64 ptsToUninit
  Reaches StackBelow regsOwn sepExists_intro pure_sepConj_intro_left sepConj_mono_left sepConj_mono_right)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB ChainEpochPB ChainPB)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeUint64Field encodeInt32Field
  encodeBytesField encodeMessage encodeOptMessage encodeRepeatedMessage)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn ChainEpochPBSliceOwn OptChainParamsPBOwn
  ChainPBOwn OptChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (pqRatchetEncodeToVecAtom veneer_none_of_all
  SpqrByteVecCapOwn encodeMessage_length prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (bv64_cap_ne_len)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (ofNat_pos_eq_zero_false)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (VecCapFacts VecBody vecBody_of_pos
  spqrByteVecOwn_pack spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice bv64_rem_lt_false
  bv64_dst_bound bv64_len_toNat list_nil_of_bv64_len_eq_zero encodeBytesField_nil bytesField_split
  encodeKey_1_varint encodeKey_2_varint encodeKey_2_lenDelim)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (StateEncEnv encodeKey_5_varint
  encodeKey_4_lenDelim encodeUint64Field_zero u64Field_split encodeInt32Field_zero sext32_trunc32
  i32Field_split spqrByteVecCapOwn_open_byte spqrByteVecCapOwn_open_slice SavedRegs144)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainBase (uninit_len_toNat add_off_al4
  shl7_sub_shl4_eq_mul112 reaches_focus_left savedRegs144_of_sp savedRegs144_norm
  reaches_perm_tail reaches_perm_head1)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChainLoop (
  add_off_al8 chain_links_loop_588 chain_params_6b0_to_6cc
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30

private theorem reaches_unfocus_chain {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {X X' ctx R S V Rest : SepProp} {post : BitVec 64 → SepProp}
    (hX : X ⊢ X')
    (h : Reaches onExit pc (ctx ∗ R ∗ S ∗ V ∗ X' ∗ Rest) post) :
    Reaches onExit pc (X ∗ ctx ∗ R ∗ S ∗ V ∗ Rest) post :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hX) (by sep_perm)) h

set_option maxHeartbeats 350000 in
private theorem chain_tail_610_to_6cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr innerWord0 : BitVec 64) (dq : Dfrac)
    (ch : ChainPB) (cap extraStack rem : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (chHead Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0) (hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 96 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (encodeBytesField 4#32 ch.nextRoot).length +
      (encodeUint64Field 5#32 ch.sendEpoch).length +
      (encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params).length + rem ≤ cap)
    (hs0 : SavedRegs144 rb r0) (hx20 : r0.x20 = selfPtr) (hx21 : r0.x21 = selfPtr + 0x80#64)
    (hx27 : r0.x27 = outVecPtr) (hx28 : r0.x28 = innerWord0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x20 = selfPtr → rEnd.x21 = selfPtr + 0x80#64 → rEnd.x27 = outVecPtr → rEnd.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x6cc#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ encodeBytesField 4#32 ch.nextRoot ++ encodeUint64Field 5#32 ch.sendEpoch ++
              encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params) ∗
          (SpqrByteVecOwn block (selfPtr + 0x48#64) dq ch.nextRoot ∗
            ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
            OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params) ∗ chHead ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x610#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        (SpqrByteVecOwn block (selfPtr + 0x48#64) dq ch.nextRoot ∗
          ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
          OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params) ∗ chHead ∗ Frame) post := by
  have hcode := env.code_self
  have hv648 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x648)
  have hv670 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x670)
  have hv6ac := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x6ac)
  have hsp0_al8 : (rb.sp - 144#64).toNat % 8 = 0 := by omega
  have _ := add_off_al8 0x18#64 (by change (rb.sp - 144#64).toNat + 24 < _; omega) hsp0_al8
  have _ := add_off_al8 0x20#64 (by change (rb.sp - 144#64).toNat + 32 < _; omega) hsp0_al8
  have _ := add_off_al8 0x28#64 (by change (rb.sp - 144#64).toNat + 40 < _; omega) hsp0_al8
  have ha20 : (rb.sp - 144#64 + 0x18#64) + 8#64 = rb.sp - 144#64 + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have ha28 : (rb.sp - 144#64 + 0x18#64) + 16#64 = rb.sp - 144#64 + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  have _ := add_off_al8 0x50#64 (by change selfPtr.toNat + 80 < _; omega) hself_al
  have _ := add_off_al8 0x58#64 (by change selfPtr.toNat + 88 < _; omega) hself_al
  have _ := add_off_al8 0x68#64 (by change selfPtr.toNat + 104 < _; omega) hself_al
  refine reaches_focus_left (SpqrByteVecOwn block (selfPtr + 0x48#64) dq ch.nextRoot) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [SpqrByteVecOwn]; rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun nrCap => ?_
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun nrBuf => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hnr_hdr => ?_
  refine Reaches.mono_pre (by dsimp only [VecBody]; sep_perm : _ ⊢
    ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
    SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
    ptsToU64 (selfPtr + 0x48#64) dq (BitVec.ofNat 64 nrCap) ∗
    ptsToU64 ((selfPtr + 0x48#64) + 8#64) dq nrBuf ∗
    ptsToU64 ((selfPtr + 0x48#64) + 16#64) dq (BitVec.ofNat 64 ch.nextRoot.length) ∗
    VecBody block nrBuf dq nrCap ch.nextRoot ∗ ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
    OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗ chHead ∗ Frame) ?_
  have ha50 : (selfPtr + 0x48#64) + 8#64 = selfPtr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
  have ha58 : (selfPtr + 0x48#64) + 16#64 = selfPtr + 0x58#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha50, ha58]
  suffices h67c : ∀ (bs1 : List (BitVec 8)) (r1 : MachineRegs),
      bs1 = curBs ++ encodeBytesField 4#32 ch.nextRoot → SavedRegs144 rb r1 →
      r1.x20 = selfPtr → r1.x21 = selfPtr + 0x80#64 → r1.x27 = outVecPtr → r1.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x67c#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
          SpqrByteVecOwn block (selfPtr + 0x48#64) dq ch.nextRoot ∗
          ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
          OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗ chHead ∗ Frame) post by
    let r0' : MachineRegs :=
      { r0 with sp := rb.sp - 144#64, x20 := selfPtr, x21 := selfPtr + 0x80#64, x27 := outVecPtr, x28 := innerWord0 }
    have hr0 : r0 = r0' := by
      have hsp := hs0.1; cases r0; dsimp [r0'] at hsp hx20 hx21 hx27 hx28 ⊢; subst hsp hx20 hx21 hx27 hx28; rfl
    conv => arg 3; arg 2; arg 1; rw [hr0]
    dsimp only [r0']; rcases id hnr_hdr with ⟨_, hnr_le, hnr_63, _, _⟩
    sym_steps; sym_branch hnr
    · have hnil := list_nil_of_bv64_len_eq_zero (by omega) hnr
      rw [← ha50, ← ha58]
      sep_rw [spqrByteVecOwn_pack block (selfPtr + 0x48#64) nrBuf dq nrCap ch.nextRoot hnr_hdr]
      exact reaches_perm_head1
        (h67c curBs _ (by simp [hnil, encodeBytesField_nil]) (savedRegs144_of_sp hs0) rfl rfl rfl rfl) (by sep_perm)
    · have hnr_ne : ch.nextRoot ≠ [] := fun h => by simp [h] at hnr
      rcases bytesField_split encodeKey_4_lenDelim hnr_ne (curBs := curBs)
        (rem := (encodeUint64Field 5#32 ch.sendEpoch).length +
          (encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params).length + rem)
        (cap := cap) (by omega) with ⟨hnr_pos, henc_nr, hfit_nr⟩
      sep_rw [spqrByteVecCapOwn_open_byte curBs hvf (by omega)]
      rw [ha20, ha28]; sym_steps; sym_branch hcap_eq
      · exfalso; exact bv64_cap_ne_len (by omega) hvf.2.1 hcap_eq
      · sym_steps; rw [← ha20, ← ha28]; sep_rw [spqrByteVecCapOwn_close_byte curBs 0x22#8 hvf (by omega)]
        sym_call (env.enc_varint_ok (BitVec.ofNat 64 ch.nextRoot.length) (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ [0x22#8]))
        have hs1 : SavedRegs144 rb { r0 with sp := rb.sp - 144#64, simd := rb_ret.simd } := savedRegs144_norm hs0 hcs
        let midBs := (curBs ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 ch.nextRoot.length)
        have hmid_len : midBs.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 ch.nextRoot.length)).length := by
          dsimp only [midBs]; simp only [List.length_append, List.length_singleton]
        sep_rw [spqrByteVecCapOwn_open_slice midBs ch.nextRoot.length hvf (by omega) (by omega)]
        have hbody := vecBody_of_pos block nrBuf dq nrCap ch.nextRoot hnr_pos hnr_le
        rw [hbody, ha20, ha28]; sym_steps; sym_branch hhi
        · exfalso; exact bv64_rem_lt_false (used := midBs.length) (n := ch.nextRoot.length) (by omega) hvf.2.1 (by simpa using hhi)
        · sym_steps
          have hlen_nat := bv64_len_toNat hnr_le hnr_63
          have _ := bv64_dst_bound (used := midBs.length) hnr_pos (by omega) hvf.2.1 hvf.2.2.2
          have _ : nrBuf.toNat + (BitVec.ofNat 64 ch.nextRoot.length).toNat ≤ 2 ^ 64 := by rw [hlen_nat]; omega
          rw [uninit_len_toNat hnr_le hnr_63]; sym_call (env.memcpy_ok dq ch.nextRoot)
          have hs2 : SavedRegs144 rb { r0 with sp := rb.sp - 144#64, simd := rb_ret.simd } := savedRegs144_norm hs1 hcs
          sym_steps to 0x67c; rw [← ha20, ← ha28, ← ha50, ← ha58]
          sep_rw [spqrByteVecCapOwn_close_slice midBs ch.nextRoot (by omega) hvf (by omega)]
          sep_rw [Entails.of_eq hbody.symm]
          sep_rw [spqrByteVecOwn_pack block (selfPtr + 0x48#64) nrBuf dq nrCap ch.nextRoot hnr_hdr]
          have hmid_nr : midBs ++ ch.nextRoot = curBs ++ encodeBytesField 4#32 ch.nextRoot := by
            dsimp [midBs]; rw [henc_nr]; simp [List.append_assoc]
          rw [hmid_nr, ← Carbon.sepConj_assoc]
          exact reaches_perm_head1
            (h67c (curBs ++ encodeBytesField 4#32 ch.nextRoot) _ rfl (savedRegs144_of_sp hs2) rfl rfl rfl rfl) (by sep_perm)
  intro bs1 r1 hbs1 hs1 h20_1 h21_1 h27_1 h28_1
  have hbs1_len : bs1.length = curBs.length + (encodeBytesField 4#32 ch.nextRoot).length := by rw [hbs1, List.length_append]
  suffices h6b0 : ∀ (bs2 : List (BitVec 8)) (r2 : MachineRegs),
      bs2 = bs1 ++ encodeUint64Field 5#32 ch.sendEpoch → SavedRegs144 rb r2 →
      r2.x20 = selfPtr → r2.x21 = selfPtr + 0x80#64 → r2.x27 = outVecPtr → r2.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x6b0#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
          OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
          (SpqrByteVecOwn block (selfPtr + 0x48#64) dq ch.nextRoot ∗
            ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗ chHead ∗ Frame)) post by
    let r1' : MachineRegs :=
      { r1 with sp := rb.sp - 144#64, x20 := selfPtr, x21 := selfPtr + 0x80#64, x27 := outVecPtr, x28 := innerWord0 }
    have hr1 : r1 = r1' := by
      have hsp := hs1.1; cases r1; dsimp [r1'] at hsp h20_1 h21_1 h27_1 h28_1 ⊢; subst hsp h20_1 h21_1 h27_1 h28_1; rfl
    conv => arg 3; arg 2; arg 1; rw [hr1]
    dsimp only [r1']; sym_steps; sym_branch hse
    · exact reaches_perm_tail (h6b0 bs1 _ (by rw [beq_iff_eq.mp hse, encodeUint64Field_zero, List.append_nil])
        (savedRegs144_of_sp hs1) rfl rfl rfl rfl) (by sep_perm)
    · rcases u64Field_split encodeKey_5_varint (beq_eq_false_iff_ne.mp hse) (curBs := bs1)
        (rem := (encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params).length + rem)
        (cap := cap) (by omega) with ⟨henc_se, hfit_se⟩
      sep_rw [spqrByteVecCapOwn_open_byte bs1 hvf (by omega)]
      rw [ha20, ha28]; sym_steps; sym_branch hcap_eq
      · exfalso; exact bv64_cap_ne_len (by omega) hvf.2.1 hcap_eq
      · sym_steps; rw [← ha20, ← ha28]; sep_rw [spqrByteVecCapOwn_close_byte bs1 0x28#8 hvf (by omega)]
        sym_call (env.enc_varint_ok ch.sendEpoch (rb.sp - 144#64 + 0x18#64) bufPtr cap (bs1 ++ [0x28#8]))
        exact reaches_perm_tail
          (h6b0 ((bs1 ++ [0x28#8]) ++ encodeVarint ch.sendEpoch) _ (by rw [henc_se, ← List.append_assoc])
            (savedRegs144_norm hs1 hcs) rfl rfl rfl rfl) (by sep_perm)
  intro bs2 r2 hbs2 hs2 h20_2 h21_2 h27_2 h28_2
  have hbs2_len : bs2.length = curBs.length + (encodeBytesField 4#32 ch.nextRoot).length +
      (encodeUint64Field 5#32 ch.sendEpoch).length := by rw [hbs2, List.length_append, hbs1_len, Nat.add_assoc]
  refine chain_params_6b0_to_6cc env selfPtr outVecPtr bufPtr innerWord0 dq ch.params cap extraStack bs2 rb r2 _
    hsp0_al hsp0_bnd hself_al hself_bnd hextra (by omega) hs2 h20_2 h21_2 h27_2 h28_2
    fun rEnd hsE h20E h21E h27E h28E => ?_
  rw [hbs2, hbs1]
  exact reaches_perm_tail (hk rEnd hsE h20E h21E h27E h28E) (by sep_perm)

set_option maxHeartbeats 400000 in
theorem state_chain_4bc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
    (selfPtr outVecPtr bufPtr chainWord0 innerWord0 : BitVec 64) (dq : Dfrac)
    (optCh : Option ChainPB) (cap extraStack rem : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 144 + extraStack ≤ rb.sp.toNat)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hextra : 112 ≤ extraStack) (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : curBs.length + (encodeOptMessage ChainPB.encodeRaw 2#32 optCh).length + rem ≤ cap)
    (hcap62 : cap < 2 ^ 62) (hch_w : (chainWord0 + 1#64 == 0#64) = optCh.isNone)
    (hs0 : SavedRegs144 rb r0) (hx19 : r0.x19 = chainWord0) (hx20 : r0.x20 = selfPtr)
    (hx21 : r0.x21 = selfPtr + 0x80#64) (hx22 : r0.x22 = selfPtr + 0x30#64)
    (hx27 : r0.x27 = outVecPtr) (hx28 : r0.x28 = innerWord0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd →
      rEnd.x20 = selfPtr → rEnd.x21 = selfPtr + 0x80#64 → rEnd.x27 = outVecPtr → rEnd.x28 = innerWord0 →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x6cc#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ encodeOptMessage ChainPB.encodeRaw 2#32 optCh) ∗
          OptChainPBOwn block (selfPtr + 0x30#64) dq optCh ∗ Frame) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x4bc#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        OptChainPBOwn block (selfPtr + 0x30#64) dq optCh ∗ Frame) post := by
  have hcode := env.code_self
  have hv4ec := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x4ec)
  have hv4f4 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x4f4)
  have hv528 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x528)
  have hv55c := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x55c)
  have hsp0_val : (rb.sp - 144#64).toNat = rb.sp.toNat - 144 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 144 ≤ rb.sp.toNat; omega)
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := by rw [hsp0_val]; omega
  have hsp0_al8 : (rb.sp - 144#64).toNat % 8 = 0 := by rw [hsp0_val]; omega
  have hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64 := by have := rb.sp.isLt; omega
  have _ := add_off_al8 0x18#64 (by change (rb.sp - 144#64).toNat + 24 < _; omega) hsp0_al8
  have _ := add_off_al8 0x20#64 (by change (rb.sp - 144#64).toNat + 32 < _; omega) hsp0_al8
  have _ := add_off_al8 0x28#64 (by change (rb.sp - 144#64).toNat + 40 < _; omega) hsp0_al8
  have _ := add_off_al8 0x30#64 (by change selfPtr.toNat + 48 < _; omega) hself_al
  have ha20 : (rb.sp - 144#64 + 0x18#64) + 8#64 = rb.sp - 144#64 + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have ha28 : (rb.sp - 144#64 + 0x18#64) + 16#64 = rb.sp - 144#64 + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  let r0' : MachineRegs :=
    { r0 with sp := rb.sp - 144#64, x19 := chainWord0, x20 := selfPtr, x21 := selfPtr + 0x80#64,
              x22 := selfPtr + 0x30#64, x27 := outVecPtr, x28 := innerWord0 }
  have hr0 : r0 = r0' := by
    have hsp := hs0.1; cases r0; dsimp [r0'] at hsp hx19 hx20 hx21 hx22 hx27 hx28 ⊢
    subst hsp hx19 hx20 hx21 hx22 hx27 hx28; rfl
  conv => arg 3; arg 2; arg 1; rw [hr0]
  dsimp only [r0']
  sym_steps; sym_branch hcmn
  · cases optCh with
    | none =>
      rw [← List.append_nil curBs]
      exact reaches_perm_tail (hk _ (savedRegs144_of_sp hs0) rfl rfl rfl rfl) Entails.rfl
    | some _ => exfalso; simp at hcmn
  · cases optCh with
    | none => exfalso; simp at hcmn
    | some ch =>
      dsimp only [encodeOptMessage, OptChainPBOwn] at hfit ⊢
      have hmsg_eq : encodeMessage ChainPB.encodeRaw 2#32 ch =
          [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodeRaw ch).length) ++
          (encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
            encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
            encodeBytesField 4#32 ch.nextRoot ++ encodeUint64Field 5#32 ch.sendEpoch ++
            encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params) := by
        unfold encodeMessage ChainPB.encodeRaw; rw [encodeKey_2_lenDelim]
      have hch_fit : ChainPB.encodedLen ch < 2 ^ 63 := by
        have hml := encodeMessage_length ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
        dsimp only [ChainPB.encodedLen]; omega
      have hcap63 := hvf.2.1
      have hpos_ch : curBs.length + 1 ≤ cap := by
        have := encodeMessage_length ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩; omega
      sep_rw [spqrByteVecCapOwn_open_byte curBs hvf hpos_ch]
      rw [ha20, ha28]; sym_steps; sym_branch hcap_eq
      · exfalso; exact bv64_cap_ne_len hpos_ch hvf.2.1 hcap_eq
      · sym_steps; rw [← ha20, ← ha28]
        sep_rw [spqrByteVecCapOwn_close_byte curBs 0x12#8 hvf hpos_ch]
        sym_call (env.comp.enc_len_chain block (selfPtr + 0x30#64) dq ch)
        have hs1 : SavedRegs144 rb { r0 with sp := rb.sp - 144#64, simd := rb_ret.simd } := savedRegs144_norm hs0 hcs
        refine reaches_focus_left (⌜rb_ret.x0 = BitVec.ofNat 64 (ChainPB.encodedLen ch)⌝)
          (by sep_frame; exact Entails.rfl) (Reaches.pure_left fun hx0_ch => ?_)
        conv in regsOwn _ => rw [hx0_ch]
        sym_steps
        have hfit_ev : curBs.length + 1 +
            (encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch))).length ≤ cap := by
          dsimp only [ChainPB.encodedLen]; rw [hmsg_eq] at hfit
          simp only [List.length_append, List.length_singleton] at hfit; omega
        sym_call (env.enc_varint_ok (BitVec.ofNat 64 (ChainPB.encodedLen ch)) (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ [0x12#8]))
        have hs2 : SavedRegs144 rb { r0 with sp := rb.sp - 144#64, simd := rb_ret.simd } := savedRegs144_norm hs1 hcs
        let hdrBs := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch))
        refine reaches_focus_left (ChainPBOwn block (selfPtr + 0x30#64) dq ch) (by sep_frame; exact Entails.rfl) ?_
        dsimp only [ChainPBOwn]; rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun chCap => ?_
        rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun chBuf => ?_
        rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hch_hdr => ?_
        have ha38 : (selfPtr + 0x30#64) + 8#64 = selfPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
        have ha40 : (selfPtr + 0x30#64) + 0x10#64 = selfPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
        have ha48 : (selfPtr + 0x30#64) + 0x18#64 = selfPtr + 0x48#64 := by rw [BitVec.add_assoc]; rfl
        have ha60 : (selfPtr + 0x30#64) + 0x30#64 = selfPtr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
        have ha68 : (selfPtr + 0x30#64) + 0x38#64 = selfPtr + 0x68#64 := by rw [BitVec.add_assoc]; rfl
        have ha70 : (selfPtr + 0x30#64) + 0x40#64 = selfPtr + 0x70#64 := by rw [BitVec.add_assoc]; rfl
        have ha7c : (selfPtr + 0x30#64) + 0x4c#64 = selfPtr + 0x7c#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha38, ha40, ha48, ha60, ha68, ha70, ha7c]
        have _ := add_off_al8 0x38#64 (by change selfPtr.toNat + 56 < _; omega) hself_al
        have _ := add_off_al8 0x40#64 (by change selfPtr.toNat + 64 < _; omega) hself_al
        have _ := add_off_al8 0x60#64 (by change selfPtr.toNat + 96 < _; omega) hself_al
        have _ := add_off_al4 0x7c#64 (by change selfPtr.toNat + 124 < _; omega) hself_al
        let linksOwn := if chCap = 0 then emp else ChainEpochPBSliceOwn block chBuf dq ch.links ∗
          (if dq = .full then ptsToUninit (chBuf + BitVec.ofNat 64 (ch.links.length * 112))
            ((chCap - ch.links.length) * 112) ∗ block chBuf (chCap * 112) else emp)
        let chTail := SpqrByteVecOwn block (selfPtr + 0x48#64) dq ch.nextRoot ∗
          ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗ OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params
        suffices h52c : ∀ (bs1 : List (BitVec 8)) (r1 : MachineRegs),
            bs1 = hdrBs ++ encodeInt32Field 1#32 ch.direction → SavedRegs144 rb r1 →
            r1.x20 = selfPtr → r1.x21 = selfPtr + 0x80#64 → r1.x27 = outVecPtr → r1.x28 = innerWord0 →
            Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x52c#64)
              (ctx ∗ regsOwn r1 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
                SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs1 ∗
                ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 chCap) ∗ ptsToU64 (selfPtr + 0x38#64) dq chBuf ∗
                ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
                linksOwn ∗ chTail ∗ ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
                ptsToU32 (selfPtr + 0x7c#64) dq ch.direction ∗ Frame) post by
          refine reaches_unfocus_chain
            (X' := ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 chCap) ∗ ptsToU64 (selfPtr + 0x38#64) dq chBuf ∗
              ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
              linksOwn ∗ chTail ∗ ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
              ptsToU32 (selfPtr + 0x7c#64) dq ch.direction)
            (by dsimp only [linksOwn, chTail]; sep_perm) ?_
          rw [Carbon.sepConj_assoc, Carbon.sepConj_assoc, Carbon.sepConj_assoc,
              Carbon.sepConj_assoc, Carbon.sepConj_assoc, Carbon.sepConj_assoc]
          sym_steps; sym_branch hdir
          · rw [sext32_trunc32] at hdir
            exact reaches_perm_tail (h52c _ _ (by rw [beq_iff_eq.mp hdir, encodeInt32Field_zero, List.append_nil])
              (savedRegs144_of_sp hs2) rfl rfl rfl rfl) (by dsimp only [hdrBs, chTail]; sep_perm)
          · rw [sext32_trunc32] at hdir
            rcases i32Field_split encodeKey_1_varint (beq_eq_false_iff_ne.mp hdir) (curBs := hdrBs)
              (rem := (encodeUint64Field 2#32 ch.currentEpoch).length +
                (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links).length +
                (encodeBytesField 4#32 ch.nextRoot).length + (encodeUint64Field 5#32 ch.sendEpoch).length +
                (encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params).length + rem)
              (cap := cap) (by
                dsimp only [hdrBs, ChainPB.encodedLen]; rw [hmsg_eq] at hfit
                simp only [List.length_append, List.length_singleton] at hfit ⊢; omega) with ⟨henc_d, hfit_d⟩
            sep_rw [spqrByteVecCapOwn_open_byte hdrBs hvf (by omega)]
            rw [ha20, ha28]; sym_steps; sym_branch hcap_eq2
            · exfalso; exact bv64_cap_ne_len (by omega) hvf.2.1 hcap_eq2
            · sym_steps; rw [← ha20, ← ha28]
              sep_rw [spqrByteVecCapOwn_close_byte hdrBs 0x08#8 hvf (by omega)]
              have _ : (hdrBs ++ [0x08#8]).length + (encodeVarint (ch.direction.signExtend 64)).length ≤ cap := by
                rw [List.length_append, List.length_singleton]; omega
              sym_call (env.enc_varint_ok (ch.direction.signExtend 64) (rb.sp - 144#64 + 0x18#64) bufPtr cap (hdrBs ++ [0x08#8]))
              exact reaches_perm_tail
                (h52c _ _ (by rw [henc_d, ← List.append_assoc]) (savedRegs144_norm hs2 hcs) rfl rfl rfl rfl)
                (by dsimp only [chTail]; sep_perm)
        intro bs1 r1 hbs1 hs1r h20_1 h21_1 h27_1 h28_1
        suffices h560 : ∀ (bs2 : List (BitVec 8)) (r2 : MachineRegs),
            bs2 = bs1 ++ encodeUint64Field 2#32 ch.currentEpoch → SavedRegs144 rb r2 →
            r2.x20 = selfPtr → r2.x21 = selfPtr + 0x80#64 → r2.x27 = outVecPtr → r2.x28 = innerWord0 →
            Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x560#64)
              (ctx ∗ regsOwn r2 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
                SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs2 ∗
                ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 chCap) ∗ ptsToU64 (selfPtr + 0x38#64) dq chBuf ∗
                ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
                linksOwn ∗ chTail ∗ ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
                ptsToU32 (selfPtr + 0x7c#64) dq ch.direction ∗ Frame) post by
          let r1' : MachineRegs :=
            { r1 with sp := rb.sp - 144#64, x20 := selfPtr, x21 := selfPtr + 0x80#64, x27 := outVecPtr, x28 := innerWord0 }
          have hr1 : r1 = r1' := by
            have hsp := hs1r.1; cases r1; dsimp [r1'] at hsp h20_1 h21_1 h27_1 h28_1 ⊢; subst hsp h20_1 h21_1 h27_1 h28_1; rfl
          conv => arg 3; arg 2; arg 1; rw [hr1]
          dsimp only [r1']; sym_steps; sym_branch hce
          · exact reaches_perm_tail (h560 _ _ (by rw [beq_iff_eq.mp hce, encodeUint64Field_zero, List.append_nil])
              (savedRegs144_of_sp hs1r) rfl rfl rfl rfl) (by sep_perm)
          · rcases u64Field_split encodeKey_2_varint (beq_eq_false_iff_ne.mp hce) (curBs := bs1)
              (rem := (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links).length +
                (encodeBytesField 4#32 ch.nextRoot).length + (encodeUint64Field 5#32 ch.sendEpoch).length +
                (encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params).length + rem)
              (cap := cap) (by
                rw [hbs1]; dsimp only [hdrBs, ChainPB.encodedLen]; rw [hmsg_eq] at hfit
                simp only [List.length_append, List.length_singleton] at hfit ⊢; omega) with ⟨henc_ce, hfit_ce⟩
            sep_rw [spqrByteVecCapOwn_open_byte bs1 hvf (by omega)]
            rw [ha20, ha28]; sym_steps; sym_branch hcap_eq3
            · exfalso; exact bv64_cap_ne_len (by omega) hvf.2.1 hcap_eq3
            · sym_steps; rw [← ha20, ← ha28]
              sep_rw [spqrByteVecCapOwn_close_byte bs1 0x10#8 hvf (by omega)]
              have _ : (bs1 ++ [0x10#8]).length + (encodeVarint ch.currentEpoch).length ≤ cap := by
                rw [List.length_append, List.length_singleton]; omega
              sym_call (env.enc_varint_ok ch.currentEpoch (rb.sp - 144#64 + 0x18#64) bufPtr cap (bs1 ++ [0x10#8]))
              exact reaches_perm_tail
                (h560 _ _ (by rw [henc_ce, ← List.append_assoc]) (savedRegs144_norm hs1r hcs) rfl rfl rfl rfl) (by sep_perm)
        intro bs2 r2 hbs2 hs2r h20_2 h21_2 h27_2 h28_2
        suffices h610 : ∀ (bs3 : List (BitVec 8)) (r3 : MachineRegs),
            bs3 = bs2 ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links →
            SavedRegs144 rb r3 → r3.x20 = selfPtr → r3.x21 = selfPtr + 0x80#64 → r3.x27 = outVecPtr → r3.x28 = innerWord0 →
            Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x610#64)
              (ctx ∗ regsOwn r3 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
                SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap bs3 ∗
                chTail ∗ (ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 chCap) ∗
                  ptsToU64 (selfPtr + 0x38#64) dq chBuf ∗ ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
                  linksOwn ∗ ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
                  ptsToU32 (selfPtr + 0x7c#64) dq ch.direction) ∗ Frame) post by
          let r2' : MachineRegs :=
            { r2 with sp := rb.sp - 144#64, x20 := selfPtr, x21 := selfPtr + 0x80#64, x27 := outVecPtr, x28 := innerWord0 }
          have hr2 : r2 = r2' := by
            have hsp := hs2r.1; cases r2; dsimp [r2'] at hsp h20_2 h21_2 h27_2 h28_2 ⊢; subst hsp h20_2 h21_2 h27_2 h28_2; rfl
          conv => arg 3; arg 2; arg 1; rw [hr2]
          dsimp only [r2']
          cases hlinks : ch.links with
          | nil =>
            sym_steps; rw [hlinks] at h610
            exact reaches_perm_tail (h610 bs2 _ (by dsimp [encodeRepeatedMessage]; rw [List.append_nil])
              (savedRegs144_of_sp hs2r) rfl rfl rfl rfl) (by dsimp only [linksOwn]; rw [hlinks]; sep_perm)
          | cons e0 es0 =>
            have hcap_ne0 : chCap ≠ 0 := by have := hch_hdr.2.1; rw [hlinks] at this; dsimp at this; omega
            have hmul_lt : (e0 :: es0).length * 112 < 2 ^ 63 := by
              have h1 := hch_hdr.2.1; have h2 := hch_hdr.2.2.1; rw [hlinks] at h1
              have : (e0 :: es0).length * 112 ≤ chCap * 112 := Nat.mul_le_mul_right 112 h1; omega
            sym_steps; sym_branch hcbz_l
            · exfalso
              have hlen_lt : (e0 :: es0).length < 2 ^ 64 := by simp only [List.length_cons] at hmul_lt ⊢; omega
              exact ofNat_pos_eq_zero_false (by simp) hlen_lt hcbz_l
            · sym_steps; dsimp only [linksOwn]; simp only [hcap_ne0, ↓reduceIte]; rw [hlinks]
              have hbuf_al8 : chBuf.toNat % 8 = 0 := hch_hdr.2.2.2.2.1
              have hbuf_bnd : chBuf.toNat + (e0 :: es0).length * 112 ≤ 2 ^ 64 := by
                have h1 := hch_hdr.2.1; have h2 := hch_hdr.2.2.2.2.2; rw [hlinks] at h1
                have := Nat.mul_le_mul_right 112 h1; omega
              refine reaches_perm_tail
                (chain_links_loop_588 (block := block) env selfPtr outVecPtr bufPtr innerWord0 dq cap extraStack
                  ((encodeBytesField 4#32 ch.nextRoot).length + (encodeUint64Field 5#32 ch.sendEpoch).length +
                    (encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params).length + rem)
                  hsp0_al hsp0_bnd hvf hextra hcap62 e0 es0 chBuf bs2 _ _ hbuf_al8 hbuf_bnd hmul_lt
                  (by rw [hbs2, hbs1, ← hlinks]; dsimp only [hdrBs, ChainPB.encodedLen]; rw [hmsg_eq] at hfit
                      simp only [List.length_append, List.length_singleton] at hfit ⊢; omega)
                  (savedRegs144_of_sp hs2r) (shl7_sub_shl4_eq_mul112 hmul_lt) rfl rfl rfl rfl rfl rfl
                  fun rOut hsO h20O h21O h27O h28O => ?_) (by sep_frame; exact Entails.rfl)
              rw [hlinks] at h610
              exact reaches_perm_tail (h610 _ rOut rfl hsO h20O h21O h27O h28O)
                (by dsimp only [linksOwn]; simp only [hcap_ne0, ↓reduceIte]; rw [hlinks]; sep_perm)
        intro bs3 r3 hbs3 hs3r h20_3 h21_3 h27_3 h28_3
        dsimp only [chTail]
        refine chain_tail_610_to_6cc env selfPtr outVecPtr bufPtr innerWord0 dq ch cap extraStack rem bs3 rb r3 _ Frame
          hsp0_al hsp0_bnd hself_al hself_bnd (by omega) hvf
          (by rw [hbs3, hbs2, hbs1]; dsimp only [hdrBs, ChainPB.encodedLen]; rw [hmsg_eq] at hfit
              simp only [List.length_append, List.length_singleton] at hfit ⊢; omega)
          hs3r h20_3 h21_3 h27_3 h28_3 fun rEnd hsE h20E h21E h27E h28E => ?_
        have htot : bs3 ++ encodeBytesField 4#32 ch.nextRoot ++ encodeUint64Field 5#32 ch.sendEpoch ++
            encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params =
            curBs ++ encodeMessage ChainPB.encodeRaw 2#32 ch := by
          rw [hbs3, hbs2, hbs1, hmsg_eq]; dsimp [hdrBs, ChainPB.encodedLen]; simp [List.append_assoc]
        rw [htot]
        have hpack_ch :
            (ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 chCap) ∗
              ptsToU64 (selfPtr + 0x38#64) dq chBuf ∗
              ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
              (if chCap = 0 then emp else ChainEpochPBSliceOwn block chBuf dq ch.links ∗
                (if dq = .full then ptsToUninit (chBuf + BitVec.ofNat 64 (ch.links.length * 112))
                  ((chCap - ch.links.length) * 112) ∗ block chBuf (chCap * 112) else emp)) ∗
              SpqrByteVecOwn block (selfPtr + 0x48#64) dq ch.nextRoot ∗
              ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
              ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
              OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
              ptsToU32 (selfPtr + 0x7c#64) dq ch.direction) ⊢
            OptChainPBOwn block (selfPtr + 0x30#64) dq (some ch) := by
          dsimp only [OptChainPBOwn, ChainPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ chCap)
          refine Entails.trans ?_ (sepExists_intro _ chBuf)
          refine pure_sepConj_intro_left hch_hdr ?_
          rw [ha38, ha40, ha48, ha60, ha68, ha70, ha7c]
          exact Entails.rfl
        refine Reaches.mono_pre ?_ (hk rEnd hsE h20E h21E h27E h28E)
        dsimp only [linksOwn, encodeOptMessage]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 chCap) ∗
            ptsToU64 (selfPtr + 0x38#64) dq chBuf ∗
            ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
            (if chCap = 0 then emp else ChainEpochPBSliceOwn block chBuf dq ch.links ∗
              (if dq = .full then ptsToUninit (chBuf + BitVec.ofNat 64 (ch.links.length * 112))
                ((chCap - ch.links.length) * 112) ∗ block chBuf (chCap * 112) else emp)) ∗
            SpqrByteVecOwn block (selfPtr + 0x48#64) dq ch.nextRoot ∗
            ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
            ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
            OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
            ptsToU32 (selfPtr + 0x7c#64) dq ch.direction) ∗
          (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
            SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
              (curBs ++ encodeMessage ChainPB.encodeRaw 2#32 ch) ∗ Frame)) ?_
        exact Entails.trans (sepConj_mono_left _ hpack_ch) (by sep_perm)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateChain
