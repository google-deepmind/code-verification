/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm4a -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1

/-!
# `PreKeySignalMessage::new` Protobuf Field Encoding (`+0x25c..+0x4c4`, `Protocol.CodecsPksm4`)

Proves the `0-sorry` symbolic execution of the 8-field `proto::wire::PreKeySignalMessage` encoder
(`+0x25c..+0x4c4` of `P033` `PreKeySignalMessage::new`) into a pre-reserved `VecU8CapOwn` buffer
of exact capacity `1 + (pksmProtoMsg ...).encode.length` with zero heap reallocations, producing
`versionByte ver :: (pksmProtoMsg ...).encode` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unusedTactic false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm4

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs AbiCallOk Reaches
  CodeAtomLoaded StackBelow emp regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append emp_sepConj sepConj_mono_right sepExists sepExists_intro
  pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalMessage versionByte)
open CryptoGames.LibsignalSessionApi (KyberPayload ProtoPreKeySignalMessage)
open CryptoGames.LibsignalSessionApi.Prost (varint key uint32Field bytesField)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ClonedVecParts)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  reachesAt_reg bind_reaches_frame' Simd8Eq simd_ch
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (varintLen_bounds)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (
  pksmNewAtom spqrProto_encodeVarint_length
  prostBytesField_eq_spqr prostUint32Field_eq_spqr
  vecU8CapOwn_open_push1 vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_close_copy
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm4a (
  pksmProtoMsg OptKyberCloneParts mov_w_from_zext32
  add_ofNat64 not_cap_beq not_cap_sub_lt cmn1_false_of_lt63
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30

/-- Completed `24`-byte stack `Vec<u8>` header at `sp + 224#64` (`[x29, #-48 .. #-24]`) after
encoding all 8 fields (note `+0x4c0` updates `x23` in-register without writing `[x29, #-32]`). -/
@[expose] def PksmVecDoneHdr (vecPtr bufPtr : BitVec 64) (cap : Nat) : SepProp :=
  ∃ₛ wLen : BitVec 64,
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
    ptsToU64 (vecPtr + 16#64) .full wLen

@[expose] def optKyberX19 : Option KyberPayload → BitVec 64
  | none => vecNoneNicheWord
  | some kp => BitVec.ofNat 64 kp.ciphertext.length

@[expose] def optKyberTag : Option KyberPayload → BitVec 32
  | none => 0#32
  | some _ => 1#32

@[expose] def OptPreKeyRegs (wTag wVal : BitVec 64) : Option (BitVec 32) → Prop
  | none => wTag.truncate 32 = 0#32
  | some id => wTag.truncate 32 = 1#32 ∧ wVal.truncate 32 = id

private theorem prostKey_eq {tag wt : Nat} {b : BitVec 8}
    (hlt : 8 * tag + wt < 128) (hb : BitVec.ofNat 8 (8 * tag + wt) = b) :
    key tag wt = [b] := by
  unfold key; rw [varint]; simp [hlt, hb]

private theorem chain_reachesAt {onExit : ProcessOutcome → Prop} {pc0 pc1 : BitVec 64}
    {P A : SepProp} (F : SepProp) {B : MachineRegs → SepProp} {Φ : MachineRegs → Prop}
    {post : BitVec 64 → SepProp}
    (hsplit : P = (F ∗ A))
    (h1 : Carbon.ReachesAt onExit pc0 pc1 A (∃ₛ r1 : MachineRegs, ⌜Φ r1⌝ ∗ B r1))
    (h2 : ∀ r1 : MachineRegs, Φ r1 → Reaches onExit pc1 (B r1 ∗ F) post) :
    Reaches onExit pc0 P post := by
  refine bind_reaches_frame' pc1 F _ hsplit h1 ?_
  refine Reaches.conseq (Entails.of_eq (Carbon.sepExists_sepConj_left _ _)) (fun _ => Entails.rfl) ?_
  refine Reaches.exists_left fun r1 => ?_
  rw [Carbon.sepConj_assoc]
  exact Reaches.pure_left (h2 r1)

/-! ## 1. Encode Fields `1..2` (`+0x25c..+0x300`: `pre_key_id`, `base_key`) -/

set_option maxHeartbeats 300000 in
private theorem encode_pksm_fields_1_to_2_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (ver : BitVec 8) (opkId : Option (BitVec 32)) (baseKey : PublicKey)
    (w19 w20 w21 w25 w27 outBuf bkSerPtr : BitVec 64)
    (cap stackRem : Nat) (rb r0 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hsp16 : (rb.sp - 368#64).toNat % 16 = 0) (hrem : 48 ≤ stackRem) (hcap63 : cap < 2 ^ 63)
    (hopk : OptPreKeyRegs w20 w25 opkId)
    (hfit : 1 + (uint32Field 1 opkId).length + (bytesField 2 (some baseKey.serialize)).length ≤ cap)
    (hbkNw : bkSerPtr.toNat + 33 ≤ 2 ^ 64)
    (hr_sp : r0.sp = rb.sp - 368#64) (hr_fp : r0.x29 = (rb.sp - 368#64) + 272#64)
    (hr_19 : r0.x19 = w19) (hr_20 : r0.x20 = w20) (hr_21 : r0.x21 = w21)
    (hr_22 : r0.x22 = 33#64) (hr_24 : r0.x24 = 33#64) (hr_25 : r0.x25 = w25)
    (hr_27 : r0.x27 = w27) (hr_28 : r0.x28 = bkSerPtr) (hsimd0 : Simd8Eq r0 rb) :
    let sp := rb.sp - 368#64
    let acc2 := [versionByte ver] ++ uint32Field 1 opkId ++ bytesField 2 (some baseKey.serialize)
    Carbon.ReachesAt onExit (pl.atomAddr pksmNewAtom.id + 0x25c#64)
      (pl.atomAddr pksmNewAtom.id + 0x300#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 224#64) outBuf cap [versionByte ver] ∗
        ptsTo bkSerPtr .full baseKey.serialize)
      (∃ₛ r2 : MachineRegs,
        ⌜r2.sp = sp ∧ r2.x29 = sp + 272#64 ∧ r2.x19 = w19 ∧ r2.x20 = w20 ∧ r2.x21 = w21 ∧
          r2.x22 = 33#64 ∧ r2.x23 = BitVec.ofNat 64 acc2.length ∧ r2.x24 = 33#64 ∧
          r2.x25 = w25 ∧ r2.x26 = BitVec.ofNat 64 cap ∧ r2.x27 = w27 ∧ r2.x28 = bkSerPtr ∧
          Simd8Eq r2 rb⌝ ∗
        ctx ∗ regsOwn r2 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 224#64) outBuf cap acc2 ∗
        ptsTo bkSerPtr .full baseKey.serialize) := by
  dsimp only []; unfold Carbon.ReachesAt
  have hcode : ctx ⊢ CodeAtomLoaded pksmNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v290 := hpl.no_veneers pksmNewAtom.id 0x290
  have v2c8 := hpl.no_veneers pksmNewAtom.id 0x2c8
  have v2f4 := hpl.no_veneers pksmNewAtom.id 0x2f4
  set sp := rb.sp - 368#64
  set bkBs := baseKey.serialize
  have hbkLen : bkBs.length = 33 := by simp [bkBs, PublicKey.serialize]
  have hf2_eq := prostBytesField_eq_spqr (prostKey_eq (tag := 2) (b := 0x12#8) (by decide) rfl) (v := bkBs) (by rw [hbkLen]; decide)
  have hl_f2 : (bytesField 2 (some bkBs)).length = 1 + (encodeVarint 33#64).length + 33 := by rw [hf2_eq, hbkLen]; simp; omega
  have hv_33 : 1 ≤ (encodeVarint 33#64).length := by rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds 33#64).1
  set acc1 := [versionByte ver] ++ uint32Field 1 opkId
  let post1a : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = pl.atomAddr pksmNewAtom.id + 0x2a0#64⌝ ∗
    ∃ₛ r1 : MachineRegs,
      ⌜r1.sp = sp ∧ r1.x29 = sp + 272#64 ∧ r1.x1 = BitVec.ofNat 64 acc1.length ∧
        r1.x19 = w19 ∧ r1.x20 = w20 ∧ r1.x21 = w21 ∧ r1.x22 = 33#64 ∧ r1.x24 = 33#64 ∧
        r1.x25 = w25 ∧ r1.x27 = w27 ∧ r1.x28 = bkSerPtr ∧ Simd8Eq r1 rb⌝ ∗
      ctx ∗ regsOwn r1 ∗ StackBelow sp stackRem ∗ VecU8CapOwn (sp + 224#64) outBuf cap acc1
  have hstage1a : Reaches onExit (pl.atomAddr pksmNewAtom.id + 0x25c#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 224#64) outBuf cap [versionByte ver]) post1a := by
    dsimp only [post1a]
    have hr0_eq : r0 = { r0 with
        sp := sp, x29 := sp + 272#64, x19 := w19, x20 := w20, x21 := w21,
        x22 := 33#64, x24 := 33#64, x25 := w25, x27 := w27, x28 := bkSerPtr } := by
      cases r0; simp_all [sp]
    conv in (regsOwn r0) => rw [hr0_eq]
    cases opkId with
    | none =>
      have hw20 : w20.truncate 32 = 0#32 := hopk
      have hacc1_none : acc1 = [versionByte ver] := by simp [acc1, uint32Field]
      sym_block to 0x260; rw [hw20]; sym_branch
      sym_block to 0x2a0; rw [hacc1_none]
      apply reachesAt_reg
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd0⟩
      · dsimp only [sp]; sep_frame
    | some opkVal =>
      obtain ⟨hw20, hw25⟩ := hopk
      have hf1_eq := prostUint32Field_eq_spqr (prostKey_eq (tag := 1) (b := 0x08#8) (by decide) rfl) opkVal
      have hl_f1 : (uint32Field 1 (some opkVal)).length = 1 + (encodeVarint (opkVal.zeroExtend 64)).length := by rw [hf1_eq]; simp; omega
      have hv_opk : 1 ≤ (encodeVarint (opkVal.zeroExtend 64)).length := by rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds _).1
      sep_rw [vecU8CapOwn_open_push1 (sp + 224#64) outBuf cap [versionByte ver] (by simp; omega)]
      sym_open_inv as ⟨hvec24, _, houtNe, houtBnd⟩; simp only [List.length_singleton]
      sym_block to 0x260; rw [hw20]; sym_branch
      sym_block to 0x26c; sym_branch hcap1
      · exfalso; exact not_cap_beq (len := 1) hcap1 (by omega) (by omega)
      · sym_block to 0x290
        rw [hw25, mov_w_from_zext32, show (sp + 272#64) - 48#64 = sp + 224#64 by bv_omega,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
            show (1#64 : BitVec 64) + 1#64 = BitVec.ofNat 64 ([versionByte ver].length + 1) from rfl,
            show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) = 0x08#8 from rfl]
        sep_rw [vecU8CapOwn_close_push1 (sp + 224#64) outBuf cap [versionByte ver] 0x08#8 hvec24 (by simp; omega) hcap63 houtNe houtBnd]
        sym_call (prost.encode_varint_cap_ok (opkVal.zeroExtend 64) (sp + 224#64) outBuf cap ([versionByte ver] ++ [0x08#8]))
        have hsimd := simd_ch hcs hsimd0
        have hacc1_eq : ([versionByte ver] ++ [0x08#8]) ++ encodeVarint (opkVal.zeroExtend 64) = acc1 := by simp [acc1, hf1_eq]
        rw [hacc1_eq]
        sep_rw [vecU8CapOwn_open_copy (sp + 224#64) outBuf cap 0 acc1 (by simp [acc1]; omega)]
        sym_open_inv as ⟨_, _, _, _⟩
        sym_block to 0x2a0
        rw [Carbon.ptsToUninit_zero (outBuf + BitVec.ofNat 64 acc1.length),
            ← Carbon.ptsTo_nil (outBuf + BitVec.ofNat 64 acc1.length) .full]
        sep_rw [vecU8CapOwn_close_copy (sp + 224#64) outBuf cap acc1 [] hvec24 (by simp [acc1]; omega) (by omega) hcap63 houtNe houtBnd]
        simp only [List.append_nil]
        apply reachesAt_reg
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
        · dsimp only [sp]; sep_frame
  refine chain_reachesAt (ptsTo bkSerPtr .full bkBs) (by dsimp only [sp, bkBs]; sep_perm) hstage1a ?_
  intro r1 ⟨h1_sp, h1_fp, h1_1, h1_19, h1_20, h1_21, h1_22, h1_24, h1_25, h1_27, h1_28, hsimd1⟩
  have hr1_eq : r1 = { r1 with
      sp := sp, x29 := sp + 272#64, x1 := BitVec.ofNat 64 acc1.length,
      x19 := w19, x20 := w20, x21 := w21, x22 := 33#64, x24 := 33#64,
      x25 := w25, x27 := w27, x28 := bkSerPtr } := by
    cases r1; simp_all [sp]
  conv in (regsOwn r1) => rw [hr1_eq]
  have hlen1 : acc1.length = 1 + (uint32Field 1 opkId).length := by simp [acc1]; omega
  sep_rw [vecU8CapOwn_open_push1 (sp + 224#64) outBuf cap acc1 (by omega)]
  sym_open_inv as ⟨hvec24, _, houtNe, houtBnd⟩
  sym_block to 0x2a8; sym_branch hcap2
  · exfalso; exact not_cap_beq hcap2 (by omega) (by omega)
  · sym_block to 0x2c8
    rw [show (sp + 272#64) - 48#64 = sp + 224#64 by bv_omega,
        show BitVec.ofNat 64 acc1.length + 1#64 = BitVec.ofNat 64 (acc1.length + 1) from add_ofNat64 acc1.length 1,
        show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 18#64)) = 0x12#8 from rfl]
    sep_rw [vecU8CapOwn_close_push1 (sp + 224#64) outBuf cap acc1 0x12#8 hvec24 (by omega) hcap63 houtNe houtBnd]
    sym_call (prost.encode_varint_cap_ok 33#64 (sp + 224#64) outBuf cap (acc1 ++ [0x12#8]))
    have hsimd := simd_ch hcs hsimd1
    set acc2a := (acc1 ++ [0x12#8]) ++ encodeVarint 33#64
    have hlen2a : acc2a.length = acc1.length + 1 + (encodeVarint 33#64).length := by simp [acc2a]; omega
    sep_rw [vecU8CapOwn_open_copy (sp + 224#64) outBuf cap 33 acc2a (by omega)]
    sym_open_inv as ⟨_, _, _, _⟩
    sym_block to 0x2dc; sym_branch hhi2
    · exfalso; exact not_cap_sub_lt (n := 33) hhi2 (by omega) (by omega)
    · sym_block to 0x2e0; sym_branch
      · sym_block to 0x2f4
        rw [show (33#64 : BitVec 64) = BitVec.ofNat 64 bkBs.length by rw [hbkLen]]
        sym_call (hmemcpy .full bkBs); have hsimd := simd_ch hcs hsimd
        sym_block to 0x300
        rw [← hbkLen, add_ofNat64]
        sep_rw [vecU8CapOwn_close_copy (sp + 224#64) outBuf cap acc2a bkBs hvec24 (by omega) (by omega) hcap63 houtNe houtBnd]
        have hacc2_eq : acc2a ++ bkBs = acc1 ++ bytesField 2 (some bkBs) := by simp [acc2a, hf2_eq, hbkLen, List.append_assoc]
        have h2a_bk : acc2a.length + bkBs.length = (acc1 ++ bytesField 2 (some bkBs)).length := by rw [← List.length_append, hacc2_eq]
        rw [hacc2_eq, h2a_bk, hbkLen, show BitVec.ofNat 64 33 = 33#64 from rfl]
        apply reachesAt_reg
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
        · dsimp only [acc1, bkBs, sp]; sep_frame

/-! ## 2. Encode Fields `3..4` (`+0x300..+0x3b8`: `identity_key`, `message`) -/

set_option maxHeartbeats 300000 in
private theorem encode_pksm_fields_3_to_4_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (acc2 : List (BitVec 8)) (ik : IdentityKey) (sm : SignalMessage)
    (w19 w20 w21 w24 w25 w28 outBuf ikSerPtr smClonePtr : BitVec 64)
    (cap stackRem : Nat) (rb r2 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hsp16 : (rb.sp - 368#64).toNat % 16 = 0) (hrem : 48 ≤ stackRem) (hcap63 : cap < 2 ^ 63)
    (hfit : acc2.length + (bytesField 3 (some ik.serialize)).length +
      (bytesField 4 (some sm.serialized)).length ≤ cap)
    (hikNw : ikSerPtr.toNat + 33 ≤ 2 ^ 64)
    (hr_sp : r2.sp = rb.sp - 368#64) (hr_fp : r2.x29 = (rb.sp - 368#64) + 272#64)
    (hr_19 : r2.x19 = w19) (hr_20 : r2.x20 = w20) (hr_21 : r2.x21 = w21)
    (hr_22 : r2.x22 = 33#64) (hr_23 : r2.x23 = BitVec.ofNat 64 acc2.length)
    (hr_24 : r2.x24 = w24) (hr_25 : r2.x25 = w25) (hr_26 : r2.x26 = BitVec.ofNat 64 cap)
    (hr_27 : r2.x27 = BitVec.ofNat 64 sm.serialized.length) (hr_28 : r2.x28 = w28)
    (hsimd2 : Simd8Eq r2 rb) :
    let sp := rb.sp - 368#64
    let acc4 := acc2 ++ bytesField 3 (some ik.serialize) ++ bytesField 4 (some sm.serialized)
    Carbon.ReachesAt onExit (pl.atomAddr pksmNewAtom.id + 0x300#64)
      (pl.atomAddr pksmNewAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 224#64) outBuf cap acc2 ∗
        ptsTo ikSerPtr .full ik.serialize ∗
        ClonedVecParts m.Block smClonePtr sm.serialized ∗
        ptsToU64 sp .full smClonePtr ∗ ptsToU64 (sp + 16#64) .full ikSerPtr)
      (∃ₛ r4 : MachineRegs,
        ⌜r4.sp = sp ∧ r4.x29 = sp + 272#64 ∧ r4.x19 = w19 ∧ r4.x20 = w20 ∧ r4.x21 = w21 ∧
          r4.x22 = 33#64 ∧ r4.x23 = BitVec.ofNat 64 acc4.length ∧ r4.x24 = w24 ∧
          r4.x25 = w25 ∧ r4.x26 = BitVec.ofNat 64 cap ∧
          r4.x27 = BitVec.ofNat 64 sm.serialized.length ∧ r4.x28 = w28 ∧ Simd8Eq r4 rb⌝ ∗
        ctx ∗ regsOwn r4 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 224#64) outBuf cap acc4 ∗
        ptsTo ikSerPtr .full ik.serialize ∗
        ClonedVecParts m.Block smClonePtr sm.serialized ∗
        ptsToU64 sp .full smClonePtr ∗ ptsToU64 (sp + 16#64) .full ikSerPtr) := by
  dsimp only []; unfold Carbon.ReachesAt
  have hcode : ctx ⊢ CodeAtomLoaded pksmNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v324 := hpl.no_veneers pksmNewAtom.id 0x324; have v350 := hpl.no_veneers pksmNewAtom.id 0x350
  have v380 := hpl.no_veneers pksmNewAtom.id 0x380; have v3ac := hpl.no_veneers pksmNewAtom.id 0x3ac
  set sp := rb.sp - 368#64
  set ikBs := ik.serialize; set smBs := sm.serialized
  have hikLen : ikBs.length = 33 := by simp [ikBs, IdentityKey.serialize, PublicKey.serialize]
  dsimp only [ClonedVecParts]; sym_open_inv as ⟨hsm63, hsmNe, hsmBnd⟩
  have hf3_eq := prostBytesField_eq_spqr (prostKey_eq (tag := 3) (b := 0x1a#8) (by decide) rfl) (v := ikBs) (by rw [hikLen]; decide)
  have hf4_eq := prostBytesField_eq_spqr (prostKey_eq (tag := 4) (b := 0x22#8) (by decide) rfl) (v := smBs) (by omega)
  have hl_f3 : (bytesField 3 (some ikBs)).length = 1 + (encodeVarint 33#64).length + 33 := by rw [hf3_eq, hikLen]; simp; omega
  have hl_f4 : (bytesField 4 (some smBs)).length = 1 + (encodeVarint (BitVec.ofNat 64 smBs.length)).length + smBs.length := by rw [hf4_eq]; simp; omega
  have hv_33 : 1 ≤ (encodeVarint 33#64).length := by rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds 33#64).1
  have hv_sm : 1 ≤ (encodeVarint (BitVec.ofNat 64 smBs.length)).length := by rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds _).1
  have hr2_eq : r2 = { r2 with
      sp := sp, x29 := sp + 272#64, x19 := w19, x20 := w20, x21 := w21,
      x22 := 33#64, x23 := BitVec.ofNat 64 acc2.length, x24 := w24,
      x25 := w25, x26 := BitVec.ofNat 64 cap, x27 := BitVec.ofNat 64 smBs.length, x28 := w28 } := by
    cases r2; simp_all [sp, smBs]
  conv in (regsOwn r2) => rw [hr2_eq]
  sep_rw [vecU8CapOwn_open_push1 (sp + 224#64) outBuf cap acc2 (by omega)]
  sym_open_inv as ⟨hvec24, _, houtNe, houtBnd⟩
  sym_block to 0x304; sym_branch hcap3
  · exfalso; exact not_cap_beq hcap3 (by omega) (by omega)
  · sym_block to 0x324
    rw [show (sp + 272#64) - 48#64 = sp + 224#64 by bv_omega,
        show BitVec.ofNat 64 acc2.length + 1#64 = BitVec.ofNat 64 (acc2.length + 1) from add_ofNat64 acc2.length 1,
        show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 26#64)) = 0x1a#8 from rfl]
    sep_rw [vecU8CapOwn_close_push1 (sp + 224#64) outBuf cap acc2 0x1a#8 hvec24 (by omega) hcap63 houtNe houtBnd]
    sym_call (prost.encode_varint_cap_ok 33#64 (sp + 224#64) outBuf cap (acc2 ++ [0x1a#8]))
    have hsimd := simd_ch hcs hsimd2
    set acc3a := (acc2 ++ [0x1a#8]) ++ encodeVarint 33#64
    have hlen3a : acc3a.length = acc2.length + 1 + (encodeVarint 33#64).length := by simp [acc3a]; omega
    sep_rw [vecU8CapOwn_open_copy (sp + 224#64) outBuf cap 33 acc3a (by omega)]
    sym_open_inv as ⟨_, _, _, _⟩
    sym_block to 0x338; sym_branch hhi3
    · exfalso; exact not_cap_sub_lt (n := 33) hhi3 (by omega) (by omega)
    · sym_block to 0x33c; sym_branch
      · sym_block to 0x350
        rw [show (33#64 : BitVec 64) = BitVec.ofNat 64 ikBs.length by rw [hikLen]]
        sym_call (hmemcpy .full ikBs); have hsimd := simd_ch hcs hsimd
        sym_block to 0x35c
        rw [← hikLen, add_ofNat64]
        sep_rw [vecU8CapOwn_close_copy (sp + 224#64) outBuf cap acc3a ikBs hvec24 (by omega) (by omega) hcap63 houtNe houtBnd]
        have hacc3_eq : acc3a ++ ikBs = acc2 ++ bytesField 3 (some ikBs) := by simp [acc3a, hf3_eq, hikLen, List.append_assoc]
        rw [hacc3_eq]
        set acc3 := acc2 ++ bytesField 3 (some ikBs)
        have hlen3 : acc3.length = acc2.length + (bytesField 3 (some ikBs)).length := by simp [acc3]
        have h3a_ik : acc3a.length + ikBs.length = acc3.length := by rw [← List.length_append, hacc3_eq]
        rw [h3a_ik, hikLen, show BitVec.ofNat 64 33 = 33#64 from rfl]
        -- Tag 4: `message` (`0x22`, `smBs.length` B, `+0x35c .. +0x3b8`)
        sep_rw [vecU8CapOwn_open_push1 (sp + 224#64) outBuf cap acc3 (by omega)]
        sym_open_inv as ⟨_, _, _, _⟩
        sym_block to 0x360; sym_branch hcap4
        · exfalso; exact not_cap_beq hcap4 (by omega) (by omega)
        · sym_block to 0x380
          rw [show (sp + 272#64) - 48#64 = sp + 224#64 by bv_omega,
              show BitVec.ofNat 64 acc3.length + 1#64 = BitVec.ofNat 64 (acc3.length + 1) from add_ofNat64 acc3.length 1,
              show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 34#64)) = 0x22#8 from rfl]
          sep_rw [vecU8CapOwn_close_push1 (sp + 224#64) outBuf cap acc3 0x22#8 hvec24 (by omega) hcap63 houtNe houtBnd]
          sym_call (prost.encode_varint_cap_ok (BitVec.ofNat 64 smBs.length) (sp + 224#64) outBuf cap (acc3 ++ [0x22#8]))
          have hsimd := simd_ch hcs hsimd
          set acc4a := (acc3 ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 smBs.length)
          have hlen4a : acc4a.length = acc3.length + 1 + (encodeVarint (BitVec.ofNat 64 smBs.length)).length := by simp [acc4a]; omega
          sep_rw [vecU8CapOwn_open_copy (sp + 224#64) outBuf cap smBs.length acc4a (by omega)]
          sym_open_inv as ⟨_, _, _, _⟩
          sym_block to 0x394; sym_branch hhi4
          · exfalso; exact not_cap_sub_lt hhi4 (by omega) (by omega)
          · sym_block to 0x398
            by_cases hsm0 : smBs.length = 0
            · have hsmNil : smBs = [] := List.eq_nil_of_length_eq_zero hsm0
              simp only [hsm0, ↓reduceIte]; sym_branch
              have hacc4_nil : acc4a = acc3 ++ bytesField 4 (some smBs) := by rw [hf4_eq]; simp [acc4a, hsmNil]
              rw [Carbon.ptsToUninit_zero (outBuf + BitVec.ofNat 64 acc4a.length),
                  ← Carbon.ptsTo_nil (outBuf + BitVec.ofNat 64 acc4a.length) .full]
              sep_rw [vecU8CapOwn_close_copy (sp + 224#64) outBuf cap acc4a [] hvec24 (by simp; omega) (by omega) hcap63 houtNe houtBnd]
              simp only [List.append_nil, Carbon.ptsTo_nil]; rw [hacc4_nil]
              apply reachesAt_reg
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
              · dsimp only [acc3, ikBs, smBs, sp, ptsToU64]
                rw [pure_eq_emp (P := 0 < 2 ^ 63 ∧ smClonePtr ≠ 0#64 ∧ smClonePtr.toNat + 0 ≤ 2 ^ 64) ⟨by decide, hsmNe, by omega⟩, emp_sepConj]
                sep_frame
            · simp only [hsm0, ↓reduceIte]
              have hsmBvNe : BitVec.ofNat 64 smBs.length ≠ 0#64 := by
                intro heq; have ht := congrArg BitVec.toNat heq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
                exact hsm0 ht
              sym_branch hcbzSm
              · exfalso; simp only [beq_iff_eq] at hcbzSm; exact hsmBvNe hcbzSm
              · sym_block to 0x3ac
                sym_call (hmemcpy .full smBs); have hsimd := simd_ch hcs hsimd
                sym_block to 0x3b8; rw [add_ofNat64]
                sep_rw [vecU8CapOwn_close_copy (sp + 224#64) outBuf cap acc4a smBs hvec24 (by omega) (by omega) hcap63 houtNe houtBnd]
                have hacc4_eq : acc4a ++ smBs = acc3 ++ bytesField 4 (some smBs) := by simp [acc4a, hf4_eq, List.append_assoc]
                have h4a_sm : acc4a.length + smBs.length = (acc3 ++ bytesField 4 (some smBs)).length := by rw [← List.length_append, hacc4_eq]
                rw [hacc4_eq, h4a_sm]
                apply reachesAt_reg
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
                · dsimp only [acc3, ikBs, smBs, sp, ptsToU64]
                  rw [pure_eq_emp (P := sm.serialized.length < 2 ^ 63 ∧ smClonePtr ≠ 0#64 ∧ smClonePtr.toNat + sm.serialized.length ≤ 2 ^ 64) ⟨hsm63, hsmNe, hsmBnd⟩, emp_sepConj]
                  sep_frame

/-! ## 3. Encode Fields `5..6` (`+0x3b8..+0x414`: `registration_id`, `signed_pre_key_id`) -/

set_option maxHeartbeats 300000 in
private theorem encode_pksm_fields_5_to_6_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (acc4 : List (BitVec 8)) (regId spkId : BitVec 32)
    (w19 w20 w21 w22 w24 w25 w27 w28 outBuf : BitVec 64)
    (cap stackRem : Nat) (rb r4 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsp16 : (rb.sp - 368#64).toNat % 16 = 0) (hrem : 48 ≤ stackRem) (hcap63 : cap < 2 ^ 63)
    (hw21 : w21.truncate 32 = spkId)
    (hfit : acc4.length + (uint32Field 5 (some regId)).length +
      (uint32Field 6 (some spkId)).length ≤ cap)
    (hr_sp : r4.sp = rb.sp - 368#64) (hr_fp : r4.x29 = (rb.sp - 368#64) + 272#64)
    (hr_19 : r4.x19 = w19) (hr_20 : r4.x20 = w20) (hr_21 : r4.x21 = w21)
    (hr_22 : r4.x22 = w22) (hr_23 : r4.x23 = BitVec.ofNat 64 acc4.length)
    (hr_24 : r4.x24 = w24) (hr_25 : r4.x25 = w25) (hr_26 : r4.x26 = BitVec.ofNat 64 cap)
    (hr_27 : r4.x27 = w27) (hr_28 : r4.x28 = w28) (hsimd4 : Simd8Eq r4 rb) :
    let sp := rb.sp - 368#64
    let acc6 := acc4 ++ uint32Field 5 (some regId) ++ uint32Field 6 (some spkId)
    Carbon.ReachesAt onExit (pl.atomAddr pksmNewAtom.id + 0x3b8#64)
      (pl.atomAddr pksmNewAtom.id + 0x414#64)
      (ctx ∗ regsOwn r4 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 224#64) outBuf cap acc4 ∗ ptsToU32 (sp + 24#64) .full regId)
      (∃ₛ r6 : MachineRegs,
        ⌜r6.sp = sp ∧ r6.x29 = sp + 272#64 ∧ r6.x19 = w19 ∧ r6.x20 = w20 ∧ r6.x21 = w21 ∧
          r6.x22 = w22 ∧ r6.x24 = w24 ∧ r6.x25 = w25 ∧ r6.x26 = BitVec.ofNat 64 cap ∧
          r6.x27 = w27 ∧ r6.x28 = w28 ∧ Simd8Eq r6 rb⌝ ∗
        ctx ∗ regsOwn r6 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 224#64) outBuf cap acc6 ∗ ptsToU32 (sp + 24#64) .full regId) := by
  dsimp only []; unfold Carbon.ReachesAt
  have hcode : ctx ⊢ CodeAtomLoaded pksmNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v3e0 := hpl.no_veneers pksmNewAtom.id 0x3e0
  have v410 := hpl.no_veneers pksmNewAtom.id 0x410
  set sp := rb.sp - 368#64
  have hf5_eq := prostUint32Field_eq_spqr (prostKey_eq (tag := 5) (b := 0x28#8) (by decide) rfl) regId
  have hf6_eq := prostUint32Field_eq_spqr (prostKey_eq (tag := 6) (b := 0x30#8) (by decide) rfl) spkId
  have hl_f5 : (uint32Field 5 (some regId)).length = 1 + (encodeVarint (regId.zeroExtend 64)).length := by rw [hf5_eq]; simp; omega
  have hl_f6 : (uint32Field 6 (some spkId)).length = 1 + (encodeVarint (spkId.zeroExtend 64)).length := by rw [hf6_eq]; simp; omega
  have hv_reg : 1 ≤ (encodeVarint (regId.zeroExtend 64)).length := by rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds _).1
  have hv_spk : 1 ≤ (encodeVarint (spkId.zeroExtend 64)).length := by rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds _).1
  have hr4_eq : r4 = { r4 with
      sp := sp, x29 := sp + 272#64, x19 := w19, x20 := w20, x21 := w21,
      x22 := w22, x23 := BitVec.ofNat 64 acc4.length, x24 := w24,
      x25 := w25, x26 := BitVec.ofNat 64 cap, x27 := w27, x28 := w28 } := by
    cases r4; simp_all [sp]
  conv in (regsOwn r4) => rw [hr4_eq]
  sep_rw [vecU8CapOwn_open_push1 (sp + 224#64) outBuf cap acc4 (by omega)]
  sym_open_inv as ⟨hvec24, _, houtNe, houtBnd⟩
  sym_block to 0x3bc; sym_branch hcap5
  · exfalso; exact not_cap_beq hcap5 (by omega) (by omega)
  · sym_block to 0x3e0
    simp only [mov_w_from_zext32]
    rw [show (sp + 272#64) - 48#64 = sp + 224#64 by bv_omega,
        show BitVec.ofNat 64 acc4.length + 1#64 = BitVec.ofNat 64 (acc4.length + 1) from add_ofNat64 acc4.length 1,
        show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 40#64)) = 0x28#8 from rfl]
    sep_rw [vecU8CapOwn_close_push1 (sp + 224#64) outBuf cap acc4 0x28#8 hvec24 (by omega) hcap63 houtNe houtBnd]
    sym_call (prost.encode_varint_cap_ok (regId.zeroExtend 64) (sp + 224#64) outBuf cap (acc4 ++ [0x28#8]))
    have hsimd := simd_ch hcs hsimd4
    have hacc5_eq : (acc4 ++ [0x28#8]) ++ encodeVarint (regId.zeroExtend 64) = acc4 ++ uint32Field 5 (some regId) := by
      simp [hf5_eq, List.append_assoc]
    rw [hacc5_eq]
    set acc5 := acc4 ++ uint32Field 5 (some regId)
    have hlen5 : acc5.length = acc4.length + (uint32Field 5 (some regId)).length := by simp [acc5]
    sep_rw [vecU8CapOwn_open_push1 (sp + 224#64) outBuf cap acc5 (by omega)]
    sym_open_inv as ⟨_, _, _, _⟩
    sym_block to 0x3f0; sym_branch hcap6
    · exfalso; exact not_cap_beq hcap6 (by omega) (by omega)
    · sym_block to 0x410
      rw [hw21, mov_w_from_zext32, show (sp + 272#64) - 48#64 = sp + 224#64 by bv_omega,
          show BitVec.ofNat 64 acc5.length + 1#64 = BitVec.ofNat 64 (acc5.length + 1) from add_ofNat64 acc5.length 1,
          show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 48#64)) = 0x30#8 from rfl]
      sep_rw [vecU8CapOwn_close_push1 (sp + 224#64) outBuf cap acc5 0x30#8 hvec24 (by omega) hcap63 houtNe houtBnd]
      sym_call (prost.encode_varint_cap_ok (spkId.zeroExtend 64) (sp + 224#64) outBuf cap (acc5 ++ [0x30#8]))
      have hsimd := simd_ch hcs hsimd
      have hacc6_eq : (acc5 ++ [0x30#8]) ++ encodeVarint (spkId.zeroExtend 64) = acc5 ++ uint32Field 6 (some spkId) := by
        simp [hf6_eq, List.append_assoc]
      rw [hacc6_eq]
      apply reachesAt_reg
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩
      · dsimp only [acc5, sp, ptsToU32]; sep_frame

/-! ## 4. Encode Fields `7..8` (`+0x414..+0x4c4`: `kyber_pre_key_id`, `kyber_ciphertext`) & Full Bridge -/

set_option maxHeartbeats 300000 in
private theorem encode_pksm_fields_7_to_8_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (prost : ProtocolProstPrimitives onExit pl ctx m)
    (acc6 : List (BitVec 8)) (kyberOpt : Option KyberPayload) (kpIdWord : BitVec 32)
    (w20 w21 w22 w24 w25 w27 w28 outBuf baseKeyPtr kpClonePtr : BitVec 64)
    (cap stackRem : Nat) (rb r6 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hsp16 : (rb.sp - 368#64).toNat % 16 = 0)
    (hrem : 48 ≤ stackRem) (hcap63 : cap < 2 ^ 63)
    (hcap_eq : acc6.length + (uint32Field 7 (kyberOpt.map (·.preKeyId))).length +
      (bytesField 8 (kyberOpt.map (·.ciphertext))).length = cap)
    (hr_sp : r6.sp = rb.sp - 368#64) (hr_fp : r6.x29 = (rb.sp - 368#64) + 272#64)
    (hr_19 : r6.x19 = optKyberX19 kyberOpt)
    (hr_20 : r6.x20 = w20) (hr_21 : r6.x21 = w21) (hr_22 : r6.x22 = w22)
    (hr_24 : r6.x24 = w24) (hr_25 : r6.x25 = w25)
    (hr_27 : r6.x27 = w27) (hr_28 : r6.x28 = w28) (hsimd6 : Simd8Eq r6 rb) :
    let sp := rb.sp - 368#64
    let acc8 := acc6 ++ uint32Field 7 (kyberOpt.map (·.preKeyId)) ++
      bytesField 8 (kyberOpt.map (·.ciphertext))
    Carbon.ReachesAt onExit (pl.atomAddr pksmNewAtom.id + 0x414#64)
      (pl.atomAddr pksmNewAtom.id + 0x4c4#64)
      (ctx ∗ regsOwn r6 ∗ StackBelow sp stackRem ∗
        VecU8CapOwn (sp + 224#64) outBuf cap acc6 ∗
        OptKyberCloneParts m.Block kpClonePtr kpIdWord kyberOpt ∗
        ptsToU32 (sp + 44#64) .full kpIdWord ∗
        ptsToU64 (sp + 48#64) .full kpClonePtr ∗
        ptsToU64 (sp + 56#64) .full baseKeyPtr ∗
        ptsToU32 (sp + 72#64) .full (optKyberTag kyberOpt))
      (∃ₛ r8 : MachineRegs,
        ⌜r8.sp = sp ∧ r8.x29 = sp + 272#64 ∧ r8.x8 = baseKeyPtr ∧
          r8.x19 = optKyberX19 kyberOpt ∧
          r8.x20 = w20 ∧ r8.x21 = w21 ∧ r8.x22 = w22 ∧ r8.x23 = BitVec.ofNat 64 cap ∧
          r8.x24 = w24 ∧ r8.x25 = w25 ∧ r8.x26 = BitVec.ofNat 64 cap ∧
          r8.x27 = w27 ∧ r8.x28 = w28 ∧ outBuf ≠ 0#64 ∧ outBuf.toNat + cap ≤ 2 ^ 64 ∧ Simd8Eq r8 rb⌝ ∗
        ctx ∗ regsOwn r8 ∗ StackBelow sp stackRem ∗
        PksmVecDoneHdr (sp + 224#64) outBuf cap ∗ ptsTo outBuf .full acc8 ∗
        OptKyberCloneParts m.Block kpClonePtr kpIdWord kyberOpt ∗
        ptsToU32 (sp + 44#64) .full kpIdWord ∗
        ptsToU64 (sp + 48#64) .full kpClonePtr ∗
        ptsToU64 (sp + 56#64) .full baseKeyPtr ∗
        ptsToU32 (sp + 72#64) .full (optKyberTag kyberOpt)) := by
  dsimp only []; unfold Carbon.ReachesAt
  have hcode : ctx ⊢ CodeAtomLoaded pksmNewAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have v44c := hpl.no_veneers pksmNewAtom.id 0x44c
  have v488 := hpl.no_veneers pksmNewAtom.id 0x488
  have v4b8 := hpl.no_veneers pksmNewAtom.id 0x4b8
  set sp := rb.sp - 368#64
  have hr6_eq : r6 = { r6 with
      sp := sp, x29 := sp + 272#64, x19 := optKyberX19 kyberOpt, x20 := w20, x21 := w21,
      x22 := w22, x24 := w24, x25 := w25, x27 := w27, x28 := w28 } := by
    cases r6; simp_all [sp]
  conv in (regsOwn r6) => rw [hr6_eq]
  cases hkyb : kyberOpt with
  | none =>
    simp only [hkyb, Option.map_none, OptKyberCloneParts, optKyberX19, optKyberTag] at hcap_eq ⊢
    have hnone78 : (uint32Field 7 none).length = 0 ∧ (bytesField 8 none).length = 0 := ⟨rfl, rfl⟩
    have hcap_acc6 : acc6.length = cap := by omega
    have hacc8_none : acc6 ++ uint32Field 7 none ++ bytesField 8 none = acc6 := by simp [uint32Field, bytesField]
    sep_rw [vecU8CapOwn_open_copy (sp + 224#64) outBuf cap 0 acc6 (by omega)]
    sym_open_inv as ⟨_, _, houtNe, houtBnd⟩
    sym_block to 0x418; sym_branch
    sym_block to 0x460; sym_branch
    rw [hacc8_none, hcap_acc6, Nat.add_zero, Nat.sub_self,
        Carbon.ptsToUninit_zero (outBuf + BitVec.ofNat 64 cap)]
    apply reachesAt_reg
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, houtNe, houtBnd, hsimd6⟩
    · dsimp only [PksmVecDoneHdr, sp, ptsToU32, ptsToU64]
      sep_cancel
      refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
      sep_frame
  | some kp =>
    simp only [hkyb, Option.map_some, OptKyberCloneParts, ClonedVecParts, optKyberX19, optKyberTag] at hcap_eq ⊢
    sym_open_inv as ⟨hkpId, hkp63, hkpNe, hkpBnd⟩
    subst hkpId
    have hf7_eq := prostUint32Field_eq_spqr (prostKey_eq (tag := 7) (b := 0x38#8) (by decide) rfl) kp.preKeyId
    have hf8_eq := prostBytesField_eq_spqr (prostKey_eq (tag := 8) (b := 0x42#8) (by decide) rfl) (v := kp.ciphertext) (by omega)
    have hl_f7 : (uint32Field 7 (some kp.preKeyId)).length = 1 + (encodeVarint (kp.preKeyId.zeroExtend 64)).length := by
      rw [hf7_eq]; simp; omega
    have hl_f8 : (bytesField 8 (some kp.ciphertext)).length =
        1 + (encodeVarint (BitVec.ofNat 64 kp.ciphertext.length)).length + kp.ciphertext.length := by
      rw [hf8_eq]; simp; omega
    have hv_kpk : 1 ≤ (encodeVarint (kp.preKeyId.zeroExtend 64)).length := by
      rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds _).1
    have hv_kct : 1 ≤ (encodeVarint (BitVec.ofNat 64 kp.ciphertext.length)).length := by
      rw [spqrProto_encodeVarint_length]; exact (varintLen_bounds _).1
    sep_rw [vecU8CapOwn_open_push1 (sp + 224#64) outBuf cap acc6 (by omega)]
    sym_open_inv as ⟨hvec24, _, houtNe, houtBnd⟩
    sym_block to 0x418; sym_branch
    sym_block to 0x428; sym_branch hcap7
    · exfalso; exact not_cap_beq hcap7 (by omega) (by omega)
    · sym_block to 0x44c
      simp only [mov_w_from_zext32]
      rw [show (sp + 272#64) - 48#64 = sp + 224#64 by bv_omega,
          show BitVec.ofNat 64 acc6.length + 1#64 = BitVec.ofNat 64 (acc6.length + 1) from add_ofNat64 acc6.length 1,
          show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 56#64)) = 0x38#8 from rfl]
      sep_rw [vecU8CapOwn_close_push1 (sp + 224#64) outBuf cap acc6 0x38#8 hvec24 (by omega) hcap63 houtNe houtBnd]
      sym_call (prost.encode_varint_cap_ok (kp.preKeyId.zeroExtend 64) (sp + 224#64) outBuf cap (acc6 ++ [0x38#8]))
      have hsimd := simd_ch hcs hsimd6
      have hacc7_eq : (acc6 ++ [0x38#8]) ++ encodeVarint (kp.preKeyId.zeroExtend 64) = acc6 ++ uint32Field 7 (some kp.preKeyId) := by
        simp [hf7_eq, List.append_assoc]
      rw [hacc7_eq]
      set acc7 := acc6 ++ uint32Field 7 (some kp.preKeyId)
      have hlen7 : acc7.length = acc6.length + (uint32Field 7 (some kp.preKeyId)).length := by simp [acc7]
      sep_rw [vecU8CapOwn_open_push1 (sp + 224#64) outBuf cap acc7 (by omega)]
      sym_open_inv as ⟨_, _, _, _⟩
      sym_block to 0x460; sym_branch hcmn8
      · exfalso; exact Bool.false_ne_true (cmn1_false_of_lt63 hkp63 ▸ hcmn8)
      · sym_block to 0x468; sym_branch hcap8
        · exfalso; exact not_cap_beq hcap8 (by omega) (by omega)
        · sym_block to 0x488
          rw [show (sp + 272#64) - 48#64 = sp + 224#64 by bv_omega,
              show BitVec.ofNat 64 acc7.length + 1#64 = BitVec.ofNat 64 (acc7.length + 1) from add_ofNat64 acc7.length 1,
              show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 66#64)) = 0x42#8 from rfl]
          sep_rw [vecU8CapOwn_close_push1 (sp + 224#64) outBuf cap acc7 0x42#8 hvec24 (by omega) hcap63 houtNe houtBnd]
          sym_call (prost.encode_varint_cap_ok (BitVec.ofNat 64 kp.ciphertext.length) (sp + 224#64) outBuf cap (acc7 ++ [0x42#8]))
          have hsimd := simd_ch hcs hsimd
          set acc8a := (acc7 ++ [0x42#8]) ++ encodeVarint (BitVec.ofNat 64 kp.ciphertext.length)
          have hlen8a : acc8a.length = acc7.length + 1 + (encodeVarint (BitVec.ofNat 64 kp.ciphertext.length)).length := by
            simp [acc8a]; omega
          sep_rw [vecU8CapOwn_open_copy (sp + 224#64) outBuf cap kp.ciphertext.length acc8a (by omega)]
          sym_open_inv as ⟨_, _, _, _⟩
          sym_block to 0x49c; sym_branch hhi8
          · exfalso; exact not_cap_sub_lt hhi8 (by omega) (by omega)
          · sym_block to 0x4a4
            by_cases hkp0 : kp.ciphertext.length = 0
            · have hkpNil : kp.ciphertext = [] := List.eq_nil_of_length_eq_zero hkp0
              simp only [hkp0, ↓reduceIte]; sym_branch
              have hacc8_nil : acc8a = acc7 ++ bytesField 8 (some kp.ciphertext) := by
                rw [hf8_eq]; simp [acc8a, hkpNil]
              have hcap_acc8a : acc8a.length = cap := by omega
              rw [Carbon.ptsToUninit_zero (outBuf + BitVec.ofNat 64 acc8a.length),
                  show cap - (acc8a.length + 0) = 0 by omega,
                  Carbon.ptsToUninit_zero (outBuf + BitVec.ofNat 64 (acc8a.length + 0)),
                  hcap_acc8a, hacc8_nil]
              apply reachesAt_reg
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, houtNe, houtBnd, hsimd⟩
              · dsimp only [PksmVecDoneHdr, acc7, sp, ptsToU32, ptsToU64]
                rw [pure_eq_emp trivial,
                    pure_eq_emp (P := 0 < 2 ^ 63 ∧ kpClonePtr ≠ 0#64 ∧ kpClonePtr.toNat + 0 ≤ 2 ^ 64) ⟨by decide, hkpNe, by omega⟩]
                simp only [emp_sepConj]
                sep_cancel
                refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
                sep_frame
            · simp only [hkp0, ↓reduceIte]
              have hkpBvNe : BitVec.ofNat 64 kp.ciphertext.length ≠ 0#64 := by
                intro heq; have ht := congrArg BitVec.toNat heq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
                exact hkp0 ht
              sym_branch hcbzKp
              · exfalso; simp only [beq_iff_eq] at hcbzKp; exact hkpBvNe hcbzKp
              · sym_block to 0x4b8
                sym_call (hmemcpy .full kp.ciphertext); have hsimd := simd_ch hcs hsimd
                sym_block to 0x4c4
                have hm8 : (ptsTo outBuf .full acc8a ∗
                    ptsTo (outBuf + BitVec.ofNat 64 acc8a.length) .full kp.ciphertext) =
                    ptsTo outBuf .full (acc8a ++ kp.ciphertext) :=
                  (ptsTo_append (addr := outBuf) (dq := .full) (bs1 := acc8a) (bs2 := kp.ciphertext) (by omega)).symm
                sep_rw [Entails.of_eq hm8]
                have hacc8_eq : acc8a ++ kp.ciphertext = acc7 ++ bytesField 8 (some kp.ciphertext) := by
                  simp [acc8a, hf8_eq, List.append_assoc]
                have hcap_sum : acc8a.length + kp.ciphertext.length = cap := by omega
                rw [add_ofNat64, hcap_sum, Nat.sub_self,
                    Carbon.ptsToUninit_zero (outBuf + BitVec.ofNat 64 cap), hacc8_eq]
                apply reachesAt_reg
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, houtNe, houtBnd, hsimd⟩
                · dsimp only [PksmVecDoneHdr, acc7, sp, ptsToU32, ptsToU64]
                  rw [pure_eq_emp trivial,
                      pure_eq_emp (P := kp.ciphertext.length < 2 ^ 63 ∧ kpClonePtr ≠ 0#64 ∧ kpClonePtr.toNat + kp.ciphertext.length ≤ 2 ^ 64) ⟨hkp63, hkpNe, hkpBnd⟩]
                  simp only [emp_sepConj]
                  sep_cancel
                  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 acc8a.length))
                  sep_frame

/-- Full `+0x25c..+0x4c4` encoder bridge producing `versionByte ver :: (pksmProtoMsg ...).encode`
at `outBuf` with zero reallocations. -/
theorem encode_pksm_wire_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (prost : ProtocolProstPrimitives onExit pl ctx m) (ver : BitVec 8)
    (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage)
    (kpIdWord : BitVec 32) (w20 w21 w25 outBuf baseKeyPtr bkSerPtr ikSerPtr smClonePtr kpClonePtr : BitVec 64)
    (stackRem : Nat) (R : SepProp) (rb r0 : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hsp16 : (rb.sp - 368#64).toNat % 16 = 0) (hrem : 48 ≤ stackRem)
    (hcap63 : 1 + (pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm).encode.length < 2 ^ 63)
    (hopk : OptPreKeyRegs w20 w25 opkId) (hw21 : w21.truncate 32 = spkId)
    (hbkNw : bkSerPtr.toNat + 33 ≤ 2 ^ 64) (hikNw : ikSerPtr.toNat + 33 ≤ 2 ^ 64)
    (hr_sp : r0.sp = rb.sp - 368#64) (hr_fp : r0.x29 = (rb.sp - 368#64) + 272#64)
    (hr_19 : r0.x19 = optKyberX19 kyberOpt) (hr_20 : r0.x20 = w20) (hr_21 : r0.x21 = w21)
    (hr_22 : r0.x22 = 33#64) (hr_24 : r0.x24 = 33#64) (hr_25 : r0.x25 = w25)
    (hr_27 : r0.x27 = BitVec.ofNat 64 sm.serialized.length) (hr_28 : r0.x28 = bkSerPtr)
    (hsimd0 : Simd8Eq r0 rb) :
    let sp := rb.sp - 368#64; let pm := pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm
    let cap := 1 + pm.encode.length
    Carbon.ReachesAt onExit (pl.atomAddr pksmNewAtom.id + 0x25c#64) (pl.atomAddr pksmNewAtom.id + 0x4c4#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow sp stackRem ∗ VecU8CapOwn (sp + 224#64) outBuf cap [versionByte ver] ∗
        ptsTo bkSerPtr .full baseKey.serialize ∗ ptsTo ikSerPtr .full ik.serialize ∗
        ClonedVecParts m.Block smClonePtr sm.serialized ∗ OptKyberCloneParts m.Block kpClonePtr kpIdWord kyberOpt ∗
        ptsToU64 sp .full smClonePtr ∗ ptsToU64 (sp + 16#64) .full ikSerPtr ∗
        ptsToU32 (sp + 24#64) .full regId ∗ ptsToU32 (sp + 44#64) .full kpIdWord ∗
        ptsToU64 (sp + 48#64) .full kpClonePtr ∗ ptsToU64 (sp + 56#64) .full baseKeyPtr ∗
        ptsToU32 (sp + 72#64) .full (optKyberTag kyberOpt) ∗ R)
      (∃ₛ r8 : MachineRegs,
        ⌜r8.sp = sp ∧ r8.x29 = sp + 272#64 ∧ r8.x8 = baseKeyPtr ∧ r8.x19 = optKyberX19 kyberOpt ∧
          r8.x20 = w20 ∧ r8.x21 = w21 ∧ r8.x22 = 33#64 ∧ r8.x23 = BitVec.ofNat 64 cap ∧
          r8.x24 = 33#64 ∧ r8.x25 = w25 ∧ r8.x26 = BitVec.ofNat 64 cap ∧
          r8.x27 = BitVec.ofNat 64 sm.serialized.length ∧ r8.x28 = bkSerPtr ∧
          outBuf ≠ 0#64 ∧ outBuf.toNat + cap ≤ 2 ^ 64 ∧ Simd8Eq r8 rb⌝ ∗
        ctx ∗ regsOwn r8 ∗ StackBelow sp stackRem ∗
        PksmVecDoneHdr (sp + 224#64) outBuf cap ∗ ptsTo outBuf .full (versionByte ver :: pm.encode) ∗
        ptsTo bkSerPtr .full baseKey.serialize ∗ ptsTo ikSerPtr .full ik.serialize ∗
        ClonedVecParts m.Block smClonePtr sm.serialized ∗ OptKyberCloneParts m.Block kpClonePtr kpIdWord kyberOpt ∗
        ptsToU64 sp .full smClonePtr ∗ ptsToU64 (sp + 16#64) .full ikSerPtr ∗
        ptsToU32 (sp + 24#64) .full regId ∗ ptsToU32 (sp + 44#64) .full kpIdWord ∗
        ptsToU64 (sp + 48#64) .full kpClonePtr ∗ ptsToU64 (sp + 56#64) .full baseKeyPtr ∗
        ptsToU32 (sp + 72#64) .full (optKyberTag kyberOpt) ∗ R) := by
  dsimp only []; unfold Carbon.ReachesAt
  let sp := rb.sp - 368#64
  let pm := pksmProtoMsg regId opkId spkId kyberOpt baseKey ik sm
  let cap := 1 + pm.encode.length
  let acc2 := [versionByte ver] ++ uint32Field 1 opkId ++ bytesField 2 (some baseKey.serialize)
  let acc4 := acc2 ++ bytesField 3 (some ik.serialize) ++ bytesField 4 (some sm.serialized)
  let acc6 := acc4 ++ uint32Field 5 (some regId) ++ uint32Field 6 (some spkId)
  have hser_eq : versionByte ver :: pm.encode =
      acc6 ++ uint32Field 7 (kyberOpt.map (·.preKeyId)) ++ bytesField 8 (kyberOpt.map (·.ciphertext)) := by
    simp [pm, pksmProtoMsg, ProtoPreKeySignalMessage.encode, acc6, acc4, acc2, List.append_assoc]
  have hcap_sum : acc6.length + (uint32Field 7 (kyberOpt.map (·.preKeyId))).length +
      (bytesField 8 (kyberOpt.map (·.ciphertext))).length = cap := by
    have hl := congrArg List.length hser_eq
    simp only [List.length_cons, List.length_append] at hl; dsimp only [cap]; omega
  have hfit56 : acc4.length + (uint32Field 5 (some regId)).length +
      (uint32Field 6 (some spkId)).length ≤ cap := by
    simp only [acc6, List.length_append] at hcap_sum; omega
  have hfit34 : acc2.length + (bytesField 3 (some ik.serialize)).length +
      (bytesField 4 (some sm.serialized)).length ≤ cap := by
    simp only [acc4, List.length_append] at hfit56; omega
  have hfit12 : 1 + (uint32Field 1 opkId).length + (bytesField 2 (some baseKey.serialize)).length ≤ cap := by
    simp only [acc2, List.length_append, List.length_singleton] at hfit34; omega
  let F12 : SepProp :=
    ptsTo ikSerPtr .full ik.serialize ∗ ClonedVecParts m.Block smClonePtr sm.serialized ∗
    OptKyberCloneParts m.Block kpClonePtr kpIdWord kyberOpt ∗
    ptsToU64 sp .full smClonePtr ∗ ptsToU64 (sp + 16#64) .full ikSerPtr ∗
    ptsToU32 (sp + 24#64) .full regId ∗ ptsToU32 (sp + 44#64) .full kpIdWord ∗
    ptsToU64 (sp + 48#64) .full kpClonePtr ∗ ptsToU64 (sp + 56#64) .full baseKeyPtr ∗
    ptsToU32 (sp + 72#64) .full (optKyberTag kyberOpt) ∗ R
  refine chain_reachesAt F12 (by dsimp only [F12, sp, pm, cap]; sep_perm)
    (encode_pksm_fields_1_to_2_ok m prost ver opkId baseKey (optKyberX19 kyberOpt) w20 w21 w25
      (BitVec.ofNat 64 sm.serialized.length) outBuf bkSerPtr cap stackRem rb r0
      hpl hcodecs hmemcpy hsp16 hrem hcap63 hopk hfit12 hbkNw
      hr_sp hr_fp hr_19 hr_20 hr_21 hr_22 hr_24 hr_25 hr_27 hr_28 hsimd0) ?_
  intro r2 ⟨h2_sp, h2_fp, h2_19, h2_20, h2_21, h2_22, h2_23, h2_24, h2_25, h2_26, h2_27, h2_28, hsimd2⟩
  let F34 : SepProp :=
    ptsTo bkSerPtr .full baseKey.serialize ∗ OptKyberCloneParts m.Block kpClonePtr kpIdWord kyberOpt ∗
    ptsToU32 (sp + 24#64) .full regId ∗ ptsToU32 (sp + 44#64) .full kpIdWord ∗
    ptsToU64 (sp + 48#64) .full kpClonePtr ∗ ptsToU64 (sp + 56#64) .full baseKeyPtr ∗
    ptsToU32 (sp + 72#64) .full (optKyberTag kyberOpt) ∗ R
  refine chain_reachesAt F34 (by dsimp only [F12, F34, sp, acc2]; sep_perm)
    (encode_pksm_fields_3_to_4_ok m prost acc2 ik sm (optKyberX19 kyberOpt) w20 w21 33#64 w25
      bkSerPtr outBuf ikSerPtr smClonePtr cap stackRem rb r2
      hpl hcodecs hmemcpy hsp16 hrem hcap63 hfit34 hikNw
      h2_sp h2_fp h2_19 h2_20 h2_21 h2_22 h2_23 h2_24 h2_25 h2_26 h2_27 h2_28 hsimd2) ?_
  intro r4 ⟨h4_sp, h4_fp, h4_19, h4_20, h4_21, h4_22, h4_23, h4_24, h4_25, h4_26, h4_27, h4_28, hsimd4⟩
  let F56 : SepProp :=
    ptsTo bkSerPtr .full baseKey.serialize ∗ ptsTo ikSerPtr .full ik.serialize ∗
    ClonedVecParts m.Block smClonePtr sm.serialized ∗
    OptKyberCloneParts m.Block kpClonePtr kpIdWord kyberOpt ∗
    ptsToU64 sp .full smClonePtr ∗ ptsToU64 (sp + 16#64) .full ikSerPtr ∗
    ptsToU32 (sp + 44#64) .full kpIdWord ∗ ptsToU64 (sp + 48#64) .full kpClonePtr ∗
    ptsToU64 (sp + 56#64) .full baseKeyPtr ∗ ptsToU32 (sp + 72#64) .full (optKyberTag kyberOpt) ∗ R
  refine chain_reachesAt F56 (by dsimp only [F34, F56, sp, acc4]; sep_perm)
    (encode_pksm_fields_5_to_6_ok m prost acc4 regId spkId (optKyberX19 kyberOpt) w20 w21 33#64
      33#64 w25 (BitVec.ofNat 64 sm.serialized.length) bkSerPtr outBuf cap stackRem rb r4
      hpl hcodecs hsp16 hrem hcap63 hw21 hfit56
      h4_sp h4_fp h4_19 h4_20 h4_21 h4_22 h4_23 h4_24 h4_25 h4_26 h4_27 h4_28 hsimd4) ?_
  intro r6 ⟨h6_sp, h6_fp, h6_19, h6_20, h6_21, h6_22, h6_24, h6_25, _, h6_27, h6_28, hsimd6⟩
  let F78 : SepProp :=
    ptsTo bkSerPtr .full baseKey.serialize ∗ ptsTo ikSerPtr .full ik.serialize ∗
    ClonedVecParts m.Block smClonePtr sm.serialized ∗
    ptsToU64 sp .full smClonePtr ∗ ptsToU64 (sp + 16#64) .full ikSerPtr ∗
    ptsToU32 (sp + 24#64) .full regId ∗ R
  rw [hser_eq]
  refine Reaches.conseq (by dsimp only [F56, F78, sp, acc6]; sep_perm)
    (fun _ => sepConj_mono_right _ ?_)
    (Carbon.ReachesAt.frame F78
      (encode_pksm_fields_7_to_8_ok m prost acc6 kyberOpt kpIdWord w20 w21 33#64 33#64 w25
        (BitVec.ofNat 64 sm.serialized.length) bkSerPtr outBuf baseKeyPtr kpClonePtr
        cap stackRem rb r6 hpl hcodecs hmemcpy hsp16 hrem hcap63 hcap_sum
        h6_sp h6_fp h6_19 h6_20 h6_21 h6_22 h6_24 h6_25 h6_27 h6_28 hsimd6))
  rw [Carbon.sepExists_sepConj_left]
  refine Carbon.sepExists_mono fun r8 => ?_
  rw [Carbon.sepConj_assoc]
  refine Carbon.pure_sepConj_elim_left fun h8 => ?_
  refine pure_sepConj_intro_left h8 ?_
  dsimp only [F78, sp]; sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsPksm4
