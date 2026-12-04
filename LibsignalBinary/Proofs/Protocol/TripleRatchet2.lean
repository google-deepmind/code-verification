/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `TripleRatchet::apply_to_session_state` Branches (`Protocol.TripleRatchet2`, `P119`)

Proves the `sender_chain` drop (`+0x0d0 .. +0x120`) and `some sc` serialization/allocation
branch (`+0x0a8 .. +0x0d0` -> `ret`) of `P119` (`TripleRatchet::apply_to_session_state`,
`0x268f60`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_zero sepExists_intro sepExists_mono pure_sepConj_intro_left sepConj_assoc
  emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey PrivateKey KeyPair ChainKey SenderChain TripleRatchet)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx
  ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData
  ProtoChainOwn VecProtoChainOwn OptProtoChainOwn PublicKeyAt PrivateKeyAt KeyPairAt
  ChainKeyAt OptSenderChainAt)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dropGlueVecMkSpec_frameX16 dropGlueVecMkSpec_frameX30
  drop_glue_vec_message_key_atom_ok dropGlueVecChainSpec_frameX16 dropGlueVecChainSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CoreCurve (BoxSliceRegsOwn publicKeySerializeSpec_frameX16
  publicKeySerializeSpec_frameX30 public_key_serialize_sym_ok privateKeySerializeSpec_frameX16
  privateKeySerializeSpec_frameX30 private_key_serialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_contradict_false
  reaches_forget_ptsTo reaches_merge_uninit reaches_strip_alloc_pure ofNat64_eq_zero_iff
  ofNat64_add_one_ne_zero SimdCsEq simdCsEq_v8_15 simdCsEq_step RelocAt reloc_ptsTo reloc_pair
  reloc_congr reloc_hdr24 reaches_forget_reloc alloc_u8_pure memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_bind_framed reaches_forget_vec_data
  dealloc_no_refund_in_runtime_ctx slt_one_eq_true_iff leBytes128_readSlice32)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trApplyToSessionStateAtom
  orr_4_of_align16 TrSavedStack NewScWords tr_apply_tail_120)
open LibsignalBinary.Generated.Protocol (cst16_off3b0Atom cst16_off3b0AtomId)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueVecMkSpec_frameX16 dropGlueVecMkSpec_frameX30
  dropGlueVecChainSpec_frameX16 dropGlueVecChainSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  privateKeySerializeSpec_frameX16 privateKeySerializeSpec_frameX30
  VerifiedLibraries.MuslRust.memcpyUninitSpec_frameX16
  VerifiedLibraries.MuslRust.memcpyUninitSpec_frameX30

/-! ## 1. Drop Old `state.sender_chain` (`+0x0d0 .. +0x120`) -/

set_option maxHeartbeats 400000 in
theorem tr_apply_drop_old_sc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (oldSc : Option ProtoChainData)
    (spFrame : BitVec 64) (stackRem : Nat) (rb0 rb : MachineRegs) (paCur saCur : Nat)
    (w21 w22 w23 w24 w25 w28 : BitVec 64)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trApplyToSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (_hst344 : rb0.x1.toNat + 344 ≤ 2 ^ 64) (_hsp_al : spFrame.toNat % 16 = 0)
    (hstack_rem : 48 + m.freeStackNeed ≤ stackRem)
    (e_sp : rb.sp = spFrame) (e_29 : rb.x29 = spFrame + 128#64)
    (e_19 : rb.x19 = rb0.x0) (e_20 : rb.x20 = rb0.x1)
    (e_21 : rb.x21 = w21) (e_22 : rb.x22 = w22) (e_23 : rb.x23 = w23)
    (e_24 : rb.x24 = w24) (e_25 : rb.x25 = w25) (e_28 : rb.x28 = w28)
    (hsimd : SimdCsEq rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr trApplyToSessionStateAtom.id + 0x0d0#64)
      (pl.atomAddr trApplyToSessionStateAtom.id + 0x120#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame stackRem ∗
        OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full oldSc ∗ m.Heap paCur saCur)
      (∃ₛ rb' : MachineRegs,
        ⌜rb'.sp = spFrame ∧ rb'.x29 = spFrame + 128#64 ∧
          rb'.x19 = rb0.x0 ∧ rb'.x20 = rb0.x1 ∧
          rb'.x21 = w21 ∧ rb'.x22 = w22 ∧ rb'.x23 = w23 ∧
          rb'.x24 = w24 ∧ rb'.x25 = w25 ∧ rb'.x28 = w28 ∧
          SimdCsEq rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame stackRem ∗
        ptsToUninit (rb0.x1 + 0x90#64) 104 ∗ m.Heap paCur saCur) := by
  have hv_d1 := hpl.no_veneers trApplyToSessionStateAtom.id 0x0e8
  have hv_d2 := hpl.no_veneers trApplyToSessionStateAtom.id 0x0fc
  have hv_d3 := hpl.no_veneers trApplyToSessionStateAtom.id 0x114
  have hv_mk := hpl.no_veneers trApplyToSessionStateAtom.id 0x11c
  unfold ReachesAt
  have hr : rb =
      { rb with sp := spFrame, x29 := spFrame + 128#64, x19 := rb0.x0, x20 := rb0.x1,
                x21 := w21, x22 := w22, x23 := w23, x24 := w24, x25 := w25, x28 := w28 } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_20 e_21 e_22 e_23 e_24 e_25 e_28 ⊢
    rw [e_sp, e_29, e_19, e_20, e_21, e_22, e_23, e_24, e_25, e_28]
  rw [hr]
  cases oldSc with
  | none =>
    dsimp only [OptProtoChainOwn, vecNoneNicheWord]
    sym_open_inv as ⟨tail, _, htail⟩
    sym_steps to 0x120
    refine reaches_forget_ptsTo (rb0.x1 + 0x90#64) 8
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((rb0.x1 + 0x90#64) + 8#64) 96
      (by sep_frame; exact Entails.rfl) htail ?_
    refine reaches_merge_uninit (rb0.x1 + 0x90#64) 8 96 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur
    sym_pack_post [rbCur]
  | some ch =>
    dsimp only [OptProtoChainOwn, ProtoChainOwn]
    sym_open_inv as ⟨hsc104⟩
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- 1. Drop `ch.senderRatchetKey` at `+0x90` (`+0x0d0 -> +0x0ec`)
    let rb0' : MachineRegs :=
      { rb with sp := spFrame, x29 := spFrame + 128#64, x19 := rb0.x0, x20 := rb0.x1,
                x21 := w21, x22 := w22, x23 := w23, x24 := w24, x25 := w25, x28 := w28 }
    have hs1 : ReachesAt onExit
        (pl.atomAddr trApplyToSessionStateAtom.id + 0x0d0#64)
        (pl.atomAddr trApplyToSessionStateAtom.id + 0x0ec#64)
        (ctx ∗ regsOwn rb0' ∗ StackBelow spFrame stackRem ∗
          RustVecU8Own m.Block (rb0.x1 + 0x90#64) .full ch.senderRatchetKey ∗ m.Heap paCur saCur)
        (∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = spFrame ∧ rb1.x29 = spFrame + 128#64 ∧ rb1.x19 = rb0.x0 ∧ rb1.x20 = rb0.x1 ∧
            rb1.x21 = w21 ∧ rb1.x22 = w22 ∧ rb1.x23 = w23 ∧ rb1.x24 = w24 ∧ rb1.x25 = w25 ∧
            rb1.x28 = w28 ∧ SimdCsEq rb0 rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow spFrame stackRem ∗
          ptsToUninit (rb0.x1 + 0x90#64) 24 ∗ m.Heap paCur saCur) := by
      unfold ReachesAt; dsimp only [RustVecU8Own, rb0']
      sym_open_inv as ⟨c1, b1, hb1_24, hle1, hc1_63, hne1, hbnd1⟩
      sym_steps to 0x0d8; sym_branch hcmn
      · exfalso; rw [ofNat64_add_one_ne_zero hc1_63] at hcmn; cases hcmn
      · by_cases hc1 : c1 = 0
        · subst hc1; simp only [↓reduceIte]; sym_branch hcbz
          refine reaches_forget_reloc (reloc_hdr24 .full 0#64 b1 (BitVec.ofNat 64 ch.senderRatchetKey.length))
            (rb0.x1 + 0x90#64) hb1_24
            (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          sym_bind_regs rb1; sym_pack_post [rb1]
        · simp only [hc1, ↓reduceIte]; sym_branch hcbz
          · exfalso; exact hc1 ((ofNat64_eq_zero_iff (by omega)).mp hcbz)
          · refine reaches_forget_vec_data b1 c1 ch.senderRatchetKey hle1 (by omega)
              (by sep_frame; exact Entails.rfl) ?_
            sym_steps
            sym_bind_regs rP1; have hsP1 : SimdCsEq rb0 rP1 := simdCsEq_v8_15 hsimd
            sym_call (dealloc_no_refund_in_runtime_ctx m b1 c1 paCur saCur hpl hrt hm)
            have hcs1 := ‹CalleeSavedPreserved _ _›
            have hsimd1 := simdCsEq_step hsP1 hcs1
            refine reaches_forget_reloc (reloc_hdr24 .full (BitVec.ofNat 64 c1) b1 (BitVec.ofNat 64 ch.senderRatchetKey.length))
              (rb0.x1 + 0x90#64) hb1_24
              (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            sym_bind_regs rb1; sym_pack_post [rb1]
    refine reaches_bind_framed (by dsimp only [rb0']; sep_frame; exact Entails.rfl) hs1 ?_
    sym_open_inv as ⟨rb1, s1_sp, s1_29, s1_19, s1_20, s1_21, s1_22, s1_23, s1_24, s1_25, s1_28, hsimd1⟩
    let rb1' : MachineRegs :=
      { rb1 with sp := spFrame, x29 := spFrame + 128#64, x19 := rb0.x0, x20 := rb0.x1,
                 x21 := w21, x22 := w22, x23 := w23, x24 := w24, x25 := w25, x28 := w28 }
    have hr1 : rb1 = rb1' := by
      cases rb1; dsimp only [rb1'] at s1_sp s1_29 s1_19 s1_20 s1_21 s1_22 s1_23 s1_24 s1_25 s1_28 ⊢
      rw [s1_sp, s1_29, s1_19, s1_20, s1_21, s1_22, s1_23, s1_24, s1_25, s1_28]
    rw [hr1]
    -- 2. Drop `ch.senderRatchetKeyPrivate` at `+0xa8` (`+0x0ec -> +0x100`)
    have hs2 : ReachesAt onExit
        (pl.atomAddr trApplyToSessionStateAtom.id + 0x0ec#64)
        (pl.atomAddr trApplyToSessionStateAtom.id + 0x100#64)
        (ctx ∗ regsOwn rb1' ∗ StackBelow spFrame stackRem ∗
          RustVecU8Own m.Block (rb0.x1 + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗ m.Heap paCur saCur)
        (∃ₛ rb2 : MachineRegs,
          ⌜rb2.sp = spFrame ∧ rb2.x29 = spFrame + 128#64 ∧ rb2.x19 = rb0.x0 ∧ rb2.x20 = rb0.x1 ∧
            rb2.x21 = w21 ∧ rb2.x22 = w22 ∧ rb2.x23 = w23 ∧ rb2.x24 = w24 ∧ rb2.x25 = w25 ∧
            rb2.x28 = w28 ∧ SimdCsEq rb0 rb2⌝ ∗
          regsOwn rb2 ∗ StackBelow spFrame stackRem ∗
          ptsToUninit (rb0.x1 + 0xa8#64) 24 ∗ m.Heap paCur saCur) := by
      unfold ReachesAt; dsimp only [RustVecU8Own, rb1']
      sym_open_inv as ⟨c2, b2, hb2_24, hle2, hc2_63, hne2, hbnd2⟩
      sym_steps to 0x0f0
      by_cases hc2 : c2 = 0
      · subst hc2; simp only [↓reduceIte]; sym_branch hcbz
        refine reaches_forget_reloc (reloc_hdr24 .full 0#64 b2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length))
          (rb0.x1 + 0xa8#64) hb2_24
          (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rb2; sym_pack_post [rb2]
      · simp only [hc2, ↓reduceIte]; sym_branch hcbz
        · exfalso; exact hc2 ((ofNat64_eq_zero_iff (by omega)).mp hcbz)
        · refine reaches_forget_vec_data b2 c2 ch.senderRatchetKeyPrivate hle2 (by omega)
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps
          sym_bind_regs rP2; have hsP2 : SimdCsEq rb0 rP2 := simdCsEq_v8_15 hsimd1
          sym_call (dealloc_no_refund_in_runtime_ctx m b2 c2 paCur saCur hpl hrt hm)
          have hcs2 := ‹CalleeSavedPreserved _ _›
          have hsimd2 := simdCsEq_step hsP2 hcs2
          refine reaches_forget_reloc (reloc_hdr24 .full (BitVec.ofNat 64 c2) b2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length))
            (rb0.x1 + 0xa8#64) hb2_24
            (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          sym_bind_regs rb2; sym_pack_post [rb2]
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs2 ?_
    sym_open_inv as ⟨rb2, s2_sp, s2_29, s2_19, s2_20, s2_21, s2_22, s2_23, s2_24, s2_25, s2_28, hsimd2⟩
    let rb2' : MachineRegs :=
      { rb2 with sp := spFrame, x29 := spFrame + 128#64, x19 := rb0.x0, x20 := rb0.x1,
                 x21 := w21, x22 := w22, x23 := w23, x24 := w24, x25 := w25, x28 := w28 }
    have hr2 : rb2 = rb2' := by
      cases rb2; dsimp only [rb2'] at s2_sp s2_29 s2_19 s2_20 s2_21 s2_22 s2_23 s2_24 s2_25 s2_28 ⊢
      rw [s2_sp, s2_29, s2_19, s2_20, s2_21, s2_22, s2_23, s2_24, s2_25, s2_28]
    rw [hr2]
    -- 3. Drop `ch.chainKey` at `+0xd8` (`+0x100 -> +0x118`)
    have hs3 : ReachesAt onExit
        (pl.atomAddr trApplyToSessionStateAtom.id + 0x100#64)
        (pl.atomAddr trApplyToSessionStateAtom.id + 0x118#64)
        (ctx ∗ regsOwn rb2' ∗ StackBelow spFrame stackRem ∗
          OptProtoChainKeyOwn m.Block (rb0.x1 + 0xd8#64) .full ch.chainKey ∗ m.Heap paCur saCur)
        (∃ₛ rb3 : MachineRegs,
          ⌜rb3.sp = spFrame ∧ rb3.x29 = spFrame + 128#64 ∧ rb3.x19 = rb0.x0 ∧ rb3.x20 = rb0.x1 ∧
            rb3.x21 = w21 ∧ rb3.x22 = w22 ∧ rb3.x23 = w23 ∧ rb3.x24 = w24 ∧ rb3.x25 = w25 ∧
            rb3.x28 = w28 ∧ SimdCsEq rb0 rb3⌝ ∗
          regsOwn rb3 ∗ StackBelow spFrame stackRem ∗
          ptsToUninit (rb0.x1 + 0xd8#64) 32 ∗ m.Heap paCur saCur) := by
      unfold ReachesAt; dsimp only [rb2']
      cases ch.chainKey with
      | none =>
        dsimp only [OptProtoChainKeyOwn, vecNoneNicheWord]
        sym_open_inv as ⟨ckTail, _, hckTail⟩
        sym_steps to 0x118
        refine reaches_forget_ptsTo (rb0.x1 + 0xd8#64) 8
          (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo ((rb0.x1 + 0xd8#64) + 8#64) 24
          (by sep_frame; exact Entails.rfl) hckTail ?_
        refine reaches_merge_uninit (rb0.x1 + 0xd8#64) 8 24 (by decide)
          (by sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rb3; sym_pack_post [rb3]
      | some ck =>
        dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
        sym_open_inv as ⟨ckPad, c4, b4, _, hckPad, hd8_24, hle4, hc4_63, hne4, hbnd4⟩
        by_cases hc4 : c4 = 0
        · subst hc4; simp only [↓reduceIte]; sym_steps to 0x108; sym_branch hlt
          refine reaches_forget_reloc (reloc_hdr24 .full 0#64 b4 (BitVec.ofNat 64 ck.key.length))
            (rb0.x1 + 0xd8#64) hd8_24
            (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_ptsTo ((rb0.x1 + 0xd8#64) + 24#64) 4
            (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) (by simp) ?_
          refine reaches_forget_ptsTo ((rb0.x1 + 0xd8#64) + 28#64) 4
            (by sep_frame; exact Entails.rfl) hckPad ?_
          refine reaches_merge_uninit (rb0.x1 + 0xd8#64) 24 4 (by decide)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (rb0.x1 + 0xd8#64) 28 4 (by decide)
            (by sep_frame; exact Entails.rfl) ?_
          sym_bind_regs rb3; sym_pack_post [rb3]
        · simp only [hc4, ↓reduceIte]; sym_steps to 0x108; sym_branch hlt
          · exfalso; exact hc4 ((slt_one_eq_true_iff hc4_63).mp hlt)
          · refine reaches_forget_vec_data b4 c4 ck.key hle4 (by omega)
              (by sep_frame; exact Entails.rfl) ?_
            sym_steps
            sym_bind_regs rP4; have hsP4 : SimdCsEq rb0 rP4 := simdCsEq_v8_15 hsimd2
            sym_call (dealloc_no_refund_in_runtime_ctx m b4 c4 paCur saCur hpl hrt hm)
            have hcs4 := ‹CalleeSavedPreserved _ _›
            have hsimd4 := simdCsEq_step hsP4 hcs4
            refine reaches_forget_reloc (reloc_hdr24 .full (BitVec.ofNat 64 c4) b4 (BitVec.ofNat 64 ck.key.length))
              (rb0.x1 + 0xd8#64) hd8_24
              (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            refine reaches_forget_ptsTo ((rb0.x1 + 0xd8#64) + 24#64) 4
              (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) (by simp) ?_
            refine reaches_forget_ptsTo ((rb0.x1 + 0xd8#64) + 28#64) 4
              (by sep_frame; exact Entails.rfl) hckPad ?_
            refine reaches_merge_uninit (rb0.x1 + 0xd8#64) 24 4 (by decide)
              (by sep_frame; exact Entails.rfl) ?_
            refine reaches_merge_uninit (rb0.x1 + 0xd8#64) 28 4 (by decide)
              (by sep_frame; exact Entails.rfl) ?_
            sym_bind_regs rb3; sym_pack_post [rb3]
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs3 ?_
    sym_open_inv as ⟨rb3, s3_sp, s3_29, s3_19, s3_20, s3_21, s3_22, s3_23, s3_24, s3_25, s3_28, hsimd3⟩
    have hr3 : rb3 =
        { rb3 with sp := spFrame, x29 := spFrame + 128#64, x19 := rb0.x0, x20 := rb0.x1,
                   x21 := w21, x22 := w22, x23 := w23, x24 := w24, x25 := w25, x28 := w28 } := by
      cases rb3; dsimp only at s3_sp s3_29 s3_19 s3_20 s3_21 s3_22 s3_23 s3_24 s3_25 s3_28 ⊢
      rw [s3_sp, s3_29, s3_19, s3_20, s3_21, s3_22, s3_23, s3_24, s3_25, s3_28]
    rw [hr3]
    -- 4. Drop `ch.messageKeys` at `+0xc0` (`+0x118 -> +0x120`)
    sym_steps
    sym_bind_regs rP5; have hsP5 : SimdCsEq rb0 rP5 := simdCsEq_v8_15 hsimd3
    sym_call (drop_glue_vec_message_key_atom_ok m (rb0.x1 + 0xc0#64) ch.messageKeys paCur saCur hpl hdrop hrt hm)
    have hcs5 := ‹CalleeSavedPreserved _ _›
    have hsimd5 := simdCsEq_step hsP5 hcs5
    refine reaches_merge_uninit (rb0.x1 + 0x90#64) 24 24 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.x1 + 0x90#64) 48 24 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.x1 + 0x90#64) 72 32 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb4; sym_pack_post [rb4]

/-! ## 2. `some sc` Allocation Branch (`+0x0a8 .. +0x0d0` -> `ret`) -/

set_option maxHeartbeats 400000 in
theorem tr_apply_some_sc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (tr : TripleRatchet (List (BitVec 8))) (sc : SenderChain)
    (oldSc : Option ProtoChainData) (oldRcs : List ProtoChainData) (oldPq : List (BitVec 8))
    (spFrame : BitVec 64) (stackRem : Nat) (rb0 rb : MachineRegs) (pa1 sa1 : Nat)
    (hsc_eq : tr.ratchet.senderChain = some sc)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcode : ctx ⊢ CodeAtomLoaded trApplyToSessionStateAtom pl)
    (hcst3b0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (_htr264 : rb0.x0.toNat + 264 ≤ 2 ^ 64) (hst344 : rb0.x1.toNat + 344 ≤ 2 ^ 64)
    (hsp_eq : spFrame = rb0.sp - 224#64) (hsp_bound : 224 ≤ rb0.sp.toNat)
    (hsp_al : spFrame.toNat % 16 = 0)
    (_hstack_m : 32 + m.mallocStackNeed ≤ stackRem)
    (hstack_f : 96 + m.freeStackNeed ≤ stackRem)
    (hpa1 : 3 * mallocPhysCost 32 + 2 * mallocPhysCost 33 ≤ pa1)
    (hsa1 : 3 * mallocSlotsCost 32 + 2 * mallocSlotsCost 33 ≤ sa1)
    (e_sp : rb.sp = spFrame) (e_29 : rb.x29 = spFrame + 128#64)
    (e_19 : rb.x19 = rb0.x0) (e_20 : rb.x20 = rb0.x1)
    (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr trApplyToSessionStateAtom.id + 0x0a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame stackRem ∗
        VecProtoChainOwn m.Block rb0.x0 .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (rb0.x0 + 0x18#64) 68 ∗
        ptsTo (rb0.x0 + 0x5c#64) .full (keyToBytes32 sc.chainKey.key) ∗
        ptsToUninit (rb0.x0 + 0x7c#64) 52 ∗
        RustVecU8Own m.Block (rb0.x0 + 0xb0#64) .full tr.pqrState ∗
        ptsToUninit (rb0.x0 + 0xc8#64) 64 ∗
        VecProtoChainOwn m.Block (rb0.x1 + 0x48#64) .full oldRcs ∗
        RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full oldPq ∗
        OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full oldSc ∗
        OptSenderChainAt spFrame .full (some sc) ∗
        ptsToUninit (spFrame + 0x68#64) 24 ∗
        TrSavedStack spFrame rb0 ∗ m.Heap pa1 sa1)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (224 + stackRem) ∗
        (∃ₛ pa' sa' : Nat,
          ⌜pa1 - (3 * mallocPhysCost 32 + 2 * mallocPhysCost 33) ≤ pa' ∧
            sa1 - (3 * mallocSlotsCost 32 + 2 * mallocSlotsCost 33) ≤ sa'⌝ ∗
          ptsToUninit rb0.x0 264 ∗
          VecProtoChainOwn m.Block (rb0.x1 + 0x48#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
          RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full tr.pqrState ∗
          OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) ∗
          m.Heap pa' sa')) := by
  have hv_pks := hpl.no_veneers trApplyToSessionStateAtom.id 0x0b0
  have hv_sh1 := hpl.no_veneers trApplyToSessionStateAtom.id 0x1b4
  have hv_al1 := hpl.no_veneers trApplyToSessionStateAtom.id 0x1c4
  have hv_mc1 := hpl.no_veneers trApplyToSessionStateAtom.id 0x1d8
  have hv_sks := hpl.no_veneers trApplyToSessionStateAtom.id 0x1e8
  have hv_sh2 := hpl.no_veneers trApplyToSessionStateAtom.id 0x228
  have hv_al2 := hpl.no_veneers trApplyToSessionStateAtom.id 0x238
  have hv_mc2 := hpl.no_veneers trApplyToSessionStateAtom.id 0x24c
  have hv_sh3 := hpl.no_veneers trApplyToSessionStateAtom.id 0x254
  have hv_al3 := hpl.no_veneers trApplyToSessionStateAtom.id 0x260
  have hv_fr1 := hpl.no_veneers trApplyToSessionStateAtom.id 0x288
  have hv_fr2 := hpl.no_veneers trApplyToSessionStateAtom.id 0x29c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have hr : rb = { rb with sp := spFrame, x29 := spFrame + 128#64, x19 := rb0.x0, x20 := rb0.x1 } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_20 ⊢; rw [e_sp, e_29, e_19, e_20]
  rw [hr]
  conv in (OptSenderChainAt spFrame .full (some sc)) =>
    dsimp only [OptSenderChainAt, KeyPairAt, ChainKeyAt]
  sym_open_inv as ⟨hsp104, _, _⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- 1. `PublicKey::serialize(spFrame + 4)` at `+0x0b0`
  sym_steps to 0x0b0
  rw [orr_4_of_align16 hsp_al]
  have hp_pks : mallocPhysCost 33 ≤ pa1 ∧ mallocSlotsCost 33 ≤ sa1 := ⟨by omega, by omega⟩
  sym_bind_regs rP1; have hsP1 : SimdCsEq rb0 rP1 := simdCsEq_v8_15 hsimd
  sym_call (public_key_serialize_sym_ok m (spFrame + 4#64) .full sc.ratchetKey.publicKey pa1 sa1
    hpl rt hcore hrt hm)
  have hsimd1 := simdCsEq_step hsP1 ‹CalleeSavedPreserved _ _›
  let pa2 := pa1 - mallocPhysCost 33; let sa2 := sa1 - mallocSlotsCost 33
  have hpub33 : sc.ratchetKey.publicKey.serialize.length = 33 := by
    simp [PublicKey.serialize, sc.ratchetKey.publicKey.bytes.toList_length]
  dsimp only [BoxSliceRegsOwn]; simp only [hpub33, show ¬(33 = 0) by decide, ↓reduceIte]
  sym_open_inv as ⟨_, hpubNe, hpubBnd, hpubLenReg⟩
  let pubBox := rb_ret.x0
  rw [hpubLenReg]
  -- 2. `+0x0b4..+0x1dc`: `pub.to_vec()` (`__rust_alloc(33, 1)` + `memcpy`)
  sym_steps to 0x1b4
  sym_bind_regs rP2; have hsP2 : SimdCsEq rb0 rP2 := simdCsEq_v8_15 hsimd1
  sym_call hshim
  have hsimd2 := simdCsEq_step hsP2 ‹CalleeSavedPreserved _ _›
  sym_steps to 0x1c4
  have hp_al33 := alloc_u8_pure (n := 33) (pa := pa2) (sa := sa2) (by decide) (by decide) (by omega) (by omega)
  sym_bind_regs rP3; have hsP3 : SimdCsEq rb0 rP3 := simdCsEq_v8_15 hsimd2
  sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hrt hm)
  have hsimd3 := simdCsEq_step hsP3 ‹CalleeSavedPreserved _ _›
  let pa3 := pa2 - mallocPhysCost 33; let sa3 := sa2 - mallocSlotsCost 33
  sym_branch hoom1
  · simp only [beq_iff_eq] at hoom1; simp only [hoom1, ne_eq, not_true_eq_false, false_and]
    exact reaches_contradict_false (by sep_cancel)
  · let newPubBuf := rb_ret.x0
    refine reaches_strip_alloc_pure (o := newPubBuf) (n := 33)
      (by sep_frame; exact Entails.rfl) fun hnewPubNe _ hnewPubBnd => ?_
    sym_steps to 0x1d8
    have hmc1a : rb_ret.x0.toNat ≤ 18446744073709551583 := Nat.le_sub_of_add_le hnewPubBnd
    have hmc1b : pubBox.toNat ≤ 18446744073709551583 := Nat.le_sub_of_add_le hpubBnd
    have hmc1 : sc.ratchetKey.publicKey.serialize.length = (33#64 : BitVec 64).toNat ∧
        newPubBuf.toNat + (33#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
        pubBox.toNat + (33#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hpub33, hnewPubBnd, hpubBnd⟩
    sym_bind_regs rP4; have hsP4 : SimdCsEq rb0 rP4 := simdCsEq_v8_15 hsimd3
    sym_call (memcpy_in_rt .full sc.ratchetKey.publicKey.serialize hpl hrt)
    have hsimd4 := simdCsEq_step hsP4 ‹CalleeSavedPreserved _ _›
    -- 3. `PrivateKey::serialize(sret = spFrame + 0x68, sk = spFrame + 0x24)` at `+0x1e8`
    sym_steps to 0x1e8
    have hsret24 : (spFrame + 0x68#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
    have hx8_eq : (spFrame + 128#64) - 24#64 = spFrame + 0x68#64 := by bv_omega
    rw [hx8_eq]
    have hp_sks : mallocPhysCost 32 ≤ pa3 ∧ mallocSlotsCost 32 ≤ sa3 := ⟨by omega, by omega⟩
    sym_bind_regs rP5; have hsP5 : SimdCsEq rb0 rP5 := simdCsEq_v8_15 hsimd4
    sym_call (private_key_serialize_sym_ok m (spFrame + 0x68#64) (spFrame + 0x24#64) .full
      sc.ratchetKey.privateKey pa3 sa3 hpl rt hcore hrt hm)
    have hsimd5 := simdCsEq_step hsP5 ‹CalleeSavedPreserved _ _›
    let pa4 := pa3 - mallocPhysCost 32; let sa4 := sa3 - mallocSlotsCost 32
    have hpriv32 : sc.ratchetKey.privateKey.bytes.toList.length = 32 :=
      sc.ratchetKey.privateKey.bytes.toList_length
    conv in (RustVecU8Own m.Block (spFrame + 0x68#64) .full _) => dsimp only [RustVecU8Own]
    sym_open_inv as ⟨privCap, privBuf, _, hprivLe, hpriv63, hprivNe, hprivBnd⟩
    have hprivCapNe : privCap ≠ 0 := by omega
    simp only [hpriv32, hprivCapNe, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hprivLe ⊢
    -- 4. `+0x1ec..+0x250`: `priv.to_vec()` (`__rust_alloc(32, 1)` + `memcpy`)
    have off_m8 : (spFrame + 128#64) + 0xfffffffffffffff8#64 = spFrame + 0x78#64 := by bv_omega
    have off_m10 : (spFrame + 128#64) + 0xfffffffffffffff0#64 = spFrame + 0x70#64 := by bv_omega
    have off_m18 : (spFrame + 128#64) + 0xffffffffffffffe8#64 = spFrame + 0x68#64 := by bv_omega
    sym_steps to 0x228
    sym_bind_regs rP6; have hsP6 : SimdCsEq rb0 rP6 := simdCsEq_v8_15 hsimd5
    sym_call hshim
    have hsimd6 := simdCsEq_step hsP6 ‹CalleeSavedPreserved _ _›
    sym_steps to 0x238
    have hp_al32a := alloc_u8_pure (n := 32) (pa := pa4) (sa := sa4) (by decide) (by decide) (by omega) (by omega)
    sym_bind_regs rP7; have hsP7 : SimdCsEq rb0 rP7 := simdCsEq_v8_15 hsimd6
    sym_call (rust_alloc_in_runtime_ctx m pa4 sa4 hpl.runtime hrt hm)
    have hsimd7 := simdCsEq_step hsP7 ‹CalleeSavedPreserved _ _›
    let pa5 := pa4 - mallocPhysCost 32; let sa5 := sa4 - mallocSlotsCost 32
    sym_branch hoom2
    · simp only [beq_iff_eq] at hoom2; simp only [hoom2, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · let newPrivBuf := rb_ret.x0
      refine reaches_strip_alloc_pure (o := newPrivBuf) (n := 32)
        (by sep_frame; exact Entails.rfl) fun hnewPrivNe _ hnewPrivBnd => ?_
      sym_steps to 0x24c
      have hmc2a : rb_ret.x0.toNat ≤ 18446744073709551584 := by dsimp [newPrivBuf] at hnewPrivBnd; omega
      have hmc2b : privBuf.toNat ≤ 18446744073709551584 := by omega
      have hpriv32Bnd : privBuf.toNat + (32#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
        change privBuf.toNat + 32 ≤ 2 ^ 64; omega
      have hmc2 : sc.ratchetKey.privateKey.bytes.toList.length = (32#64 : BitVec 64).toNat ∧
          newPrivBuf.toNat + (32#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
          privBuf.toNat + (32#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hpriv32, hnewPrivBnd, hpriv32Bnd⟩
      sym_bind_regs rP8; have hsP8 : SimdCsEq rb0 rP8 := simdCsEq_v8_15 hsimd7
      sym_call (memcpy_in_rt .full sc.ratchetKey.privateKey.bytes.toList hpl hrt)
      have hsimd8 := simdCsEq_step hsP8 ‹CalleeSavedPreserved _ _›
      -- 5. `+0x250..+0x2a0`: `ChainKey::to_pb` (`__rust_alloc(32, 1)`) + dealloc temporaries
      sym_steps to 0x254
      sym_bind_regs rP9; have hsP9 : SimdCsEq rb0 rP9 := simdCsEq_v8_15 hsimd8
      sym_call hshim
      have hsimd9 := simdCsEq_step hsP9 ‹CalleeSavedPreserved _ _›
      sym_steps to 0x260
      have hp_al32b : 1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧
          mallocPhysCost (32#64 : BitVec 64).toNat ≤ pa5 ∧ mallocSlotsCost (32#64 : BitVec 64).toNat ≤ sa5 := by
        change 1 ≤ 32 ∧ 32 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 32 ∧ mallocPhysCost 32 ≤ pa5 ∧ mallocSlotsCost 32 ≤ sa5
        exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩
      sym_bind_regs rP10; have hsP10 : SimdCsEq rb0 rP10 := simdCsEq_v8_15 hsimd9
      sym_call (rust_alloc_in_runtime_ctx m pa5 sa5 hpl.runtime hrt hm)
      have hsimd10 := simdCsEq_step hsP10 ‹CalleeSavedPreserved _ _›
      let pa6 := pa5 - mallocPhysCost 32; let sa6 := sa5 - mallocSlotsCost 32
      sym_branch hoom3
      · simp only [beq_iff_eq] at hoom3; simp only [hoom3, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)
      · let newCkBuf := rb_ret.x0
        refine reaches_strip_alloc_pure (o := newCkBuf) (n := 32)
          (by sep_frame; exact Entails.rfl) fun hnewCkNe _ hnewCkBnd => ?_
        have hck32 : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
        sym_steps to 0x27c
        rw [leBytes128_readSlice32 hck32]
        sym_branch hpriv0
        · exfalso; exact hprivCapNe ((ofNat64_eq_zero_iff (by omega)).mp hpriv0)
        · refine reaches_forget_ptsTo privBuf 32 (by sep_frame; exact Entails.rfl) hpriv32 ?_
          refine reaches_merge_uninit privBuf 32 (privCap - 32) (by omega)
            (by sep_frame; exact Entails.rfl) ?_
          rw [show 32 + (privCap - 32) = privCap by omega]
          sym_steps to 0x288
          sym_bind_regs rP11; have hsP11 : SimdCsEq rb0 rP11 := simdCsEq_v8_15 hsimd10
          sym_call (dealloc_no_refund_in_runtime_ctx m privBuf privCap pa6 sa6 hpl hrt hm)
          have hsimd11 := simdCsEq_step hsP11 ‹CalleeSavedPreserved _ _›
          sym_steps to 0x29c
          refine reaches_forget_ptsTo pubBox 33 (by sep_frame; exact Entails.rfl) hpub33 ?_
          sym_bind_regs rP12; have hsP12 : SimdCsEq rb0 rP12 := simdCsEq_v8_15 hsimd11
          sym_call (dealloc_no_refund_in_runtime_ctx m pubBox 33 pa6 sa6 hpl hrt hm)
          have hsimd12 := simdCsEq_step hsP12 ‹CalleeSavedPreserved _ _›
          sym_steps to 0x0d0
          -- Reclaim `rb0.x0 + 0x18..+0xb0` (152 B) and `spFrame + 0x00..+0x80` (128 B)
          refine reaches_forget_ptsTo (rb0.x0 + 0x5c#64) 32
            (by sep_frame; exact Entails.rfl) hck32 ?_
          refine reaches_merge_uninit (rb0.x0 + 0x18#64) 68 32 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (rb0.x0 + 0x18#64) 100 52 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          have hsp128 : spFrame.toNat + 128 ≤ 2 ^ 64 := by bv_omega
          have hrel_sp128 : RelocAt (fun p =>
              ptsToU32 p .full 1#32 ∗
              PublicKeyAt (p + 4#64) .full sc.ratchetKey.publicKey ∗
              PrivateKeyAt (p + 0x24#64) .full sc.ratchetKey.privateKey ∗
              ptsTo (p + 0x44#64) .full (keyToBytes32 sc.chainKey.key) ∗
              ptsToU32 (p + 0x64#64) .full sc.chainKey.index ∗
              ptsToU64 (p + 0x68#64) .full (BitVec.ofNat 64 privCap) ∗
              ptsToU64 (p + 0x70#64) .full privBuf ∗
              ptsToU64 (p + 0x78#64) .full 32#64) .full 128 := by
            have r1 : RelocAt (fun q => ptsTo q .full sc.ratchetKey.publicKey.bytes.toList) .full 32 := by
              have h := reloc_ptsTo .full sc.ratchetKey.publicKey.bytes.toList
              rwa [sc.ratchetKey.publicKey.bytes.toList_length] at h
            have r2 : RelocAt (fun q => ptsTo q .full sc.ratchetKey.privateKey.bytes.toList) .full 32 := by
              have h := reloc_ptsTo .full sc.ratchetKey.privateKey.bytes.toList
              rwa [sc.ratchetKey.privateKey.bytes.toList_length] at h
            have r3 : RelocAt (fun q => ptsTo q .full (keyToBytes32 sc.chainKey.key)) .full 32 := by
              have h := reloc_ptsTo .full (keyToBytes32 sc.chainKey.key)
              rwa [hck32] at h
            dsimp only [PublicKeyAt, PrivateKeyAt]
            refine reloc_congr (fun p => ?_)
              (reloc_pair (reloc_pair (reloc_pair (reloc_pair (reloc_pair
                (reloc_ptsTo .full (leBytes32 1#32))
                (SessionClone0.reloc_pure r1))
                (SessionClone0.reloc_pure r2))
                r3)
                (reloc_ptsTo .full (leBytes32 sc.chainKey.index)))
                (reloc_hdr24 .full (BitVec.ofNat 64 privCap) privBuf 32#64))
            simp only [show (leBytes32 1#32).length = 4 by simp,
              show (leBytes32 sc.chainKey.index).length = 4 by simp,
              Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; rfl
          refine reaches_forget_reloc hrel_sp128 spFrame hsp128
            (by sep_frame; exact Entails.rfl) ?_
          -- Build `NewScWords ⊢ OptProtoChainOwn` for `some (.ofSenderChain sc)`
          let wIdx64 := BitVec.zeroExtend 64 sc.chainKey.index
          have htrunc_idx : BitVec.truncate 32 wIdx64 = sc.chainKey.index := by
            simp [wIdx64]
          let WandRes :=
            ptsTo newPubBuf .full sc.ratchetKey.publicKey.serialize ∗ m.Block newPubBuf 33 ∗
            ptsTo newPrivBuf .full sc.ratchetKey.privateKey.bytes.toList ∗ m.Block newPrivBuf 32 ∗
            ptsTo newCkBuf .full (keyToBytes32 sc.chainKey.key) ∗ m.Block newCkBuf 32
          have hwand_sc : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
              (WandRes ∗ NewScWords rb0.x1 33#64 newPubBuf 32#64 newPrivBuf newCkBuf (BitVec.truncate 32 wIdx64) ckPad) ⊢
              OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) := by
            intro ckPad hckPad
            rw [hsc_eq, htrunc_idx]
            dsimp only [Option.map, OptProtoChainOwn, ProtoChainOwn, ProtoChainData.ofSenderChain,
              ProtoChainKeyData.ofChainKey, NewScWords, WandRes]
            have h90_104 : (rb0.x1 + 0x90#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
            have h90_24 : (rb0.x1 + 0x90#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
            have ha8_24 : (rb0.x1 + 0xa8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
            have hc0_24 : (rb0.x1 + 0xc0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
            have hd8_32 : (rb0.x1 + 0xd8#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
            have hd8_24 : (rb0.x1 + 0xd8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
            rw [pure_eq_emp h90_104, emp_sepConj]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
            have hv1 : (ptsToU64 (rb0.x1 + 0x90#64) .full 33#64 ∗
                ptsToU64 (rb0.x1 + 0x98#64) .full newPubBuf ∗
                ptsToU64 (rb0.x1 + 0xa0#64) .full 33#64 ∗
                ptsTo newPubBuf .full sc.ratchetKey.publicKey.serialize ∗ m.Block newPubBuf 33) ⊢
                RustVecU8Own m.Block (rb0.x1 + 0x90#64) .full sc.ratchetKey.publicKey.serialize := by
              dsimp only [RustVecU8Own]
              refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) 33)
              refine Entails.trans ?_ (sepExists_intro _ newPubBuf)
              rw [pure_eq_emp ⟨h90_24, by omega, by decide, hnewPubNe, hnewPubBnd⟩, emp_sepConj, hpub33]
              simp only [BitVec.add_assoc, BitVec.reduceAdd, show ¬(33 = 0) by decide, ↓reduceIte,
                Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_frame
            have hv2 : (ptsToU64 (rb0.x1 + 0xa8#64) .full 32#64 ∗
                ptsToU64 (rb0.x1 + 0xb0#64) .full newPrivBuf ∗
                ptsToU64 (rb0.x1 + 0xb8#64) .full 32#64 ∗
                ptsTo newPrivBuf .full sc.ratchetKey.privateKey.bytes.toList ∗ m.Block newPrivBuf 32) ⊢
                RustVecU8Own m.Block (rb0.x1 + 0xa8#64) .full sc.ratchetKey.privateKey.bytes.toList := by
              dsimp only [RustVecU8Own]
              refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) 32)
              refine Entails.trans ?_ (sepExists_intro _ newPrivBuf)
              rw [pure_eq_emp ⟨ha8_24, by omega, by decide, hnewPrivNe, hnewPrivBnd⟩, emp_sepConj, hpriv32]
              simp only [BitVec.add_assoc, BitVec.reduceAdd, show ¬(32 = 0) by decide, ↓reduceIte,
                Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_frame
            have hv3 : (ptsToU64 (rb0.x1 + 0xc0#64) .full 0#64 ∗
                ptsToU64 (rb0.x1 + 0xc8#64) .full 8#64 ∗
                ptsToU64 (rb0.x1 + 0xd0#64) .full 0#64) ⊢
                VecProtoMessageKeyOwn m.Block (rb0.x1 + 0xc0#64) .full [] := by
              dsimp only [VecProtoMessageKeyOwn]
              refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) 0)
              refine Entails.trans ?_ (sepExists_intro _ 8#64)
              rw [pure_eq_emp ⟨hc0_24, Nat.zero_le 0, by decide, by decide, by decide, by decide, by decide⟩,
                emp_sepConj]
              simp only [List.length_nil, BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte, sepConj_emp]; sep_frame
            have hv4 : (ptsToU64 (rb0.x1 + 0xd8#64) .full 32#64 ∗
                ptsToU64 (rb0.x1 + 0xe0#64) .full newCkBuf ∗
                ptsToU64 (rb0.x1 + 0xe8#64) .full 32#64 ∗
                ptsToU32 (rb0.x1 + 0xf0#64) .full sc.chainKey.index ∗
                ptsTo (rb0.x1 + 0xf4#64) .full ckPad ∗
                ptsTo newCkBuf .full (keyToBytes32 sc.chainKey.key) ∗ m.Block newCkBuf 32) ⊢
                OptProtoChainKeyOwn m.Block (rb0.x1 + 0xd8#64) .full
                  (some { key := keyToBytes32 sc.chainKey.key, index := sc.chainKey.index }) := by
              dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
              refine Entails.trans ?_ (sepExists_intro _ ckPad)
              rw [pure_eq_emp ⟨hd8_32, hckPad⟩, emp_sepConj]
              refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c => ∃ₛ b, _) 32))
              refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ newCkBuf))
              rw [pure_eq_emp ⟨hd8_24, by simp [hck32], by decide, hnewCkNe, hnewCkBnd⟩,
                emp_sepConj, hck32]
              simp only [BitVec.add_assoc, BitVec.reduceAdd, show ¬(32 = 0) by decide, ↓reduceIte,
                Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_frame
            sep_rw [hv1]; sep_rw [hv2]; sep_rw [hv3]; sep_rw [hv4]; sep_frame
          sym_bind_regs rbAtD0
          have hdrop_sc := tr_apply_drop_old_sc m oldSc spFrame stackRem rb0 rbAtD0 pa6 sa6
            33#64 newPubBuf 32#64 newPrivBuf newCkBuf wIdx64
            hpl hcode hdrop hrt hm hst344 hsp_al (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd12)
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hdrop_sc ?_
          sym_open_inv as ⟨rbAt120, t_sp, t_29, t_19, t_20, t_21, t_22, t_23, t_24, t_25, t_28, hsimdAt120⟩
          have htail := tr_apply_tail_120 m tr oldRcs oldPq spFrame stackRem rb0 rbAt120 pa6 sa6
            33#64 newPubBuf 32#64 newPrivBuf newCkBuf wIdx64 WandRes
            hpl hcode hcst3b0 hdrop hrt hm hst344 hsp_eq hsp_bound hsp_al hstack_f hwand_sc
            t_sp t_29 t_19 t_20 t_21 t_22 t_23 t_24 t_25 t_28 hsimdAt120
          refine Reaches.mono_pre (by dsimp only [WandRes]; sep_frame) (Reaches.mono_post ?_ htail)
          intro pc'
          refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
          refine Entails.trans ?_ (sepExists_intro (fun pa' => ∃ₛ sa', _) pa6)
          refine Entails.trans ?_ (sepExists_intro _ sa6)
          exact pure_sepConj_intro_left ⟨by dsimp [pa6, pa5, pa4, pa3, pa2]; omega,
            by dsimp [sa6, sa5, sa4, sa3, sa2]; omega⟩ Entails.rfl

end LibsignalBinary.Proofs.Protocol.TripleRatchet2
