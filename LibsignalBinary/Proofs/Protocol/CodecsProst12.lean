/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst11 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CodecsProst2
import LibsignalBinary.Proofs.Protocol.CodecsProst3
import LibsignalBinary.Proofs.Protocol.CodecsProst6
import LibsignalBinary.Proofs.Protocol.CodecsProst7
import LibsignalBinary.Proofs.Protocol.CodecsProst9
import LibsignalBinary.Proofs.Protocol.CodecsProst10

/-!
# Unified `prost::encoding::bytes::merge` Contract (`Protocol.CodecsProst12`)

Proves the unified inlined varint header (`+0x000..+0x0dc`, `+0x398..+0x3b0`) and top-level
`prost_bytes_merge_vec_gen_atom_ok` (`P038`) over `BytesMergeBackend`, plus its `MallocngIface`
instantiation `prost_bytes_merge_vec_atom_ok` (`prostBytesMergeVecSpec`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst12

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepExists sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_left sepConj_mono_right
  ptsTo_uninit_of_full ptsTo_append ptsToUninit_add bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rawVecGrowCapGen rawVecMinNonZeroCap rawVecGrowCapGen_le_of_bounds rdlAllocSpec
)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire SliceRefOwn DecodeVarintSlowPost promotableEvenDropInlineCallSpec
  decodeVarintSlowCallSpec_frameX16 decodeVarintSlowCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostBytesMergeVecAtom bytesMergeStepPhys prostBytesMergeSubStack
  ProstBufCursorOwn ProstDecodeErr0Own prostBytesMergeVecSpec
  decodeVarintSliceSpec_frameX16 decodeVarintSliceSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  prostKindNonOwning_of_word prostDecodeErr0Own_of_inner
  ptsToU64_pair_eq slice16_to_uninit
  reaches_pull_pure_4 reaches_perm_from_2nd
  reaches_replace_from_2nd reaches_bupd_from_2nd
  varintSlow_some_iff decodeVarint_none_of_varintSlow_none
  signExtend64_bit63 signExtend32_ze64_bit31
  ptsTo_peel_at ptsTo_split_last_at_m1
)
open LibsignalBinary.Proofs.Protocol.CodecsProst3 (decode_varint_slice_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.CodecsProst6 (
  reaches_pull_exists_from_2nd reaches_pull_pure_from_2nd
  reaches_pull_pure_head2 reaches_pull_pure_after_sb
  ptsToU64_0_split32 ptsToU64_1_split32
)
open LibsignalBinary.Proofs.Protocol.CodecsProst7 (
  cursor_adv1 decodeVarint_1byte_ok decodeVarint_some_adv
)
open LibsignalBinary.Proofs.Protocol.CodecsProst9 (
  prostBytesMergeSubStack_bounds
  mallocPhysCost_le_stepPhys reallocPhysCost_le_stepPhys
  mallocSlotsCost_le_32 reallocSlotsCost_le_36
  mergeBytes_of_wt_ne mergeBytes_of_decode_none
  wmask_ff_eq_two_iff sp_sub224_bound uninit_split_at
  BytesMergeSavedRegs bmSavedRegs_step bmSavedRegs_after_call BytesMergeSavedArea csp_of_epilogue
)
open LibsignalBinary.Proofs.Protocol.CodecsProst10 (
  BmVecCapOwn bmVecCapOwn_to_own bmEvenDropStepSpec BytesMergeAppendOps
  abiCallOk_conseq_with_pre bmReserveStep_of_mallocng
)
open LibsignalBinary.Proofs.Protocol.CodecsProst11 (
  drop_offset_of_decodeVarint_some
  ptsTo_append_at reaches_materialize_from_2nd reaches_stack_bound reaches_cursor_bounds
  bmAllocStepSpec BytesMergePosPlan BytesMergeBackend prostBytesMergeVecGenSpec BmFullEnv
  bytes_merge_gen_err_from_at_f8 bytes_merge_gen_err_word_at_f8 bytes_merge_gen_after_varint_at_0e0
)

attribute [local irreducible] prostBytesMergeSubStack RustVecU8Own ProstDecodeErr0Own

attribute [local simp]
  decodeVarintSliceSpec_frameX16 decodeVarintSliceSpec_frameX30
  decodeVarintSlowCallSpec_frameX16 decodeVarintSlowCallSpec_frameX30

/-! ## 1. `sret` (`sp + 8 .. sp + 32`) & Error Return Helpers -/

private def callPreRegs {r0 r1 : MachineRegs} (_ : CalleeSavedPreserved r0 r1) : MachineRegs := r0

private theorem sret24_at_sp8_to_uninit160 (sp0 a : BitVec 64) (w0 w1 : BitVec 32)
    (bs8 : List (BitVec 8)) (hbs8 : bs8.length = 8) :
    (ptsToUninit sp0 8 ∗
      ptsToU32 (sp0 + 8#64) .full w0 ∗ ptsToU32 ((sp0 + 8#64) + 4#64) .full w1 ∗
      ptsToU64 ((sp0 + 8#64) + 8#64) .full a ∗ ptsTo ((sp0 + 8#64) + 16#64) .full bs8 ∗
      ptsToUninit (sp0 + 32#64) 128) ⊢ AtomSep.bupd (ptsToUninit sp0 160) := by
  have h04 : (ptsToU32 (sp0 + 8#64) .full w0 ∗ ptsToU32 ((sp0 + 8#64) + 4#64) .full w1) =
      ptsTo (sp0 + 8#64) .full (leBytes32 w0 ++ leBytes32 w1) := by
    have h := ptsTo_append (addr := sp0 + 8#64) (dq := .full) (bs1 := leBytes32 w0) (bs2 := leBytes32 w1) (by simp [leBytes32])
    rwa [show (leBytes32 w0).length = 4 by simp [leBytes32]] at h |> Eq.symm
  have h824 : (ptsToU64 ((sp0 + 8#64) + 8#64) .full a ∗ ptsTo ((sp0 + 8#64) + 16#64) .full bs8) =
      ptsTo ((sp0 + 8#64) + 8#64) .full (leBytes64 a ++ bs8) := by
    have h := ptsTo_append (addr := (sp0 + 8#64) + 8#64) (dq := .full) (bs1 := leBytes64 a) (bs2 := bs8)
      (by simp [leBytes64, hbs8])
    rw [show (leBytes64 a).length = 8 by simp [leBytes64],
        show ((sp0 + 8#64) + 8#64) + 8#64 = (sp0 + 8#64) + 16#64 by rw [BitVec.add_assoc]; rfl] at h
    exact h.symm
  have h024 : (ptsTo (sp0 + 8#64) .full (leBytes32 w0 ++ leBytes32 w1) ∗
      ptsTo ((sp0 + 8#64) + 8#64) .full (leBytes64 a ++ bs8)) =
      ptsTo (sp0 + 8#64) .full ((leBytes32 w0 ++ leBytes32 w1) ++ (leBytes64 a ++ bs8)) := by
    have h := ptsTo_append (addr := sp0 + 8#64) (dq := .full)
      (bs1 := leBytes32 w0 ++ leBytes32 w1) (bs2 := leBytes64 a ++ bs8) (by simp [leBytes32, leBytes64, hbs8])
    rw [show (leBytes32 w0 ++ leBytes32 w1).length = 8 by simp [leBytes32]] at h; exact h.symm
  have hu160 : ptsToUninit sp0 160 =
      (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 24 ∗ ptsToUninit (sp0 + 32#64) 128) := by
    rw [ptsToUninit_add (addr := sp0) (m := 8) (n := 152) (by decide),
      ptsToUninit_add (addr := sp0 + 8#64) (m := 24) (n := 128) (by decide),
      show (sp0 + 8#64) + 24#64 = sp0 + 32#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans (show _ ⊢
      ptsTo (sp0 + 8#64) .full ((leBytes32 w0 ++ leBytes32 w1) ++ (leBytes64 a ++ bs8)) ∗
      (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 32#64) 128) by rw [← h024, ← h04, ← h824]; sep_perm) ?_
  rw [hu160, show (24 : Nat) = ((leBytes32 w0 ++ leBytes32 w1) ++ (leBytes64 a ++ bs8)).length by
    simp [leBytes32, leBytes64, hbs8]]
  exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (sp0 + 8#64) _))
    (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm)))

private theorem bm_err_ret_pack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {wt : WireType} {rEnd : MachineRegs}
    (E : BmFullEnv (onExit := onExit) (pl := pl) ctx wt)
    (hcsp : CalleeSavedPreserved E.rb rEnd) :
    Reaches onExit E.rb.x30
      (ctx ∗ regsOwn rEnd ∗ StackBelow E.rb.sp (prostBytesMergeSubStack E.mErr + 224) ∗
        BmVecCapOwn E.mErr.Block E.vecPtr .full E.oldCap E.oldBs ∗
        ptsToU64 E.bufPtrPtr .full E.slicePtr ∗ ptsToUninit E.slicePtr 16 ∗
        ptsTo E.dataPtr E.dq E.bs ∗ ProstDecodeErr0Own E.mErr.Block rEnd.x0 ∗
        E.mErr.Heap (E.B.paErr - mallocPhysCost 72) (E.B.saErr - mallocSlotsCost 72))
      E.errPost := by
  refine AtomSep.Reaches.ret (Q := fun rb' =>
    StackBelow E.rb.sp (224 + prostBytesMergeSubStack E.mErr) ∗
    (RustVecU8Own E.mErr.Block E.vecPtr .full E.oldBs ∗ ptsToU64 E.bufPtrPtr .full E.slicePtr ∗
      ptsToUninit E.slicePtr 16 ∗ ptsTo E.dataPtr E.dq E.bs ∗
      ProstDecodeErr0Own E.mErr.Block rb'.x0 ∗ E.heapErr)) rfl hcsp ?_
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  rw [Nat.add_comm (prostBytesMergeSubStack E.mErr) 224]
  sep_rw [bmVecCapOwn_to_own (block := E.mErr.Block) (hdrPtr := E.vecPtr) (cap := E.oldCap) (bs := E.oldBs)]
  sep_rw [E.B.h_err_out _ _ (Nat.le_refl _) (Nat.le_refl _)]; sep_frame

/-! ## 2. Unified `decode_varint_slice` Sub-Path (`+0x08c`) -/

private theorem bytes_merge_gen_slice_at_08c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (E : BmFullEnv (onExit := onExit) (pl := pl) ctx .lengthDelimited)
    (hbpp_bd : E.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl_bd : E.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbs62 : E.bs.length < 2 ^ 62) (hdata_bd : E.dataPtr.toNat + E.bs.length ≤ 2 ^ 64)
    (hcond : ∃ hne : E.bs ≠ [], 11 ≤ E.bs.length ∨ (E.bs.getLast hne).getLsbD 7 = false)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hs : BytesMergeSavedRegs E.rb rCur)
    (hx1 : rCur.x1 = E.dataPtr) (hx8 : rCur.x8 = BitVec.ofNat 64 E.bs.length)
    (hx19 : rCur.x19 = E.vecPtr) (hx20 : rCur.x20 = E.slicePtr) (hx21 : rCur.x21 = E.bufPtrPtr) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x08c#64)
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea E.rb (prostBytesMergeSubStack E.mErr) ∗
        ptsToUninit (E.rb.sp - 224#64) 160 ∗
        BmVecCapOwn E.mErr.Block E.vecPtr .full E.oldCap E.oldBs ∗
        ptsToU64 E.bufPtrPtr .full E.slicePtr ∗ ptsToU64 E.slicePtr .full E.dataPtr ∗
        ptsToU64 (E.slicePtr + 8#64) .full (BitVec.ofNat 64 E.bs.length) ∗
        ptsTo E.dataPtr E.dq E.bs ∗ E.heapIn)
      E.genPost := by
  have hcode := E.hcode; have hsp := E.hsp
  have hsp0_bd : (E.rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := E.toCallEnv.hsp0_224
  have hv94 := E.hpl.no_veneers prostBytesMergeVecAtom.id 0x094
  have hsub_dec : 160 + E.mErr.mallocStackNeed ≤ prostBytesMergeSubStack E.mErr :=
    (prostBytesMergeSubStack_bounds E.mErr).2.2.1
  have hsp8_24 : (E.rb.sp - 224#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (E.rb.sp - 224#64).toNat + 8 < 2 ^ 64)]; omega
  have hu160 : ptsToUninit (E.rb.sp - 224#64) 160 =
      (ptsToUninit (E.rb.sp - 224#64) 8 ∗ ptsToUninit (E.rb.sp - 224#64 + 8#64) 24 ∗
       ptsToUninit (E.rb.sp - 224#64 + 32#64) 128) := by
    rw [ptsToUninit_add (addr := E.rb.sp - 224#64) (m := 8) (n := 152) (by decide),
      ptsToUninit_add (addr := E.rb.sp - 224#64 + 8#64) (m := 24) (n := 128) (by decide),
      show (E.rb.sp - 224#64 + 8#64) + 24#64 = E.rb.sp - 224#64 + 32#64 by rw [BitVec.add_assoc]; rfl]
  rw [hu160]; dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x1 := E.dataPtr, x8 := BitVec.ofNat 64 E.bs.length,
      x19 := E.vecPtr, x20 := E.slicePtr, x21 := E.bufPtrPtr,
      x29 := (E.rb.sp - 224#64) + 160#64, sp := E.rb.sp - 224#64 } by
    cases rCur; dsimp at hx1 hx8 hx19 hx20 hx21 hsp_r hx29_r
    subst hx1 hx8 hx19 hx20 hx21 hsp_r hx29_r; rfl]
  refine reaches_replace_from_2nd E.B.h_to_err (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  have hsl_lt64 : E.bs.length < 2 ^ 64 := by omega
  have hsl_pa := E.B.hpaErr; have hsl_sa := E.B.hsaErr
  sym_call (decode_varint_slice_atom_ok E.mErr (E.rb.sp - 224#64 + 8#64) E.dataPtr E.dq E.bs
    E.B.paErr E.B.saErr E.hpl hcodecs E.B.hwireErr)
  have hcs_sl : CalleeSavedPreserved _ _ := ‹_›
  have hs_sl := bmSavedRegs_after_call hs hcs_sl
  cases hdec_res : decodeVarint E.bs with
  | none =>
    unfold BmFullEnv.genPost; dsimp only [prostBytesMergeVecGenSpec]; rw [mergeBytes_of_decode_none hdec_res]
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun boxPtr => ?_
    refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun pad8 => ?_
    refine reaches_pull_pure_head2 fun hpad8 => ?_
    rw [ptsToU64_1_split32 (E.rb.sp - 224#64 + 8#64) (by omega)]
    have hsp16 : (E.rb.sp - 224#64) + 16#64 = (E.rb.sp - 224#64 + 8#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
    sym_steps
    refine reaches_bupd_from_2nd (sret24_at_sp8_to_uninit160 (E.rb.sp - 224#64) boxPtr 1#32 0#32 pad8 hpad8)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_from_2nd (slice16_to_uninit E.slicePtr E.dataPtr (BitVec.ofNat 64 E.bs.length))
      (by sep_frame; exact Entails.rfl) ?_
    sym_stack_free; sym_bind_regs rEnd
    exact Reaches.mono_pre (by sep_perm) (bm_err_ret_pack E (csp_of_epilogue (rEnd := rEnd) hs_sl))
  | some p =>
    obtain ⟨len, rest⟩ := p; dsimp only
    obtain ⟨_, hnlt, hsub_bv⟩ := decodeVarint_some_adv hdec_res (by omega)
    rw [ptsToU64_0_split32 (E.rb.sp - 224#64 + 8#64) (by omega)]
    refine reaches_replace_from_2nd
      (Entails.of_eq (ptsToU64_pair_eq E.slicePtr E.dataPtr (BitVec.ofNat 64 E.bs.length)).symm)
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_branch hlo
    · exact absurd (of_decide_eq_true hlo) hnlt
    · sym_steps to 0x0e0
      rw [hsub_bv, ptsToU64_pair_eq E.slicePtr]
      refine reaches_bupd_from_2nd
        (sret24_at_sp8_to_uninit160 (E.rb.sp - 224#64) len 0#32 0#32
          (leBytes64 (BitVec.ofNat 64 (E.bs.length - rest.length))) rfl)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_replace_from_2nd E.B.h_from_err (by sep_frame; exact Entails.rfl) ?_
      apply reaches_perm_from_2nd
        (bytes_merge_gen_after_varint_at_0e0 E len rest hbpp_bd hsl_bd hbs62 hdata_bd hdec_res hrt
          (bmSavedRegs_step hs_sl) rfl rfl rfl)
      dsimp only [BytesMergeSavedArea]; sep_perm

/-! ## 3. Unified Top-Level `prost_bytes_merge_vec_gen_atom_ok` (`P038`) -/

theorem prost_bytes_merge_vec_gen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mErr : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (oldCap : Nat)
    (heapIn : SepProp) (heapOk : Nat → SepProp) (heapErr : SepProp)
    (B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hslow : DecodeVarintSlowOk onExit pl ctx mErr) :
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (prostBytesMergeVecGenSpec mErr wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        oldCap heapIn heapOk heapErr) := by
  have hcode : ctx ⊢ CodeAtomLoaded prostBytesMergeVecAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hvfc := hpl.no_veneers prostBytesMergeVecAtom.id 0x0fc
  have hv39c := hpl.no_veneers prostBytesMergeVecAtom.id 0x39c
  have hsub_slow96 : 96 + mErr.mallocStackNeed ≤ prostBytesMergeSubStack mErr := by
    have := (prostBytesMergeSubStack_bounds mErr).2.2.1; omega
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [prostBytesMergeVecGenSpec]
  refine reaches_pull_pure_4 fun ⟨hx0_wt, hx1, hx2, hbs62⟩ => ?_
  subst hx1 hx2
  refine reaches_stack_bound (by sep_frame; exact Entails.rfl) fun hsp224 => ?_
  refine reaches_cursor_bounds (bufPtrPtr := rb.x2) (slicePtr := slicePtr) (dataPtr := dataPtr)
    (bs := bs) (by sep_frame; exact Entails.rfl) fun ⟨hbpp_bd, hsl_bd, hdata_bd⟩ => ?_
  sym_stack_alloc 224
  have hsp0_bd : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hsub_eq : 224 + prostBytesMergeSubStack mErr - 224 = prostBytesMergeSubStack mErr := by omega
  have hu0 : ptsToUninit (rb.sp - 224#64) 224 = ptsToUninit ((rb.sp - 224#64) + 0#64) (224 - 0) := by
    rw [BitVec.add_zero]
  rw [hsub_eq, hu0,
    uninit_split_at (rb.sp - 224#64) 0 160 224 (by omega) hsp0_bd,
    uninit_split_at (rb.sp - 224#64) 160 16 224 (by omega) hsp0_bd,
    uninit_split_at (rb.sp - 224#64) 176 16 224 (by omega) hsp0_bd,
    uninit_split_at (rb.sp - 224#64) 192 16 224 (by omega) hsp0_bd,
    BitVec.add_zero, show BitVec.ofNat 64 (192 + 16) = 208#64 from rfl]
  have hs0 : BytesMergeSavedRegs rb { rb with x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } :=
    ⟨rfl, rfl, CalleeSavedPreserved.refl _⟩
  let E : BmFullEnv (onExit := onExit) (pl := pl) ctx wt :=
    ⟨mErr, rb.x1, rb.x2, slicePtr, dataPtr, dq, oldBs, bs, oldCap,
      heapIn, heapOk, heapErr, B, rb, hsp, hsp224, hpl, hcode⟩
  sym_steps; sym_branch hbne_wt
  · have hwt_ne : wt ≠ .lengthDelimited := fun heq => by
      simp only [bne_iff_ne, ne_eq] at hbne_wt; exact hbne_wt ((wmask_ff_eq_two_iff hx0_wt).mpr heq)
    rw [mergeBytes_of_wt_ne bs hwt_ne]
    sym_open_inv [ProstBufCursorOwn] as ⟨_, _, _⟩
    have hu160 : ptsToUninit (rb.sp - 224#64) 160 = ptsToUninit ((rb.sp - 224#64) + 0#64) (160 - 0) := by
      rw [BitVec.add_zero]
    rw [hu160,
      uninit_split_at (rb.sp - 224#64) 0 8 160 (by omega) (by omega),
      uninit_split_at (rb.sp - 224#64) 8 8 160 (by omega) (by omega),
      uninit_split_at (rb.sp - 224#64) 16 1 160 (by omega) (by omega),
      uninit_split_at (rb.sp - 224#64) 17 1 160 (by omega) (by omega),
      uninit_split_at (rb.sp - 224#64) 18 38 160 (by omega) (by omega),
      BitVec.add_zero, show BitVec.ofNat 64 (18 + 38) = 56#64 from rfl]
    sym_steps to 0x0f8
    refine reaches_materialize_from_2nd (rb.sp - 224#64 + 18#64) 38 (by sep_frame; exact Entails.rfl) fun pad38 hpad38 => ?_
    have hcomb1 := ptsTo_append_at (rb.sp - 224#64 + 17#64) [BitVec.truncate 8 2#64] pad38 (by simp [hpad38])
    rw [show (rb.sp - 224#64 + 17#64) + BitVec.ofNat 64 [BitVec.truncate 8 2#64].length = rb.sp - 224#64 + 18#64 by
      change (rb.sp - 224#64 + 17#64) + 1#64 = _; rw [BitVec.add_assoc]; rfl] at hcomb1
    have hcomb2 := ptsTo_append_at (rb.sp - 224#64 + 16#64) [BitVec.truncate 8 rb.x0]
      ([BitVec.truncate 8 2#64] ++ pad38) (by simp [hpad38])
    rw [show (rb.sp - 224#64 + 16#64) + BitVec.ofNat 64 [BitVec.truncate 8 rb.x0].length = rb.sp - 224#64 + 17#64 by
      change (rb.sp - 224#64 + 16#64) + 1#64 = _; rw [BitVec.add_assoc]; rfl] at hcomb2
    have hcomb3 := ptsTo_append_at (rb.sp - 224#64 + 8#64) (leBytes64 0x8000000000000006#64)
      ([BitVec.truncate 8 rb.x0] ++ ([BitVec.truncate 8 2#64] ++ pad38)) (by simp [leBytes64, hpad38])
    rw [show (rb.sp - 224#64 + 8#64) + BitVec.ofNat 64 (leBytes64 0x8000000000000006#64).length = rb.sp - 224#64 + 16#64 by
      rw [show (leBytes64 0x8000000000000006#64).length = 8 by simp [leBytes64]]; rw [BitVec.add_assoc]; rfl] at hcomb3
    apply reaches_perm_from_2nd
      (bytes_merge_gen_err_from_at_f8 E dataPtr (BitVec.ofNat 64 bs.length)
        (leBytes64 0x8000000000000006#64 ++ ([BitVec.truncate 8 rb.x0] ++ ([BitVec.truncate 8 2#64] ++ pad38)))
        hvfc (by simp [leBytes64, hpad38])
        (prostKindNonOwning_of_word _ (by simp [hpad38]) (k := 6) (by decide) rfl) (bmSavedRegs_step hs0))
    dsimp only [BytesMergeSavedArea, E]
    refine Entails.trans (show _ ⊢
      (ptsTo (rb.sp - 224#64 + 8#64) .full (leBytes64 0x8000000000000006#64) ∗
        (ptsTo (rb.sp - 224#64 + 16#64) .full [BitVec.truncate 8 rb.x0] ∗
          (ptsTo (rb.sp - 224#64 + 17#64) .full [BitVec.truncate 8 2#64] ∗
            ptsTo (rb.sp - 224#64 + 18#64) .full pad38))) ∗ _ by sep_frame; exact Entails.rfl) ?_
    rw [hcomb1, hcomb2, hcomb3]; sep_perm
  · have hwt_eq : wt = .lengthDelimited := (wmask_ff_eq_two_iff hx0_wt).mp (by simpa using hbne_wt)
    subst hwt_eq
    sym_open_inv [ProstBufCursorOwn] as ⟨_, _, _⟩
    sym_steps; sym_branch hcbz_empty
    · have hbs_nil : bs = [] := by
        cases bs with
        | nil => rfl
        | cons b rest =>
          exfalso; have ht := congrArg BitVec.toNat (beq_iff_eq.mp hcbz_empty)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (b :: rest).length < 2 ^ 64)] at ht; simp at ht
      subst hbs_nil
      rw [mergeBytes_of_decode_none (rfl : decodeVarint [] = none)]
      have hu160 : ptsToUninit (rb.sp - 224#64) 160 = ptsToUninit ((rb.sp - 224#64) + 0#64) (160 - 0) := by
        rw [BitVec.add_zero]
      rw [hu160,
        uninit_split_at (rb.sp - 224#64) 0 8 160 (by omega) (by omega),
        uninit_split_at (rb.sp - 224#64) 8 8 160 (by omega) (by omega),
        uninit_split_at (rb.sp - 224#64) 16 40 160 (by omega) (by omega),
        BitVec.add_zero, show BitVec.ofNat 64 (16 + 40) = 56#64 from rfl]
      sym_steps to 0x0f8
      apply reaches_perm_from_2nd
        (bytes_merge_gen_err_word_at_f8 E dataPtr 0#64 0x8000000000000001#64 1 (by decide) (by decide)
          hvfc (bmSavedRegs_step hs0))
      dsimp only [BytesMergeSavedArea, E]; sep_perm
    · cases bs with
      | nil => exfalso; simp at hcbz_empty
      | cons b0 rest0 =>
        have hne : b0 :: rest0 ≠ [] := by simp
        have hbs_lt : (b0 :: rest0).length < 2 ^ 64 := by omega
        have hp0 : ptsTo dataPtr dq (b0 :: rest0) = (ptsTo dataPtr dq [b0] ∗ ptsTo (dataPtr + 1#64) dq rest0) := by
          simpa [BitVec.add_zero] using ptsTo_peel_at dataPtr dq 0 b0 rest0 (by omega) (by simp at hdata_bd ⊢; omega)
        conv => arg 3; rw [hp0]
        sym_steps; sym_branch hb0_br
        · refine reaches_replace_from_2nd (Entails.of_eq hp0.symm) (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_branch hhi10
          · have hge11 : 11 ≤ (b0 :: rest0).length := by
              have h := BitVec.lt_def.mp (of_decide_eq_true hhi10)
              simp only [BitVec.toNat_ofNat] at h; simp at hbs_lt ⊢; omega
            apply reaches_perm_from_2nd
              (bytes_merge_gen_slice_at_08c E hbpp_bd hsl_bd hbs62 hdata_bd ⟨hne, .inl hge11⟩
                hcodecs hrt (bmSavedRegs_step hs0) rfl rfl rfl rfl rfl)
            dsimp only [BytesMergeSavedArea, E]; sep_perm
          · obtain ⟨pLast, hpLast, hsplit⟩ := ptsTo_split_last_at_m1 dataPtr dq (b0 :: rest0) hne hbs_lt
            simp only [List.length_cons] at hpLast
            sym_steps to 0x084
            conv => arg 3; arg 2; arg 1; simp only [hpLast]
            refine reaches_replace_from_2nd (Entails.of_eq hsplit) (by sep_frame; exact Entails.rfl) ?_
            sym_steps; sym_branch hlast_br
            · refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm) (by sep_frame; exact Entails.rfl) ?_
              sym_steps
              refine reaches_replace_from_2nd
                (Entails.trans B.h_to_err
                  (pure_sepConj_intro_left (φ := mallocPhysCost 72 ≤ B.paErr ∧ mallocSlotsCost 72 ≤ B.saErr)
                    ⟨B.hpaErr, B.hsaErr⟩ Entails.rfl))
                (by sep_frame; exact Entails.rfl) ?_
              have hsr : (ptsToU64 slicePtr .full dataPtr ∗
                  ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length)) ⊢
                  SliceRefOwn slicePtr dataPtr (rest0.length + 1) := Entails.rfl
              refine reaches_replace_from_2nd hsr (by sep_frame; exact Entails.rfl) ?_
              sym_call (hslow rb.x2 slicePtr dataPtr .full dq (b0 :: rest0) B.paErr B.saErr)
              have hcs_slow : CalleeSavedPreserved _ _ := ‹_›
              have hs_pre : BytesMergeSavedRegs rb (callPreRegs hcs_slow) := bmSavedRegs_step hs0
              have hs_slow := bmSavedRegs_after_call hs_pre hcs_slow
              dsimp only [DecodeVarintSlowPost]
              cases hvs : varintSlow (b0 :: rest0) with
              | some vk =>
                obtain ⟨len, k⟩ := vk
                obtain ⟨_, _, hdec_ok⟩ := (varintSlow_some_iff (b0 :: rest0) len k).mp hvs
                dsimp only [SliceRefOwn]
                refine reaches_pull_pure_after_sb fun ⟨hr0, hr1⟩ => ?_
                refine reaches_pull_pure_from_2nd
                  (P := mallocPhysCost 72 ≤ B.paErr ∧ mallocSlotsCost 72 ≤ B.saErr)
                  (by sep_frame; exact Entails.rfl) fun _ => ?_
                conv => arg 3; arg 2; arg 1; simp only [hr0, hr1]
                refine reaches_replace_from_2nd B.h_from_err (by sep_frame; exact Entails.rfl) ?_
                sym_steps to 0x0e0
                set rest := (b0 :: rest0).drop k with hrest_def
                have hdlen : rest.length = (b0 :: rest0).length - k := by rw [hrest_def]; exact List.length_drop
                have hk_diff : (b0 :: rest0).length - rest.length = k := by rw [hdlen]; omega
                rw [← hdlen, ← hk_diff]
                apply reaches_perm_from_2nd
                · exact bytes_merge_gen_after_varint_at_0e0 E len rest hbpp_bd hsl_bd hbs62 hdata_bd hdec_ok
                    hrt (bmSavedRegs_step hs_slow) rfl rfl rfl
                · dsimp only [BytesMergeSavedArea, E]; sep_perm
              | none =>
                rw [mergeBytes_of_decode_none (decodeVarint_none_of_varintSlow_none hvs)]
                dsimp only [SliceRefOwn]
                refine reaches_pull_exists_from_2nd (by sep_frame; exact Entails.rfl) fun padBs => ?_
                refine reaches_pull_pure_head2 fun ⟨hr0, hpadBs⟩ => ?_
                refine reaches_replace_from_2nd
                  (prostDecodeErr0Own_of_inner mErr.Block _ _ (prostKindNonOwning_of_word padBs hpadBs (k := 1) (by omega) rfl))
                  (by sep_frame; exact Entails.rfl) ?_
                refine reaches_bupd_from_2nd (slice16_to_uninit slicePtr _ _) (by sep_frame; exact Entails.rfl) ?_
                conv => arg 3; arg 2; arg 1; simp only [hr0]
                sym_steps; sym_stack_free; sym_bind_regs rEnd
                exact Reaches.mono_pre (by sep_perm) (bm_err_ret_pack E (csp_of_epilogue (rEnd := rEnd) hs_slow))
            · refine reaches_replace_from_2nd (Entails.of_eq hsplit.symm) (by sep_frame; exact Entails.rfl) ?_
              apply reaches_perm_from_2nd
                (bytes_merge_gen_slice_at_08c E hbpp_bd hsl_bd hbs62 hdata_bd
                  ⟨hne, .inr (by simpa [signExtend32_ze64_bit31] using hlast_br)⟩
                  hcodecs hrt (bmSavedRegs_step hs0) rfl rfl rfl rfl rfl)
              dsimp only [BytesMergeSavedArea, E]; sep_perm
        · have hdec1 := decodeVarint_1byte_ok rest0 (by simpa [signExtend64_bit63] using hb0_br)
          obtain ⟨hsub1, hk1⟩ := cursor_adv1 b0 rest0 hbs_lt
          simp only [List.length_cons] at hsub1
          refine reaches_replace_from_2nd
            (Entails.of_eq (ptsToU64_pair_eq slicePtr dataPtr (BitVec.ofNat 64 (b0 :: rest0).length)).symm)
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x0e0
          refine reaches_replace_from_2nd (Entails.of_eq hp0.symm) (by sep_frame; exact Entails.rfl) ?_
          rw [hsub1, ptsToU64_pair_eq slicePtr,
            show dataPtr + 1#64 = dataPtr + BitVec.ofNat 64 ((b0 :: rest0).length - rest0.length) by rw [hk1]]
          apply reaches_perm_from_2nd
          · exact bytes_merge_gen_after_varint_at_0e0 E (b0.signExtend 64) rest0 hbpp_bd hsl_bd hbs62 hdata_bd hdec1
              hrt (bmSavedRegs_step hs0) rfl rfl rfl
          · dsimp only [BytesMergeSavedArea, E]; sep_perm

/-! ## 4. `MallocngIface` Instantiation `prost_bytes_merge_vec_atom_ok` (`P038`) -/

private theorem entails_pull_exists {α : Type} {P Q : SepProp} {Φ : α → SepProp}
    (h : ∀ a, P ∗ Φ a ⊢ Q) : P ∗ (∃ₛ a, Φ a) ⊢ Q := by
  rw [AtomSep.sepConj_comm, AtomSep.sepExists_sepConj_left]
  exact AtomSep.sepExists_elim fun a => Entails.trans (by rw [AtomSep.sepConj_comm]; exact Entails.rfl) (h a)

private theorem pack_mheap_ex {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {pa sa paMin saMin : Nat} (hpa : paMin ≤ pa) (hsa : saMin ≤ sa) :
    m.Heap pa sa ⊢ ∃ₛ p s : Nat, ⌜paMin ≤ p ∧ saMin ≤ s⌝ ∗ m.Heap p s := by
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl

private theorem bmDropStep_of_mallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (fnDropEven dataVal slicePtr : BitVec 64)
    (len paCur saCur paMin saMin : Nat)
    (hpa_min : paMin ≤ paCur + freePhysRefund (len + 0)) (hsa_min : saMin ≤ saCur)
    (hdrop : AbiCallOk onExit fnDropEven ctx
      (promotableEvenDropInlineCallSpec m.Heap m.Block (48 + m.freeStackNeed)
        dataVal slicePtr len 0 paCur saCur)) :
    AbiCallOk onExit fnDropEven ctx
      (bmEvenDropStepSpec (m.Heap paCur saCur)
        (∃ₛ pa sa : Nat, ⌜paMin ≤ pa ∧ saMin ≤ sa⌝ ∗ m.Heap pa sa)
        m.Block (prostBytesMergeSubStack m) dataVal slicePtr len 0) :=
  AbiCallOk.conseq (prostBytesMergeSubStack_bounds m).2.2.2.2.2.1
    (fun _ => by
      dsimp only [bmEvenDropStepSpec, promotableEvenDropInlineCallSpec]
      apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h6, h5, h7, h8, h9⟩ Entails.rfl)
    (fun _ _ => pack_mheap_ex m hpa_min hsa_min)
    hdrop

/-- `0-sorry` layout-independent `AbiCallOk` contract for
`prost::encoding::bytes::merge::<Vec<u8>, &mut &[u8]>` (`prostBytesMergeVecAtom`, `P038`, `248i`). -/
theorem prost_bytes_merge_vec_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (prostBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        physAvail slotsAvail) := by
  let maxCap := Nat.max 72 (2 * bs.length)
  let stepPhys := bytesMergeStepPhys maxCap
  let heapOut : SepProp :=
    ∃ₛ pa sa : Nat, ⌜physAvail - 2 * stepPhys ≤ pa ∧ slotsAvail - 72 ≤ sa⌝ ∗ m.Heap pa sa
  have hm72_phys : mallocPhysCost 72 ≤ stepPhys := mallocPhysCost_le_stepPhys (Nat.le_max_left _ _)
  have hm72_slots : mallocSlotsCost 72 ≤ 32 := mallocSlotsCost_le_32 72
  obtain ⟨_, _, vtEven, fnDropEven, _, hvt_even, _, hfrom_even, _, hdrop_even⟩ :=
    hwire.bytes_empty_and_even
  intro rb cap hsp hstack
  dsimp only [prostBytesMergeVecSpec]
  refine Reaches.mono_pre (show _ ⊢
      ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
        bs.length < 2 ^ 62 ∧ maxCap ≤ MAX_MALLOC_REQ ∧
        2 * stepPhys ≤ physAvail ∧ 72 ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        RustVecU8Own m.Block vecPtr .full oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
        ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0_wt, hx1, hx2, hbs62, hmax, hpa_in, hsa_in⟩ => ?_
  have hvec_eq : RustVecU8Own m.Block vecPtr .full oldBs =
      ∃ₛ oldCap, BmVecCapOwn m.Block vecPtr .full oldCap oldBs := by unfold RustVecU8Own BmVecCapOwn; rfl
  refine Reaches.mono_pre (show _ ⊢
      (∃ₛ oldCap, BmVecCapOwn m.Block vecPtr .full oldCap oldBs) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
        ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail) by rw [← hvec_eq]; sep_perm) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine Reaches.exists_left fun oldCap => ?_
  let B : BytesMergeBackend ctx m wt vecPtr oldCap bs
      (m.Heap physAvail slotsAvail) (fun _ => heapOut) heapOut := {
    paErr := physAvail, saErr := slotsAvail, hpaErr := by omega, hsaErr := by omega
    hwireErr := hwire, h_to_err := Entails.rfl, h_from_err := Entails.rfl
    h_err_out := fun _ _ hpa hsa => pack_mheap_ex m (by omega) (by omega)
    h_zero_heap := pack_mheap_ex m (by omega) (by omega)
    pos_plan := fun _ len rest hdec hlen_ne hlen_le => by
      obtain ⟨_, hrest_drop⟩ := drop_offset_of_decodeVarint_some hdec
      have hr_le : rest.length ≤ bs.length := by rw [hrest_drop, List.length_drop]; omega
      have hlen_pos : 1 ≤ len.toNat := by
        by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
      have hlen_maxCap : len.toNat ≤ maxCap := Nat.le_trans (by omega : len.toNat ≤ 2 * bs.length) (Nat.le_max_right _ _)
      have h2len_maxCap : 2 * len.toNat ≤ maxCap := Nat.le_trans (by omega : 2 * len.toNat ≤ 2 * bs.length) (Nat.le_max_right _ _)
      have hlen_max : len.toNat ≤ MAX_MALLOC_REQ := Nat.le_trans hlen_maxCap hmax
      have hpa1_cost : mallocPhysCost len.toNat ≤ stepPhys := mallocPhysCost_le_stepPhys hlen_maxCap
      have hsa1_cost : mallocSlotsCost len.toNat ≤ 32 := mallocSlotsCost_le_32 _
      let pa1 := physAvail - mallocPhysCost len.toNat
      let sa1 := slotsAvail - mallocSlotsCost len.toNat
      have halloc_step : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
          (bmAllocStepSpec m.Block (prostBytesMergeSubStack m) len.toNat
            (m.Heap physAvail slotsAvail) (fun _ => m.Heap pa1 sa1)) := by
        refine abiCallOk_conseq_with_pre (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
          (by dsimp only [bmAllocStepSpec, rdlAllocSpec]; have := (prostBytesMergeSubStack_bounds m).2.1; omega)
          (φ := fun rb' => rb'.x0 = BitVec.ofNat 64 len.toNat ∧ rb'.x1 = 1#64)
          (fun _ => AtomSep.sepConj_elim_left _ _)
          (fun rb' hrb' => by
            dsimp only [bmAllocStepSpec, rdlAllocSpec]; apply pure_sepConj_elim_left; intro _
            have hx0_n : rb'.x0.toNat = len.toNat := by
              rw [hrb'.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len.toNat < 2 ^ 64)]
            rw [hx0_n, show rb'.x1.toNat = 1 by rw [hrb'.2]; rfl]
            exact pure_sepConj_intro_left ⟨hlen_pos, hlen_max, by omega, hlen_pos, by omega, by omega⟩ Entails.rfl)
          (fun rb' _ hrb' => by
            dsimp only [bmAllocStepSpec, rdlAllocSpec, pa1, sa1]
            rw [show rb'.x0.toNat = len.toNat by
              rw [hrb'.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len.toNat < 2 ^ 64)]]
            exact pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ => pure_sepConj_intro_left ⟨h1, h2, h4⟩ Entails.rfl)
      exact {
        vtEven := vtEven, fnDropEven := fnDropEven, hvt_even := hvt_even, hfrom_even := hfrom_even
        heapMid1 := fun _ => m.Heap pa1 sa1, halloc_step := halloc_step
        append_ops := fun allocPtr _ _ _ => by
          by_cases hlt : oldCap < len.toNat
          · have hnew_le : rawVecGrowCapGen 1 oldCap len.toNat ≤ maxCap :=
              rawVecGrowCapGen_le_of_bounds (by omega) (by omega)
                (Nat.le_trans (by decide : rawVecMinNonZeroCap 1 ≤ 72) (Nat.le_max_left _ _))
            have hnew63 : rawVecGrowCapGen 1 oldCap len.toNat < 2 ^ 63 := by
              have : MAX_MALLOC_REQ < 2 ^ 63 := by unfold MAX_MALLOC_REQ; decide
              omega
            let newCap := rawVecGrowCapGen 1 oldCap len.toNat
            let pa2 := if oldCap = 0 then pa1 - mallocPhysCost newCap
              else pa1 - reallocPhysCost (1 * newCap) + freePhysRefund (1 * oldCap)
            let sa2 := if oldCap = 0 then sa1 - mallocSlotsCost newCap
              else sa1 - reallocSlotsCost (1 * newCap)
            have hpa2_ge : physAvail - 2 * stepPhys ≤ pa2 := by
              dsimp only [pa2, pa1, newCap]; split
              · have := mallocPhysCost_le_stepPhys hnew_le; omega
              · rw [Nat.one_mul]; have := reallocPhysCost_le_stepPhys hnew_le; omega
            have hsa2_ge : slotsAvail - 72 ≤ sa2 := by
              dsimp only [sa2, sa1, newCap]; split
              · have := mallocSlotsCost_le_32 (rawVecGrowCapGen 1 oldCap len.toNat); omega
              · rw [Nat.one_mul]; have := reallocSlotsCost_le_36 (rawVecGrowCapGen 1 oldCap len.toNat); omega
            exact .grow hlt hnew63 (m.Heap pa2 sa2)
              (fun oldPtr hvec16 _ holdNe _ =>
                bmReserveStep_of_mallocng m vecPtr oldPtr oldCap len.toNat maxCap pa1 sa1
                  hlt h2len_maxCap hmax (Nat.le_max_left _ _) hvec16 holdNe (by omega) (by omega)
                  hpl halloc hrt hm)
              (bmDropStep_of_mallocng m fnDropEven (allocPtr ||| 1#64) (allocPtr + len)
                len.toNat pa2 sa2 (physAvail - 2 * stepPhys) (slotsAvail - 72) (by omega) hsa2_ge
                (hdrop_even (allocPtr ||| 1#64) (allocPtr + len) len.toNat 0 pa2 sa2))
          · exact .fits (by omega)
              (bmDropStep_of_mallocng m fnDropEven (allocPtr ||| 1#64) (allocPtr + len)
                len.toNat pa1 sa1 (physAvail - 2 * stepPhys) (slotsAvail - 72) (by omega) (by omega)
                (hdrop_even (allocPtr ||| 1#64) (allocPtr + len) len.toNat 0 pa1 sa1))
      }
  }
  have hgen := prost_bytes_merge_vec_gen_atom_ok m wt vecPtr bufPtrPtr slicePtr dataPtr dq
    oldBs bs oldCap (m.Heap physAvail slotsAvail) (fun _ => heapOut) heapOut B
    hpl hcodecs hrt hslow rb cap hsp hstack
  dsimp only [prostBytesMergeVecGenSpec] at hgen
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hgen)
  · exact Entails.trans
      (pure_sepConj_intro_left
        (φ := BitVec.truncate 8 rb.x0 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧ bs.length < 2 ^ 62)
        ⟨hx0_wt, hx1, hx2, hbs62⟩ Entails.rfl)
      (by sep_perm)
  · intro pc'
    refine sepConj_mono_right _ (AtomSep.sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    cases mergeBytes wt bs with
    | none =>
      dsimp only [heapOut]
      repeat rw [← AtomSep.sepConj_assoc]
      refine entails_pull_exists fun pa => entails_pull_exists fun sa => ?_
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      sep_perm
    | some p =>
      obtain ⟨valBs, bs'⟩ := p; dsimp only [heapOut]
      apply pure_sepConj_elim_left; intro hx0'
      repeat rw [← AtomSep.sepConj_assoc]
      refine entails_pull_exists fun pa => entails_pull_exists fun sa => ?_
      rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hpa_o, hsa_o⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      refine pure_sepConj_intro_left ⟨hx0', hpa_o, hsa_o⟩ ?_
      sep_rw [bmVecCapOwn_to_own (block := m.Block) (hdrPtr := vecPtr) (bs := valBs)]; sep_perm

end LibsignalBinary.Proofs.Protocol.CodecsProst12
