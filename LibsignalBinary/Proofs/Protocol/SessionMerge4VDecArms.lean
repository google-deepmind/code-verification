/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.IPM -- proof-setup: allow-public-import
public import ProofLib.VDec.V2 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge4a
import GeneratedLean.VDec.SessionStructMergeFieldDecomp

/-!
# VDec V2 Simple (`int32`/`bytes`) & Chain (`sender_chain`/`receiver_chains`) Arms (`SessionMerge4VDecArms`)

Proves tags `1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 15` of `SessionStructure::merge_field` over
`GeneratedLean.VDec.SessionStructMergeFieldDecomp` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4VDecArms

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt RegLoc AbiVal fnSpecAt_of_abiCallOk_ofAbiSpec)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add length_leBytes64 pure_sepConj_intro_left sepExists_intro
  sepConj_mono_left sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalProtoCodec (WireType mergeBytes)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn ProstKindNonOwning ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueVecMkSpec freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.AllocGrow (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (reloc_protoChain)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP emptyChain mergeInt32
  mergeChain mergeLengthDelimited mergeSessionStructureField)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ssMaxVecLen optChainMkLen
  ProstDecodeErrLeOwn prostDecodeErrLe_of_err0 prostDecodeErrLe_peek_nz
  prostKindNonOwning_of_word protoChainSliceOwn_append)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Protocol.SessionMerge3 (chain_merge_unified_ok)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (relocAny_chainSlice
  leBytes128_of_len16 leBytes64_of_len8 split_bytes_104 ptsTo_chunks_104 uninit_chunks_104
  madd_104_eq)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (ChainCapMode ProtoChainModeOwn
  protoChainModeOwn_to_own pack_empty_chain_fresh genDelimitedCost
  uSubInt32MergeSpec uSubBytesMergeSpec uGrow104FreshSpec uGrow104GrowSpec uChainMergeSpec
  ProtoMergeEnv)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (pack_session_structure add_off_bound)
open LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase (g0 g1 g2 g3 g4 g5
  ssCfg ssTarget checkCall_ss ssCfg_symAddr_18 SSCtx
  ptsTo_forget_u64 ptsTo_forget_bytes ptsTo_forget_cursor
  uninit152_split_8_144 uninit152_split_104_48 uninit48_split_8_1_1_38 ptsTo_join_wt_pad38
  ro_cst16_off0_extract err0_peek_nz bv_zext32_trunc8 bv_zext32_trunc32
  cap_add1_ne_zero slt_one_eq_true_iff rustVecU8Own_unfold wt_eq_lengthDelimited_of_ne
  u_dealloc_err_ok u_drop_vec_mk_err_ok uErrFromSpec u_err_from_ok
  ss_b105_ok ss_b104_err_le2 ss_b104_err_err0 ss_b103_err_le2 ss_b72_err_le2)
open GeneratedLean.VDec.SessionStructMergeFieldDecomp (sessionStructMergeFieldMachCFG)

attribute [local irreducible] ProtoMergeEnv.chainSubStack ProtoMergeEnv.ssSubStack

set_option hygiene false in
local macro "v2_call_ss" c:ident sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max " stack " hst:tactic : tactic => `(tactic| (
  have hle_tmp : ($abi).stackNeed ≤ ($c).E.ssSubStack ($c).depth := ?_
  swap
  $hst
  have hchk_tmp := checkCall_ss pl (mcs := ($c).E.ssSubStack ($c).depth) (sym := $sym) (aLocs := $aLocs) (rLocs := $rLocs) (st := ($abi).stackNeed) (by decide) hle_tmp
  have hcal_spec_tmp : _ ⊢ FnSpecAt onExit (ssTarget pl $sym)
      (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi) :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (onExit := onExit) { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $hok
  dsimp only [ssTarget, sessionStructMergeFieldMachCFG] at hcal_spec_tmp
  iDestruct (hcal_spec_tmp) with [#hctx] as #hcal_tmp
  wp_call (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi)
  clear hle_tmp hchk_tmp hcal_spec_tmp
  dsimp only [CallSpec.ofAbiSpec, g0, g1, g2, g3, g4, g5, CallSig.regsOfVals, RegLoc.write, AbiVal.as64, AtomSep.ABI.V2.writeGpr8]))

/-! ## 1. All 9 Simple Scalar (`int32`) & Bytes Arms -/

section SimpleArms
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (c : SSCtx onExit pl ctx)

private theorem ss_b10_err_err0 (t : Nat) (errPtr mPtr fPtr : BitVec 64)
    (sd : ProtoSessionData) (errP errS : Nat) (hres : c.res = none) (ht : t < 2)
    (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own c.E.Block errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 10 [.i64 mPtr, .i64 fPtr] := by
  iStart as [#hctx [hab0 [hab8 [hsd [hbuf [hsl [hdata [herr0 hheap]]]]]]]]
  wp_steps; wp_jump
  iApply (ss_b104_err_err0 c t errPtr mPtr _ fPtr _ sd errP errS hres ht hpa hsa); iFrame!

private theorem ss_b47_err_err0 (t : Nat) (errPtr mPtr fPtr : BitVec 64)
    (sd : ProtoSessionData) (errP errS : Nat) (hres : c.res = none) (ht : t < 2)
    (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own c.E.Block errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 47 [.i64 mPtr, .i64 fPtr] := by
  iStart as [#hctx [hab0 [hab8 [hsd [hbuf [hsl [hdata [herr0 hheap]]]]]]]]
  wp_steps; wp_jump
  iApply (ss_b104_err_err0 c t errPtr mPtr _ fPtr _ sd errP errS hres ht hpa hsa); iFrame!

private theorem ss_b103_err_err0 (t : Nat) (errPtr mPtr fPtr : BitVec 64)
    (sd : ProtoSessionData) (errP errS : Nat) (hres : c.res = none) (ht : t < 2)
    (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own c.E.Block errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 103 [.i64 mPtr, .i64 fPtr] := by
  iStart as [#hctx [hab0 [hab8 [hsd [hbuf [hsl [hdata [herr0 hheap]]]]]]]]
  iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 errPtr) with [herr0] as herr
  iApply (ss_b103_err_le2 c t errPtr mPtr fPtr sd errP errS hres ht hpa hsa); iFrame!

private theorem ss_b72_err_err0 (t : Nat) (errPtr mPtr fPtr : BitVec 64)
    (sd : ProtoSessionData) (errP errS : Nat) (hres : c.res = none) (ht : t < 2)
    (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own c.E.Block errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 72 [.i64 mPtr, .i64 fPtr] := by
  iStart as [#hctx [hab0 [hab8 [hsd [hbuf [hsl [hdata [herr0 hheap]]]]]]]]
  iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 errPtr) with [herr0] as herr
  iApply (ss_b72_err_le2 c t errPtr mPtr fPtr sd errP errS hres ht hpa hsa); iFrame!

set_option hygiene false in
local macro "ss_int32_arm" tagN:num fldHyp:ident fldAddr:term:max fldVal:term:max fldUpd:term:max errThm:ident : tactic => `(tactic| (
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  have hfp : c.E.ssFieldP c.depth sd $tagN wt c.bs = c.E.errP := rfl
  have hfs : c.E.ssFieldS c.depth sd $tagN wt c.bs = c.E.errS := rfl
  rw [hfp] at hpa hpout; rw [hfs] at hsa hsout
  have hstk : 192 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.1 c.stack_bounds.1
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  dsimp only [SessionStructureOwn]
  iDestruct hsd as [%h344 [hf0 [hf1 [hf2 [hf3 [hf4 [hf5 [hf6 [hf7 [hf8 [hf9 [hf10 [hf11 hf12]]]]]]]]]]]]]
  wp_steps
  v2_call_ss c 8 g3 g1
    (c.int32MergeSpec wt $fldAddr $fldVal c.bs paCur saCur)
    (c.E.sub_int32_merge_ok wt $fldAddr c.bufPtrPtr c.slicePtr c.dataPtr c.dq $fldVal c.bs c.bs paCur saCur)
    stack (dsimp [SSCtx.int32MergeSpec, uSubInt32MergeSpec]; exact hstk)
  iSplitL [$fldHyp hcur hdata hheap]
  · dsimp only [SSCtx.int32MergeSpec, uSubInt32MergeSpec]
    iSplitL []; · iPureIntro; exact ⟨bv_zext32_trunc8 x2 hx2, rfl, rfl, add_off_bound h344 (by decide), Nat.le_refl _, by simp, hbs_cap, hbnd, hpa, hsa⟩
    simp only [Nat.sub_self, BitVec.add_zero]; iFrame!
  iIntros %r0 hpost
  dsimp only [SSCtx.int32MergeSpec, uSubInt32MergeSpec]
  rcases hm : mergeInt32 wt c.bs with _ | ⟨v', bs'⟩
  · simp only [hm]
    iDestruct hpost as [hfv [hbuf [hsl [hdata [herr0 hheap]]]]]
    iDestruct (err0_peek_nz c.E.Block r0) with [herr0] as [%hnz herr0]
    wp_steps; wp_branch hz
    · exfalso; exact hnz (by simpa using hz)
    · iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
      wp_steps; wp_jump
      iApply ($errThm c 0 r0 _ _ sd (paCur - c.E.err72P) (saCur - c.E.err72S)
        (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl)
        (by decide) (by omega) (by omega))
      iSplitL []; · iExact #hctx
      iSplitL [hab0]; · dsimp only [ptsToU64]; iExact hab0
      iSplitL [hab8]; · iExact hab8
      iSplitR [hbuf hsl hdata herr0 hheap]
      · iApply (pack_session_structure c.E.Block c.selfPtr sd h344); iFrame!
      iFrame!
  · simp only [hm]
    iDestruct hpost as [%hp [hfv [hcur [hdata hheap]]]]
    obtain ⟨hr0, _, _⟩ := hp; subst hr0
    wp_steps; wp_branch hz
    · iApply (ss_b105_ok c ($fldUpd v') bs' paCur saCur
        (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl) (by omega) (by omega))
      iSplitL []; · iExact #hctx
      iSplitL [hab]; · iExact hab
      iSplitR [hcur hdata hheap]
      · iApply (pack_session_structure c.E.Block c.selfPtr ($fldUpd v') h344); iFrame!
      iFrame!
    · exfalso; simp at hz))

set_option hygiene false in
local macro "ss_bytes_arm" tagN:num fldHyp:ident fldAddr:term:max fldVal:term:max fldUpd:term:max errApply:tactic : tactic => `(tactic| (
  have hfp : c.E.ssFieldP c.depth sd $tagN wt c.bs = c.E.bytesP wt c.bs := rfl
  have hfs : c.E.ssFieldS c.depth sd $tagN wt c.bs = c.E.bytesS wt c.bs := rfl
  rw [hfp] at hpa hpout; rw [hfs] at hsa hsout
  have hstk : 224 + (176 + c.E.allocStack) ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.1 c.stack_bounds.1
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  dsimp only [SessionStructureOwn]
  iDestruct hsd as [%h344 [hf0 [hf1 [hf2 [hf3 [hf4 [hf5 [hf6 [hf7 [hf8 [hf9 [hf10 [hf11 hf12]]]]]]]]]]]]]
  wp_steps
  v2_call_ss c 7 g3 g1
    (c.bytesMergeSpec wt $fldAddr $fldVal c.bs paCur saCur)
    (c.E.sub_bytes_merge_ok wt $fldAddr c.bufPtrPtr c.slicePtr c.dataPtr c.dq $fldVal c.bs c.bs paCur saCur)
    stack (dsimp [SSCtx.bytesMergeSpec, uSubBytesMergeSpec]; exact hstk)
  iSplitL [$fldHyp hcur hdata hheap]
  · dsimp only [SSCtx.bytesMergeSpec, uSubBytesMergeSpec]
    iSplitL []; · iPureIntro; exact ⟨bv_zext32_trunc8 x2 hx2, rfl, rfl, Nat.le_refl _, by simp, hbs_cap, hbnd, hpa, hsa⟩
    simp only [Nat.sub_self, BitVec.add_zero]; iFrame!
  iIntros %r0 hpost
  dsimp only [SSCtx.bytesMergeSpec, uSubBytesMergeSpec]
  rcases hm : mergeBytes wt c.bs with _ | ⟨v', bs'⟩
  · simp only [hm]
    iDestruct hpost as [hfv [hbuf [hsl [hdata [herr0 hheap]]]]]
    iDestruct (err0_peek_nz c.E.Block r0) with [herr0] as [%hnz herr0]
    wp_steps; wp_branch hz
    · exfalso; exact hnz (by simpa using hz)
    · iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
      wp_steps; wp_jump
      $errApply
      iSplitL []; · iExact #hctx
      iSplitL [hab0]; · dsimp only [ptsToU64]; iExact hab0
      iSplitL [hab8]; · iExact hab8
      iSplitR [hbuf hsl hdata herr0 hheap]
      · iApply (pack_session_structure c.E.Block c.selfPtr sd h344); iFrame!
      iFrame!
  · simp only [hm]
    iDestruct hpost as [%hp [hfv [hcur [hdata hheap]]]]
    obtain ⟨hr0, _, _⟩ := hp; subst hr0
    wp_steps; wp_branch hz
    · iApply (ss_b105_ok c ($fldUpd v') bs' (paCur - c.E.bytesP wt c.bs) (saCur - c.E.bytesS wt c.bs)
        (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl) (by omega) (by omega))
      iSplitL []; · iExact #hctx
      iSplitL [hab]; · iExact hab
      iSplitR [hcur hdata hheap]
      · iApply (pack_session_structure c.E.Block c.selfPtr ($fldUpd v') h344); iFrame!
      iFrame!
    · exfalso; simp at hz))

theorem ss_arm_tag1_b2 (wt : WireType) (x2 : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 1 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 1 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 1 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 1 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 1 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 2 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr] := by
  ss_int32_arm 1 hf9 (c.selfPtr + 0x148#64) sd.sessionVersion (fun v' => { sd with sessionVersion := v' }) ss_b103_err_err0

theorem ss_arm_tag5_b6 (wt : WireType) (x2 : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 5 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 5 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 5 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 5 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 5 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 6 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr] := by
  ss_int32_arm 5 hf10 (c.selfPtr + 0x14c#64) sd.previousCounter (fun v' => { sd with previousCounter := v' }) ss_b10_err_err0

theorem ss_arm_tag10_b45 (wt : WireType) (x2 : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 10 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 10 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 10 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 10 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 10 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 45 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr] := by
  ss_int32_arm 10 hf11 (c.selfPtr + 0x150#64) sd.remoteRegistrationId (fun v' => { sd with remoteRegistrationId := v' }) ss_b47_err_err0

theorem ss_arm_tag11_b43 (wt : WireType) (x2 : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 11 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 11 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 11 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 11 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 11 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 43 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr] := by
  ss_int32_arm 11 hf12 (c.selfPtr + 0x154#64) sd.localRegistrationId (fun v' => { sd with localRegistrationId := v' }) ss_b72_err_err0

theorem ss_arm_tag2_b26 (wt : WireType) (x2 : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 2 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 2 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 2 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 2 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 2 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 26 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr] := by
  ss_bytes_arm 2 hf0 c.selfPtr sd.localIdentityPublic (fun v' => { sd with localIdentityPublic := v' })
    (iApply (ss_b72_err_err0 c 0 r0 _ _ sd (paCur - c.E.bytesP wt c.bs + c.E.errPushP) (saCur - c.E.bytesS wt c.bs + c.E.errPushS)
      (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl) (by decide) (by omega) (by omega)))

theorem ss_arm_tag3_b24 (wt : WireType) (x2 : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 3 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 3 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 3 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 3 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 3 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 24 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr] := by
  ss_bytes_arm 3 hf1 (c.selfPtr + 0x18#64) sd.remoteIdentityPublic (fun v' => { sd with remoteIdentityPublic := v' })
    (iApply (ss_b47_err_err0 c 0 r0 _ _ sd (paCur - c.E.bytesP wt c.bs + c.E.errPushP) (saCur - c.E.bytesS wt c.bs + c.E.errPushS)
      (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl) (by decide) (by omega) (by omega)))

theorem ss_arm_tag4_b21 (wt : WireType) (x2 : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 4 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 4 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 4 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 4 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 4 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 21 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr] := by
  ss_bytes_arm 4 hf2 (c.selfPtr + 0x30#64) sd.rootKey (fun v' => { sd with rootKey := v' })
    (iApply (ss_b104_err_err0 c 0 r0 _ _ _ _ sd (paCur - c.E.bytesP wt c.bs + c.E.errPushP) (saCur - c.E.bytesS wt c.bs + c.E.errPushS)
      (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl) (by decide) (by omega) (by omega)))

theorem ss_arm_tag13_b4 (wt : WireType) (x2 : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 13 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 13 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 13 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 13 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 13 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 4 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr] := by
  ss_bytes_arm 13 hf4 (c.selfPtr + 0x60#64) sd.aliceBaseKey (fun v' => { sd with aliceBaseKey := v' })
    (iApply (ss_b104_err_err0 c 0 r0 _ _ _ _ sd (paCur - c.E.bytesP wt c.bs + c.E.errPushP) (saCur - c.E.bytesS wt c.bs + c.E.errPushS)
      (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl) (by decide) (by omega) (by omega)))

theorem ss_arm_tag15_b8 (wt : WireType) (x2 : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 15 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 15 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 15 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 15 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 15 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 8 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr] := by
  ss_bytes_arm 15 hf5 (c.selfPtr + 0x78#64) sd.pqRatchetState (fun v' => { sd with pqRatchetState := v' })
    (iApply (ss_b10_err_err0 c 0 r0 _ _ sd (paCur - c.E.bytesP wt c.bs + c.E.errPushP) (saCur - c.E.bytesS wt c.bs + c.E.errPushS)
      (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl) (by decide) (by omega) (by omega)))

end SimpleArms

/-! ## 2. Tag 6 (`sender_chain`, `B11..B14`) & Tag 7 (`receiver_chains`, `B28..B36, B49..B54, B150`) -/

private theorem opt_chain_none_to_init104 (p : BitVec 64) (tail : List (BitVec 8)) (ht : tail.length = 96) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
        ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 24) := by
  have h104 : (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 vecNoneNicheWord ++ tail) := by
    rw [ptsTo_append (by rw [length_leBytes64, ht]; decide), length_leBytes64]; rfl
  rw [h104]
  have hu := AtomSep.ptsTo_uninit_of_full p (leBytes64 vecNoneNicheWord ++ tail)
  rw [List.length_append, length_leBytes64, ht] at hu
  have hsp : ptsToUninit p 104 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 24) := by
    rw [ptsToUninit_add (addr := p) (m := 80) (n := 24) (by decide),
        ptsToUninit_add (addr := p) (m := 64) (n := 16) (by decide),
        ptsToUninit_add (addr := p) (m := 48) (n := 16) (by decide),
        ptsToUninit_add (addr := p) (m := 32) (n := 16) (by decide),
        ptsToUninit_add (addr := p) (m := 16) (n := 16) (by decide)]
    simp only [sepConj_assoc]
  rwa [hsp] at hu

private theorem uninit104_to_init_chunks (p : BitVec 64) :
    ptsToUninit p 104 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 24) := by
  rw [ptsToUninit_add (addr := p) (m := 80) (n := 24) (by decide),
      ptsToUninit_add (addr := p) (m := 64) (n := 16) (by decide),
      ptsToUninit_add (addr := p) (m := 48) (n := 16) (by decide),
      ptsToUninit_add (addr := p) (m := 32) (n := 16) (by decide),
      ptsToUninit_add (addr := p) (m := 16) (n := 16) (by decide)]
  simp only [sepConj_assoc]

private theorem pack_empty_chain_of_u64s (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hb : p.toNat + 104 ≤ 2 ^ 64) (tail24 : List (BitVec 8)) (ht24 : tail24.length = 24) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗
     ptsToU64 (p + 16#64) .full 0#64 ∗ ptsToU64 (p + 24#64) .full 0#64 ∗
     ptsToU64 (p + 32#64) .full 1#64 ∗ ptsToU64 (p + 40#64) .full 0#64 ∗
     ptsToU64 (p + 48#64) .full 0#64 ∗ ptsToU64 (p + 56#64) .full 8#64 ∗
     ptsTo (p + 64#64) .full (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) ∗
     ptsTo (p + 80#64) .full tail24) ⊢
      ProtoChainModeOwn .fresh block p .full emptyChain := by
  have h1 := ptsTo_append (addr := p + 64#64) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 vecNoneNicheWord) (by simp)
  rw [length_leBytes64, show (p + 64#64) + 8#64 = p + 72#64 by bv_omega] at h1
  rw [h1]
  have hv1 : (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      RustVecU8Own block p .full [] := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
    simp only [↓reduceIte, List.length_nil]
    exact pure_sepConj_intro_left ⟨by omega, by omega, by decide, by decide, by omega⟩ (by sep_perm)
  have hv2 : (ptsToU64 (p + 24#64) .full 0#64 ∗ ptsToU64 (p + 32#64) .full 1#64 ∗
      ptsToU64 (p + 40#64) .full 0#64) ⊢ RustVecU8Own block (p + 24#64) .full [] := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
    simp only [↓reduceIte, List.length_nil,
      show (p + 24#64) + 8#64 = p + 32#64 by bv_omega,
      show (p + 24#64) + 16#64 = p + 40#64 by bv_omega]
    have hb24 : (p + 24#64).toNat + 24 ≤ 2 ^ 64 := by
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    exact pure_sepConj_intro_left ⟨hb24, by omega, by decide, by decide, by omega⟩ (by sep_perm)
  have hb48 : (p + 48#64).toNat + 24 ≤ 2 ^ 64 := by
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [BitVec.toNat_add, show (48#64 : BitVec 64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hb72 : (p + 72#64).toNat + 32 ≤ 2 ^ 64 := by
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [BitVec.toNat_add, show (72#64 : BitVec 64).toNat = 72 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  refine Entails.trans ?_ (pack_empty_chain_fresh block p hb hb48 hb72 tail24 ht24)
  sep_rw [hv1]; sep_rw [hv2]; sep_perm

section ChainArms
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (c : SSCtx onExit pl ctx)

private def SsWithoutScOwn (Block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own Block p .full sd.localIdentityPublic ∗
  RustVecU8Own Block (p + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own Block (p + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn Block (p + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own Block (p + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own Block (p + 0x78#64) .full sd.pqRatchetState ∗
  OptPendingPreKeyOwn Block (p + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn Block (p + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (p + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (p + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (p + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (p + 0x154#64) .full sd.localRegistrationId

private theorem unpack_session_sc (Block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn Block p .full sd ⊢
      (⌜p.toNat + 344 ≤ 2 ^ 64⌝ ∗ SsWithoutScOwn Block p sd ∗
        OptProtoChainOwn Block (p + 0x90#64) .full sd.senderChain) := by
  dsimp only [SessionStructureOwn, SsWithoutScOwn]
  iStart as [%h344 [hf0 [hf1 [hf2 [hf3 [hf4 [hf5 [hsc [hf7 [hf8 [hf9 [hf10 [hf11 hf12]]]]]]]]]]]]]
  iSplitL []; · iPureIntro; exact h344
  iFrame!

private theorem pack_session_with_sc (Block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (sd : ProtoSessionData) (ch : ProtoChainData) (h344 : p.toNat + 344 ≤ 2 ^ 64) :
    (SsWithoutScOwn Block p sd ∗ ProtoChainOwn Block (p + 0x90#64) .full ch) ⊢
      SessionStructureOwn Block p .full { sd with senderChain := some ch } := by
  dsimp only [SsWithoutScOwn]
  iStart as [[hf0 [hf1 [hf2 [hf3 [hf4 [hf5 [hf7 [hf8 [hf9 [hf10 [hf11 hf12]]]]]]]]]]] hch]
  iApply (pack_session_structure Block p { sd with senderChain := some ch } h344)
  dsimp only [OptProtoChainOwn]; iFrame!

private theorem ss_tag6_b13 (mode : ChainCapMode) (wt : WireType) (x2 x4 : BitVec 64)
    (sd : ProtoSessionData) (ch0 : ProtoChainData) (paCur saCur : Nat)
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ c.E.lenCap) (hch_len : ch0.messageKeys.length + c.bs.length ≤ c.E.lenCap)
    (hres : c.res = mergeSessionStructureField c.depth sd 6 wt c.bs)
    (hmode_eq : c.E.chainMergeP mode c.depth wt ch0 c.bs = c.E.ssFieldP c.depth sd 6 wt c.bs ∧
      c.E.chainMergeS mode c.depth wt ch0 c.bs = c.E.ssFieldS c.depth sd 6 wt c.bs ∧
      (mergeChain c.depth wt ch0 c.bs).map (fun p => ({ sd with senderChain := some p.1 }, p.2)) =
        mergeSessionStructureField c.depth sd 6 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 6 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 6 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 6 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 6 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SsWithoutScOwn c.E.Block c.selfPtr sd ∗
      ProtoChainModeOwn mode c.E.Block (c.selfPtr + 0x90#64) .full ch0 ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 13 [.i64 x2, .i64 c.bufPtrPtr, .i64 x4, .i64 (c.selfPtr + 0x90#64)] := by
  obtain ⟨hp_eq, hs_eq, hm_eq⟩ := hmode_eq
  iStart as [#hctx [hab [hss [hch [hcur [hdata hheap]]]]]]
  wp_steps
  v2_call_ss c 10 g4 g1
    (uChainMergeSpec c.E mode wt c.depth (c.selfPtr + 0x90#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq ch0 c.bs paCur saCur)
    (chain_merge_unified_ok c.E mode wt c.depth (c.selfPtr + 0x90#64) c.bufPtrPtr c.slicePtr c.dataPtr c.dq ch0 c.bs paCur saCur c.hpl c.hcm c.hrt)
    stack (dsimp [uChainMergeSpec]; exact c.stack_bounds.2.1)
  iSplitL [hch hcur hdata hheap]
  · dsimp only [uChainMergeSpec]
    iSplitL []; · iPureIntro; exact ⟨bv_zext32_trunc8 x2 hx2, rfl, rfl, bv_zext32_trunc32 x4 hx4, c.hd2, hd32, hbs_cap, hch_len, by omega, by omega⟩
    iFrame!
  iIntros %r0 hpost
  dsimp only [uChainMergeSpec]
  rcases hm : mergeChain c.depth wt ch0 c.bs with _ | ⟨ch', bs'⟩
  · dsimp only
    iDestruct hpost as ⟨%chErr, hchE, hbuf, hsl, hdata, herr, hheap⟩
    iDestruct (prostDecodeErrLe_peek_nz c.E.Block 2 r0) with [herr] as [%hnz herr]
    wp_steps; wp_branch hz
    · exfalso; exact hnz (by simpa using hz)
    · iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
      wp_steps; wp_jump
      iDestruct (pack_session_with_sc c.E.Block c.selfPtr sd chErr h344) with [hss hchE] as hsd
      iApply (ss_b104_err_le2 c 1 r0 _ _ _ _ { sd with senderChain := some chErr }
        ((paCur - c.E.chainMergeP mode c.depth wt ch0 c.bs) + c.E.errPushP)
        ((saCur - c.E.chainMergeS mode c.depth wt ch0 c.bs) + c.E.errPushS)
        (by rw [hres, ← hm_eq, hm]; rfl) (by decide) (by omega) (by omega))
      dsimp only [ptsToU64]; iFrame!
  · dsimp only
    iDestruct hpost as [%hr0 [hch' [hcur [hdata hheap]]]]; subst hr0
    wp_steps; wp_branch hz
    · iDestruct (protoChainModeOwn_to_own mode c.E.Block (c.selfPtr + 0x90#64) .full ch') with [hch'] as hch'
      iDestruct (pack_session_with_sc c.E.Block c.selfPtr sd ch' h344) with [hss hch'] as hsd
      iApply (ss_b105_ok c { sd with senderChain := some ch' } bs'
        ((paCur - c.E.chainMergeP mode c.depth wt ch0 c.bs) + c.E.errPushP)
        ((saCur - c.E.chainMergeS mode c.depth wt ch0 c.bs) + c.E.errPushS)
        (by rw [hres, ← hm_eq, hm]; rfl) (by omega) (by omega))
      iFrame!
    · exfalso; simp at hz

theorem ss_arm_tag6_b11 (wt : WireType) (x2 x4 : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ c.E.lenCap) (hmax : ssMaxVecLen sd + c.bs.length ≤ c.E.lenCap)
    (hres : c.res = mergeSessionStructureField c.depth sd 6 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 6 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 6 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 6 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 6 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 11 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr, .i64 x4] := by
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  iDestruct (unpack_session_sc c.E.Block c.selfPtr sd) with [hsd] as [%h344 [hss hsc]]
  rcases hsc_eq : sd.senderChain with _ | ch
  · dsimp only [OptProtoChainOwn]
    iDestruct hsc as ⟨%tail, %hp, hnic, htail⟩
    obtain ⟨h104, ht96⟩ := hp
    dsimp only [ptsToU64]
    wp_steps; wp_branch hne
    · exfalso; exact absurd hne (by decide)
    · have hopt_i := opt_chain_none_to_init104 (c.selfPtr + 0x90#64) tail ht96
      simp only [ptsToU64, show (c.selfPtr + 0x90#64) + 8#64 = c.selfPtr + BitVec.ofNat 64 (144 + 8) by bv_omega] at hopt_i
      iMod (hopt_i) with [hnic htail] as
        [hu0 [hu16 [hu32 [hu48 [hu64 hu80]]]]]
      iDestruct (ro_cst16_off0_extract hmro) with [#hctx] as [_ hro16]
      have hrw16 : (c.selfPtr + 0x90#64) + 16#64 = c.selfPtr + 0xa0#64 := by bv_omega
      have hrw32 : (c.selfPtr + 0x90#64) + 32#64 = c.selfPtr + 0xb0#64 := by bv_omega
      have hrw48 : (c.selfPtr + 0x90#64) + 48#64 = c.selfPtr + 0xc0#64 := by bv_omega
      have hrw64 : (c.selfPtr + 0x90#64) + 64#64 = c.selfPtr + 0xd0#64 := by bv_omega
      have hrw80 : (c.selfPtr + 0x90#64) + 80#64 = c.selfPtr + 0xe0#64 := by bv_omega
      rw [hrw16]; rw [hrw32]; rw [hrw48]; rw [hrw64]; rw [hrw80]
      iMaterialize hu80 as ⟨%tail24, %ht24, htail24⟩
      iDestruct (Entails.rfl) with [hab hss hcur hdata hheap htail24] as hfr
      generalize hraw0 : (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) = raw0
      have hraw0_len : raw0.length = 16 := by rw [← hraw0]; decide
      wp_steps
      rw [ssCfg_symAddr_18]
      wp_step
      generalize hw0 : word128OfBytesLE raw0 0 = w0
      wp_steps; wp_jump
      subst hw0; subst hraw0; rw [leBytes128_of_len16 (by decide)]
      iClear hro16
      iDestruct hfr as [hab hss hcur hdata hheap htail24]
      have hpack := pack_empty_chain_of_u64s c.E.Block (c.selfPtr + 0x90#64)
        (add_off_bound h344 (by decide)) tail24 ht24
      simp only [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at hpack
      iApply (ss_tag6_b13 c .fresh wt x2 x4 sd emptyChain paCur saCur h344 hx2 hx4 hd32 hbs_cap
        (by simp [emptyChain]; exact hbs_cap) hres
        (by dsimp only [ProtoMergeEnv.ssFieldP, ProtoMergeEnv.ssFieldS, mergeSessionStructureField]
            rw [hsc_eq]; exact ⟨rfl, rfl, rfl⟩) hpa hsa hpout hsout)
      iSplitL []; · iExact #hctx
      iSplitL [hab]; · iExact hab
      iSplitL [hss]; · iExact hss
      iSplitR [hcur hdata hheap]
      · iApply (hpack); iFrame!
      iFrame!
  · dsimp only [OptProtoChainOwn, ProtoChainOwn]
    iDestruct hsc as [%h104 [hsrk [hsrkp [hmks hck]]]]
    iDestruct (Entails.of_eq (rustVecU8Own_unfold c.E.Block (c.selfPtr + 0x90#64) .full ch.senderRatchetKey)) with [hsrk] as
      ⟨%cap, %bufPtr, %hp, hcap, hbp, hlen, hbufM⟩
    obtain ⟨h24, hle, hc63, hne_bp, hbp_bd⟩ := hp
    dsimp only [ptsToU64]
    wp_steps; wp_branch hne
    · have hmk : ch.messageKeys.length + c.bs.length ≤ c.E.lenCap := by
        have h1 : optChainMkLen sd.senderChain ≤ ssMaxVecLen sd := by unfold ssMaxVecLen; exact Nat.le_max_right _ _
        rw [hsc_eq] at h1; dsimp only [optChainMkLen] at h1; omega
      iApply (ss_tag6_b13 c .any wt x2 x4 sd ch paCur saCur h344 hx2 hx4 hd32 hbs_cap hmk hres
        (by dsimp only [ProtoMergeEnv.ssFieldP, ProtoMergeEnv.ssFieldS, mergeSessionStructureField]
            rw [hsc_eq]; exact ⟨rfl, rfl, rfl⟩) hpa hsa hpout hsout)
      iSplitL []; · iExact #hctx
      iSplitL [hab]; · iExact hab
      iSplitL [hss]; · iExact hss
      iSplitR [hcur hdata hheap]
      · dsimp only [ProtoChainModeOwn, ProtoChainOwn]
        rw [show (c.selfPtr + 0x90#64) + 0x18#64 = c.selfPtr + BitVec.ofNat 64 (144 + 24) by bv_omega,
            show (c.selfPtr + 0x90#64) + 0x30#64 = c.selfPtr + BitVec.ofNat 64 (144 + 48) by bv_omega,
            show (c.selfPtr + 0x90#64) + 0x48#64 = c.selfPtr + BitVec.ofNat 64 (144 + 72) by bv_omega]
        iSplitL []; · iPureIntro; exact h104
        iSplitL [hcap hbp hlen hbufM]
        · rw [rustVecU8Own_unfold]; iExists cap; iExists bufPtr
          iSplitL []; · iPureIntro; exact ⟨h24, hle, hc63, hne_bp, hbp_bd⟩
          dsimp only [ptsToU64]
          rw [show (c.selfPtr + 0x90#64) + 8#64 = c.selfPtr + BitVec.ofNat 64 (144 + 8) by bv_omega,
              show (c.selfPtr + 0x90#64) + 16#64 = c.selfPtr + BitVec.ofNat 64 (144 + 16) by bv_omega]
          simp only [↓reduceIte]
          iFrame!
        iFrame!
      iFrame!
    · exfalso; dsimp only [Arm64.ConditionHolds] at hne; rw [cap_add1_ne_zero cap hc63] at hne; cases hne

private theorem ss_tag7_drop_b30 (errPtr : BitVec 64) (chErr : ProtoChainData) (sd : ProtoSessionData)
    (errP errS : Nat) (hres : c.res = none)
    (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
    (□ ctx ∗ ProtoChainOwn c.E.Block (c.ab 0) .full chErr ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn c.E.Block 2 errPtr ∗ c.E.ErrHeap 1 errP errS) ⊢
      c.wp 30 [.i64 errPtr] := by
  have hdealloc_stk : c.E.freeStackNeed ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.2 c.stack_bounds.1
  have hB36 : (□ ctx ∗ ptsToUninit (c.ab 0) 24 ∗ ptsToUninit (c.ab 0 + 24#64) 24 ∗
      VecProtoMessageKeyOwn c.E.Block (c.ab 0 + 48#64) .full chErr.messageKeys ∗
      ptsToUninit (c.ab 0 + 72#64) 32 ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn c.E.Block 2 errPtr ∗ c.E.ErrHeap 1 errP errS) ⊢
      c.wp 36 [.i64 errPtr] := by
    iStart as [#hctx [hu0 [hu24 [hmks [hu72 [hu104 [hsd [hbuf [hsl [hdata [herr hheap]]]]]]]]]]]
    wp_steps
    v2_call_ss c 5 g1 g0
      (dropGlueVecMkSpec (c.E.ErrHeap 1) c.E.Block (c.ab 0 + 48#64) chErr.messageKeys errP errS c.E.freeStackNeed)
      (u_drop_vec_mk_err_ok c.E 1 (by decide) (c.ab 0 + 48#64) chErr.messageKeys errP errS c.hpl c.halloc c.hrt)
      stack (dsimp [dropGlueVecMkSpec]; exact c.stack_bounds.2.2.2)
    iSplitL [hmks hheap]
    · dsimp only [dropGlueVecMkSpec]; iSplitL []; · iPureIntro; exact rfl
      iFrame!
    dsimp only [dropGlueVecMkSpec]
    iIntros [hu48 hheap]
    wp_steps; wp_jump
    have hm152 : (ptsToUninit (c.ab 0) 24 ∗ ptsToUninit (c.ab 0 + 24#64) 24 ∗
        ptsToUninit (c.ab 0 + 48#64) 24 ∗ ptsToUninit (c.ab 0 + 72#64) 32 ∗
        ptsToUninit (c.ab 0 + 104#64) 48) = ptsToUninit (c.ab 0) 152 := by
      rw [ptsToUninit_add (addr := c.ab 0) (m := 104) (n := 48) (by decide),
          ptsToUninit_add (addr := c.ab 0) (m := 72) (n := 32) (by decide),
          ptsToUninit_add (addr := c.ab 0) (m := 48) (n := 24) (by decide),
          ptsToUninit_add (addr := c.ab 0) (m := 24) (n := 24) (by decide)]; simp only [sepConj_assoc]
    iDestruct (Entails.of_eq (hm152.trans (uninit152_split_8_144 (c.ab 0)))) with [hu0 hu24 hu48 hu72 hu104] as [hab0 hab8]
    wp_steps; wp_jump
    iApply (ss_b103_err_le2 c 1 errPtr _ _ sd errP errS hres (by decide) hpa hsa); iFrame!
  have hB34 : (□ ctx ∗ ptsToUninit (c.ab 0) 24 ∗ ptsToUninit (c.ab 0 + 24#64) 24 ∗
      VecProtoMessageKeyOwn c.E.Block (c.ab 0 + 48#64) .full chErr.messageKeys ∗
      OptProtoChainKeyOwn c.E.Block (c.ab 0 + 72#64) .full chErr.chainKey ∗
      ptsToUninit (c.ab 0 + 104#64) 48 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn c.E.Block 2 errPtr ∗ c.E.ErrHeap 1 errP errS) ⊢
      c.wp 34 [.i64 errPtr] := by
    iStart as [#hctx [hu0 [hu24 [hmks [hck [hu104 [hsd [hbuf [hsl [hdata [herr hheap]]]]]]]]]]]
    rcases hck_eq : chErr.chainKey with _ | ck
    · dsimp only [OptProtoChainKeyOwn]
      iDestruct hck as ⟨%tail, %hp, hnic, htail⟩
      obtain ⟨_, ht24⟩ := hp
      dsimp only [ptsToU64]
      wp_steps; wp_branch hlt
      · rw [show c.ab 0 + BitVec.ofNat 64 (72 + 8) = (c.ab 0 + 72#64) + 8#64 by bv_omega]
        have h32 : (ptsTo (c.ab 0 + 72#64) .full (leBytes64 vecNoneNicheWord) ∗ ptsTo ((c.ab 0 + 72#64) + 8#64) .full tail) =
            ptsTo (c.ab 0 + 72#64) .full (leBytes64 vecNoneNicheWord ++ tail) := by
          rw [ptsTo_append (by rw [length_leBytes64, ht24]; decide), length_leBytes64]
        iDestruct (Entails.of_eq h32) with [hnic htail] as h32m
        iMod (ptsTo_forget_bytes (c.ab 0 + 72#64) (leBytes64 vecNoneNicheWord ++ tail) 32 (by simp [ht24])) with [h32m] as hu72
        iApply (hB36); iFrame!
      · exfalso; exact absurd hlt (by decide)
    · dsimp only [OptProtoChainKeyOwn]
      iDestruct hck as ⟨%pad, %hp, hvec, hidx, hpad⟩
      obtain ⟨_, hp4⟩ := hp
      rw [rustVecU8Own_unfold]
      iDestruct hvec as ⟨%cap, %bp, %hpv, hcap, hbp, hlen, hbufM⟩
      obtain ⟨_, hle, hc63, hne, _⟩ := hpv
      have hm32 : (ptsToUninit (c.ab 0 + 72#64) 8 ∗ ptsToUninit (c.ab 0 + 72#64 + 8#64) 8 ∗
          ptsToUninit (c.ab 0 + 72#64 + 16#64) 8 ∗ ptsToUninit (c.ab 0 + 72#64 + 24#64) 4 ∗
          ptsToUninit (c.ab 0 + 72#64 + 28#64) 4) = ptsToUninit (c.ab 0 + 72#64) 32 := by
        rw [ptsToUninit_add (addr := c.ab 0 + 72#64) (m := 28) (n := 4) (by decide),
            ptsToUninit_add (addr := c.ab 0 + 72#64) (m := 24) (n := 4) (by decide),
            ptsToUninit_add (addr := c.ab 0 + 72#64) (m := 16) (n := 8) (by decide),
            ptsToUninit_add (addr := c.ab 0 + 72#64) (m := 8) (n := 8) (by decide)]; simp only [sepConj_assoc]
      dsimp only [ptsToU64]
      wp_steps; wp_branch hlt
      · have hc0 : cap = 0 := (slt_one_eq_true_iff hc63).mp (by simpa using hlt)
        subst hc0; simp only [↓reduceIte]; iClear hbufM
        rw [show c.ab 0 + BitVec.ofNat 64 (72 + 8) = (c.ab 0 + 72#64) + 8#64 by bv_omega,
            show c.ab 0 + BitVec.ofNat 64 (72 + 16) = (c.ab 0 + 72#64) + 16#64 by bv_omega,
            show c.ab 0 + BitVec.ofNat 64 (72 + 24) = (c.ab 0 + 72#64) + 24#64 by bv_omega,
            show c.ab 0 + BitVec.ofNat 64 (72 + 28) = (c.ab 0 + 72#64) + 28#64 by bv_omega]
        iMod (ptsTo_forget_u64 (c.ab 0 + 72#64) 0#64) with [hcap] as hu72a
        iMod (ptsTo_forget_u64 (c.ab 0 + 72#64 + 8#64) bp) with [hbp] as hu72b
        iMod (ptsTo_forget_u64 (c.ab 0 + 72#64 + 16#64) (BitVec.ofNat 64 ck.key.length)) with [hlen] as hu72c
        iMod (ptsTo_forget_bytes (c.ab 0 + 72#64 + 24#64) (leBytes32 ck.index) 4 (by simp)) with [hidx] as hu72d
        iMod (ptsTo_forget_bytes (c.ab 0 + 72#64 + 28#64) pad 4 hp4) with [hpad] as hu72e
        iDestruct (Entails.of_eq hm32) with [hu72a hu72b hu72c hu72d hu72e] as hu72
        iApply (hB36); iFrame!
      · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; exact absurd hlt (by decide)
        simp only [hc_ne, ↓reduceIte]
        iDestruct hbufM as [hbk [hbu hblk]]
        have hbp80 : c.ab 0 + BitVec.ofNat 64 (72 + 8) = c.ab 0 + 80#64 := by bv_omega
        rw [hbp80]
        wp_steps
        iMod (ptsTo_forget_bytes bp ck.key ck.key.length rfl) with [hbk] as hbk'
        have hbuf : (ptsToUninit bp ck.key.length ∗
            ptsToUninit (bp + BitVec.ofNat 64 ck.key.length) (cap - ck.key.length)) = ptsToUninit bp cap := by
          have h := (ptsToUninit_add (addr := bp) (m := ck.key.length) (n := cap - ck.key.length) (by omega)).symm
          rwa [Nat.add_sub_of_le hle] at h
        iDestruct (Entails.of_eq hbuf) with [hbk' hbu] as hbfull
        v2_call_ss c 1 g3 g0
          (freeBlockNoRefundSpec (c.E.ErrHeap 1) c.E.Block bp cap errP errS c.E.freeStackNeed)
          (u_dealloc_err_ok c.E 1 (by decide) bp cap errP errS c.hpl c.hrt)
          stack (dsimp [freeBlockNoRefundSpec]; exact hdealloc_stk)
        iSplitL [hbfull hblk hheap]
        · dsimp only [freeBlockNoRefundSpec]; iSplitL []; · iPureIntro; exact ⟨rfl, hne⟩
          iFrame!
        iIntros hheap; dsimp only [freeBlockNoRefundSpec]; wp_steps; wp_jump
        rw [show c.ab 0 + 80#64 = (c.ab 0 + 72#64) + 8#64 by bv_omega,
            show c.ab 0 + BitVec.ofNat 64 (72 + 16) = (c.ab 0 + 72#64) + 16#64 by bv_omega,
            show c.ab 0 + BitVec.ofNat 64 (72 + 24) = (c.ab 0 + 72#64) + 24#64 by bv_omega,
            show c.ab 0 + BitVec.ofNat 64 (72 + 28) = (c.ab 0 + 72#64) + 28#64 by bv_omega]
        iMod (ptsTo_forget_u64 (c.ab 0 + 72#64) (BitVec.ofNat 64 cap)) with [hcap] as hu72a
        iMod (ptsTo_forget_u64 (c.ab 0 + 72#64 + 8#64) bp) with [hbp] as hu72b
        iMod (ptsTo_forget_u64 (c.ab 0 + 72#64 + 16#64) (BitVec.ofNat 64 ck.key.length)) with [hlen] as hu72c
        iMod (ptsTo_forget_bytes (c.ab 0 + 72#64 + 24#64) (leBytes32 ck.index) 4 (by simp)) with [hidx] as hu72d
        iMod (ptsTo_forget_bytes (c.ab 0 + 72#64 + 28#64) pad 4 hp4) with [hpad] as hu72e
        iDestruct (Entails.of_eq hm32) with [hu72a hu72b hu72c hu72d hu72e] as hu72
        iApply (hB36); dsimp only [ptsToU64]; iFrame!
  have hB32 : (□ ctx ∗ ptsToUninit (c.ab 0) 24 ∗
      RustVecU8Own c.E.Block (c.ab 0 + 24#64) .full chErr.senderRatchetKeyPrivate ∗
      VecProtoMessageKeyOwn c.E.Block (c.ab 0 + 48#64) .full chErr.messageKeys ∗
      OptProtoChainKeyOwn c.E.Block (c.ab 0 + 72#64) .full chErr.chainKey ∗
      ptsToUninit (c.ab 0 + 104#64) 48 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn c.E.Block 2 errPtr ∗ c.E.ErrHeap 1 errP errS) ⊢
      c.wp 32 [.i64 errPtr] := by
    iStart as [#hctx [hu0 [hvec [hmks [hck [hu104 [hsd [hbuf [hsl [hdata [herr hheap]]]]]]]]]]]
    rw [rustVecU8Own_unfold]
    iDestruct hvec as ⟨%cap, %bp, %hpv, hcap, hbp, hlen, hbufM⟩
    obtain ⟨_, hle, hc63, hne, _⟩ := hpv
    have h64 : cap < 2 ^ 64 := Nat.lt_trans hc63 (by decide)
    have hm24 : (ptsToUninit (c.ab 0 + 24#64) 8 ∗ ptsToUninit (c.ab 0 + 24#64 + 8#64) 8 ∗
        ptsToUninit (c.ab 0 + 24#64 + 16#64) 8) = ptsToUninit (c.ab 0 + 24#64) 24 := by
      rw [ptsToUninit_add (addr := c.ab 0 + 24#64) (m := 16) (n := 8) (by decide),
          ptsToUninit_add (addr := c.ab 0 + 24#64) (m := 8) (n := 8) (by decide), sepConj_assoc]
    dsimp only [ptsToU64]
    wp_steps; wp_branch hz
    · have hc0 : cap = 0 := (ofNat64_eq_zero_iff h64).mp (by simpa using hz)
      subst hc0; simp only [↓reduceIte]; iClear hbufM
      rw [show c.ab 0 + BitVec.ofNat 64 (24 + 8) = (c.ab 0 + 24#64) + 8#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 (24 + 16) = (c.ab 0 + 24#64) + 16#64 by bv_omega]
      iMod (ptsTo_forget_u64 (c.ab 0 + 24#64) 0#64) with [hcap] as hu24a
      iMod (ptsTo_forget_u64 (c.ab 0 + 24#64 + 8#64) bp) with [hbp] as hu24b
      iMod (ptsTo_forget_u64 (c.ab 0 + 24#64 + 16#64) (BitVec.ofNat 64 chErr.senderRatchetKeyPrivate.length)) with [hlen] as hu24c
      iDestruct (Entails.of_eq hm24) with [hu24a hu24b hu24c] as hu24
      iApply (hB34); iFrame!
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hz
      simp only [hc_ne, ↓reduceIte]
      iDestruct hbufM as [hbk [hbu hblk]]
      have hbp32 : c.ab 0 + BitVec.ofNat 64 (24 + 8) = c.ab 0 + 32#64 := by bv_omega
      rw [hbp32]
      wp_steps
      iMod (ptsTo_forget_bytes bp chErr.senderRatchetKeyPrivate chErr.senderRatchetKeyPrivate.length rfl) with [hbk] as hbk'
      have hbuf : (ptsToUninit bp chErr.senderRatchetKeyPrivate.length ∗
          ptsToUninit (bp + BitVec.ofNat 64 chErr.senderRatchetKeyPrivate.length)
            (cap - chErr.senderRatchetKeyPrivate.length)) = ptsToUninit bp cap := by
        have h := (ptsToUninit_add (addr := bp) (m := chErr.senderRatchetKeyPrivate.length)
          (n := cap - chErr.senderRatchetKeyPrivate.length) (by omega)).symm
        rwa [Nat.add_sub_of_le hle] at h
      iDestruct (Entails.of_eq hbuf) with [hbk' hbu] as hbfull
      v2_call_ss c 1 g3 g0
        (freeBlockNoRefundSpec (c.E.ErrHeap 1) c.E.Block bp cap errP errS c.E.freeStackNeed)
        (u_dealloc_err_ok c.E 1 (by decide) bp cap errP errS c.hpl c.hrt)
        stack (dsimp [freeBlockNoRefundSpec]; exact hdealloc_stk)
      iSplitL [hbfull hblk hheap]
      · dsimp only [freeBlockNoRefundSpec]; iSplitL []; · iPureIntro; exact ⟨rfl, hne⟩
        iFrame!
      iIntros hheap; dsimp only [freeBlockNoRefundSpec]; wp_steps; wp_jump
      rw [show c.ab 0 + 32#64 = (c.ab 0 + 24#64) + 8#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 (24 + 16) = (c.ab 0 + 24#64) + 16#64 by bv_omega]
      iMod (ptsTo_forget_u64 (c.ab 0 + 24#64) (BitVec.ofNat 64 cap)) with [hcap] as hu24a
      iMod (ptsTo_forget_u64 (c.ab 0 + 24#64 + 8#64) bp) with [hbp] as hu24b
      iMod (ptsTo_forget_u64 (c.ab 0 + 24#64 + 16#64) (BitVec.ofNat 64 chErr.senderRatchetKeyPrivate.length)) with [hlen] as hu24c
      iDestruct (Entails.of_eq hm24) with [hu24a hu24b hu24c] as hu24
      iApply (hB34); dsimp only [ptsToU64]; iFrame!
  iStart as [#hctx [hch [hu104 [hsd [hbuf [hsl [hdata [herr hheap]]]]]]]]
  dsimp only [ProtoChainOwn]
  iDestruct hch as [%_h104 [hvec [hsrkp [hmks hck]]]]
  rw [rustVecU8Own_unfold]
  iDestruct hvec as ⟨%cap, %bp, %hpv, hcap, hbp, hlen, hbufM⟩
  obtain ⟨_, hle, hc63, hne, _⟩ := hpv
  have h64 : cap < 2 ^ 64 := Nat.lt_trans hc63 (by decide)
  have hm24 : (ptsToUninit (c.ab 0) 8 ∗ ptsToUninit (c.ab 0 + 8#64) 8 ∗
      ptsToUninit (c.ab 0 + 16#64) 8) = ptsToUninit (c.ab 0) 24 := by
    rw [ptsToUninit_add (addr := c.ab 0) (m := 16) (n := 8) (by decide),
        ptsToUninit_add (addr := c.ab 0) (m := 8) (n := 8) (by decide), sepConj_assoc]
  dsimp only [ptsToU64]
  wp_steps; wp_branch hz
  · have hc0 : cap = 0 := (ofNat64_eq_zero_iff h64).mp (by simpa using hz)
    subst hc0; simp only [↓reduceIte]; iClear hbufM
    iMod (ptsTo_forget_u64 (c.ab 0) 0#64) with [hcap] as hu0a
    iMod (ptsTo_forget_u64 (c.ab 0 + 8#64) bp) with [hbp] as hu0b
    iMod (ptsTo_forget_u64 (c.ab 0 + 16#64) (BitVec.ofNat 64 chErr.senderRatchetKey.length)) with [hlen] as hu0c
    iDestruct (Entails.of_eq hm24) with [hu0a hu0b hu0c] as hu0
    iApply (hB32); iFrame!
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hz
    simp only [hc_ne, ↓reduceIte]
    iDestruct hbufM as [hbk [hbu hblk]]
    wp_steps
    iMod (ptsTo_forget_bytes bp chErr.senderRatchetKey chErr.senderRatchetKey.length rfl) with [hbk] as hbk'
    have hbuf : (ptsToUninit bp chErr.senderRatchetKey.length ∗
        ptsToUninit (bp + BitVec.ofNat 64 chErr.senderRatchetKey.length)
          (cap - chErr.senderRatchetKey.length)) = ptsToUninit bp cap := by
      have h := (ptsToUninit_add (addr := bp) (m := chErr.senderRatchetKey.length)
        (n := cap - chErr.senderRatchetKey.length) (by omega)).symm
      rwa [Nat.add_sub_of_le hle] at h
    iDestruct (Entails.of_eq hbuf) with [hbk' hbu] as hbfull
    v2_call_ss c 1 g3 g0
      (freeBlockNoRefundSpec (c.E.ErrHeap 1) c.E.Block bp cap errP errS c.E.freeStackNeed)
      (u_dealloc_err_ok c.E 1 (by decide) bp cap errP errS c.hpl c.hrt)
      stack (dsimp [freeBlockNoRefundSpec]; exact hdealloc_stk)
    iSplitL [hbfull hblk hheap]
    · dsimp only [freeBlockNoRefundSpec]; iSplitL []; · iPureIntro; exact ⟨rfl, hne⟩
      iFrame!
    iIntros hheap; dsimp only [freeBlockNoRefundSpec]; wp_steps; wp_jump
    iMod (ptsTo_forget_u64 (c.ab 0) (BitVec.ofNat 64 cap)) with [hcap] as hu0a
    iMod (ptsTo_forget_u64 (c.ab 0 + 8#64) bp) with [hbp] as hu0b
    iMod (ptsTo_forget_u64 (c.ab 0 + 16#64) (BitVec.ofNat 64 chErr.senderRatchetKey.length)) with [hlen] as hu0c
    iDestruct (Entails.of_eq hm24) with [hu0a hu0b hu0c] as hu0
    iApply (hB32); dsimp only [ptsToU64]; iFrame!

private theorem ss_tag7_copy_b54 (cap' : Nat) (bufPtr' : BitVec 64)
    (ch' : ProtoChainData) (sd : ProtoSessionData) (bs' : List (BitVec 8))
    (pa' sa' : Nat) (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hlt_cap : sd.receiverChains.length < cap') (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0) (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hres : c.res = some ({ sd with receiverChains := sd.receiverChains ++ [ch'] }, bs'))
    (hpa : c.physOut ≤ pa') (hsa : c.slotsOut ≤ sa') :
    (□ ctx ∗ ProtoChainOwn c.E.Block (c.ab 0) .full ch' ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      RustVecU8Own c.E.Block c.selfPtr .full sd.localIdentityPublic ∗
      RustVecU8Own c.E.Block (c.selfPtr + 0x18#64) .full sd.remoteIdentityPublic ∗
      RustVecU8Own c.E.Block (c.selfPtr + 0x30#64) .full sd.rootKey ∗
      ptsToU64 (c.selfPtr + 0x48#64) .full (BitVec.ofNat 64 cap') ∗
      ptsToU64 (c.selfPtr + 0x50#64) .full bufPtr' ∗
      ptsToU64 (c.selfPtr + 0x58#64) .full (BitVec.ofNat 64 sd.receiverChains.length) ∗
      ProtoChainSliceOwn c.E.Block bufPtr' .full sd.receiverChains ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length))
        (104 * (cap' - sd.receiverChains.length)) ∗
      c.E.Block bufPtr' (104 * cap') ∗
      RustVecU8Own c.E.Block (c.selfPtr + 0x60#64) .full sd.aliceBaseKey ∗
      RustVecU8Own c.E.Block (c.selfPtr + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn c.E.Block (c.selfPtr + 0x90#64) .full sd.senderChain ∗
      OptPendingPreKeyOwn c.E.Block (c.selfPtr + 0xf8#64) .full sd.pendingPreKey ∗
      OptPendingKyberOwn c.E.Block (c.selfPtr + 0x128#64) .full sd.pendingKyberPreKey ∗
      ptsToU32 (c.selfPtr + 0x148#64) .full sd.sessionVersion ∗
      ptsToU32 (c.selfPtr + 0x14c#64) .full sd.previousCounter ∗
      ptsToU32 (c.selfPtr + 0x150#64) .full sd.remoteRegistrationId ∗
      ptsToU32 (c.selfPtr + 0x154#64) .full sd.localRegistrationId ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap pa' sa') ⊢
      c.wp 54 [.i64 c.selfPtr, .i64 (BitVec.ofNat 64 sd.receiverChains.length)] := by
  let dst := bufPtr' + BitVec.ofNat 64 (104 * sd.receiverChains.length)
  have hdst_bd : dst.toNat + 104 ≤ 2 ^ 64 := by
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    dsimp only [dst]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hrem_split : ptsToUninit dst (104 * (cap' - sd.receiverChains.length)) =
      (ptsToUninit dst 104 ∗ ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (sd.receiverChains.length + 1)))
        (104 * (cap' - (sd.receiverChains.length + 1)))) := by
    have h1 := ptsToUninit_add (addr := dst) (m := 104)
      (n := 104 * (cap' - (sd.receiverChains.length + 1))) (by omega)
    rw [show 104 + 104 * (cap' - (sd.receiverChains.length + 1)) = 104 * (cap' - sd.receiverChains.length) by omega] at h1
    rw [h1]; congr 1; dsimp only [dst]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  have hmadd : bufPtr' + BitVec.ofNat 64 sd.receiverChains.length * BitVec.zeroExtend 64 (104#32 : BitVec 32) = dst := by
    dsimp only [dst]; have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    exact madd_104_eq bufPtr' sd.receiverChains.length (by omega)
  iStart as [#hctx [hch [hu104 [hf0 [hf1 [hf2 [hcap [hbp [hlen [hsl [hrem [hblk [hf4 [hf5 [hf6 [hf7 [hf8 [hf9 [hf10 [hf11 [hf12 [hcur [hdata hheap]]]]]]]]]]]]]]]]]]]]]]]
  iDestruct (reloc_protoChain c.E.Block .full ch' (c.ab 0) dst hdst_bd) with [hch] as ⟨%bs104, %h104len, hsrc, hwand⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcat⟩ := split_bytes_104 h104len
  iDestruct (Entails.of_eq (congrArg (ptsTo (c.ab 0) .full) hcat)) with [hsrc] as hsrc
  iDestruct (Entails.of_eq (ptsTo_chunks_104 (c.ab 0) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6)) with [hsrc] as
    [hs0 [hs1 [hs2 [hs3 [hs4 [hs5 hs6]]]]]]
  iDestruct (Entails.of_eq hrem_split) with [hrem] as [hdst104 hrem']
  iDestruct (Entails.of_eq (uninit_chunks_104 dst hdst_bd)) with [hdst104] as [hd0 [hd1 [hd2 [hd3 [hd4 [hd5 hd6]]]]]]
  rw [← hmadd]
  iDestruct (Entails.rfl) with [hu104 hf0 hf1 hf2 hcap hsl hrem' hblk hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hcur hdata hheap hwand] as hfr
  dsimp only [ptsToU64]
  wp_steps; wp_jump
  iDestruct hfr as [hu104 hf0 hf1 hf2 hcap hsl hrem' hblk hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hcur hdata hheap hwand]
  rw [hmadd, leBytes128_of_len16 hc0, leBytes128_of_len16 hc1, leBytes128_of_len16 hc2,
      leBytes128_of_len16 hc3, leBytes128_of_len16 hc4, leBytes128_of_len16 hc5, leBytes64_of_len8 hc6]
  iDestruct (Entails.of_eq (ptsTo_chunks_104 dst .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm) with
    [hd0 hd1 hd2 hd3 hd4 hd5 hd6] as hdstBs
  iDestruct (Entails.of_eq (congrArg (ptsTo dst .full) hcat.symm)) with [hdstBs] as hdstBs
  iApplyWand hwand hdstBs as hchDst
  iMod (ptsTo_forget_bytes (c.ab 0) c0 16 hc0) with [hs0] as hs0
  iMod (ptsTo_forget_bytes (c.ab 0 + 16#64) c1 16 hc1) with [hs1] as hs1
  iMod (ptsTo_forget_bytes (c.ab 0 + 32#64) c2 16 hc2) with [hs2] as hs2
  iMod (ptsTo_forget_bytes (c.ab 0 + 48#64) c3 16 hc3) with [hs3] as hs3
  iMod (ptsTo_forget_bytes (c.ab 0 + 64#64) c4 16 hc4) with [hs4] as hs4
  iMod (ptsTo_forget_bytes (c.ab 0 + 80#64) c5 16 hc5) with [hs5] as hs5
  iMod (ptsTo_forget_bytes (c.ab 0 + 96#64) c6 8 hc6) with [hs6] as hs6
  have huninit104 : (ptsToUninit (c.ab 0) 16 ∗ ptsToUninit (c.ab 0 + 16#64) 16 ∗ ptsToUninit (c.ab 0 + 32#64) 16 ∗
      ptsToUninit (c.ab 0 + 48#64) 16 ∗ ptsToUninit (c.ab 0 + 64#64) 16 ∗ ptsToUninit (c.ab 0 + 80#64) 16 ∗
      ptsToUninit (c.ab 0 + 96#64) 8) = ptsToUninit (c.ab 0) 104 := by
    rw [ptsToUninit_add (addr := c.ab 0) (m := 96) (n := 8) (by decide),
        ptsToUninit_add (addr := c.ab 0) (m := 80) (n := 16) (by decide),
        ptsToUninit_add (addr := c.ab 0) (m := 64) (n := 16) (by decide),
        ptsToUninit_add (addr := c.ab 0) (m := 48) (n := 16) (by decide),
        ptsToUninit_add (addr := c.ab 0) (m := 32) (n := 16) (by decide),
        ptsToUninit_add (addr := c.ab 0) (m := 16) (n := 16) (by decide)]; simp only [sepConj_assoc]
  iDestruct (Entails.of_eq huninit104) with [hs0 hs1 hs2 hs3 hs4 hs5 hs6] as hu0_104
  iDestruct (Entails.of_eq (uninit152_split_104_48 (c.ab 0)).symm) with [hu0_104 hu104] as hab
  have hlen_add : BitVec.ofNat 64 sd.receiverChains.length + 1#64 =
      BitVec.ofNat 64 (sd.receiverChains ++ [ch']).length := by
    simp only [List.length_append, List.length_singleton, BitVec.ofNat_add]
  rw [hlen_add]
  iDestruct (Entails.of_eq (protoChainSliceOwn_append c.E.Block .full sd.receiverChains ch' bufPtr'
      (by have : (2 : Nat) ^ 63 < 2 ^ 64 := (by decide); omega)).symm) with [hsl hchDst] as hsl'
  iApply (ss_b105_ok c { sd with receiverChains := sd.receiverChains ++ [ch'] } bs' pa' sa' hres hpa hsa)
  iSplitL []; · iExact #hctx
  iSplitL [hab]; · iExact hab
  iSplitR [hcur hdata hheap]
  · iApply (pack_session_structure c.E.Block c.selfPtr { sd with receiverChains := sd.receiverChains ++ [ch'] } h344)
    iSplitL [hf0]; · iExact hf0
    iSplitL [hf1]; · iExact hf1
    iSplitL [hf2]; · iExact hf2
    iSplitL [hcap hbp hlen hsl' hrem' hblk]
    · have hne_c : cap' ≠ 0 := by omega
      dsimp only [VecProtoChainOwn]
      iExists cap'; iExists bufPtr'
      simp only [hne_c, ↓reduceIte, List.length_append, List.length_singleton,
        show (c.selfPtr + 0x48#64) + 8#64 = c.selfPtr + 0x50#64 by bv_omega,
        show (c.selfPtr + 0x48#64) + 16#64 = c.selfPtr + 0x58#64 by bv_omega]
      iSplitL []; · iPureIntro; exact ⟨add_off_bound h344 (by decide), by omega, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
      dsimp only [ptsToU64]; iFrame!
    iFrame!
  iFrame!

private theorem ss_tag7_push_b53 (ch' : ProtoChainData) (sd : ProtoSessionData) (bs' : List (BitVec 8))
    (paCur saCur : Nat)
    (hm : mergeChain c.depth .lengthDelimited emptyChain c.bs = some (ch', bs'))
    (hmax : ssMaxVecLen sd + c.bs.length ≤ c.E.lenCap)
    (hres' : c.res = some ({ sd with receiverChains := sd.receiverChains ++ [ch'] }, bs'))
    (hpa : c.E.ssFieldP c.depth sd 7 .lengthDelimited c.bs ≤ paCur)
    (hsa : c.E.ssFieldS c.depth sd 7 .lengthDelimited c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 7 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 7 .lengthDelimited c.bs) :
    (□ ctx ∗ ProtoChainOwn c.E.Block (c.ab 0) .full ch' ∗ ptsToUninit (c.ab 0 + 104#64) 48 ∗
      SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗
      c.E.Heap ((paCur - c.E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushP)
        ((saCur - c.E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushS)) ⊢
      c.wp 53 [.i64 c.selfPtr] := by
  have hfp7 : c.E.ssFieldP c.depth sd 7 .lengthDelimited c.bs =
      c.E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs + c.E.grow104P .any sd.receiverChains.length := rfl
  have hfs7 : c.E.ssFieldS c.depth sd 7 .lengthDelimited c.bs =
      c.E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs + c.E.grow104S .any sd.receiverChains.length := rfl
  iStart as [#hctx [hch' [hu104 [hsd [hcur [hdata hheap]]]]]]
  dsimp only [SessionStructureOwn]
  iDestruct hsd as [%h344 [hf0 [hf1 [hf2 [hvec [hf4 [hf5 [hf6 [hf7 [hf8 [hf9 [hf10 [hf11 hf12]]]]]]]]]]]]]
  dsimp only [VecProtoChainOwn]
  iDestruct hvec as ⟨%cap, %bp, %hpv, hcap, hbp, hlen, hvecM⟩
  obtain ⟨h48b, hle_c, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩ := hpv
  have hrw50 : (c.selfPtr + 0x48#64) + 8#64 = c.selfPtr + 0x50#64 := by bv_omega
  have hrw58 : (c.selfPtr + 0x48#64) + 16#64 = c.selfPtr + 0x58#64 := by bv_omega
  rw [hrw50]; rw [hrw58]
  dsimp only [ptsToU64]
  wp_steps; wp_branch heq
  · have hlen_eq : sd.receiverChains.length = cap := by
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
      have hbv : BitVec.ofNat 64 sd.receiverChains.length = BitVec.ofNat 64 cap := by clear *- heq; simpa using heq
      have := congrArg BitVec.toNat hbv
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have hrc_lt : sd.receiverChains.length < c.E.lenCap := by
      have h1 : sd.receiverChains.length ≤ ssMaxVecLen sd := by unfold ssMaxVecLen; exact Nat.le_max_left _ _
      have hlen_pos : 0 < c.bs.length := by
        cases hbe : c.bs with
        | nil => rw [hbe] at hm; exact absurd hm (by simp [mergeChain, mergeLengthDelimited,
            CryptoVerification.LibsignalProtoCodec.decodeVarint, CryptoVerification.LibsignalProtoCodec.decodeVarintAux])
        | cons _ _ => simp
      omega
    wp_steps
    by_cases hc0 : cap = 0
    · subst hc0
      have hnil : sd.receiverChains = [] := List.eq_nil_of_length_eq_zero hlen_eq
      simp only [↓reduceIte]; iClear hvecM
      have hstk_gf : 112 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth :=
        Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.1 c.stack_bounds.1
      v2_call_ss c 3 g1 g0
        (uGrow104FreshSpec c.E.Heap c.E.Block c.E.mallocStackNeed (c.E.grow104P .any 0) (c.E.grow104S .any 0)
          (c.selfPtr + 0x48#64) bp
          ((paCur - c.E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushP)
          ((saCur - c.E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushS))
        (c.E.grow_104_fresh_ok .any (c.selfPtr + 0x48#64) bp _ _)
        stack (dsimp [uGrow104FreshSpec]; exact hstk_gf)
      iSplitL [hcap hbp hheap]
      · dsimp only [uGrow104FreshSpec]
        iSplitL []; · iPureIntro; exact ⟨rfl, add_off_bound h344 (off := 0x48) (sz := 16) (by decide), by rw [hfp7, hlen_eq] at hpa; omega, by rw [hfs7, hlen_eq] at hsa; omega⟩
        rw [show c.selfPtr + BitVec.ofNat 64 (72 + 8) = (c.selfPtr + 0x48#64) + 8#64 by bv_omega]
        dsimp only [ptsToU64]; iFrame!
      iIntros hgp
      dsimp only [uGrow104FreshSpec]
      iDestruct hgp as ⟨%newBuf, %hgp, hcap', hbp', hrem4, hblk', hheap⟩
      obtain ⟨hnb_ne, hnb_al16, _, hnb_bd⟩ := hgp
      wp_steps; wp_jump
      rw [show c.selfPtr + BitVec.ofNat 64 (72 + 8) = c.selfPtr + 0x50#64 by bv_omega]
      have hrem4_eq : ptsToUninit newBuf 416 =
          ptsToUninit (newBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (4 - sd.receiverChains.length)) := by
        rw [hlen_eq]; simp
      rw [hrem4_eq]
      iApply (ss_tag7_copy_b54 c 4 newBuf ch' sd bs'
        ((paCur - c.E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushP - c.E.grow104P .any 0)
        ((saCur - c.E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushS - c.E.grow104S .any 0)
        h344 (by omega) (by decide) (by decide) hnb_ne (by omega) (by omega) hres'
        (by rw [hfp7, hlen_eq] at hpout; omega) (by rw [hfs7, hlen_eq] at hsout; omega))
      have hnil_sl : ProtoChainSliceOwn c.E.Block newBuf .full sd.receiverChains = emp := by
        rw [hnil]; rfl
      rw [hnil_sl]; dsimp only [ptsToU64]; iFrame!
    · simp only [hc0, ↓reduceIte]
      iDestruct hvecM as [hsl [hrem hblk]]
      have hlc := c.E.lenCap_le; have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
      have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
      let newCap := rawVecGrowOneCap cap
      have hnc_gt : cap < newCap := by dsimp only [newCap, rawVecGrowOneCap, Nat.max]; omega
      have hnc_le : newCap ≤ 2 * 67108864 := by dsimp only [newCap, rawVecGrowOneCap, Nat.max]; omega
      have hnc63 : newCap < 2 ^ 63 := by omega
      have h104nc63 : 104 * newCap < 2 ^ 63 := by omega
      have h104_bd : 104 * sd.receiverChains.length ≤ 2 ^ 64 := by
        have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := (by decide)
        omega
      iDestruct (relocAny_chainSlice c.E.Block .full sd.receiverChains h104_bd bp) with [hsl] as
        ⟨%sliceBs, %Hslice, %hp_rel, hslBs, hH⟩
      obtain ⟨hsLen, hsRestore⟩ := hp_rel
      have hrem_eq : ptsToUninit (bp + BitVec.ofNat 64 (104 * sd.receiverChains.length))
          (104 * (cap - sd.receiverChains.length)) =
          ptsToUninit (bp + BitVec.ofNat 64 sliceBs.length) (104 * cap - sliceBs.length) := by
        rw [hsLen, hlen_eq, Nat.sub_self, Nat.mul_zero, Nat.sub_self]
      rw [hrem_eq]
      have hstk_gg : 112 + Nat.max 64 c.E.reallocStackNeed ≤ c.E.ssSubStack c.depth :=
        Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.1 c.stack_bounds.1
      v2_call_ss c 3 g1 g0
        (uGrow104GrowSpec c.E.Heap c.E.Block c.E.reallocStackNeed c.E.lenCap .any
          (c.E.grow104P .any cap) (c.E.grow104S .any cap) (c.selfPtr + 0x48#64) bp sliceBs cap
          ((paCur - c.E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushP)
          ((saCur - c.E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushS))
        (c.E.grow_104_grow_ok .any (c.selfPtr + 0x48#64) bp sliceBs cap _ _)
        stack (dsimp [uGrow104GrowSpec]; exact hstk_gg)
      iSplitL [hcap hbp hslBs hrem hblk hheap]
      · dsimp only [uGrow104GrowSpec]
        iSplitL []; · iPureIntro; exact ⟨rfl, add_off_bound h344 (off := 0x48) (sz := 16) (by decide), by omega, by omega,
          (fun h => nomatch h), hbp_ne, by rw [hsLen]; omega, by rw [hfp7, hlen_eq] at hpa; omega, by rw [hfs7, hlen_eq] at hsa; omega⟩
        rw [show c.selfPtr + BitVec.ofNat 64 (72 + 8) = (c.selfPtr + 0x48#64) + 8#64 by bv_omega]
        dsimp only [ptsToU64]; iFrame!
      iIntros hgp
      dsimp only [uGrow104GrowSpec]
      iDestruct hgp as ⟨%newBuf, %hgp, hcap', hbp', hslBs', hrem', hblk', hheap⟩
      obtain ⟨hnb_ne, hnb_al16, _, hnb_bd⟩ := hgp
      wp_steps; wp_jump
      rw [show c.selfPtr + BitVec.ofNat 64 (72 + 8) = c.selfPtr + 0x50#64 by bv_omega]
      iDestruct (hsRestore newBuf (by dsimp [newCap] at *; omega)) with [hslBs' hH] as hsl'
      have hrem'_eq : ptsToUninit (newBuf + BitVec.ofNat 64 sliceBs.length) (104 * newCap - sliceBs.length) =
          ptsToUninit (newBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (newCap - sd.receiverChains.length)) := by
        rw [hsLen]; congr 1; dsimp [newCap]; omega
      rw [hrem'_eq]
      iApply (ss_tag7_copy_b54 c newCap newBuf ch' sd bs'
        ((paCur - c.E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushP - c.E.grow104P .any cap)
        ((saCur - c.E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushS - c.E.grow104S .any cap)
        h344 (by omega) hnc63 h104nc63 hnb_ne (by omega) (by omega) hres'
        (by rw [hfp7, hlen_eq] at hpout; omega) (by rw [hfs7, hlen_eq] at hsout; omega))
      dsimp only [ptsToU64]; iFrame!
  · have hlt_c : sd.receiverChains.length < cap := by
      have hne_c : sd.receiverChains.length ≠ cap := fun h => by subst h; exact absurd heq (by simp)
      omega
    have hc_ne : cap ≠ 0 := by omega
    simp only [hc_ne, ↓reduceIte]
    iDestruct hvecM as [hsl [hrem hblk]]
    iApply (ss_tag7_copy_b54 c cap bp ch' sd bs'
      ((paCur - c.E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushP)
      ((saCur - c.E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushS)
      h344 hlt_c hc63 h104c63 hbp_ne hbp_al hbp_bd hres'
      (by rw [hfp7] at hpout; omega) (by rw [hfs7] at hsout; omega))
    dsimp only [ptsToU64]; iFrame!

theorem ss_arm_tag7_b28 (wt : WireType) (x2 x4 : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ c.E.lenCap) (hmax : ssMaxVecLen sd + c.bs.length ≤ c.E.lenCap)
    (hres : c.res = mergeSessionStructureField c.depth sd 7 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 7 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 7 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 7 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 7 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 28 [.i64 x2, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 x4] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  wp_steps; wp_branch hne
  · have hwt_ne : wt ≠ .lengthDelimited := by
      intro h; subst h
      have h32 : (x2.truncate 32 &&& 0xff#32) = 2#32 := by have h8 : x2.truncate 8 = 2#8 := hx2; bv_solve
      simp [h32] at hne
    have hnone : c.res = none := by
      rw [hres]; dsimp only [mergeSessionStructureField, mergeChain, mergeLengthDelimited]; simp [hwt_ne]
    have hpe : c.E.errP ≤ c.E.ssFieldP c.depth sd 7 wt c.bs := by
      dsimp only [ProtoMergeEnv.ssFieldP, ProtoMergeEnv.chainMergeP, genDelimitedCost]; simp [hwt_ne]
    have hse : c.E.errS ≤ c.E.ssFieldS c.depth sd 7 wt c.bs := by
      dsimp only [ProtoMergeEnv.ssFieldS, ProtoMergeEnv.chainMergeS, genDelimitedCost]; simp [hwt_ne]
    iMod (ptsTo_forget_cursor c.bufPtrPtr c.slicePtr c.dataPtr c.bs) with [hcur] as [hbuf hsl]
    iDestruct (Entails.of_eq (uninit152_split_104_48 (c.ab 0))) with [hab] as [hu104 hu48]
    iDestruct (Entails.of_eq (uninit48_split_8_1_1_38 (c.ab 0 + 104#64))) with [hu48] as [h104 [h112 [h113 h114]]]
    rw [show (c.ab 0 + 104#64) + 8#64 = c.ab 0 + 112#64 by bv_omega]
    rw [show (c.ab 0 + 104#64) + 9#64 = c.ab 0 + 113#64 by bv_omega]
    rw [show (c.ab 0 + 104#64) + 10#64 = c.ab 0 + 114#64 by bv_omega]
    iMaterialize h114 as ⟨%pad38, %hp38, hpad38⟩
    wp_steps
    have hjoin := ptsTo_join_wt_pad38 (c.ab 0 + 104#64)
      (6#64 &&& 281474976710655#64 ||| 9223372036854775808#64) (x2.truncate 8) ((2#32).truncate 8) pad38 hp38
    simp only [ptsToU64, AtomSep.ptsToU8, show (c.ab 0 + 104#64) + 8#64 = c.ab 0 + 112#64 by bv_omega,
               show (c.ab 0 + 104#64) + 9#64 = c.ab 0 + 113#64 by bv_omega,
               show (c.ab 0 + 104#64) + 10#64 = c.ab 0 + 114#64 by bv_omega] at hjoin
    iDestruct (Entails.of_eq hjoin) with [h104 h112 h113 hpad38] as hkb
    have hno : ProstKindNonOwning (leBytes64 (6#64 &&& 281474976710655#64 ||| 9223372036854775808#64) ++
        [x2.truncate 8, (2#32).truncate 8] ++ pad38) := by
      rw [List.append_assoc]
      exact prostKindNonOwning_of_word ([x2.truncate 8, (2#32).truncate 8] ++ pad38)
        (by simp [hp38]) (k := 6) (by decide) (by decide)
    have hstk4 : 32 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth :=
      Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.1 c.stack_bounds.1
    v2_call_ss c 4 g1 g1
      (uErrFromSpec c.E 0 (c.ab 0 + 104#64)
        (leBytes64 (6#64 &&& 281474976710655#64 ||| 9223372036854775808#64) ++ [x2.truncate 8, (2#32).truncate 8] ++ pad38)
        paCur saCur)
      (u_err_from_ok c.E 0 (c.ab 0 + 104#64) _ paCur saCur)
      stack (dsimp [uErrFromSpec]; exact hstk4)
    iSplitL [hkb hheap]
    · dsimp only [uErrFromSpec]
      iSplitL []; · iPureIntro; exact ⟨rfl, c.ab0_off_bound 104 48 (by decide), by simp [hp38], hno, by decide, by omega, by omega⟩
      iFrame!
    dsimp only [uErrFromSpec]
    iIntros %errPtr [%_hnz [hkb [hinn hheap]]]
    wp_steps; wp_jump
    iMod (ptsTo_forget_bytes (c.ab 0 + 104#64)
        (leBytes64 (6#64 &&& 281474976710655#64 ||| 9223372036854775808#64) ++ [x2.truncate 8, (2#32).truncate 8] ++ pad38)
        48 (by rw [List.length_append, List.length_append, length_leBytes64, hp38]; rfl)) with [hkb] as hu48'
    iDestruct (Entails.of_eq ((uninit152_split_104_48 (c.ab 0)).symm.trans (uninit152_split_8_144 (c.ab 0))))
      with [hu104 hu48'] as [hab0 hab8]
    wp_steps; wp_jump
    let kb := leBytes64 (6#64 &&& 281474976710655#64 ||| 9223372036854775808#64) ++ [x2.truncate 8, (2#32).truncate 8] ++ pad38
    have hle : ProstDecodeErrorInnerOwn c.E.Block errPtr kb 0 [] ⊢
        ProstDecodeErrLeOwn c.E.Block 2 errPtr := by
      refine Entails.trans ?_ (sepExists_intro _ kb)
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ [])
      exact pure_sepConj_intro_left ⟨hno, by decide, fun _ => rfl, fun h => False.elim (h rfl)⟩ Entails.rfl
    iDestruct (hle) with [hinn] as herr
    iApply (ss_b103_err_le2 c 0 errPtr _ _ sd (paCur - c.E.err72P) (saCur - c.E.err72S)
      hnone (by decide) (by omega) (by omega)); iFrame!
  · have hwt2 : wt = .lengthDelimited := wt_eq_lengthDelimited_of_ne hx2 (by simpa using hne)
    subst hwt2
    iDestruct (ro_cst16_off0_extract hmro) with [#hctx] as [_ hro16]
    iDestruct (Entails.of_eq (uninit152_split_104_48 (c.ab 0))) with [hab] as [hu104 hu48]
    iDestruct (Entails.of_eq (uninit104_to_init_chunks (c.ab 0))) with [hu104] as [h0 [h16 [h32 [h48 [h64 h80]]]]]
    iMaterialize h80 as ⟨%tail24, %ht24, htail24⟩
    iDestruct (Entails.rfl) with [hu48 hsd hcur hdata hheap htail24] as hfr
    generalize hraw0 : (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) = raw0
    have hraw0_len : raw0.length = 16 := by rw [← hraw0]; decide
    wp_steps
    rw [ssCfg_symAddr_18]
    wp_step
    generalize hw0 : word128OfBytesLE raw0 0 = w0
    wp_steps
    subst hw0; subst hraw0; rw [leBytes128_of_len16 (by decide)]
    iClear hro16
    iDestruct hfr as [hu48 hsd hcur hdata hheap htail24]
    have hpack := pack_empty_chain_of_u64s c.E.Block (c.ab 0)
      (by simpa using c.ab0_off_bound 0 104 (by decide)) tail24 ht24
    simp only [ptsToU64] at hpack
    iApply (AtomSep.sepImp_mp_symm (ProtoChainModeOwn .fresh c.E.Block (c.ab 0) .full emptyChain) _)
    iSplitR [hu48 hsd hcur hdata hheap]
    · iApply (hpack); iFrame!
    iIntros hch0
    have hcm_p : c.E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs ≤
        c.E.ssFieldP c.depth sd 7 .lengthDelimited c.bs := Nat.le_add_right _ _
    have hcm_s : c.E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs ≤
        c.E.ssFieldS c.depth sd 7 .lengthDelimited c.bs := Nat.le_add_right _ _
    v2_call_ss c 10 g4 g1
      (uChainMergeSpec c.E .fresh .lengthDelimited c.depth (c.ab 0) c.bufPtrPtr c.slicePtr c.dataPtr c.dq emptyChain c.bs paCur saCur)
      (chain_merge_unified_ok c.E .fresh .lengthDelimited c.depth (c.ab 0) c.bufPtrPtr c.slicePtr c.dataPtr c.dq emptyChain c.bs paCur saCur c.hpl c.hcm c.hrt)
      stack (dsimp [uChainMergeSpec]; exact c.stack_bounds.2.1)
    iSplitL [hch0 hcur hdata hheap]
    · dsimp only [uChainMergeSpec]
      iSplitL []; · iPureIntro; exact ⟨by decide, rfl, rfl, bv_zext32_trunc32 x4 hx4, c.hd2, hd32, hbs_cap, by simp [emptyChain]; exact hbs_cap, by omega, by omega⟩
      iFrame!
    iIntros %r0 hpost
    dsimp only [uChainMergeSpec]
    rcases hm : mergeChain c.depth .lengthDelimited emptyChain c.bs with _ | ⟨ch', bs'⟩
    · dsimp only
      iDestruct hpost as ⟨%chErr, hchE, hbuf, hsl, hdata, herr, hheap⟩
      iDestruct (prostDecodeErrLe_peek_nz c.E.Block 2 r0) with [herr] as [%hnz herr]
      wp_steps; wp_branch hz
      · exfalso; exact hnz (by simpa using hz)
      · iApply (ss_tag7_drop_b30 c r0 chErr sd
          ((paCur - c.E.chainMergeP .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushP)
          ((saCur - c.E.chainMergeS .fresh c.depth .lengthDelimited emptyChain c.bs) + c.E.errPushS)
          (by rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl) (by omega) (by omega))
        iFrame!
    · dsimp only
      iDestruct hpost as [%hr0 [hch' [hcur [hdata hheap]]]]; subst hr0
      wp_steps; wp_branch hz
      · iDestruct (protoChainModeOwn_to_own .fresh c.E.Block (c.ab 0) .full ch') with [hch'] as hch'
        have hres' : c.res = some ({ sd with receiverChains := sd.receiverChains ++ [ch'] }, bs') := by
          rw [hres]; dsimp only [mergeSessionStructureField]; rw [hm]; rfl
        iApply (ss_tag7_push_b53 c ch' sd bs' paCur saCur hm hmax hres' hpa hsa hpout hsout); iFrame!
      · exfalso; simp at hz

end ChainArms

end LibsignalBinary.Proofs.Protocol.SessionMerge4VDecArms
