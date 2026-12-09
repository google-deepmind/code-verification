/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.IPM
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs
import GeneratedLean.VDec.SpqrMergeChainParamsDecomp

/-!
# SPQR v1.6.0 `ChainParams` `prost::encoding::message::merge` V2 Proof (`ProtoMergeLeaf`)

ProofLib V2 (`wpBlock` + `IPM` + `ABI.V2` + `liftFn_prostMerge_abiCallOk`) proof of unified
`merge_chain_params_unified_atom_ok` and legacy `merge_chain_params_atom_ok` for `ChainParams`
(`depth = 99`, `maxStack = 1`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails ptsTo ptsToU32 ptsToU64 ptsToUninit length_leBytes64)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec)
open VDec.IR (AllocaId Val)
open VDec.V2 (CallCfg wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr decodeVarint decodeKey checkWireType skipField mergeUint32 mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin protoPrefixStep_chainParamsPB_mergeField
)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (extProstDecodeErrorFromSym extProstDecodeErrorPushSym)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergeChainParamsAtom decodeVarintAtom skipFieldAtom ChainParamsPBOwn
  decodeVarint_suffix ProstSubCursorOwn prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers SpqrProtoCodecDeps)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU LoopBudgetU
  loopBudgetU_has_step_lin loopBudgetU_decode_varint_ok_or_lin
  loopU_err_of_field loopU_step_not_canon loopU_step_canon_info loopU_ok_of_field
  prostMessageMergeUnifiedSpec SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  spqrProtoCodecDepsToU stackNeedU_varint_le need_ge_varint_u loopBudgetU_varint_le
  entry_dv_ok_or_lin chainParamsStepCanon
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  checkCall_ofFn_c fnSpecAt_atom_add_zero fnSpecAt_errFromUninit fnSpecAt_errPushWrap
  fnSpecAt_subDecodeVarint fnSpecAt_subSkipField forget_subCursor_v2
  liftFn_prostMerge_abiCallOk pmPost pm_errKind_tail_ok pm_err_ptr_ne_zero pm_join2_b8
  pm_ret_err pm_ret_ok pm_tag_eq pm_tag_ne pm_tag_trunc32_zext64 pm_wt_eq0 pm_wt_ne0
  prostErrFromUninitV2Spec prostErrPushWrapV2Spec ptsToU32_to_raw raw_to_ptsToU32
  subDecodeVarintV2Spec subSkipFieldV2Spec uninit_48_for_err10 uninit_split_8)
open GeneratedLean.VDec.SpqrMergeChainParamsDecomp (
  spqrMergeChainParamsHints spqrMergeChainParamsIR spqrMergeChainParamsMachCFG spqrMergeChainParams_decompiled)

@[expose] public def chainParamsCallOffs : List Nat :=
  [0x2c, 0x6c, 0x94, 0xb0, 0xec, 0x10c, 0x1b4, 0x1f8, 0x220]

private abbrev cpCfg (pl : LinkPlacement) (mcs : Nat) : CallCfg :=
  CallCfg.ofFn pl spqrMergeChainParamsMachCFG spqrMergeChainParamsHints mcs .sysv

private theorem cp_sym0 (pl : LinkPlacement) (mcs : Nat) :
    (cpCfg pl mcs).symAddr 0 = pl.symAddr extProstDecodeErrorPushSym := rfl
private theorem cp_sym1 (pl : LinkPlacement) (mcs : Nat) :
    (cpCfg pl mcs).symAddr 1 = pl.symAddr extProstDecodeErrorFromSym := rfl
private theorem cp_sym2 (pl : LinkPlacement) (mcs : Nat) :
    (cpCfg pl mcs).symAddr 2 = pl.atomAddr skipFieldAtom.id + 0#64 := rfl
private theorem cp_sym3 (pl : LinkPlacement) (mcs : Nat) :
    (cpCfg pl mcs).symAddr 3 = pl.atomAddr decodeVarintAtom.id + 0#64 := rfl

private theorem cp_chk_push (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (cpCfg pl mcs).checkCall (some 0) 5 0 (CallSig.c 5 0 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeChainParamsMachCFG spqrMergeChainParamsHints mcs 0 5 0 stk (hstk := h)
private theorem cp_chk_from (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (cpCfg pl mcs).checkCall (some 1) 1 1 (CallSig.c 1 1 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeChainParamsMachCFG spqrMergeChainParamsHints mcs 1 1 1 stk (hstk := h)
private theorem cp_chk_skip (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (cpCfg pl mcs).checkCall (some 2) 4 1 (CallSig.c 4 1 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeChainParamsMachCFG spqrMergeChainParamsHints mcs 2 4 1 stk (hstk := h)
private theorem cp_chk_dv (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (cpCfg pl mcs).checkCall (some 3) 1 2 (CallSig.c 1 2 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeChainParamsMachCFG spqrMergeChainParamsHints mcs 3 1 2 stk (hstk := h)

section ChainParamsV2

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : ChainParamsPB) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
  (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}

private abbrev cpMcs : Nat := deps.stackNeedU 0 5136 - spqrMergeChainParamsHints.layout.frameSize

private abbrev CpWp (wt : WireType) (bid : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (cpCfg pl (cpMcs deps)) spqrMergeChainParamsIR ab
    (pmPost ChainParamsPBOwn ChainParamsPB.mergeField heap block wt 99 1
      msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 99)
      (msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 99) ab 48)
    bid args tailPost

private theorem wp_cp_ok (wt : WireType) (mOk : ChainParamsPB) (rem : List (BitVec 8))
    (pa sa : Nat) (hmm : mergeMessage ChainParamsPB.mergeField wt msg bs 99 = .ok (mOk, rem))
    (hpa : physAvail - msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 99 ≤ pa)
    (hsa : slotsAvail - msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 99 ≤ sa) :
    (ctx ∗ ptsToUninit (ab 0) 48 ∗ ChainParamsPBOwn block msgPtr .full mOk ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rem.length)) rem ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    CpWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 27 [] := by
  iStart as [#hctx ha48 hm hbuf hd hh]
  wp_steps; wp_ret; iApply (pm_ret_ok hmm hpa hsa); iFrame

private theorem wp_cp_7 (_hlin : mode = .linear) (wt : WireType) (mErr : ChainParamsPB)
    (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hmm : mergeMessage ChainParamsPB.mergeField wt msg bs 99 = .error e)
    (hpa : physAvail - msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 99 ≤ pa)
    (hsa : slotsAvail - msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 99 ≤ sa) :
    (ctx ∗ ptsToUninit (ab 0) 48 ∗ ChainParamsPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa) ⊢
    CpWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 7 [.i64 boxPtr] := by
  iStart as [#hctx ha48 hm hb hs hd herr hh]
  wp_steps; wp_ret; iApply (pm_ret_err mErr hmm hpa hsa); iFrame

private theorem wp_cp_6 (hlin : mode = .linear) (wt : WireType) (mErr : ChainParamsPB)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage ChainParamsPB.mergeField wt msg bs 99 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 99 ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 99 ≤ sa - deps.errSlots) :
    (ctx ∗ ptsTo (ab 0) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
      ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      ChainParamsPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    CpWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 6 [] := by
  subst hlin
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hstk := deps.baseCalleeStack_bounds
  have hchk := cp_chk_from pl (cpMcs deps) (32 + deps.allocStack) (by
    dsimp only [cpMcs, spqrMergeChainParamsHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
  let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
  have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0) init 0 pa sa)
  rw [← cp_sym1 pl (cpMcs deps)] at hspec
  iStart as [#hctx h0 htail hrem hm hb hs hd hh]
  have hkt := pm_errKind_tail_ok k hk tailBs ht
  pm_do_errFrom hctx, hspec,
    (prostErrFromUninitV2Spec heap block (ab 0) init 0 pa sa deps.allocStack),
    ab 0, (0x8000000000000000#64 + BitVec.ofNat 64 k), tailBs, ht,
    [h0 htail hrem hh],
    ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retFrom ha48' herr hh'
  wp_jump
  iDestruct (prostDecodeErrOwn_mono block retFrom (by decide : 0 ≤ 1)) with [herr] as herr1
  iApply (wp_cp_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
    rfl wt mErr retFrom (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm (by omega) (by omega)); iFrame

private theorem wp_cp_4 (hlin : mode = .linear) (wt : WireType) (mErr : ChainParamsPB)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage ChainParamsPB.mergeField wt msg bs 99 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 99 ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 99 ≤ sa - deps.errSlots) :
    (ctx ∗ ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      ChainParamsPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    CpWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 4 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  iStart as [#hctx ha8 htail hrem hm hb hs hd hh]
  wp_steps; wp_jump
  iApply (wp_cp_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
    hlin wt mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame

private theorem wp_cp_36 (hlin : mode = .linear) (wt : WireType) (mErr : ChainParamsPB)
    (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hmm : mergeMessage ChainParamsPB.mergeField wt msg bs 99 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 99 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
    (ctx ∗ ptsTo (ab 0) .full (leBytes64 boxPtr) ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
      ChainParamsPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    CpWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 36 [.i64 msgStr, .i64 msgLen, .i64 fldStr, .i64 fldLen] := by
  subst hlin
  have hstk := deps.baseCalleeStack_bounds
  have hchk := cp_chk_push pl (cpMcs deps) (176 + Nat.max deps.allocStack deps.reallocStack) (by
    dsimp only [cpMcs, spqrMergeChainParamsHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
  let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
  have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps rfl (ab 0) boxPtr entry 0 pa sa)
  rw [← cp_sym0 pl (cpMcs deps)] at hspec
  iStart as [#hctx hbox ha40 hm hb hs hd herr hh]
  pm_do_errPush hctx, hspec,
    (prostErrPushWrapV2Spec heap block (ab 0) boxPtr entry 0 pa sa deps.allocStack deps.reallocStack),
    ab 0, boxPtr, [hbox ha40 herr hh], ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_s, hs_s⟩ => pa' sa' hpe ha48 herr' hh'
  wp_ret; iApply (pm_ret_err (pa := pa') (sa := sa') mErr hmm (by omega) (by omega)); iFrame

private theorem wp_cp_u32_arm (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length)
    (hlen_le : len.toNat ≤ rest0.length) (isTag1 : Bool) (curM : ChainParamsPB)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
    (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
    (hlt_dv : rest.length < cur.length) (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok (((if isTag1 then 1#32 else 2#32), wt_f), rest))
    (hloop_eq : mergeLoopBin ChainParamsPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
      mergeLoopBin ChainParamsPB.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
    (hb : LoopBudgetU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
    (hih : ∀ (m' : ChainParamsPB) (c' : List (BitVec 8)) (p' s' : Nat),
      c'.length < cur.length → c'.length ≤ rest0.length →
      mergeLoopBin ChainParamsPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
        mergeLoopBin ChainParamsPB.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 98 →
      LoopBudgetU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 99 () m' c' (rest0.length - len.toNat) 98 p' s' →
      (ctx ∗ ptsToUninit (ab 0) 48 ∗ ChainParamsPBOwn block msgPtr .full m' ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
      CpWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
        .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr]) :
    (ctx ∗ ptsToUninit (ab 0) 48 ∗ ChainParamsPBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    CpWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
      .lengthDelimited (if isTag1 then 20 else 16)
      [.i64 (keyVal &&& 7#64), .i64 bufPtrPtr, .i64 msgPtr, .i64 slicePtr,
        .i64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hmax_lt := deps.h_maxWireLen_lt; have hstk := deps.baseCalleeStack_bounds
  have hchk_dv := cp_chk_dv pl (cpMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5136 96 (by decide) (by decide))
  iStart as [#hctx ha48 hm hcur hdata hh]
  cases isTag1 <;> (
    wp_steps; wp_branch hwt_nz
    · have hwt_ne0 := pm_wt_ne0 hwt_lt hwt_tr8 (by simpa using hwt_nz)
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_chainParamsPB_mergeField
        hdv0 hlen_le hgt hdk (show ChainParamsPB.mergeField curM _ wt_f rest 98 = .error (.unexpectedWireType .varint wt_f) by
          simp [ChainParamsPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne0]) hloop_eq hb
      subst hlin
      have hchk_from := cp_chk_from pl (cpMcs deps) (32 + deps.allocStack) (by
        dsimp only [cpMcs, spqrMergeChainParamsHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest) with [hcur] as [hbp' hsp']
      iDestruct (Entails.of_eq (uninit_48_for_err10 (ab 0))) with [ha48] as [ha8 [ha1a [ha1b ha38]]]
      let init := leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 0#8]
      have hspec_f := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0) init 0 curPhys curSlots)
      rw [← cp_sym1 pl (cpMcs deps)] at hspec_f
      wp_steps
      iDestruct (pm_join2_b8 (ab 0) ((keyVal &&& 7#64).truncate 8) 0#8) with [ha1a ha1b] as htail2
      have hkt := pm_errKind_tail_ok 6 (by decide) [(keyVal &&& 7#64).truncate 8, 0#8] (by simp)
      pm_do_errFrom hctx, hspec_f,
        (prostErrFromUninitV2Spec heap block (ab 0) init 0 curPhys curSlots deps.allocStack),
        ab 0, 0x8000000000000006#64, [(keyVal &&& 7#64).truncate 8, 0#8], (by simp),
        [ha8 htail2 ha38 hh],
        ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
      wp_jump
      iDestruct (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide))) with [ha48'] as [ha8' ha40']
      wp_steps; wp_jump
      iApply (wp_cp_36 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl .lengthDelimited curM retF _ _ _ _ (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots) e hmm (by omega) (by omega) (by omega) (by omega)); iFrame
    · have hwt0 := pm_wt_eq0 hwt_lt hwt_tr8 (by simpa using hwt_nz); subst hwt0
      have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
      have hdv_can : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
        cases mode with
        | linear => exact Or.inl rfl
        | canon =>
          obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info hgt hdk hb
          rcases hdv : decodeVarint rest with _ | ⟨v, r⟩
          · simp [ChainParamsPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv] at hmf_ok
          · exact Or.inr ⟨v, r, rfl⟩
      have hspec_dv := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega) hdv_can))
      rw [← cp_sym3 pl (cpMcs deps)] at hspec_dv
      pm_call_dv hctx, hspec_dv,
        (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots deps.varintPhys deps.varintSlots deps.varintStack),
        [hcur hdata hh], ⟨rfl, hdv_p, hdv_s⟩ => ret0 ret1 hpostDv
      rcases hdv_v : decodeVarint rest with edv | ⟨v, rest'⟩
      · dsimp only; iDestruct hpostDv as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
        rcases hpe with ⟨hret_dv, hpa_dv, hsa_dv⟩
        iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := ret1) (k := 0)) with [herr] as [%hne0 herr]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_chainParamsPB_mergeField
          hdv0 hlen_le hgt hdk (show ChainParamsPB.mergeField curM _ .varint rest 98 = .error edv by
            simp [ChainParamsPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv_v]) hloop_eq hb
        subst hlin; wp_steps; wp_branch hbz
        · exfalso; simp [hret_dv] at hbz
        · wp_steps; wp_branch hnz
          · iDestruct (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
            wp_steps; wp_jump
            iApply (wp_cp_36 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
              rfl .lengthDelimited curM ret1 _ _ _ _ pa' sa' e hmm (by omega) (by omega) (by omega) (by omega)); iFrame
          · exfalso; exact hne0 (by simpa using hnz)
      · dsimp only; iDestruct hpostDv as ⟨%hpok, hcur', hd', hh'⟩
        have ⟨hlt_v, _⟩ := decodeVarint_suffix hdv_v
        wp_steps; wp_branch hbz
        · rw [hpok.2]
          iDestruct (show ChainParamsPBOwn block msgPtr .full curM ⊢
            (⌜msgPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU32 msgPtr .full curM.maxJump ∗ ptsToU32 (msgPtr + 4#64) .full curM.maxOooKeys) from Entails.rfl)
            with [hm] as ⟨%hb8, hmj, hmo⟩
          iDestruct (ptsToU32_to_raw msgPtr curM.maxJump) with [hmj] as hmj
          iDestruct (ptsToU32_to_raw (msgPtr + 4#64) curM.maxOooKeys) with [hmo] as hmo
          wp_steps; wp_jump
          first
          | (have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_chainParamsPB_mergeField hgt hdk
               (nextM := { curM with maxOooKeys := v.truncate 32 })
               (show ChainParamsPB.mergeField curM 2#32 .varint rest 98 = .ok ({ curM with maxOooKeys := v.truncate 32 }, rest') by
                 simp [ChainParamsPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv_v])
               (costP := 0) (costS := 0) (nextF := ())
               (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun hcan => by simp [chainParamsStepCanon])
               (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
             iDestruct (raw_to_ptsToU32 msgPtr curM.maxJump) with [hmj] as hmj
             iDestruct (raw_to_ptsToU32 (msgPtr + 4#64) (v.truncate 32)) with [hmo] as hmo
             iApply (hih { curM with maxOooKeys := v.truncate 32 } rest' curPhys curSlots (by omega) (by omega) hloop' hb')
             iFrame; unfold ChainParamsPBOwn; iSplit; · exact hb8
             · iFrame)
          | (have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_chainParamsPB_mergeField hgt hdk
               (nextM := { curM with maxJump := v.truncate 32 })
               (show ChainParamsPB.mergeField curM 1#32 .varint rest 98 = .ok ({ curM with maxJump := v.truncate 32 }, rest') by
                 simp [ChainParamsPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv_v])
               (costP := 0) (costS := 0) (nextF := ())
               (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun hcan => by simp [chainParamsStepCanon])
               (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
             iDestruct (raw_to_ptsToU32 msgPtr (v.truncate 32)) with [hmj] as hmj
             iDestruct (raw_to_ptsToU32 (msgPtr + 4#64) curM.maxOooKeys) with [hmo] as hmo
             iApply (hih { curM with maxJump := v.truncate 32 } rest' curPhys curSlots (by omega) (by omega) hloop' hb')
             iFrame; unfold ChainParamsPBOwn; iSplit; · exact hb8
             · iFrame)
        · exfalso; simp [hpok.1] at hbz)

private theorem wp_cp_loop (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (fuel : Nat) (curM : ChainParamsPB) (cur : List (BitVec 8)) (curPhys curSlots : Nat),
      cur.length ≤ fuel → cur.length ≤ rest0.length →
      mergeLoopBin ChainParamsPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
        mergeLoopBin ChainParamsPB.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98 →
      LoopBudgetU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots →
      (ctx ∗ ptsToUninit (ab 0) 48 ∗ ChainParamsPBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      CpWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab (tailPost := tailPost)
        .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr] := by
  intro fuel
  refine Nat.strongRecOn fuel fun fuel ih curM cur curPhys curSlots hfuel hcur_le hloop_eq hb => ?_
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  have hdv_b := fun (hgt : rest0.length - len.toNat < cur.length) => loopBudgetU_varint_le deps hgt hb
  have hchk_dv := cp_chk_dv pl (cpMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5136 96 (by decide) (by decide))
  iStart as [#hctx ha48 hmsg hcur hdata hh]
  pm_loop_key_cascade bufPtrPtr, slicePtr, dataPtr, bs, rest0, len, cur, ab 0,
    [hctx ha48 hmsg hcur hdata hh],
    protoPrefixStep_chainParamsPB_mergeField, hdv0, hr0_sub, hr0_le, hlen_le,
    hcur_lt64, hlim_lt64, hloop_eq, hb,
    (by
      have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega)
          (loopBudgetU_decode_varint_ok_or_lin ‹rest0.length - len.toNat < cur.length› hb)))
      rw [← cp_sym3 pl (cpMcs deps)] at h; exact h),
    (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots deps.varintPhys deps.varintSlots deps.varintStack),
    (hdv_b ‹_›).1, (hdv_b ‹_›).2,
    flexToOwn := Entails.rfl,
    okRet := (fun hmm hpa hsa => wp_cp_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited curM cur curPhys curSlots hmm hpa hsa),
    errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_cp_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin .lengthDelimited curM bp pa sa e hmm hpa hsa),
    errStore := (fun hlin k hk tbs ht e hmm hp hs hpa hsa => wp_cp_4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin .lengthDelimited curM k hk tbs ht curPhys curSlots e hab0 hmm hp hs hpa hsa)
    => keyVal rest wt_f tag hgt hlt_dv hwt_lt hwt_tr8 hdk
  have hih_next := fun m' c' p' s' (hlt : c'.length < cur.length) hle =>
    ih c'.length (by omega) m' c' p' s' (Nat.le_refl _) hle
  wp_steps; wp_branch ht1
  · have ht1_eq : tag = 1#32 := pm_tag_eq (by simpa [tag] using ht1)
    iApply (wp_cp_u32_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      rest0 len hab0 hbs_max hdv0 hr0_le hlen_le true curM cur rest keyVal wt_f curPhys curSlots
      hcur_le hgt hlt_dv hwt_lt hwt_tr8 (by rwa [← ht1_eq]) hloop_eq hb hih_next); iFrame
  · have ht1_ne : tag ≠ 1#32 := pm_tag_ne (by simpa [tag] using ht1)
    wp_steps; wp_branch ht2
    · have ht2_ne : tag ≠ 2#32 := pm_tag_ne (by simpa [tag] using ht2)
      have hlin := loopU_step_not_canon hgt hdk (by simp [chainParamsStepCanon, tag, ht1_ne, ht2_ne]) hb
      subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_sk := cp_chk_skip pl (cpMcs deps) deps.skipStack (by
        dsimp only [cpMcs, spqrMergeChainParamsHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      have hspec_sk := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
        (sub_skip_field_u_ok deps rfl wt_f tag 98 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega)))
      rw [← cp_sym2 pl (cpMcs deps)] at hspec_sk
      have ht1_ne' : keyVal.truncate 32 >>> 3 ≠ 1#32 := ht1_ne
      have ht2_ne' : keyVal.truncate 32 >>> 3 ≠ 2#32 := ht2_ne
      pm_skip_arm_ne hctx, hspec_sk,
        (subSkipFieldV2Spec heap block wt_f tag 98 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots deps.skipPhys deps.skipSlots deps.skipStack),
        [hmsg hcur hdata hh], ⟨hwt_tr8.symm, pm_tag_trunc32_zext64 tag, rfl, rfl, by omega, by omega, by omega⟩,
        (), curM,
        protoPrefixStep_chainParamsPB_mergeField, hdv0, hlen_le, hgt, hdk, hloop_eq, hb,
        flexToOwn := Entails.rfl,
        stepErr := (fun esk hsk => by dsimp only [tag] at hsk; simp only [ChainParamsPB.mergeField, beq_eq_false_iff_ne.mpr ht1_ne', beq_eq_false_iff_ne.mpr ht2_ne', Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk]; rfl),
        stepOk := (fun rest' hsk => by dsimp only [tag] at hsk; simp only [ChainParamsPB.mergeField, beq_eq_false_iff_ne.mpr ht1_ne', beq_eq_false_iff_ne.mpr ht2_ne', Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk]),
        errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_cp_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin .lengthDelimited curM bp pa sa e hmm hpa hsa)
        => rest' hlt_sk hloop' hb'
      iApply (hih_next curM rest' curPhys curSlots (by omega) (by omega) hloop' hb'); iFrame
    · have ht2_eq : tag = 2#32 := pm_tag_eq (by simpa [tag] using ht2)
      iApply (wp_cp_u32_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rest0 len hab0 hbs_max hdv0 hr0_le hlen_le false curM cur rest keyVal wt_f curPhys curSlots
        hcur_le hgt hlt_dv hwt_lt hwt_tr8 (by rwa [← ht2_eq]) hloop_eq hb hih_next); iFrame

/-- Unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<ChainParams>`
(`depth = 99`, `maxStack = 1`) over both `.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`). -/
public theorem merge_chain_params_unified_atom_ok (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcan : mode = .canon → (mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt () msg bs 99).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChainParamsAtom pl)
    (hven : AtomNoVeneers pl mergeChainParamsAtom.id chainParamsCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeChainParamsAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChainParamsPBOwn ChainParamsPBOwn ChainParamsPB.mergeField
        heap block wt 99 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 99)
        (msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 99)
        (deps.stackNeedU 0 5136)) := by
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hframe : spqrMergeChainParamsHints.layout.frameSize < deps.stackNeedU 0 5136 := by
    cases mode <;> dsimp only [spqrMergeChainParamsHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed] <;> omega
  refine liftFn_prostMerge_abiCallOk mergeChainParamsAtom spqrMergeChainParamsMachCFG spqrMergeChainParamsHints
    spqrMergeChainParamsIR chainParamsCallOffs 48 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hcode := hcode) (hven_no := hven) (hdec := spqrMergeChainParams_decompiled) (hframe := hframe) (hbody := ?_)
  intro ab wtVal tailPost hab0 hwt_tr _hdep hbs_lt62 hphys hslots
  have hchk_dv := cp_chk_dv pl (cpMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5136 96 (by decide) (by decide))
  iStart as [#hctx ha48 hmsg hbuf hdata hh]
  pm_entry_styleB ChainParamsPB.mergeField, msg, 99, 98,
    bufPtrPtr, slicePtr, dataPtr, bs, wt, wtVal, hwt_tr, ab 0,
    [hctx ha48 hmsg hbuf hdata hh],
    protoPrefixStep_chainParamsPB_mergeField, hcan, hphys, hslots,
    deps,
    (by
      have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin hcan)))
      rw [← cp_sym3 pl (cpMcs deps)] at h; exact h),
    (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail deps.varintPhys deps.varintSlots deps.varintStack),
    flexToOwn := Entails.rfl,
    errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_cp_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin .lengthDelimited msg bp pa sa e hmm hpa hsa),
    errStore := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa => wp_cp_4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa),
    errFrom := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa => wp_cp_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa)
    => len rest0 hdv0 hlt0 hr0_sub hr0_lt64 hlen_le hb0 hcur
  iApply (wp_cp_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
    rest0 len hab0 hbs_max hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
    rest0.length msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_refl _) rfl hb0); iFrame

end ChainParamsV2

/-- Verified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<ChainParams>`
(`depth = 99`, `maxStack = 1`). -/
public theorem merge_chain_params_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : ChainParamsPB) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChainParamsAtom pl)
    (hven : AtomNoVeneers pl mergeChainParamsAtom.id chainParamsCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeChainParamsAtom.id) ctx
      (prostMessageMergeSpec ChainParamsPBOwn ChainParamsPB.mergeField
        m.Heap m.Block wt 99 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed ChainParamsPB.mergeField deps.stepPhys deps.errPhys 1 wt msg bs 99)
        (mergeSlotsNeed ChainParamsPB.mergeField deps.stepSlots deps.errSlots 1 wt msg bs 99)
        (deps.levelStackNeed 0)) :=
  merge_chain_params_unified_atom_ok (spqrProtoCodecDepsToU deps) msgPtr bufPtrPtr slicePtr dataPtr
    dq msg bs physAvail slotsAvail wt hbs_max (fun h => nomatch h) hcode hven

end LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf
