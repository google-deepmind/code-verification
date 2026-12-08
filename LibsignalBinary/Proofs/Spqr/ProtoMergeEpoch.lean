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
import GeneratedLean.VDec.SpqrMergeEpochDirDecomp

/-!
# SPQR v1.6.0 `EpochDirection` `prost::encoding::message::merge` V2 Proof (`ProtoMergeEpoch`)

ProofLib V2 (`wpBlock` + `IPM` + `ABI.V2` + `liftFn_prostMerge_abiCallOk`) proof of unified
`merge_epoch_direction_unified_atom_ok` and legacy `merge_epoch_direction_atom_ok` for
`EpochDirection` (`depth = 98`, `maxStack = 1`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails ptsTo ptsToU32 ptsToU64 ptsToUninit length_leBytes64)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec)
open VDec.IR (AllocaId Val)
open VDec.V2 (CallCfg wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (EpochDirectionPB)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr decodeVarint decodeKey checkWireType skipField mergeUint32 mergeBytes mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin protoPrefixStep_epochDirectionPB_mergeField
)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn EpochDirectionPBOwn extProstDecodeErrorFromSym extProstDecodeErrorPushSym
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergeEpochDirectionAtom decodeVarintAtom skipFieldAtom bytesMergeAtom
  decodeVarint_suffix mergeBytes_suffix ProstSubCursorOwn prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers SpqrProtoCodecDeps)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU LoopBudgetU
  loopBudgetU_has_step_lin loopBudgetU_decode_varint_ok_or_lin
  loopU_err_of_field loopU_step_not_canon loopU_step_canon_info loopU_ok_of_field
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn EpochDirFlexOwn epochDirFlexOwn_to_own
  prostMessageMergeUnifiedSpec bytesCostP bytesCostS SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok
  sub_bytes_merge_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  spqrProtoCodecDepsToU stackNeedU_varint_le stackNeedU_bytes_le
  need_ge_varint_u loopBudgetU_varint_le entry_dv_ok_or_lin epochDirStepCanon
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  checkCall_ofFn_c fnSpecAt_atom_add_zero fnSpecAt_errFromUninit fnSpecAt_errPushWrap
  fnSpecAt_subBytesMerge fnSpecAt_subDecodeVarint fnSpecAt_subSkipField forget_subCursor_v2
  liftFn_prostMerge_abiCallOk pmPost pm_errKind_tail_ok pm_err_ptr_ne_zero pm_join2_b8
  pm_ret_err pm_ret_ok pm_tag_eq pm_tag_ne pm_tag_trunc32_zext64 pm_wt_eq0 pm_wt_ne0
  prostErrFromUninitV2Spec prostErrPushWrapV2Spec ptsToU32_to_raw raw_to_ptsToU32
  subBytesMergeV2Spec subDecodeVarintV2Spec subSkipFieldV2Spec uninit_48_for_err10 uninit_split_8)
open GeneratedLean.VDec.SpqrMergeEpochDirDecomp (
  spqrMergeEpochDirHints spqrMergeEpochDirIR spqrMergeEpochDirMachCFG spqrMergeEpochDir_decompiled)

@[expose] public def epochDirectionCallOffs : List Nat := [0x2c, 0x6c, 0x94, 0xb0, 0xf4, 0x10c, 0x124, 0x1fc, 0x224]

private abbrev edCfg (pl : LinkPlacement) (mcs : Nat) : CallCfg :=
  CallCfg.ofFn pl spqrMergeEpochDirMachCFG spqrMergeEpochDirHints mcs .sysv

private theorem ed_sym0 (pl : LinkPlacement) (mcs : Nat) :
    (edCfg pl mcs).symAddr 0 = pl.symAddr extProstDecodeErrorPushSym := rfl
private theorem ed_sym1 (pl : LinkPlacement) (mcs : Nat) :
    (edCfg pl mcs).symAddr 1 = pl.symAddr extProstDecodeErrorFromSym := rfl
private theorem ed_sym2 (pl : LinkPlacement) (mcs : Nat) :
    (edCfg pl mcs).symAddr 2 = pl.atomAddr skipFieldAtom.id + 0#64 := rfl
private theorem ed_sym3 (pl : LinkPlacement) (mcs : Nat) :
    (edCfg pl mcs).symAddr 3 = pl.atomAddr bytesMergeAtom.id + 0#64 := rfl
private theorem ed_sym4 (pl : LinkPlacement) (mcs : Nat) :
    (edCfg pl mcs).symAddr 4 = pl.atomAddr decodeVarintAtom.id + 0#64 := rfl

private theorem ed_chk_push (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (edCfg pl mcs).checkCall (some 0) 5 0 (CallSig.c 5 0 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeEpochDirMachCFG spqrMergeEpochDirHints mcs 0 5 0 stk (hstk := h)
private theorem ed_chk_from (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (edCfg pl mcs).checkCall (some 1) 1 1 (CallSig.c 1 1 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeEpochDirMachCFG spqrMergeEpochDirHints mcs 1 1 1 stk (hstk := h)
private theorem ed_chk_skip (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (edCfg pl mcs).checkCall (some 2) 4 1 (CallSig.c 4 1 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeEpochDirMachCFG spqrMergeEpochDirHints mcs 2 4 1 stk (hstk := h)
private theorem ed_chk_bytes (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (edCfg pl mcs).checkCall (some 3) 3 1 (CallSig.c 3 1 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeEpochDirMachCFG spqrMergeEpochDirHints mcs 3 3 1 stk (hstk := h)
private theorem ed_chk_dv (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (edCfg pl mcs).checkCall (some 4) 1 2 (CallSig.c 1 2 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeEpochDirMachCFG spqrMergeEpochDirHints mcs 4 1 2 stk (hstk := h)

section EpochDirV2

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
  (dq : Dfrac) (fr0 : Bool × Bool) (msg : EpochDirectionPB)
  (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
  (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}

private abbrev edMcs : Nat := deps.stackNeedU 0 5360 - spqrMergeEpochDirHints.layout.frameSize

private abbrev EdWp (wt : WireType) (bid : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (edCfg pl (edMcs deps)) spqrMergeEpochDirIR ab
    (pmPost EpochDirectionPBOwn EpochDirectionPB.mergeField heap block wt 98 1
      msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98)
      (msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98) ab 48)
    bid args tailPost

private theorem wp_ed_ok (wt : WireType) (mOk : EpochDirectionPB) (rem : List (BitVec 8))
    (pa sa : Nat) (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .ok (mOk, rem))
    (hpa : physAvail - msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98 ≤ pa)
    (hsa : slotsAvail - msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98 ≤ sa) :
    (ctx ∗ ptsToUninit (ab 0) 48 ∗ EpochDirectionPBOwn block msgPtr .full mOk ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rem.length)) rem ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    EdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 27 [] := by
  iStart as [#hctx ha48 hm hbuf hd hh]
  wp_steps; wp_ret; iApply (pm_ret_ok hmm hpa hsa); iFrame

private theorem wp_ed_7 (_hlin : mode = .linear) (wt : WireType) (mErr : EpochDirectionPB)
    (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hpa : physAvail - msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98 ≤ pa)
    (hsa : slotsAvail - msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98 ≤ sa) :
    (ctx ∗ ptsToUninit (ab 0) 48 ∗ EpochDirectionPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa) ⊢
    EdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 7 [.i64 boxPtr] := by
  iStart as [#hctx ha48 hm hb hs hd herr hh]
  wp_steps; wp_ret; iApply (pm_ret_err mErr hmm hpa hsa); iFrame

private theorem wp_ed_6 (hlin : mode = .linear) (wt : WireType) (mErr : EpochDirectionPB)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98 ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98 ≤ sa - deps.errSlots) :
    (ctx ∗ ptsTo (ab 0) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
      ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      EpochDirectionPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    EdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 6 [] := by
  subst hlin
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hstk := deps.baseCalleeStack_bounds
  have hchk := ed_chk_from pl (edMcs deps) (32 + deps.allocStack) (by
    dsimp only [edMcs, spqrMergeEpochDirHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
  let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
  have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0) init 0 pa sa)
  rw [← ed_sym1 pl (edMcs deps)] at hspec
  iStart as [#hctx h0 htail hrem hm hb hs hd hh]
  have hkt := pm_errKind_tail_ok k hk tailBs ht
  pm_do_errFrom hctx, hspec,
    (prostErrFromUninitV2Spec heap block (ab 0) init 0 pa sa deps.allocStack),
    ab 0, (0x8000000000000000#64 + BitVec.ofNat 64 k), tailBs, ht,
    [h0 htail hrem hh],
    ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retFrom ha48' herr hh'
  wp_jump
  iDestruct (prostDecodeErrOwn_mono block retFrom (by decide : 0 ≤ 1)) with [herr] as herr1
  iApply (wp_ed_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
    rfl wt mErr retFrom (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm (by omega) (by omega)); iFrame

private theorem wp_ed_4 (hlin : mode = .linear) (wt : WireType) (mErr : EpochDirectionPB)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98 ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98 ≤ sa - deps.errSlots) :
    (ctx ∗ ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      EpochDirectionPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    EdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 4 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  iStart as [#hctx ha8 htail hrem hm hb hs hd hh]
  wp_steps; wp_jump
  iApply (wp_ed_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
    hlin wt mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame

private theorem wp_ed_37 (hlin : mode = .linear) (wt : WireType) (mErr : EpochDirectionPB)
    (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hmm : mergeMessage EpochDirectionPB.mergeField wt msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98 ≤ sa - prostErrStepSlots) :
    (ctx ∗ ptsTo (ab 0) .full (leBytes64 boxPtr) ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
      EpochDirectionPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    EdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 37 [.i64 msgStr, .i64 msgLen, .i64 fldStr, .i64 fldLen] := by
  subst hlin
  have hstk := deps.baseCalleeStack_bounds
  have hchk := ed_chk_push pl (edMcs deps) (176 + Nat.max deps.allocStack deps.reallocStack) (by
    dsimp only [edMcs, spqrMergeEpochDirHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
  let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
  have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps rfl (ab 0) boxPtr entry 0 pa sa)
  rw [← ed_sym0 pl (edMcs deps)] at hspec
  iStart as [#hctx hbox ha40 hm hb hs hd herr hh]
  pm_do_errPush hctx, hspec,
    (prostErrPushWrapV2Spec heap block (ab 0) boxPtr entry 0 pa sa deps.allocStack deps.reallocStack),
    ab 0, boxPtr, [hbox ha40 herr hh], ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_s, hs_s⟩ => pa' sa' hpe ha48 herr' hh'
  wp_ret; iApply (pm_ret_err (pa := pa') (sa := sa') mErr hmm (by omega) (by omega)); iFrame

private theorem wp_ed_bytes_arm (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (isTag2 : Bool) (curF : Bool × Bool) (curM : EpochDirectionPB)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
    (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
    (hlt_dv : rest.length < cur.length) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok (((if isTag2 then 2#32 else 3#32), wt_f), rest))
    (hloop_eq : mergeLoopBin EpochDirectionPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin EpochDirectionPB.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
    (hih : ∀ (f' : Bool × Bool) (m' : EpochDirectionPB) (c' : List (BitVec 8)) (p' s' : Nat),
      c'.length < cur.length → c'.length ≤ rest0.length →
      mergeLoopBin EpochDirectionPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
        mergeLoopBin EpochDirectionPB.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 97 →
      LoopBudgetU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 98 f' m' c' (rest0.length - len.toNat) 97 p' s' →
      (ctx ∗ ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn f' block msgPtr m' ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
      EdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
        .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr]) :
    (ctx ∗ ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    EdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
      .lengthDelimited (if isTag2 then 19 else 17)
      [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyVal &&& 7#64), .i64 slicePtr,
        .i64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hmax_lt := deps.h_maxWireLen_lt
  have hchk_bm := ed_chk_bytes pl (edMcs deps) deps.bytesStack (stackNeedU_bytes_le deps 0 5360 96 (by decide) (by decide))
  have ⟨hbm_p, hbm_s, hbm_can⟩ :
      bytesCostP mode deps.bytesPhys wt_f rest ≤ curPhys ∧
      bytesCostS mode deps.bytesSlots wt_f rest ≤ curSlots ∧
      (mode = .canon → (if isTag2 then curF.1 else curF.2) = true ∧
        ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) := by
    cases mode with
    | linear =>
      have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
      dsimp only [bytesCostP, bytesCostS]; exact ⟨by omega, by omega, fun h => nomatch h⟩
    | canon =>
      obtain ⟨_, cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt hdk hb
      unfold epochDirStepCanon at hsc
      cases isTag2 <;> (
        simp only [↓reduceIte, beq_self_eq_true, show (2#32 == 1#32) = false from rfl,
          show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl, Bool.false_eq_true] at hsc ⊢
        rcases hmb : mergeBytes wt_f rest with _ | ⟨newBs, cur'⟩
        · simp [hmb, Except.toOption] at hsc
        · simp only [hmb, Except.toOption, Option.isSome_some, Bool.and_true] at hsc
          split at hsc
          · rcases Option.some.inj hsc with ⟨_, rfl, rfl⟩; exact ⟨hcp, hcs, fun _ => ⟨by assumption, newBs, cur', rfl⟩⟩
          · cases hsc)
  let fieldFr : Bool := if isTag2 then curF.1 else curF.2
  let fieldPtr : BitVec 64 := if isTag2 then msgPtr else msgPtr + 0x18#64
  let fieldBs : List (BitVec 8) := if isTag2 then curM.next else curM.prev
  let otherFr : Bool := if isTag2 then curF.2 else curF.1
  let otherPtr : BitVec 64 := if isTag2 then msgPtr + 0x18#64 else msgPtr
  let otherBs : List (BitVec 8) := if isTag2 then curM.prev else curM.next
  let nextF : Bool × Bool := if isTag2 then (false, curF.2) else (curF.1, false)
  let mkNextM (newBs : List (BitVec 8)) : EpochDirectionPB :=
    if isTag2 then { curM with next := newBs } else { curM with prev := newBs }
  have hopen : EpochDirFlexOwn curF block msgPtr curM ⊢
      ∃ₛ pad : List (BitVec 8), ⌜msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        MaybeZeroCapByteVecOwn fieldFr block fieldPtr fieldBs ∗
        MaybeZeroCapByteVecOwn otherFr block otherPtr otherBs ∗
        ptsToU32 (msgPtr + 0x30#64) .full curM.ctr ∗ ptsTo (msgPtr + 0x34#64) .full pad := by
    cases isTag2 <;>
      (iStart as h; unfold EpochDirFlexOwn; iDestruct h as ⟨%pad, %hbp, h1, h2, h3, h4⟩;
       iExists pad; iSplit; { exact hbp }; iFrame)
  have hre_err (pad : List (BitVec 8)) (hbp : msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4) :
      (SpqrByteVecOwn block fieldPtr .full fieldBs ∗
        MaybeZeroCapByteVecOwn otherFr block otherPtr otherBs ∗
        ptsToU32 (msgPtr + 0x30#64) .full curM.ctr ∗ ptsTo (msgPtr + 0x34#64) .full pad) ⊢
        EpochDirectionPBOwn block msgPtr .full curM := by
    cases isTag2 <;>
      (iStart as [hf ho hctr hpad]; iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn _ block _ _) with [ho] as ho';
       unfold EpochDirectionPBOwn; iExists pad; iSplit; { exact hbp }; iFrame)
  have hre_ok (pad : List (BitVec 8)) (hbp : msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4) (newBs : List (BitVec 8)) :
      (SpqrByteVecOwn block fieldPtr .full newBs ∗
        MaybeZeroCapByteVecOwn otherFr block otherPtr otherBs ∗
        ptsToU32 (msgPtr + 0x30#64) .full curM.ctr ∗ ptsTo (msgPtr + 0x34#64) .full pad) ⊢
        EpochDirFlexOwn nextF block msgPtr (mkNextM newBs) := by
    cases isTag2 <;>
      (dsimp only [fieldPtr, otherFr, otherPtr, otherBs, nextF, mkNextM]
       iStart as [hf ho hctr hpad]; unfold EpochDirFlexOwn; iExists pad; iSplit; { exact hbp };
       simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; iFrame)
  have hmf_err (emb : DecodeErr) (hmb : mergeBytes wt_f rest = .error emb) :
      EpochDirectionPB.mergeField curM (if isTag2 then 2#32 else 3#32) wt_f rest 97 = .error emb := by
    cases isTag2 <;> simp only [EpochDirectionPB.mergeField, Bind.bind, Except.bind, hmb] <;> rfl
  have hmf_ok (newBs rest' : List (BitVec 8)) (hmb : mergeBytes wt_f rest = .ok (newBs, rest')) :
      EpochDirectionPB.mergeField curM (if isTag2 then 2#32 else 3#32) wt_f rest 97 = .ok (mkNextM newBs, rest') := by
    cases isTag2 <;> simp only [EpochDirectionPB.mergeField, Bind.bind, Except.bind, hmb, mkNextM] <;> rfl
  have hspec := fnSpecAt_atom_add_zero (fnSpecAt_subBytesMerge
    (sub_bytes_merge_u_ok deps fieldFr wt_f fieldPtr bufPtrPtr slicePtr dataPtr dq fieldBs bs rest curPhys curSlots (by omega) hbm_can))
  rw [← ed_sym3 pl (edMcs deps)] at hspec
  iStart as [#hctx ha48 hmsg hcur hdata hh]
  iDestruct (hopen) with [hmsg] as ⟨%pad, %hbp, hvf, hvo, hctr, hpad⟩
  cases isTag2 <;> (
    pm_call_bytes hctx, hspec,
      (subBytesMergeV2Spec fieldFr heap block wt_f fieldPtr bufPtrPtr slicePtr dataPtr dq fieldBs bs rest
        curPhys curSlots (bytesCostP mode deps.bytesPhys wt_f rest) (bytesCostS mode deps.bytesSlots wt_f rest) deps.bytesStack),
      [hvf hcur hdata hh], ⟨hwt_tr8.symm, rfl, rfl, by omega, hbm_p, hbm_s⟩ => retBm hpost
    rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
    · dsimp only; iDestruct hpost as ⟨%pa', %sa', %hpe, hvf', hb', hs', hd', herr, hh'⟩
      rcases hpe with ⟨hpa_b, hsa_b⟩
      iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retBm) (k := 0)) with [herr] as [%hne0 herr]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_epochDirectionPB_mergeField
        hdv0 hlen_le hgt hdk (hmf_err emb hmb) hloop_eq hb
      subst hlin; dsimp only [bytesCostP, bytesCostS] at hpa_b hsa_b
      wp_steps; wp_branch hnz
      · iDestruct (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
        wp_steps; wp_jump; wp_steps; wp_jump
        iDestruct (hre_err pad hbp) with [hvf' hvo hctr hpad] as hm_err
        iApply (wp_ed_37 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          rfl .lengthDelimited curM retBm _ _ _ _ pa' sa' e hmm (by omega) (by omega) (by omega) (by omega)); iFrame
      · exfalso; exact hne0 (by simpa using hnz)
    · dsimp only; iDestruct hpost as ⟨%pa', %sa', %hpe, hvf', hcur', hd', hh'⟩
      have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
      have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_epochDirectionPB_mergeField hgt hdk
        (hmf_ok newBs rest' hmb)
        (costP := bytesCostP mode deps.bytesPhys wt_f rest) (costS := bytesCostS mode deps.bytesSlots wt_f rest)
        (nextF := nextF)
        (fun hlin => by subst hlin; have := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur.length - rest'.length by omega); have := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur.length - rest'.length by omega); exact ⟨by dsimp only [bytesCostP]; omega, by dsimp only [bytesCostS]; omega⟩)
        (fun hcan => by have ⟨hfr, _⟩ := hbm_can hcan; simp [epochDirStepCanon, hmb, Except.toOption, bytesCostP, bytesCostS, hcan, nextF]; simpa using hfr)
        hpe.2.1 hpe.2.2 hloop_eq hb
      wp_steps; wp_branch hnz
      · exfalso; simp [hpe.1] at hnz
      · wp_steps; wp_jump
        iDestruct (hre_ok pad hbp newBs) with [hvf' hvo hctr hpad] as hm_ok
        iApply (hih nextF (mkNextM newBs) rest' pa' sa' (by omega) (by omega) hloop' hb'); iFrame)

private theorem wp_ed_u32_arm (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length)
    (hlen_le : len.toNat ≤ rest0.length) (curF : Bool × Bool) (curM : EpochDirectionPB)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
    (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
    (hlt_dv : rest.length < cur.length) (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((1#32, wt_f), rest))
    (hloop_eq : mergeLoopBin EpochDirectionPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin EpochDirectionPB.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
    (hih : ∀ (f' : Bool × Bool) (m' : EpochDirectionPB) (c' : List (BitVec 8)) (p' s' : Nat),
      c'.length < cur.length → c'.length ≤ rest0.length →
      mergeLoopBin EpochDirectionPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
        mergeLoopBin EpochDirectionPB.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 97 →
      LoopBudgetU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 98 f' m' c' (rest0.length - len.toNat) 97 p' s' →
      (ctx ∗ ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn f' block msgPtr m' ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
      EdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
        .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr]) :
    (ctx ∗ ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    EdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
      .lengthDelimited 21
      [.i64 (keyVal &&& 7#64), .i64 bufPtrPtr, .i64 msgPtr, .i64 slicePtr,
        .i64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hmax_lt := deps.h_maxWireLen_lt; have hstk := deps.baseCalleeStack_bounds
  have hchk_dv := ed_chk_dv pl (edMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5360 96 (by decide) (by decide))
  iStart as [#hctx ha48 hmsg hcur hdata hh]
  wp_steps; wp_branch hwt_nz
  · have hwt_ne0 := pm_wt_ne0 hwt_lt hwt_tr8 (by simpa using hwt_nz)
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_epochDirectionPB_mergeField
      hdv0 hlen_le hgt hdk
      (show EpochDirectionPB.mergeField curM 1#32 wt_f rest 97 = .error (.unexpectedWireType .varint wt_f) by
        simp [EpochDirectionPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne0]) hloop_eq hb
    subst hlin
    have hchk_from := ed_chk_from pl (edMcs deps) (32 + deps.allocStack) (by
      dsimp only [edMcs, spqrMergeEpochDirHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
    iDestruct (epochDirFlexOwn_to_own curF block msgPtr curM) with [hmsg] as hm_own
    iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest) with [hcur] as [hbp' hsp']
    iDestruct (Entails.of_eq (uninit_48_for_err10 (ab 0))) with [ha48] as [ha8 [ha1a [ha1b ha38]]]
    let init := leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 0#8]
    have hspec_f := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0) init 0 curPhys curSlots)
    rw [← ed_sym1 pl (edMcs deps)] at hspec_f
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
    iApply (wp_ed_37 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
      rfl .lengthDelimited curM retF _ _ _ _ (curPhys - prostErrStepPhys) (curSlots - prostErrStepSlots) e hmm (by omega) (by omega) (by omega) (by omega)); iFrame
  · have hwt0 := pm_wt_eq0 hwt_lt hwt_tr8 (by simpa using hwt_nz); subst hwt0
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
    have hdv_can : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
      cases mode with
      | linear => exact Or.inl rfl
      | canon =>
        obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info hgt hdk hb
        rcases hdv : decodeVarint rest with _ | ⟨v, r⟩
        · simp [EpochDirectionPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv] at hmf_ok
        · exact Or.inr ⟨v, r, rfl⟩
    have hspec_dv := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
      (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega) hdv_can))
    rw [← ed_sym4 pl (edMcs deps)] at hspec_dv
    pm_call_dv hctx, hspec_dv,
      (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots deps.varintPhys deps.varintSlots deps.varintStack),
      [hcur hdata hh], ⟨rfl, hdv_p, hdv_s⟩ => ret0 ret1 hpostDv
    rcases hdv_v : decodeVarint rest with edv | ⟨v, rest'⟩
    · dsimp only; iDestruct hpostDv as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
      rcases hpe with ⟨hret_dv, hpa_dv, hsa_dv⟩
      iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := ret1) (k := 0)) with [herr] as [%hne0 herr]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_epochDirectionPB_mergeField
        hdv0 hlen_le hgt hdk
        (show EpochDirectionPB.mergeField curM 1#32 .varint rest 97 = .error edv by
          simp [EpochDirectionPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv_v]) hloop_eq hb
      subst hlin; wp_steps; wp_branch hbz
      · exfalso; simp [hret_dv] at hbz
      · wp_steps; wp_branch hnz
        · iDestruct (epochDirFlexOwn_to_own curF block msgPtr curM) with [hmsg] as hm_own
          iDestruct (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
          wp_steps; wp_jump
          iApply (wp_ed_37 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
            rfl .lengthDelimited curM ret1 _ _ _ _ pa' sa' e hmm (by omega) (by omega) (by omega) (by omega)); iFrame
        · exfalso; exact hne0 (by simpa using hnz)
    · dsimp only; iDestruct hpostDv as ⟨%hpok, hcur', hd', hh'⟩
      have ⟨hlt_v, _⟩ := decodeVarint_suffix hdv_v
      wp_steps; wp_branch hbz
      · have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_epochDirectionPB_mergeField hgt hdk
          (show EpochDirectionPB.mergeField curM 1#32 .varint rest 97 = .ok ({ curM with ctr := v.truncate 32 }, rest') by
            simp [EpochDirectionPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv_v])
          (costP := 0) (costS := 0) (nextF := curF)
          (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
          (fun hcan => by simp [epochDirStepCanon])
          (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
        rw [hpok.2]
        have hopen : EpochDirFlexOwn curF block msgPtr curM ⊢
            ∃ₛ pad : List (BitVec 8), ⌜msgPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
              MaybeZeroCapByteVecOwn curF.1 block msgPtr curM.next ∗
              MaybeZeroCapByteVecOwn curF.2 block (msgPtr + 0x18#64) curM.prev ∗
              ptsToU32 (msgPtr + 0x30#64) .full curM.ctr ∗ ptsTo (msgPtr + 0x34#64) .full pad := Entails.rfl
        iDestruct (hopen) with [hmsg] as ⟨%pad, %hbp, hv1, hv2, hctr, hpad⟩
        iDestruct (ptsToU32_to_raw (msgPtr + 0x30#64) curM.ctr) with [hctr] as hctr
        wp_steps; wp_jump
        iDestruct (raw_to_ptsToU32 (msgPtr + 0x30#64) (v.truncate 32)) with [hctr] as hctr
        iApply (hih curF { curM with ctr := v.truncate 32 } rest' curPhys curSlots (by omega) (by omega) hloop' hb')
        iFrame; unfold EpochDirFlexOwn; iExists pad; iSplit; · exact hbp
        · iFrame
      · exfalso; simp [hpok.1] at hbz

private theorem wp_ed_loop (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (fuel : Nat) (curF : Bool × Bool) (curM : EpochDirectionPB) (cur : List (BitVec 8)) (curPhys curSlots : Nat),
      cur.length ≤ fuel → cur.length ≤ rest0.length →
      mergeLoopBin EpochDirectionPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
        mergeLoopBin EpochDirectionPB.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97 →
      LoopBudgetU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 98 curF curM cur (rest0.length - len.toNat) 97 curPhys curSlots →
      (ctx ∗ ptsToUninit (ab 0) 48 ∗ EpochDirFlexOwn curF block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      EdWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
        .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr] := by
  intro fuel
  refine Nat.strongRecOn fuel fun fuel ih curF curM cur curPhys curSlots hfuel hcur_le hloop_eq hb => ?_
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  have hdv_b := fun (hgt : rest0.length - len.toNat < cur.length) => loopBudgetU_varint_le deps hgt hb
  have hchk_dv := ed_chk_dv pl (edMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5360 96 (by decide) (by decide))
  iStart as [#hctx ha48 hmsg hcur hdata hh]
  pm_loop_key_cascade bufPtrPtr, slicePtr, dataPtr, bs, rest0, len, cur, ab 0,
    [hctx ha48 hmsg hcur hdata hh],
    protoPrefixStep_epochDirectionPB_mergeField, hdv0, hr0_sub, hr0_le, hlen_le,
    hcur_lt64, hlim_lt64, hloop_eq, hb,
    (by
      have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega)
          (loopBudgetU_decode_varint_ok_or_lin ‹rest0.length - len.toNat < cur.length› hb)))
      rw [← ed_sym4 pl (edMcs deps)] at h; exact h),
    (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots deps.varintPhys deps.varintSlots deps.varintStack),
    (hdv_b ‹_›).1, (hdv_b ‹_›).2,
    flexToOwn := epochDirFlexOwn_to_own curF block msgPtr curM,
    okRet := (fun hmm hpa hsa => wp_ed_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited curM cur curPhys curSlots hmm hpa hsa),
    errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_ed_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab hlin .lengthDelimited curM bp pa sa e hmm hpa hsa),
    errStore := (fun hlin k hk tbs ht e hmm hp hs hpa hsa => wp_ed_4 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab hlin .lengthDelimited curM k hk tbs ht curPhys curSlots e hab0 hmm hp hs hpa hsa)
    => keyVal rest wt_f tag hgt hlt_dv hwt_lt hwt_tr8 hdk
  have hih_next := fun f' m' c' p' s' (hlt : c'.length < cur.length) hle =>
    ih c'.length (by omega) f' m' c' p' s' (Nat.le_refl _) hle
  wp_steps; wp_branch ht1
  · have ht1_eq : tag = 1#32 := pm_tag_eq (by simpa [tag] using ht1)
    iApply (wp_ed_u32_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
      rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curF curM cur rest keyVal wt_f curPhys curSlots
      hcur_le hgt hlt_dv hwt_lt hwt_tr8 (by dsimp only [tag] at ht1_eq; rwa [← ht1_eq]) hloop_eq hb hih_next); iFrame
  · have ht1_ne : tag ≠ 1#32 := pm_tag_ne (by simpa [tag] using ht1)
    wp_steps; wp_branch ht2
    · have ht2_eq : tag = 2#32 := pm_tag_eq (by simpa [tag] using ht2)
      iApply (wp_ed_bytes_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
        rest0 len hbs_max hdv0 hr0_le hlen_le true curF curM cur rest keyVal wt_f curPhys curSlots
        hcur_le hgt hlt_dv hwt_tr8 (by dsimp only [tag] at ht2_eq; rwa [← ht2_eq]) hloop_eq hb hih_next); iFrame
    · have ht2_ne : tag ≠ 2#32 := pm_tag_ne (by simpa [tag] using ht2)
      wp_steps; wp_branch ht3
      · have ht3_ne : tag ≠ 3#32 := pm_tag_ne (by simpa [tag] using ht3)
        have hlin := loopU_step_not_canon hgt hdk (by simp [epochDirStepCanon, tag, ht1_ne, ht2_ne, ht3_ne]) hb
        subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
        have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
        have hchk_sk := ed_chk_skip pl (edMcs deps) deps.skipStack (by
          dsimp only [edMcs, spqrMergeEpochDirHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
        have hspec_sk := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
          (sub_skip_field_u_ok deps rfl wt_f tag 97 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega)))
        rw [← ed_sym2 pl (edMcs deps)] at hspec_sk
        have ht1_ne' : keyVal.truncate 32 >>> 3 ≠ 1#32 := ht1_ne
        have ht2_ne' : keyVal.truncate 32 >>> 3 ≠ 2#32 := ht2_ne
        have ht3_ne' : keyVal.truncate 32 >>> 3 ≠ 3#32 := ht3_ne
        pm_skip_arm_ne hctx, hspec_sk,
          (subSkipFieldV2Spec heap block wt_f tag 97 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots deps.skipPhys deps.skipSlots deps.skipStack),
          [hmsg hcur hdata hh], ⟨hwt_tr8.symm, pm_tag_trunc32_zext64 tag, rfl, rfl, by omega, by omega, by omega⟩,
          curF, curM,
          protoPrefixStep_epochDirectionPB_mergeField, hdv0, hlen_le, hgt, hdk, hloop_eq, hb,
          flexToOwn := epochDirFlexOwn_to_own curF block msgPtr curM,
          stepErr := (fun esk hsk => by dsimp only [tag] at hsk; simp only [EpochDirectionPB.mergeField, beq_eq_false_iff_ne.mpr ht1_ne', beq_eq_false_iff_ne.mpr ht2_ne', beq_eq_false_iff_ne.mpr ht3_ne', Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk]; rfl),
          stepOk := (fun rest' hsk => by dsimp only [tag] at hsk; simp only [EpochDirectionPB.mergeField, beq_eq_false_iff_ne.mpr ht1_ne', beq_eq_false_iff_ne.mpr ht2_ne', beq_eq_false_iff_ne.mpr ht3_ne', Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk]),
          errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_ed_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab hlin .lengthDelimited curM bp pa sa e hmm hpa hsa)
          => rest' hlt_sk hloop' hb'
        iApply (hih_next curF curM rest' curPhys curSlots (by omega) (by omega) hloop' hb'); iFrame
      · have ht3_eq : tag = 3#32 := pm_tag_eq (by simpa [tag] using ht3)
        iApply (wp_ed_bytes_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          rest0 len hbs_max hdv0 hr0_le hlen_le false curF curM cur rest keyVal wt_f curPhys curSlots
          hcur_le hgt hlt_dv hwt_tr8 (by dsimp only [tag] at ht3_eq; rwa [← ht3_eq]) hloop_eq hb hih_next); iFrame

/-- Unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<EpochDirection>`
(`depth = 98`, `maxStack = 1`) over both `.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`). -/
public theorem merge_epoch_direction_unified_atom_ok (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcan : mode = .canon → (mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt fr0 msg bs 98).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl)
    (hven : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeEpochDirectionAtom.id) ctx
      (prostMessageMergeUnifiedSpec (fun b p _ m => EpochDirFlexOwn fr0 b p m) EpochDirectionPBOwn
        EpochDirectionPB.mergeField heap block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail
        (msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 98)
        (msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 98)
        (deps.stackNeedU 0 5360)) := by
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hframe : spqrMergeEpochDirHints.layout.frameSize < deps.stackNeedU 0 5360 := by
    cases mode <;> dsimp only [spqrMergeEpochDirHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed] <;> omega
  refine liftFn_prostMerge_abiCallOk mergeEpochDirectionAtom spqrMergeEpochDirMachCFG spqrMergeEpochDirHints
    spqrMergeEpochDirIR epochDirectionCallOffs 48 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hcode := hcode) (hven_no := hven) (hdec := spqrMergeEpochDir_decompiled) (hframe := hframe) (hbody := ?_)
  intro ab wtVal tailPost hab0 hwt_tr _hdep hbs_lt62 hphys hslots
  have hchk_dv := ed_chk_dv pl (edMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5360 96 (by decide) (by decide))
  iStart as [#hctx ha48 hmsg hbuf hdata hh]
  pm_entry_styleB EpochDirectionPB.mergeField, msg, 98, 97,
    bufPtrPtr, slicePtr, dataPtr, bs, wt, wtVal, hwt_tr, ab 0,
    [hctx ha48 hmsg hbuf hdata hh],
    protoPrefixStep_epochDirectionPB_mergeField, hcan, hphys, hslots,
    deps,
    (by
      have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin hcan)))
      rw [← ed_sym4 pl (edMcs deps)] at h; exact h),
    (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail deps.varintPhys deps.varintSlots deps.varintStack),
    flexToOwn := epochDirFlexOwn_to_own fr0 block msgPtr msg,
    errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_ed_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab hlin .lengthDelimited msg bp pa sa e hmm hpa hsa),
    errStore := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa => wp_ed_4 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa),
    errFrom := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa => wp_ed_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa)
    => len rest0 hdv0 hlt0 hr0_sub hr0_lt64 hlen_le hb0 hcur
  iApply (wp_ed_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
    rest0 len hab0 hbs_max hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
    rest0.length fr0 msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_refl _) rfl hb0); iFrame

end EpochDirV2

/-- Verified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<EpochDirection>`
(`depth = 98`, `maxStack = 1`). -/
public theorem merge_epoch_direction_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : EpochDirectionPB) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcode : ctx ⊢ CodeAtomLoaded mergeEpochDirectionAtom pl)
    (hven : AtomNoVeneers pl mergeEpochDirectionAtom.id epochDirectionCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeEpochDirectionAtom.id) ctx
      (prostMessageMergeSpec EpochDirectionPBOwn EpochDirectionPB.mergeField
        m.Heap m.Block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed EpochDirectionPB.mergeField deps.stepPhys deps.errPhys 1 wt msg bs 98)
        (mergeSlotsNeed EpochDirectionPB.mergeField deps.stepSlots deps.errSlots 1 wt msg bs 98)
        (deps.levelStackNeed 0)) :=
  merge_epoch_direction_unified_atom_ok (spqrProtoCodecDepsToU deps) msgPtr bufPtrPtr slicePtr
    dataPtr dq (false, false) msg bs physAvail slotsAvail wt hbs_max (fun h => nomatch h) hcode hven

end LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch
