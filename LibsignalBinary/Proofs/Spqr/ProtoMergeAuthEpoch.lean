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
import GeneratedLean.VDec.SpqrMergeAuthDecomp

/-!
# SPQR v1.6.0 `Authenticator` `prost::encoding::message::merge` V2 Proof (`ProtoMergeAuthEpoch`)

ProofLib V2 (`wpBlock` + `IPM` + `ABI.V2` + `liftFn_prostMerge_abiCallOk`) proof of unified
`merge_authenticator_unified_atom_ok` and legacy `merge_authenticator_atom_ok` for `Authenticator`
(`depth = 97`, `maxStack = 1`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails ptsTo ptsToU64 ptsToUninit length_leBytes64)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec)
open VDec.IR (AllocaId Val)
open VDec.V2 (CallCfg wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr decodeVarint decodeKey skipField mergeBytes mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin protoPrefixStep_protoAuthenticator_mergeField
)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (
  ProtoAuthenticatorOwn extProstDecodeErrorFromSym extProstDecodeErrorPushSym
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergeAuthenticatorAtom decodeVarintAtom skipFieldAtom bytesMergeAtom
  mergeBytes_suffix ProstSubCursorOwn prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers SpqrProtoCodecDeps)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU LoopBudgetU
  loopBudgetU_has_step_lin loopBudgetU_decode_varint_ok_or_lin
  loopU_err_of_field loopU_step_not_canon loopU_step_canon_info loopU_ok_of_field
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn AuthFlexOwn authFlexOwn_to_own
  prostMessageMergeUnifiedSpec bytesCostP bytesCostS SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok
  sub_bytes_merge_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  spqrProtoCodecDepsToU stackNeedU_varint_le stackNeedU_bytes_le
  need_ge_varint_u loopBudgetU_varint_le entry_dv_ok_or_lin authStepCanon
)
open LibsignalBinary.Generated.Spqr (cst8_off48Atom)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  checkCall_ofFn_c fnSpecAt_atom_add_zero fnSpecAt_errFromUninit fnSpecAt_errPushWrap
  fnSpecAt_subBytesMerge fnSpecAt_subDecodeVarint fnSpecAt_subSkipField
  liftFn_prostMerge_abiCallOk pmPost pm_errKind_tail_ok pm_err_ptr_ne_zero pm_ret_err pm_ret_ok
  pm_tag_eq pm_tag_ne pm_tag_trunc32_zext64 prostErrFromUninitV2Spec prostErrPushWrapV2Spec
  subBytesMergeV2Spec subDecodeVarintV2Spec subSkipFieldV2Spec uninit_split_8)
open GeneratedLean.VDec.SpqrMergeAuthDecomp (
  spqrMergeAuthHints spqrMergeAuthIR spqrMergeAuthMachCFG spqrMergeAuth_decompiled)

@[expose] public def authenticatorCallOffs : List Nat := [0x2c, 0x6c, 0x94, 0xb0, 0xec, 0x104, 0x1b4]

private abbrev authCfg (pl : LinkPlacement) (mcs : Nat) : CallCfg :=
  CallCfg.ofFn pl spqrMergeAuthMachCFG spqrMergeAuthHints mcs .sysv

private theorem auth_sym0 (pl : LinkPlacement) (mcs : Nat) :
    (authCfg pl mcs).symAddr 0 = pl.symAddr extProstDecodeErrorPushSym := rfl
private theorem auth_sym1 (pl : LinkPlacement) (mcs : Nat) :
    (authCfg pl mcs).symAddr 1 = pl.symAddr extProstDecodeErrorFromSym := rfl
private theorem auth_sym2 (pl : LinkPlacement) (mcs : Nat) :
    (authCfg pl mcs).symAddr 2 = pl.atomAddr skipFieldAtom.id + 0#64 := rfl
private theorem auth_sym3 (pl : LinkPlacement) (mcs : Nat) :
    (authCfg pl mcs).symAddr 3 = pl.atomAddr bytesMergeAtom.id + 0#64 := rfl
private theorem auth_sym4 (pl : LinkPlacement) (mcs : Nat) :
    (authCfg pl mcs).symAddr 4 = pl.atomAddr decodeVarintAtom.id + 0#64 := rfl

private theorem auth_chk_push (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (authCfg pl mcs).checkCall (some 0) 5 0 (CallSig.c 5 0 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeAuthMachCFG spqrMergeAuthHints mcs 0 5 0 stk (hstk := h)
private theorem auth_chk_from (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (authCfg pl mcs).checkCall (some 1) 1 1 (CallSig.c 1 1 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeAuthMachCFG spqrMergeAuthHints mcs 1 1 1 stk (hstk := h)
private theorem auth_chk_skip (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (authCfg pl mcs).checkCall (some 2) 4 1 (CallSig.c 4 1 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeAuthMachCFG spqrMergeAuthHints mcs 2 4 1 stk (hstk := h)
private theorem auth_chk_bytes (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (authCfg pl mcs).checkCall (some 3) 3 1 (CallSig.c 3 1 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeAuthMachCFG spqrMergeAuthHints mcs 3 3 1 stk (hstk := h)
private theorem auth_chk_dv (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
    (authCfg pl mcs).checkCall (some 4) 1 2 (CallSig.c 1 2 stk .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrMergeAuthMachCFG spqrMergeAuthHints mcs 4 1 2 stk (hstk := h)

section AuthV2

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
  (dq : Dfrac) (fr0 : Bool × Bool) (msg : ProtoAuthenticator)
  (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
  (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}

private abbrev authMcs : Nat := deps.stackNeedU 0 5360 - spqrMergeAuthHints.layout.frameSize

private abbrev AuthWp (wt : WireType) (bid : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (authCfg pl (authMcs deps)) spqrMergeAuthIR ab
    (pmPost ProtoAuthenticatorOwn ProtoAuthenticator.mergeField heap block wt 97 1
      msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 97)
      (msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 97) ab 48)
    bid args tailPost

private theorem wp_auth_ok (wt : WireType) (mOk : ProtoAuthenticator) (rem : List (BitVec 8))
    (pa sa : Nat) (hmm : mergeMessage ProtoAuthenticator.mergeField wt msg bs 97 = .ok (mOk, rem))
    (hpa : physAvail - msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 97 ≤ pa)
    (hsa : slotsAvail - msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 97 ≤ sa) :
    (ctx ∗ ptsToUninit (ab 0) 48 ∗ ProtoAuthenticatorOwn block msgPtr .full mOk ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rem.length)) rem ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 20 [] := by
  iStart as [#hctx ha48 hm hbuf hd hh]
  wp_steps; wp_ret; iApply (pm_ret_ok hmm hpa hsa); iFrame

private theorem wp_auth_6 (_hlin : mode = .linear) (wt : WireType) (mErr : ProtoAuthenticator)
    (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hmm : mergeMessage ProtoAuthenticator.mergeField wt msg bs 97 = .error e)
    (hpa : physAvail - msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 97 ≤ pa)
    (hsa : slotsAvail - msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 97 ≤ sa) :
    (ctx ∗ ptsToUninit (ab 0) 48 ∗ ProtoAuthenticatorOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa) ⊢
    AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 6 [.i64 boxPtr] := by
  iStart as [#hctx ha48 hm hb hs hd herr hh]
  wp_steps; wp_ret; iApply (pm_ret_err mErr hmm hpa hsa); iFrame

private theorem wp_auth_5 (hlin : mode = .linear) (wt : WireType) (mErr : ProtoAuthenticator)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage ProtoAuthenticator.mergeField wt msg bs 97 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 97 ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 97 ≤ sa - deps.errSlots) :
    (ctx ∗ ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      ProtoAuthenticatorOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 5 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  subst hlin
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hstk := deps.baseCalleeStack_bounds
  have hchk := auth_chk_from pl (authMcs deps) (32 + deps.allocStack) (by
    dsimp only [authMcs, spqrMergeAuthHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
  let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
  have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0) init 0 pa sa)
  rw [← auth_sym1 pl (authMcs deps)] at hspec
  iStart as [#hctx ha8 htail hrem hm hb hs hd hh]
  wp_steps
  have hkt := pm_errKind_tail_ok k hk tailBs ht
  pm_do_errFrom hctx, hspec,
    (prostErrFromUninitV2Spec heap block (ab 0) init 0 pa sa deps.allocStack),
    ab 0, (0x8000000000000000#64 + BitVec.ofNat 64 k), tailBs, ht,
    [ha8 htail hrem hh],
    ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retFrom ha48' herr hh'
  wp_jump
  iDestruct (prostDecodeErrOwn_mono block retFrom (by decide : 0 ≤ 1)) with [herr] as herr1
  iApply (wp_auth_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
    rfl wt mErr retFrom (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm (by omega) (by omega)); iFrame

private theorem wp_auth_27 (hlin : mode = .linear) (wt : WireType) (mErr : ProtoAuthenticator)
    (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hmm : mergeMessage ProtoAuthenticator.mergeField wt msg bs 97 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 97 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 97 ≤ sa - prostErrStepSlots) :
    (ctx ∗ ptsTo (ab 0) .full (leBytes64 boxPtr) ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
      ProtoAuthenticatorOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
      wt 27 [.i64 msgStr, .i64 msgLen, .i64 fldStr, .i64 fldLen] := by
  subst hlin
  have hstk := deps.baseCalleeStack_bounds
  have hchk := auth_chk_push pl (authMcs deps) (176 + Nat.max deps.allocStack deps.reallocStack) (by
    dsimp only [authMcs, spqrMergeAuthHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
  let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
  have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps rfl (ab 0) boxPtr entry 0 pa sa)
  rw [← auth_sym0 pl (authMcs deps)] at hspec
  iStart as [#hctx hbox ha40 hm hb hs hd herr hh]
  pm_do_errPush hctx, hspec,
    (prostErrPushWrapV2Spec heap block (ab 0) boxPtr entry 0 pa sa deps.allocStack deps.reallocStack),
    ab 0, boxPtr, [hbox ha40 herr hh], ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_s, hs_s⟩ => pa' sa' hpe ha48 herr' hh'
  wp_ret; iApply (pm_ret_err (pa := pa') (sa := sa') mErr hmm (by omega) (by omega)); iFrame

private theorem wp_auth_bytes_arm (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (isTag1 : Bool) (curF : Bool × Bool) (curM : ProtoAuthenticator)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
    (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
    (hlt_dv : rest.length < cur.length) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok (((if isTag1 then 1#32 else 2#32), wt_f), rest))
    (hloop_eq : mergeLoopBin ProtoAuthenticator.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 96 =
      mergeLoopBin ProtoAuthenticator.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 96)
    (hb : LoopBudgetU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 97 curF curM cur (rest0.length - len.toNat) 96 curPhys curSlots)
    (hih : ∀ (f' : Bool × Bool) (m' : ProtoAuthenticator) (c' : List (BitVec 8)) (p' s' : Nat),
      c'.length < cur.length → c'.length ≤ rest0.length →
      mergeLoopBin ProtoAuthenticator.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 96 =
        mergeLoopBin ProtoAuthenticator.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 96 →
      LoopBudgetU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 97 f' m' c' (rest0.length - len.toNat) 96 p' s' →
      (ctx ∗ ptsToUninit (ab 0) 48 ∗ AuthFlexOwn f' block msgPtr m' ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
      AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
        .lengthDelimited 8 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr]) :
    (ctx ∗ ptsToUninit (ab 0) 48 ∗ AuthFlexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
      .lengthDelimited (if isTag1 then 17 else 15)
      [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyVal &&& 7#64), .i64 slicePtr,
        .i64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hmax_lt := deps.h_maxWireLen_lt
  have hchk_bm := auth_chk_bytes pl (authMcs deps) deps.bytesStack (stackNeedU_bytes_le deps 0 5360 96 (by decide) (by decide))
  have ⟨hbm_p, hbm_s, hbm_can⟩ :
      bytesCostP mode deps.bytesPhys wt_f rest ≤ curPhys ∧
      bytesCostS mode deps.bytesSlots wt_f rest ≤ curSlots ∧
      (mode = .canon → (if isTag1 then curF.1 else curF.2) = true ∧
        ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) := by
    cases mode with
    | linear =>
      have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
      dsimp only [bytesCostP, bytesCostS]; exact ⟨by omega, by omega, fun h => nomatch h⟩
    | canon =>
      obtain ⟨_, cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt hdk hb
      unfold authStepCanon at hsc
      cases isTag1 <;> simp only [↓reduceIte, beq_self_eq_true, show (2#32 == 1#32) = false from rfl, Bool.false_eq_true] at hsc ⊢
      · rcases hfr : curF.2 with _ | _
        · simp [hfr] at hsc
        · rcases hmb : mergeBytes wt_f rest with _ | ⟨newBs, cur'⟩
          · simp [hfr, hmb, Except.toOption] at hsc
          · simp only [hfr, hmb, Except.toOption, Option.isSome_some, Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsc
            rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨hcp, hcs, fun _ => ⟨rfl, newBs, cur', rfl⟩⟩
      · rcases hfr : curF.1 with _ | _
        · simp [hfr] at hsc
        · rcases hmb : mergeBytes wt_f rest with _ | ⟨newBs, cur'⟩
          · simp [hfr, hmb, Except.toOption] at hsc
          · simp only [hfr, hmb, Except.toOption, Option.isSome_some, Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsc
            rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨hcp, hcs, fun _ => ⟨rfl, newBs, cur', rfl⟩⟩
  iStart as [#hctx ha48 hmsg hcur hdata hh]
  have hopen : AuthFlexOwn curF block msgPtr curM ⊢
      ⌜msgPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗ MaybeZeroCapByteVecOwn curF.1 block msgPtr curM.rootKey ∗
      MaybeZeroCapByteVecOwn curF.2 block (msgPtr + 24#64) curM.macKey := Entails.rfl
  iDestruct (hopen) with [hmsg] as [%hb48 hv1 hv2]
  cases isTag1
  · have hspec := fnSpecAt_atom_add_zero (fnSpecAt_subBytesMerge
      (sub_bytes_merge_u_ok deps curF.2 wt_f (msgPtr + 24#64) bufPtrPtr slicePtr dataPtr dq curM.macKey bs rest curPhys curSlots (by omega) hbm_can))
    rw [← auth_sym3 pl (authMcs deps)] at hspec
    pm_call_bytes hctx, hspec,
      (subBytesMergeV2Spec curF.2 heap block wt_f (msgPtr + 24#64) bufPtrPtr slicePtr dataPtr dq curM.macKey bs rest
        curPhys curSlots (bytesCostP mode deps.bytesPhys wt_f rest) (bytesCostS mode deps.bytesSlots wt_f rest) deps.bytesStack),
      [hv2 hcur hdata hh], ⟨hwt_tr8.symm, rfl, rfl, by omega, hbm_p, hbm_s⟩ => retBm hpost
    rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
    · dsimp only; iDestruct hpost as ⟨%pa', %sa', %hpe, hv2', hb', hs', hd', herr, hh'⟩
      rcases hpe with ⟨hpa_b, hsa_b⟩
      iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retBm) (k := 0)) with [herr] as [%hne0 herr]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_protoAuthenticator_mergeField
        hdv0 hlen_le hgt hdk (show ProtoAuthenticator.mergeField curM 2#32 wt_f rest 96 = .error emb by
          simp only [ProtoAuthenticator.mergeField, Bind.bind, Except.bind, hmb]; rfl) hloop_eq hb
      subst hlin; dsimp only [bytesCostP, bytesCostS] at hpa_b hsa_b
      wp_steps; wp_branch hnz
      · iDestruct (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
        wp_steps; wp_jump
        iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn curF.1 block msgPtr curM.rootKey) with [hv1] as hv1'
        iApply (wp_auth_27 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          rfl .lengthDelimited curM retBm _ _ _ _ pa' sa' e hmm (by omega) (by omega) (by omega) (by omega))
        iFrame; unfold ProtoAuthenticatorOwn; iSplit; · exact hb48
        · iFrame
      · exfalso; exact hne0 (by simpa using hnz)
    · dsimp only; iDestruct hpost as ⟨%pa', %sa', %hpe, hv2', hcur', hd', hh'⟩
      have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
      have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_protoAuthenticator_mergeField hgt hdk
        (show ProtoAuthenticator.mergeField curM 2#32 wt_f rest 96 = .ok ({ curM with macKey := newBs }, rest') by
          simp only [ProtoAuthenticator.mergeField, Bind.bind, Except.bind, hmb]; rfl)
        (costP := bytesCostP mode deps.bytesPhys wt_f rest) (costS := bytesCostS mode deps.bytesSlots wt_f rest)
        (nextF := (curF.1, false))
        (fun hlin => by subst hlin; have := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur.length - rest'.length by omega); have := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur.length - rest'.length by omega); exact ⟨by dsimp only [bytesCostP]; omega, by dsimp only [bytesCostS]; omega⟩)
        (fun hcan => by have ⟨hfr2, _⟩ := hbm_can hcan; simp [authStepCanon, hmb, Except.toOption, bytesCostP, bytesCostS, hcan]; simpa using hfr2)
        hpe.2.1 hpe.2.2 hloop_eq hb
      wp_steps; wp_branch hnz
      · exfalso; simp [hpe.1] at hnz
      · wp_steps; wp_jump
        iApply (hih (curF.1, false) { curM with macKey := newBs } rest' pa' sa' (by omega) (by omega) hloop' hb')
        iFrame; unfold AuthFlexOwn; iSplit; · exact hb48
        · simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; iFrame
  · have hspec := fnSpecAt_atom_add_zero (fnSpecAt_subBytesMerge
      (sub_bytes_merge_u_ok deps curF.1 wt_f msgPtr bufPtrPtr slicePtr dataPtr dq curM.rootKey bs rest curPhys curSlots (by omega) hbm_can))
    rw [← auth_sym3 pl (authMcs deps)] at hspec
    pm_call_bytes hctx, hspec,
      (subBytesMergeV2Spec curF.1 heap block wt_f msgPtr bufPtrPtr slicePtr dataPtr dq curM.rootKey bs rest
        curPhys curSlots (bytesCostP mode deps.bytesPhys wt_f rest) (bytesCostS mode deps.bytesSlots wt_f rest) deps.bytesStack),
      [hv1 hcur hdata hh], ⟨hwt_tr8.symm, rfl, rfl, by omega, hbm_p, hbm_s⟩ => retBm hpost
    rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
    · dsimp only; iDestruct hpost as ⟨%pa', %sa', %hpe, hv1', hb', hs', hd', herr, hh'⟩
      rcases hpe with ⟨hpa_b, hsa_b⟩
      iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retBm) (k := 0)) with [herr] as [%hne0 herr]
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_protoAuthenticator_mergeField
        hdv0 hlen_le hgt hdk (show ProtoAuthenticator.mergeField curM 1#32 wt_f rest 96 = .error emb by
          simp only [ProtoAuthenticator.mergeField, Bind.bind, Except.bind, hmb]; rfl) hloop_eq hb
      subst hlin; dsimp only [bytesCostP, bytesCostS] at hpa_b hsa_b
      wp_steps; wp_branch hnz
      · iDestruct (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
        wp_steps; wp_jump
        iDestruct (maybeZeroCapByteVec_to_spqrByteVecOwn curF.2 block (msgPtr + 24#64) curM.macKey) with [hv2] as hv2'
        iApply (wp_auth_27 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
          rfl .lengthDelimited curM retBm _ _ _ _ pa' sa' e hmm (by omega) (by omega) (by omega) (by omega))
        iFrame; unfold ProtoAuthenticatorOwn; iSplit; · exact hb48
        · iFrame
      · exfalso; exact hne0 (by simpa using hnz)
    · dsimp only; iDestruct hpost as ⟨%pa', %sa', %hpe, hv1', hcur', hd', hh'⟩
      have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
      have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_protoAuthenticator_mergeField hgt hdk
        (show ProtoAuthenticator.mergeField curM 1#32 wt_f rest 96 = .ok ({ curM with rootKey := newBs }, rest') by
          simp only [ProtoAuthenticator.mergeField, Bind.bind, Except.bind, hmb]; rfl)
        (costP := bytesCostP mode deps.bytesPhys wt_f rest) (costS := bytesCostS mode deps.bytesSlots wt_f rest)
        (nextF := (false, curF.2))
        (fun hlin => by subst hlin; have := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur.length - rest'.length by omega); have := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur.length - rest'.length by omega); exact ⟨by dsimp only [bytesCostP]; omega, by dsimp only [bytesCostS]; omega⟩)
        (fun hcan => by have ⟨hfr1, _⟩ := hbm_can hcan; simp [authStepCanon, hmb, Except.toOption, bytesCostP, bytesCostS, hcan]; simpa using hfr1)
        hpe.2.1 hpe.2.2 hloop_eq hb
      wp_steps; wp_branch hnz
      · exfalso; simp [hpe.1] at hnz
      · wp_steps; wp_jump
        iApply (hih (false, curF.2) { curM with rootKey := newBs } rest' pa' sa' (by omega) (by omega) hloop' hb')
        iFrame; unfold AuthFlexOwn; iSplit; · exact hb48
        · simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; iFrame

private theorem wp_auth_loop (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (fuel : Nat) (curF : Bool × Bool) (curM : ProtoAuthenticator) (cur : List (BitVec 8)) (curPhys curSlots : Nat),
      cur.length ≤ fuel → cur.length ≤ rest0.length →
      mergeLoopBin ProtoAuthenticator.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 96 =
        mergeLoopBin ProtoAuthenticator.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 96 →
      LoopBudgetU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 97 curF curM cur (rest0.length - len.toNat) 96 curPhys curSlots →
      (ctx ∗ ptsToUninit (ab 0) 48 ∗ AuthFlexOwn curF block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab (tailPost := tailPost)
        .lengthDelimited 8 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 bufPtrPtr, .i64 msgPtr] := by
  intro fuel
  refine Nat.strongRecOn fuel fun fuel ih curF curM cur curPhys curSlots hfuel hcur_le hloop_eq hb => ?_
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  have hdv_b := fun (hgt : rest0.length - len.toNat < cur.length) => loopBudgetU_varint_le deps hgt hb
  have hchk_dv := auth_chk_dv pl (authMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5360 96 (by decide) (by decide))
  iStart as [#hctx ha48 hmsg hcur hdata hh]
  pm_loop_key_cascade bufPtrPtr, slicePtr, dataPtr, bs, rest0, len, cur, ab 0,
    [hctx ha48 hmsg hcur hdata hh],
    protoPrefixStep_protoAuthenticator_mergeField, hdv0, hr0_sub, hr0_le, hlen_le,
    hcur_lt64, hlim_lt64, hloop_eq, hb,
    (by
      have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega)
          (loopBudgetU_decode_varint_ok_or_lin ‹rest0.length - len.toNat < cur.length› hb)))
      rw [← auth_sym4 pl (authMcs deps)] at h; exact h),
    (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots deps.varintPhys deps.varintSlots deps.varintStack),
    (hdv_b ‹_›).1, (hdv_b ‹_›).2,
    flexToOwn := authFlexOwn_to_own curF block msgPtr curM,
    okRet := (fun hmm hpa hsa => wp_auth_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab .lengthDelimited curM cur curPhys curSlots hmm hpa hsa),
    errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_auth_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab hlin .lengthDelimited curM bp pa sa e hmm hpa hsa),
    errStore := (fun hlin k hk tbs ht e hmm hp hs hpa hsa => wp_auth_5 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab hlin .lengthDelimited curM k hk tbs ht curPhys curSlots e hab0 hmm hp hs hpa hsa)
    => keyVal rest wt_f tag hgt hlt_dv hwt_lt hwt_tr8 hdk
  have hih_next := fun f' m' c' p' s' (hlt : c'.length < cur.length) hle =>
    ih c'.length (by omega) f' m' c' p' s' (Nat.le_refl _) hle
  wp_steps; wp_branch ht1
  · have ht1_eq : tag = 1#32 := pm_tag_eq (by simpa [tag] using ht1)
    iApply (wp_auth_bytes_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
      rest0 len hbs_max hdv0 hr0_le hlen_le true curF curM cur rest keyVal wt_f curPhys curSlots
      hcur_le hgt hlt_dv hwt_tr8 (by rwa [← ht1_eq]) hloop_eq hb hih_next); iFrame
  · have ht1_ne : tag ≠ 1#32 := pm_tag_ne (by simpa [tag] using ht1)
    wp_steps; wp_branch ht2
    · have ht2_ne : tag ≠ 2#32 := pm_tag_ne (by simpa [tag] using ht2)
      have hlin := loopU_step_not_canon hgt hdk (by simp [authStepCanon, tag, ht1_ne, ht2_ne]) hb
      subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_sk := auth_chk_skip pl (authMcs deps) deps.skipStack (by
        dsimp only [authMcs, spqrMergeAuthHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      have hspec_sk := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
        (sub_skip_field_u_ok deps rfl wt_f tag 96 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega)))
      rw [← auth_sym2 pl (authMcs deps)] at hspec_sk
      have ht1_ne' : keyVal.truncate 32 >>> 3 ≠ 1#32 := ht1_ne
      have ht2_ne' : keyVal.truncate 32 >>> 3 ≠ 2#32 := ht2_ne
      pm_skip_arm_ne hctx, hspec_sk,
        (subSkipFieldV2Spec heap block wt_f tag 96 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots deps.skipPhys deps.skipSlots deps.skipStack),
        [hmsg hcur hdata hh], ⟨hwt_tr8.symm, pm_tag_trunc32_zext64 tag, rfl, rfl, by omega, by omega, by omega⟩,
        curF, curM,
        protoPrefixStep_protoAuthenticator_mergeField, hdv0, hlen_le, hgt, hdk, hloop_eq, hb,
        flexToOwn := authFlexOwn_to_own curF block msgPtr curM,
        stepErr := (fun esk hsk => by dsimp only [tag] at hsk; simp only [ProtoAuthenticator.mergeField, beq_eq_false_iff_ne.mpr ht1_ne', beq_eq_false_iff_ne.mpr ht2_ne', Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk]; rfl),
        stepOk := (fun rest' hsk => by dsimp only [tag] at hsk; simp only [ProtoAuthenticator.mergeField, beq_eq_false_iff_ne.mpr ht1_ne', beq_eq_false_iff_ne.mpr ht2_ne', Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk]),
        errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_auth_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab hlin .lengthDelimited curM bp pa sa e hmm hpa hsa)
        => rest' hlt_sk hloop' hb'
      iApply (hih_next curF curM rest' curPhys curSlots (by omega) (by omega) hloop' hb'); iFrame
    · have ht2_eq : tag = 2#32 := pm_tag_eq (by simpa [tag] using ht2)
      iApply (wp_auth_bytes_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
        rest0 len hbs_max hdv0 hr0_le hlen_le false curF curM cur rest keyVal wt_f curPhys curSlots
        hcur_le hgt hlt_dv hwt_tr8 (by rwa [← ht2_eq]) hloop_eq hb hih_next); iFrame

/-- Unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<Authenticator>`
(`depth = 97`, `maxStack = 1`) over both `.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`). -/
public theorem merge_authenticator_unified_atom_ok (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcan : mode = .canon → (mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt fr0 msg bs 97).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (_h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeAuthenticatorAtom.id) ctx
      (prostMessageMergeUnifiedSpec (fun b p _ m => AuthFlexOwn fr0 b p m) ProtoAuthenticatorOwn
        ProtoAuthenticator.mergeField heap block wt 97 1 msgPtr bufPtrPtr slicePtr dataPtr dq
        msg bs physAvail slotsAvail
        (msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 97)
        (msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 97)
        (deps.stackNeedU 0 5360)) := by
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hframe : spqrMergeAuthHints.layout.frameSize < deps.stackNeedU 0 5360 := by
    cases mode <;> dsimp only [spqrMergeAuthHints, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed] <;> omega
  refine liftFn_prostMerge_abiCallOk mergeAuthenticatorAtom spqrMergeAuthMachCFG spqrMergeAuthHints
    spqrMergeAuthIR authenticatorCallOffs 48 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hcode := hcode) (hven_no := hven) (hdec := spqrMergeAuth_decompiled) (hframe := hframe) (hbody := ?_)
  intro ab wtVal tailPost hab0 hwt_tr _hdep hbs_lt62 hphys hslots
  have hchk_dv := auth_chk_dv pl (authMcs deps) deps.varintStack (stackNeedU_varint_le deps 0 5360 96 (by decide) (by decide))
  iStart as [#hctx ha48 hmsg hbuf hdata hh]
  pm_entry_styleA ProtoAuthenticator.mergeField, msg, 97, 96,
    bufPtrPtr, slicePtr, dataPtr, bs, wt, wtVal, hwt_tr, ab 0,
    [hctx ha48 hmsg hbuf hdata hh],
    protoPrefixStep_protoAuthenticator_mergeField, hcan, hphys, hslots,
    deps,
    (by
      have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin hcan)))
      rw [← auth_sym4 pl (authMcs deps)] at h; exact h),
    (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail deps.varintPhys deps.varintSlots deps.varintStack),
    flexToOwn := authFlexOwn_to_own fr0 block msgPtr msg,
    errRet := (fun hlin bp pa sa e hmm hpa hsa => wp_auth_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab hlin .lengthDelimited msg bp pa sa e hmm hpa hsa),
    errStore := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa => wp_auth_5 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa)
    => len rest0 hdv0 hlt0 hr0_sub hr0_lt64 hlen_le hb0 hcur
  iApply (wp_auth_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab
    rest0 len hab0 hbs_max hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
    rest0.length fr0 msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_refl _) rfl hb0); iFrame

end AuthV2

/-- Verified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<Authenticator>`
(`depth = 97`, `maxStack = 1`). -/
public theorem merge_authenticator_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : ProtoAuthenticator) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcode : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeAuthenticatorAtom.id) ctx
      (prostMessageMergeSpec ProtoAuthenticatorOwn ProtoAuthenticator.mergeField
        m.Heap m.Block wt 97 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed ProtoAuthenticator.mergeField deps.stepPhys deps.errPhys 1 wt msg bs 97)
        (mergeSlotsNeed ProtoAuthenticator.mergeField deps.stepSlots deps.errSlots 1 wt msg bs 97)
        (deps.levelStackNeed 0)) :=
  merge_authenticator_unified_atom_ok (spqrProtoCodecDepsToU deps) msgPtr bufPtrPtr slicePtr dataPtr
    dq (false, false) msg bs physAvail slotsAvail wt hbs_max (fun h => nomatch h) hcode h_ro_cst8_48 hven

end LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch
