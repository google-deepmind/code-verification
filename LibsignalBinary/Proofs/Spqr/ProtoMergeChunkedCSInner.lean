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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedBBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec
import LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedB
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked

/-!
# SPQR v1.6.0 `chunked::Ct1Sampled` Exits & Tags 1–2 (`ProtoMergeChunkedCSInner`)

Pure nested-vector length bound, error-epilogue helpers (`0x78`, `0x70`, `0x260`), and field-tag
`1` (`uc`) and `2` (`sendingCt1`) merge proofs for
`prost::encoding::message::merge<pqrpb::v1_state::chunked::Ct1Sampled>` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSInner

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails bupd_mono bupd_frame_r sepConj_mono_left
  ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro MachineRegs CalleeSavedPreserved regsOwn StackBelow Reaches)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder V1State pbToProtoPolyEncoder)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey skipField mergeMessage mergeOptMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin protoPrefixStep_chunked_ct1Sampled_mergeField)
open LibsignalBinary.Generated.Spqr (cst8_off48Atom)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrNestedByteVecOwn ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn ChunkedCt1SampledPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergeAuthenticatorAtom mergePolyDecoderAtom mergePolyEncoderAtom mergeUnchunkedCt1SentAtom
  mergeChunkedCt1SampledAtom prostErrStepPhys prostErrStepSlots
  ProstSubCursorOwn skipField_suffix mergeMessage_suffix
  prostDecodeErrOwn_mono mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX24 SavedFrame128X24
  regs_with_x0 err_ptr_ne_zero cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec (mergeMessage_count_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs polyDec_mergeMessage_pts_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs
  polyEnc_mergeMessage_pts_polys_le merge_polynomial_encoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedBBase (unchunkedCt1SentCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunkedB (merge_unchunked_ct1_sent_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase (
  cst16NicheBytes leBytes128_cst16NicheBytes
  spFrame128_bounds uninit64_join
  errOff16_uninit_tail errOff16_box_to_uninit reaches_uninit16
  sub_msg_err_rem
  spqrByteVecOwn_open spqrByteVecOwn_close
  spqrNestedByteVecOwn_open spqrNestedByteVecOwn_close
  reaches_optPolyEnc_none_to_uninit
  reaches_optUcCt1Sent_none_to_uninit)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec
  PolyEncFlexOwn UcCt1SentFlexOwn SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_message_merge_u_ok
  loopU_err_of_field loopU_step_not_canon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  stackNeedU_sub_le polyEncStepCanon ucCt1SentStepCanon chunkedCSStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (
  polyEncFlexOwn_default_of_stps ucCt1SentFlexOwn_default_of_stps)

/-- Call-site offsets inside `mergeChunkedCt1SampledAtom`. -/
@[expose] def chunkedCt1SampledCallOffs : List Nat :=
  [0x30, 0x70, 0xb4, 0xd0, 0x12c, 0x160, 0x1a0, 0x260]

/-- Maximum nested repeated-bytes vector length inside `V1State.Chunked.Ct1Sampled`. -/
@[expose] def chunkedCt1SampledMaxVecLen (m : V1State.Chunked.Ct1Sampled) : Nat :=
  Nat.max
    (match m.sendingCt1 with | none => 0 | some e => Nat.max e.pts.length e.polys.length)
    (match m.receivingEk with | none => 0 | some d => d.pts.length)

abbrev csMf := V1State.Chunked.Ct1Sampled.mergeField

/-! ## 1. Pure `mergeMessage` Nested-Vector Length Bound -/

theorem chunkedCS_mergeField_vec_step (m : V1State.Chunked.Ct1Sampled)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) (d : Nat)
    (m' : V1State.Chunked.Ct1Sampled) (rest' : List (BitVec 8))
    (hok : V1State.Chunked.Ct1Sampled.mergeField m tag wt rest d = .ok (m', rest')) :
    chunkedCt1SampledMaxVecLen m' + rest'.length ≤
      chunkedCt1SampledMaxVecLen m + rest.length := by
  unfold V1State.Chunked.Ct1Sampled.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok; unfold mergeOptMessage at hok
    rcases hm : mergeMessage V1State.Unchunked.Ct1Sent.mergeField wt (m.uc.getD default) rest d with _ | ⟨_, _⟩ <;>
      simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; have ⟨_, hle⟩ := mergeMessage_suffix hm
    dsimp only [chunkedCt1SampledMaxVecLen]; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok; unfold mergeOptMessage at hok
      rcases hopt : m.sendingCt1 with _ | e0 <;> simp only [hopt, Option.getD] at hok
      · rcases hm : mergeMessage PolynomialEncoder.mergeField wt default rest d with _ | ⟨e', rest''⟩ <;>
          simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩
        obtain ⟨hpts, hpolys⟩ := polyEnc_mergeMessage_pts_polys_le hm
        have ⟨_, hle⟩ := mergeMessage_suffix hm
        change e'.pts.length + rest''.length ≤ 0 + rest.length at hpts
        change e'.polys.length + rest''.length ≤ 0 + rest.length at hpolys
        dsimp only [chunkedCt1SampledMaxVecLen]; rw [hopt]; simp only [Nat.max_def]; split_ifs <;> omega
      · rcases hm : mergeMessage PolynomialEncoder.mergeField wt e0 rest d with _ | ⟨e', rest''⟩ <;>
          simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩
        obtain ⟨hpts, hpolys⟩ := polyEnc_mergeMessage_pts_polys_le hm
        have ⟨_, hle⟩ := mergeMessage_suffix hm
        dsimp only [chunkedCt1SampledMaxVecLen]; rw [hopt]; simp only [Nat.max_def]; split_ifs <;> omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h3 : tag == 3#32
      · simp only [h3, ↓reduceIte] at hok; unfold mergeOptMessage at hok
        rcases hopt : m.receivingEk with _ | d0 <;> simp only [hopt, Option.getD] at hok
        · rcases hm : mergeMessage PolynomialDecoder.mergeField wt default rest d with _ | ⟨d', rest''⟩ <;>
            simp [hm, Bind.bind, Except.bind] at hok
          rcases hok with ⟨rfl, rfl⟩; have hpts := polyDec_mergeMessage_pts_le hm
          have ⟨_, hle⟩ := mergeMessage_suffix hm
          change d'.pts.length + rest''.length ≤ 0 + rest.length at hpts
          dsimp only [chunkedCt1SampledMaxVecLen]; rw [hopt]; simp only [Nat.max_def]; split_ifs <;> omega
        · rcases hm : mergeMessage PolynomialDecoder.mergeField wt d0 rest d with _ | ⟨d', rest''⟩ <;>
            simp [hm, Bind.bind, Except.bind] at hok
          rcases hok with ⟨rfl, rfl⟩; have hpts := polyDec_mergeMessage_pts_le hm
          have ⟨_, hle⟩ := mergeMessage_suffix hm
          dsimp only [chunkedCt1SampledMaxVecLen]; rw [hopt]; simp only [Nat.max_def]; split_ifs <;> omega
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; have ⟨hle, _⟩ := skipField_suffix hm; omega

theorem chunkedCS_mergeMessage_vec_le {wt : WireType} {m m' : V1State.Chunked.Ct1Sampled}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage V1State.Chunked.Ct1Sampled.mergeField wt m bs d = .ok (m', rest')) :
    chunkedCt1SampledMaxVecLen m' + rest'.length ≤
      chunkedCt1SampledMaxVecLen m + bs.length :=
  mergeMessage_count_le protoPrefixStep_chunked_ct1Sampled_mergeField
    (fun m tag wt rest d m' rest' hok =>
      Nat.le_trans (chunkedCS_mergeField_vec_step m tag wt rest d m' rest' hok) (Nat.le_succ _)) hok

/-! ## 2. Loop Environment, Error Exits, Tag 1 (`uc`), & Tag 2 (`sendingCt1`) -/

section Ct1SampledInner

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx]
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : V1State.Chunked.Ct1Sampled) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat)

abbrev csPost (wt : WireType) (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (deps.stackNeedU 2 5600) ∗
    (prostMessageMergeUnifiedSpec ChunkedCt1SampledPBOwn ChunkedCt1SampledPBOwn csMf
      heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode csMf chunkedCSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99)
      (msgSlotsNeedU mode csMf chunkedCSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99)
      (deps.stackNeedU 2 5600)).post rb0 rb'

abbrev CsStep (off : BitVec 64) (rb0 rb : MachineRegs)
    (curM : V1State.Chunked.Ct1Sampled) (cur : List (BitVec 8)) (pa sa : Nat) : Prop :=
  Reaches onExit (pl.atomAddr mergeChunkedCt1SampledAtom.id + off)
    (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
      ptsTo (rb0.sp - 128#64) .full cst16NicheBytes ∗
      ptsToUninit ((rb0.sp - 128#64) + 16#64) 48 ∗ SavedFrame128X24 (rb0.sp - 128#64) rb0 ∗
      ChunkedCt1SampledPBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
    (csPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0)

abbrev CsIH (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) (fuel : Nat) : Prop :=
  ∀ (curM : V1State.Chunked.Ct1Sampled) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (rb : MachineRegs),
    cur.length - (rest0.length - len.toNat) ≤ fuel → cur.length ≤ rest0.length →
    chunkedCt1SampledMaxVecLen curM + cur.length ≤ deps.maxVecCap →
    rb.sp = rb0.sp - 128#64 → rb.x19 = bufPtrPtr → rb.x20 = msgPtr → rb.x21 = slicePtr →
    rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat) → rb.x23 = 1#64 → rb.x24 = 8#64 →
    CsAboveX24 rb0 rb →
    mergeLoopBin csMf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
      mergeLoopBin csMf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98 →
    LoopBudgetU mode csMf chunkedCSStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
      3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots →
    CsStep deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0xc0#64 rb0 rb curM cur curPhys curSlots

structure CsLoopEnv (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) : Prop where
  hcode : ctx ⊢ CodeAtomLoaded mergeChunkedCt1SampledAtom pl
  hcode_uc : ctx ⊢ CodeAtomLoaded mergeUnchunkedCt1SentAtom pl
  hcode_enc : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl
  hcode_dec : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl
  hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl
  h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl
  hven : AtomNoVeneers pl mergeChunkedCt1SampledAtom.id chunkedCt1SampledCallOffs
  hven_uc : AtomNoVeneers pl mergeUnchunkedCt1SentAtom.id unchunkedCt1SentCallOffs
  hven_enc : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs
  hven_dec : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs
  hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs
  hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots
  hsp0 : rb0.sp.toNat % 16 = 0
  hsp_bound : 128 ≤ rb0.sp.toNat
  hbs_max : bs.length ≤ deps.maxWireLen
  hdv0 : decodeVarint bs = .ok (len, rest0)
  hr0_le : rest0.length ≤ bs.length
  hlen_le : len.toNat ≤ rest0.length

structure CsFieldEnv (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 : MachineRegs) (fuel : Nat)
    (curM : V1State.Chunked.Ct1Sampled) (cur rest : List (BitVec 8))
    (keyVal : BitVec 64) (curPhys curSlots : Nat) (rb : MachineRegs) : Prop where
  hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1
  hcur_le : cur.length ≤ rest0.length
  hvec_cur : chunkedCt1SampledMaxVecLen curM + cur.length ≤ deps.maxVecCap
  hgt : rest0.length - len.toNat < cur.length
  hlt_dv : rest.length < cur.length
  hrb_sp : rb.sp = rb0.sp - 128#64
  hx0 : rb.x0 = keyVal &&& 7#64
  hx19 : rb.x19 = bufPtrPtr
  hx20 : rb.x20 = msgPtr
  hx21 : rb.x21 = slicePtr
  hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)
  hx23 : rb.x23 = 1#64
  hx24 : rb.x24 = 8#64
  hcs_dv : CsAboveX24 rb0 rb
  hloop_eq : mergeLoopBin csMf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
    mergeLoopBin csMf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98
  hb : LoopBudgetU mode csMf chunkedCSStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
    3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots

set_option linter.unusedSectionVars false in
theorem cs_err78 (_hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.Ct1Sampled) (pa' sa' : Nat)
    (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedCt1SampledAtom pl)
    (hmm : mergeMessage csMf wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 128 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hcs0 : CsAboveX24 rb0 rb)
    (hpa' : physAvail - msgPhysNeedU mode csMf chunkedCSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa')
    (hsa' : slotsAvail - msgSlotsNeedU mode csMf chunkedCSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa') :
    Reaches onExit (pl.atomAddr mergeChunkedCt1SampledAtom.id + 0x78#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 16 ∗ ptsToUninit ((rb0.sp - 128#64) + 16#64) 48 ∗
        SavedFrame128X24 (rb0.sp - 128#64) rb0 ∗
        ChunkedCt1SampledPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block rb.x1 3 ∗ heap pa' sa')
      (csPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  have ⟨hsp_al, _, _, _, _, _, _⟩ := spFrame128_bounds hsp0 hsp_bound
  have hrb_eq : rb = { rb with sp := rb0.sp - 128#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  unfold csPost prostMessageMergeUnifiedSpec; rw [hmm]
  cases hcs0
  sep_rw [Entails.of_eq (uninit64_join (rb0.sp - 128#64))]
  dsimp only [SavedFrame128X24]; sym_steps; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ mErr))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa'))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa'))
  have hp := And.intro hpa' hsa'; sep_frame

set_option linter.unusedSectionVars false in
theorem cs_err70 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.Ct1Sampled)
    (initBytes : List (BitVec 8)) (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedCt1SampledAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedCt1SampledAtom.id chunkedCt1SampledCallOffs)
    (hmm : mergeMessage csMf wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 128 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hx0 : rb.x0 = (rb0.sp - 128#64) + 16#64)
    (hcs0 : CsAboveX24 rb0 rb)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode csMf chunkedCSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode csMf chunkedCSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedCt1SampledAtom.id + 0x70#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 16 ∗
        ptsTo ((rb0.sp - 128#64) + 16#64) .full initBytes ∗
        ptsToUninit (((rb0.sp - 128#64) + 16#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        SavedFrame128X24 (rb0.sp - 128#64) rb0 ∗
        ChunkedCt1SampledPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      (csPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv70 := veneerAt_of_all hven (off := 0x70); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _, herr48, _, _⟩ := spFrame128_bounds hsp0 hsp_bound
  obtain ⟨hl48, hl8, hkind⟩ := hinit
  have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 2 5600 - 128 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  have hrb_eq : rb = { rb with sp := rb0.sp - 128#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  rw [errOff16_uninit_tail (rb0.sp - 128#64) initBytes.length]
  sym_call (err_from_uninit_u_ok deps rfl ((rb0.sp - 128#64) + 16#64) initBytes 3 pa sa)
  sym_steps to 0x78; sym_bind_regs rb78
  exact Reaches.mono_pre (by sep_perm)
    (cs_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rb78 hcode hmm hsp0 hsp_bound
      rfl (hcs0.of_sym_call rb78 hcs) hpa' hsa')

set_option linter.unusedSectionVars false in
theorem cs_err260 (hlin : mode = .linear) (wt : WireType) (mErr : V1State.Chunked.Ct1Sampled)
    (boxPtr : BitVec 64) (k_in pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedCt1SampledAtom pl)
    (hven : AtomNoVeneers pl mergeChunkedCt1SampledAtom.id chunkedCt1SampledCallOffs)
    (hmm : mergeMessage csMf wt msg bs 99 = .error e)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 128 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 128#64) (hx0 : rb.x0 = (rb0.sp - 128#64) + 16#64)
    (hcs0 : CsAboveX24 rb0 rb)
    (hk_in : k_in ≤ 2) (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode csMf chunkedCSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode csMf chunkedCSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
    Reaches onExit (pl.atomAddr mergeChunkedCt1SampledAtom.id + 0x260#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsToUninit (rb0.sp - 128#64) 16 ∗
        ptsToU64 ((rb0.sp - 128#64) + 16#64) .full boxPtr ∗
        ptsToUninit (((rb0.sp - 128#64) + 16#64) + 8#64) 40 ∗
        SavedFrame128X24 (rb0.sp - 128#64) rb0 ∗
        ChunkedCt1SampledPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr k_in ∗ heap pa sa)
      (csPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
  subst hlin
  have hv260 := veneerAt_of_all hven (off := 0x260); have hstk := deps.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _, _, _, _⟩ := spFrame128_bounds hsp0 hsp_bound
  have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 2 5600 - 128 := by
    dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
  let entry : ProstStackEntry := ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩
  have hpure_push : rb.x0 = (rb0.sp - 128#64) + 16#64 ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ k_in ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨hx0, rfl, rfl, rfl, rfl, by omega, hp_step, hs_step⟩
  have hrb_eq : rb = { rb with sp := rb0.sp - 128#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_call (err_push_wrap_u_ok deps rfl ((rb0.sp - 128#64) + 16#64) boxPtr entry k_in pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
  sep_rw [prostDecodeErrOwn_mono block boxPtr (show k_in + 1 ≤ 3 by omega)]
  sym_steps to 0x78; sym_bind_regs rb78
  refine Reaches.bupd_left (Entails.trans
    (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsToU64 ((rb0.sp - 128#64) + 16#64) .full boxPtr ∗
        ptsToUninit (((rb0.sp - 128#64) + 16#64) + 8#64) 40) ∗ _)
    (Entails.trans (sepConj_mono_left _ (errOff16_box_to_uninit (rb0.sp - 128#64) boxPtr))
      (bupd_frame_r _ _))) ?_
  exact Reaches.mono_pre (by sep_perm)
    (cs_err78 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
      pa' sa' e rb0 rb78 hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rb78 hcs)
      (by omega) (by omega))

set_option linter.unusedSectionVars false in
private theorem cs_tag1_call {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : CsLoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : CsIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curM : V1State.Chunked.Ct1Sampled} {ucFr : Bool × Bool × Bool} {ucInit : V1State.Unchunked.Ct1Sent}
    {cur rest : List (BitVec 8)} {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : CsFieldEnv deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rest0 len rb0 fuel curM cur rest keyVal curPhys curSlots rb)
    (hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (huc_init : ucInit = curM.uc.getD default)
    (huc_can : mode = .canon → curM.uc = none ∧ ucFr = (true, true, true))
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((1#32, wt_f), rest)) :
    Reaches onExit (pl.atomAddr mergeChunkedCt1SampledAtom.id + 0x198#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsTo (rb0.sp - 128#64) .full cst16NicheBytes ∗
        ptsToUninit ((rb0.sp - 128#64) + 16#64) 48 ∗ SavedFrame128X24 (rb0.sp - 128#64) rb0 ∗
        UcCt1SentFlexOwn ucFr block msgPtr ucInit ∗
        OptPolyEncoderPBOwn block (msgPtr + 0x80#64) .full curM.sendingCt1 ∗
        OptPolyDecoderPBOwn block (msgPtr + 0xb8#64) .full curM.receivingEk ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (csPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := env.hcode; have hcode_uc := env.hcode_uc; have hcode_auth := env.hcode_auth
  have h_ro_cst8_48 := env.h_ro_cst8_48; have hven := env.hven; have hven_uc := env.hven_uc
  have hven_auth := env.hven_auth; have hsp0 := env.hsp0; have hsp_bound := env.hsp_bound
  have hbs_max := env.hbs_max; have hdv0 := env.hdv0; have hr0_le := env.hr0_le; have hlen_le := env.hlen_le
  have hfuel := fe.hfuel; have hcur_le := fe.hcur_le; have hvec_cur := fe.hvec_cur
  have hgt := fe.hgt; have hlt_dv := fe.hlt_dv
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hx24 := fe.hx24
  have hcs_dv := fe.hcs_dv; have hloop_eq := fe.hloop_eq; have hb := fe.hb
  have hv1a0 := veneerAt_of_all hven (off := 0x1a0)
  have ⟨hsp_al, _, _, _, herr48, _, _⟩ := spFrame128_bounds hsp0 hsp_bound
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have htr_wt := hwt_tr8.symm
  have hneed_sub : deps.stackNeedU 1 5472 ≤ deps.stackNeedU 2 5600 - 128 :=
    stackNeedU_sub_le deps 1 2 5472 5600 128 (by omega) (by omega) (by omega)
  have herr_imp : ∀ e, mergeMessage V1State.Unchunked.Ct1Sent.mergeField wt_f ucInit rest 98 = .error e →
      csMf curM 1#32 wt_f rest 98 = .error e := by
    intro e he; subst huc_init
    simp only [csMf, V1State.Chunked.Ct1Sampled.mergeField,
      show (1#32 == 1#32) = true from rfl, ↓reduceIte, mergeOptMessage_err he, Bind.bind, Except.bind]
  have hok_imp : ∀ u' rest', mergeMessage V1State.Unchunked.Ct1Sent.mergeField wt_f ucInit rest 98 = .ok (u', rest') →
      ∃ nextM, csMf curM 1#32 wt_f rest 98 = .ok (nextM, rest') := by
    intro u' rest' hok; subst huc_init
    exact ⟨{ curM with uc := some u' }, by
      simp only [csMf, V1State.Chunked.Ct1Sampled.mergeField,
        show (1#32 == 1#32) = true from rfl, ↓reduceIte, mergeOptMessage_ok hok, Bind.bind, Except.bind]⟩
  have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ := sub_msg_need_le_u
    (subSc := ucCt1SentStepCanon) (subF0 := ucFr) (nextF := ())
    (by decide : 2 ≤ 3) hgt hlt_dv hdk
    herr_imp hok_imp
    (fun hcan f' p s hsc => by
      obtain ⟨hnone, hfr_eq⟩ := huc_can hcan
      have hinit_eq : ucInit = default := by rw [huc_init, hnone]; rfl
      subst hfr_eq; subst hinit_eq
      simp only [chunkedCSStepCanon, show (1#32 == 1#32) = true from rfl, hnone, Option.isNone_none,
        Bool.and_self, ↓reduceIte] at hsc
      rcases hmc : mergeMsgCanon V1State.Unchunked.Ct1Sent.mergeField ucCt1SentStepCanon
          wt_f (true, true, true) default rest 98 with _ | ⟨rf, p0, s0⟩
      · simp [hmc] at hsc
      · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, rfl⟩)
    hb
  have hdepth98 : (98 : Nat) ≤ RECURSION_LIMIT := by decide
  have hrest_lt62 : rest.length < 2 ^ 62 := by omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := keyVal &&& 7#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x1a0
  sym_call (sub_message_merge_u_ok (merge_unchunked_ct1_sent_unified_atom_ok deps msgPtr bufPtrPtr slicePtr
    (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq ucFr ucInit rest
    curPhys curSlots wt_f (by omega) hsub_can hcode_uc hcode_auth h_ro_cst8_48 hven_uc hven_auth))
  rcases hsub : mergeMessage V1State.Unchunked.Ct1Sent.mergeField wt_f ucInit rest 98 with esub | ⟨u', rest'⟩
  · dsimp only; sym_open_inv as ⟨mErrUc, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 2)]; sym_open_inv as ⟨hbox_ne⟩
    obtain ⟨hlin, e, hmm, _, _⟩ :=
      loopU_err_of_field protoPrefixStep_chunked_ct1Sampled_mergeField hdv0 hlen_le hgt hdk (herr_imp esub hsub) hloop_eq hb
    subst hlin
    obtain ⟨hbp, hbs⟩ := hb
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed] at hpa_sub hsa_sub
    have ⟨hep_rem, hpa_rem⟩ := sub_msg_err_rem (by decide : 2 < 3) hgt hdk hsub (herr_imp esub hsub) hpa_sub hbp
    have ⟨hes_rem, hsa_rem⟩ := sub_msg_err_rem (by decide : 2 < 3) hgt hdk hsub (herr_imp esub hsub) hsa_sub hbs
    sym_branch hcbnz
    · sym_steps to 0x260; simp only [BitVec.add_assoc]; sym_bind_regs rb260
      refine reaches_uninit16 (rb0.sp - 128#64) (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre ?_
        (cs_err260 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { curM with uc := some mErrUc } rb_ret.x0 2 pa' sa' e rb0 rb260
          hcode hven hmm hsp0 hsp_bound rfl rfl (hcs_dv.of_sym_call rb260 ‹_›)
          (by decide) (by omega) (by omega)
          (by dsimp only [msgPhysNeedU, csMf] at hpa_rem ⊢; omega)
          (by dsimp only [msgSlotsNeedU, csMf, mergeSlotsNeed] at hsa_rem ⊢; omega))
      dsimp only [ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn]; sep_frame
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨_, _⟩ := mergeMessage_suffix hsub
    have hmf : csMf curM 1#32 wt_f rest 98 = .ok ({ curM with uc := some u' }, rest') := by
      subst huc_init
      simp only [csMf, V1State.Chunked.Ct1Sampled.mergeField,
        show (1#32 == 1#32) = true from rfl, ↓reduceIte, mergeOptMessage_ok hsub, Bind.bind, Except.bind]
    have hvec_next := chunkedCS_mergeField_vec_step curM 1#32 wt_f rest 98 _ rest' hmf
    have ⟨hloop', hb'⟩ := sub_msg_ok_loopU protoPrefixStep_chunked_ct1Sampled_mergeField
      hgt hlt_dv hdk hsub hmf hcan_eq hpa_sub hsa_sub hloop_eq hb
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0xc0; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih { curM with uc := some u' } rest' pa' sa' rbNext
      (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')
    dsimp only [ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn]; sep_frame

set_option linter.unusedSectionVars false in
theorem cs_tag1 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : CsLoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : CsIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curM : V1State.Chunked.Ct1Sampled} {cur rest : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : CsFieldEnv deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rest0 len rb0 fuel curM cur rest keyVal curPhys curSlots rb)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((1#32, wt_f), rest)) :
    CsStep deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0x170#64 rb0 rb curM rest curPhys curSlots := by
  have hcode := env.hcode; have hsp0 := env.hsp0; have hsp_bound := env.hsp_bound
  have ⟨hsp_al, _, hsp16, _, _, _, _⟩ := spFrame128_bounds hsp0 hsp_bound
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hx24 := fe.hx24
  have hcs_dv := fe.hcs_dv
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := keyVal &&& 7#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  dsimp only [CsStep]
  conv in regsOwn _ => rw [hrb_eq]
  sym_open_inv [ChunkedCt1SampledPBOwn] as ⟨hb_msg⟩
  rcases huc : curM.uc with _ | u
  · dsimp only [OptUnchunkedCt1SentPBOwn]; sym_open_inv as ⟨tail, hb_uc, htail⟩
    sym_steps to 0x17c
    refine reaches_optUcCt1Sent_none_to_uninit msgPtr htail (by sep_frame; exact Entails.rfl)
      (fun tail40 ht40 => ?_)
    have hb0 : msgPtr.toNat + 16 ≤ 2 ^ 64 := by omega
    have hb10 : (msgPtr + 0x10#64).toNat + 16 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hb20 : (msgPtr + 0x20#64).toNat + 16 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hb30 : (msgPtr + 0x30#64).toNat + 16 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hb40 : (msgPtr + 0x40#64).toNat + 16 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hb78 : (msgPtr + 0x78#64).toNat + 8 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    sym_steps to 0x198; sym_bind_regs rb198
    rw [leBytes128_cst16NicheBytes]
    sep_rw [ucCt1SentFlexOwn_default_of_stps (mode == .canon) block msgPtr tail40 hb_uc ht40]
    refine Reaches.mono_pre (by sep_perm)
      (cs_tag1_call deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail env ih
        (ucFr := (mode == .canon, mode == .canon, mode == .canon)) (ucInit := default)
        { fe with
          hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
          hx21 := rfl, hx22 := rfl, hx23 := rfl, hx24 := rfl, hcs_dv := hcs_dv.of_step rb198 }
        hb_msg (by rw [huc]; rfl) (fun h => by subst h; exact ⟨huc, rfl⟩) hwt_tr8 hdk)
  · have hlin := loopU_step_not_canon fe.hgt hdk (by simp [chunkedCSStepCanon, huc]) fe.hb
    subst hlin
    dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
    sym_open_inv as ⟨hb_uc⟩
    sep_rw [spqrByteVecOwn_open block msgPtr u.hdr]
    sym_open_inv as ⟨cap, bufPtr, hcap_lt⟩
    sym_steps to 0x178; sym_branch hne
    · sym_bind_regs rb198
      sep_rw [spqrByteVecOwn_close block msgPtr u.hdr cap bufPtr hcap_lt]
      refine Reaches.mono_pre ?_
        (cs_tag1_call deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail env ih
          (ucFr := (false, false, false)) (ucInit := u)
          { fe with
            hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
            hx21 := rfl, hx22 := rfl, hx23 := rfl, hx24 := rfl, hcs_dv := hcs_dv.of_step rb198 }
          hb_msg (by rw [huc]; rfl) (fun h => nomatch h) hwt_tr8 hdk)
      rw [show UcCt1SentFlexOwn (false, false, false) block msgPtr u =
        UnchunkedCt1SentPBOwn block msgPtr .full u from rfl]
      dsimp only [UnchunkedCt1SentPBOwn]; sep_frame
    · exfalso; exact cap_add_one_ne_zero hcap_lt (by simpa using hne)

set_option linter.unusedSectionVars false in
private theorem cs_tag2_call {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : CsLoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : CsIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curM : V1State.Chunked.Ct1Sampled} {encInit : PolynomialEncoder}
    {cur rest : List (BitVec 8)} {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : CsFieldEnv deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rest0 len rb0 fuel curM cur rest keyVal curPhys curSlots rb)
    (hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (henc_init : encInit = curM.sendingCt1.getD default)
    (henc_can : mode = .canon → curM.sendingCt1 = none)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((2#32, wt_f), rest)) :
    Reaches onExit (pl.atomAddr mergeChunkedCt1SampledAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 128#64) (deps.stackNeedU 2 5600 - 128) ∗
        ptsTo (rb0.sp - 128#64) .full cst16NicheBytes ∗
        ptsToUninit ((rb0.sp - 128#64) + 16#64) 48 ∗ SavedFrame128X24 (rb0.sp - 128#64) rb0 ∗
        OptUnchunkedCt1SentPBOwn block msgPtr .full curM.uc ∗
        PolyEncFlexOwn (mode == .canon) block (msgPtr + 0x80#64) encInit ∗
        OptPolyDecoderPBOwn block (msgPtr + 0xb8#64) .full curM.receivingEk ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots)
      (csPost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
  have hcode := env.hcode; have hcode_enc := env.hcode_enc; have hven := env.hven
  have hven_enc := env.hven_enc; have hgrow_min := env.hgrow_min
  have hsp0 := env.hsp0; have hsp_bound := env.hsp_bound
  have hbs_max := env.hbs_max; have hdv0 := env.hdv0; have hr0_le := env.hr0_le; have hlen_le := env.hlen_le
  have hfuel := fe.hfuel; have hcur_le := fe.hcur_le; have hvec_cur := fe.hvec_cur
  have hgt := fe.hgt; have hlt_dv := fe.hlt_dv
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hx24 := fe.hx24
  have hcs_dv := fe.hcs_dv; have hloop_eq := fe.hloop_eq; have hb := fe.hb
  have hv160 := veneerAt_of_all hven (off := 0x160)
  have ⟨hsp_al, _, _, _, herr48, _, _⟩ := spFrame128_bounds hsp0 hsp_bound
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have htr_wt := hwt_tr8.symm
  have hneed_sub : deps.stackNeedU 0 5424 ≤ deps.stackNeedU 2 5600 - 128 :=
    stackNeedU_sub_le deps 0 2 5424 5600 128 (by omega) (by omega) (by omega)
  have hpts_max : encInit.pts.length + rest.length ≤ deps.maxVecCap := by
    subst henc_init
    cases hopt : curM.sendingCt1
    · change 0 + rest.length ≤ deps.maxVecCap; omega
    · dsimp only [Option.getD]
      dsimp only [chunkedCt1SampledMaxVecLen] at hvec_cur; rw [hopt] at hvec_cur
      simp only [Nat.max_def] at hvec_cur; split_ifs at hvec_cur <;> omega
  have hpolys_max : encInit.polys.length + rest.length ≤ deps.maxVecCap := by
    subst henc_init
    cases hopt : curM.sendingCt1
    · change 0 + rest.length ≤ deps.maxVecCap; omega
    · dsimp only [Option.getD]
      dsimp only [chunkedCt1SampledMaxVecLen] at hvec_cur; rw [hopt] at hvec_cur
      simp only [Nat.max_def] at hvec_cur; split_ifs at hvec_cur <;> omega
  have herr_imp : ∀ e, mergeMessage PolynomialEncoder.mergeField wt_f encInit rest 98 = .error e →
      csMf curM 2#32 wt_f rest 98 = .error e := by
    intro e he; subst henc_init
    simp only [csMf, V1State.Chunked.Ct1Sampled.mergeField,
      show (2#32 == 1#32) = false from rfl, show (2#32 == 2#32) = true from rfl,
      Bool.false_eq_true, ↓reduceIte, mergeOptMessage_err he, Bind.bind, Except.bind]
  have hok_imp : ∀ e' rest', mergeMessage PolynomialEncoder.mergeField wt_f encInit rest 98 = .ok (e', rest') →
      ∃ nextM, csMf curM 2#32 wt_f rest 98 = .ok (nextM, rest') := by
    intro e' rest' hok; subst henc_init
    exact ⟨{ curM with sendingCt1 := some e' }, by
      simp only [csMf, V1State.Chunked.Ct1Sampled.mergeField,
        show (2#32 == 1#32) = false from rfl, show (2#32 == 2#32) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, mergeOptMessage_ok hok, Bind.bind, Except.bind]⟩
  have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ := sub_msg_need_le_u
    (subSc := polyEncStepCanon) (subF0 := ()) (nextF := ())
    (by decide : 1 ≤ 3) hgt hlt_dv hdk
    herr_imp hok_imp
    (fun hcan f' p s hsc => by
      have hnone := henc_can hcan
      have hinit_eq : encInit = default := by rw [henc_init, hnone]; rfl
      subst hinit_eq
      simp only [chunkedCSStepCanon, show (2#32 == 1#32) = false from rfl,
        show (2#32 == 2#32) = true from rfl, hnone, Option.isNone_none,
        Bool.false_and, Bool.false_eq_true, Bool.and_self, ↓reduceIte] at hsc
      rcases hmc : mergeMsgCanon PolynomialEncoder.mergeField polyEncStepCanon wt_f () default rest 98 with _ | ⟨rf, p0, s0⟩
      · simp [hmc] at hsc
      · rw [hmc] at hsc; simp only [Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨rfl, rf, rfl⟩)
    hb
  have hdepth98 : (98 : Nat) ≤ RECURSION_LIMIT := by decide
  have hrest_lt62 : rest.length < 2 ^ 62 := by omega
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := keyVal &&& 7#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x160
  sym_call (sub_message_merge_u_ok (merge_polynomial_encoder_unified_atom_ok deps (msgPtr + 0x80#64) bufPtrPtr slicePtr
    (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq encInit rest
    curPhys curSlots wt_f (by omega) hpts_max hpolys_max hgrow_min hsub_can hcode_enc hven_enc))
  rcases hsub : mergeMessage PolynomialEncoder.mergeField wt_f encInit rest 98 with esub | ⟨e', rest'⟩
  · dsimp only; sym_open_inv as ⟨mErrEnc, pa', sa', hpa_sub, hsa_sub⟩
    sep_rw [err_ptr_ne_zero (block := block) (errPtr := rb_ret.x0) (k := 1)]; sym_open_inv as ⟨hbox_ne⟩
    obtain ⟨hlin, e, hmm, _, _⟩ :=
      loopU_err_of_field protoPrefixStep_chunked_ct1Sampled_mergeField hdv0 hlen_le hgt hdk (herr_imp esub hsub) hloop_eq hb
    subst hlin
    obtain ⟨hbp, hbs⟩ := hb
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed] at hpa_sub hsa_sub
    have ⟨hep_rem, hpa_rem⟩ := sub_msg_err_rem (by decide : 1 < 3) hgt hdk hsub (herr_imp esub hsub) hpa_sub hbp
    have ⟨hes_rem, hsa_rem⟩ := sub_msg_err_rem (by decide : 1 < 3) hgt hdk hsub (herr_imp esub hsub) hsa_sub hbs
    sym_branch hcbnz
    · sym_steps to 0x260; simp only [BitVec.add_assoc]; sym_bind_regs rb260
      refine reaches_uninit16 (rb0.sp - 128#64) (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre ?_
        (cs_err260 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
          .lengthDelimited { curM with sendingCt1 := some mErrEnc } rb_ret.x0 1 pa' sa' e rb0 rb260
          hcode hven hmm hsp0 hsp_bound rfl rfl (hcs_dv.of_sym_call rb260 ‹_›)
          (by decide) (by omega) (by omega)
          (by dsimp only [msgPhysNeedU, csMf] at hpa_rem ⊢; omega)
          (by dsimp only [msgSlotsNeedU, csMf, mergeSlotsNeed] at hsa_rem ⊢; omega))
      dsimp only [ChunkedCt1SampledPBOwn, OptPolyEncoderPBOwn]; sep_frame
    · exfalso; exact hbox_ne (by simpa using hcbnz)
  · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨_, _⟩ := mergeMessage_suffix hsub
    have hmf : csMf curM 2#32 wt_f rest 98 = .ok ({ curM with sendingCt1 := some e' }, rest') := by
      subst henc_init
      simp only [csMf, V1State.Chunked.Ct1Sampled.mergeField,
        show (2#32 == 1#32) = false from rfl, show (2#32 == 2#32) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, mergeOptMessage_ok hsub, Bind.bind, Except.bind]
    have hvec_next := chunkedCS_mergeField_vec_step curM 2#32 wt_f rest 98 _ rest' hmf
    have ⟨hloop', hb'⟩ := sub_msg_ok_loopU protoPrefixStep_chunked_ct1Sampled_mergeField
      hgt hlt_dv hdk hsub hmf hcan_eq hpa_sub hsa_sub hloop_eq hb
    conv in regsOwn _ => rw [regs_with_x0 hx0_ok]
    sym_steps to 0xc0; sym_bind_regs rbNext
    refine Reaches.mono_pre ?_ (ih { curM with sendingCt1 := some e' } rest' pa' sa' rbNext
      (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl (hcs_dv.of_sym_call rbNext ‹_›) hloop' hb')
    dsimp only [ChunkedCt1SampledPBOwn, OptPolyEncoderPBOwn]; sep_frame

set_option linter.unusedSectionVars false in
theorem cs_tag2 {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs}
    (env : CsLoopEnv deps bs rest0 len rb0)
    {fuel : Nat} (ih : CsIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
    {curM : V1State.Chunked.Ct1Sampled} {cur rest : List (BitVec 8)}
    {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
    (fe : CsFieldEnv deps msgPtr bufPtrPtr slicePtr msg bs physAvail slotsAvail rest0 len rb0 fuel curM cur rest keyVal curPhys curSlots rb)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((2#32, wt_f), rest)) :
    CsStep deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail 0x13c#64 rb0 rb curM rest curPhys curSlots := by
  have hcode := env.hcode
  have hrb_sp := fe.hrb_sp; have hx0 := fe.hx0; have hx19 := fe.hx19; have hx20 := fe.hx20
  have hx21 := fe.hx21; have hx22 := fe.hx22; have hx23 := fe.hx23; have hx24 := fe.hx24
  have hcs_dv := fe.hcs_dv
  have hrb_eq : rb =
      { rb with
        sp := rb0.sp - 128#64, x0 := keyVal &&& 7#64,
        x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
        x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
    cases rb; subst hrb_sp hx0 hx19 hx20 hx21 hx22 hx23 hx24; rfl
  dsimp only [CsStep]
  conv in regsOwn _ => rw [hrb_eq]
  sym_open_inv [ChunkedCt1SampledPBOwn] as ⟨hb_msg⟩
  rcases henc : curM.sendingCt1 with _ | e
  · dsimp only [OptPolyEncoderPBOwn]; sym_open_inv as ⟨tail, hb_enc, htail⟩
    have hb80 : (msgPtr + 0x80#64).toNat + 16 ≤ 2 ^ 64 := by omega
    have hb90 : (msgPtr + 0x90#64).toNat + 16 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hba0 : (msgPtr + 0xa0#64).toNat + 16 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hbb0 : (msgPtr + 0xb0#64).toNat + 4 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    sym_steps to 0x148
    refine reaches_optPolyEnc_none_to_uninit (msgPtr + 0x80#64) htail (by sep_frame; exact Entails.rfl)
      (fun pad4 hpad4 => ?_)
    have h90 : (msgPtr + 0x80#64) + 16#64 = msgPtr + 0x90#64 := by rw [BitVec.add_assoc]; rfl
    have ha0 : (msgPtr + 0x80#64) + 32#64 = msgPtr + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
    have hb0 : (msgPtr + 0x80#64) + 48#64 = msgPtr + 0xb0#64 := by rw [BitVec.add_assoc]; rfl
    rw [h90, ha0, hb0]
    sym_steps to 0x158; sym_bind_regs rb158
    have hinit_enc := polyEncFlexOwn_default_of_stps (mode == .canon) block (msgPtr + 0x80#64) pad4 hb_enc hpad4
    rw [h90, ha0, hb0] at hinit_enc
    sep_rw [hinit_enc]
    refine Reaches.mono_pre (by sep_perm)
      (cs_tag2_call deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail env ih
        (encInit := default)
        { fe with
          hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
          hx21 := rfl, hx22 := rfl, hx23 := rfl, hx24 := rfl, hcs_dv := hcs_dv.of_step rb158 }
        hb_msg (by rw [henc]; rfl) (fun _ => henc) hwt_tr8 hdk)
  · have hlin := loopU_step_not_canon fe.hgt hdk (by simp [chunkedCSStepCanon, henc]) fe.hb
    subst hlin
    dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, ProtoPolyEncoderOwn]
    sym_open_inv as ⟨pad, hb_enc, hpad⟩
    sep_rw [spqrNestedByteVecOwn_open block (msgPtr + 0x80#64) (pbToProtoPolyEncoder e).pts]
    sym_open_inv as ⟨cap, bufPtr, hcap_lt⟩
    have hb80 : (msgPtr + 0x80#64).toNat + 8 ≤ 2 ^ 64 := by omega
    sym_steps to 0x144; sym_branch hne
    · sym_bind_regs rb158
      sep_rw [spqrNestedByteVecOwn_close block (msgPtr + 0x80#64) (pbToProtoPolyEncoder e).pts cap bufPtr]
      have hfold_enc :
          (SpqrNestedByteVecOwn block (msgPtr + 0x80#64) .full (pbToProtoPolyEncoder e).pts ∗
            SpqrNestedByteVecOwn block ((msgPtr + 0x80#64) + 0x18#64) .full (pbToProtoPolyEncoder e).polys ∗
            ptsToU32 ((msgPtr + 0x80#64) + 0x30#64) .full (pbToProtoPolyEncoder e).idx ∗
            ptsTo ((msgPtr + 0x80#64) + 0x34#64) .full pad) ⊢
          PolyEncFlexOwn (BudgetMode.linear == BudgetMode.canon) block (msgPtr + 0x80#64) e := by
        rw [show PolyEncFlexOwn (BudgetMode.linear == BudgetMode.canon) block (msgPtr + 0x80#64) e =
          PolynomialEncoderPBOwn block (msgPtr + 0x80#64) .full e from rfl]
        unfold PolynomialEncoderPBOwn ProtoPolyEncoderOwn
        refine Entails.trans ?_ (sepExists_intro _ pad)
        have hp := And.intro hb_enc hpad; sep_frame
      sep_rw [hfold_enc]
      refine Reaches.mono_pre (by sep_perm)
        (cs_tag2_call deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail env ih
          (encInit := e)
          { fe with
            hrb_sp := rfl, hx0 := rfl, hx19 := rfl, hx20 := rfl,
            hx21 := rfl, hx22 := rfl, hx23 := rfl, hx24 := rfl, hcs_dv := hcs_dv.of_step rb158 }
          hb_msg (by rw [henc]; rfl) (fun h => nomatch h) hwt_tr8 hdk)
    · exfalso; exact cap_add_one_ne_zero hcap_lt (by simpa using hne)

end Ct1SampledInner

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSInner
