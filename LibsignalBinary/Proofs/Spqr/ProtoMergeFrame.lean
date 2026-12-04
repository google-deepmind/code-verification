/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import

/-!
# Shared Stack-Frame, Niche, & Loop Step Helpers (`ProtoMergeFrame`)

Shared callee-saved register frame invariants (`96`..`160` B stack frames), `DecodeErrorKind`
stack-slot initializers, cursor forget/finish combinators, `Option` niche default-initializers, and
compact 1-line `LoopBudget` / `mergeMessageBin` step lemmas for SPQR `message::merge` proofs in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeFrame

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit Reaches
  sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_append ptsTo_uninit_of_full
  bupd_frame_l bupd_frame_r length_leBytes64)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialEncoder PolynomialDecoder
  pbToProtoPolyEncoder pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep decodeKey_length_lt
  mergeLoopBin mergeMessageBin mergeLoopBin_fuel)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrNestedByteVecOwn
  SpqrFlatVecOwn ProtoAuthenticatorOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn PolynomialDecoderPBOwn OptPolyDecoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (ProstSubCursorOwn mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (LoopBudget loopBudget_exit_ok loopBudget_err_direct
  loopBudget_step_ok loopBudget_step_err mergeMessage_of_bin_none mergeMessage_of_bin_some
  prostSubCursorOwn_forget_slice)

/-! ## 1. Callee-Saved Register Invariants (`CsAboveX22`..`CsAboveX26`) & Saved Stack Frames -/

abbrev v64 (v : BitVec 128) : BitVec 64 := v.truncate 64
private abbrev trunc64 := @BitVec.truncate 128 64

@[expose] def CsAboveX22 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x29 := rb.x29, sp := rb.sp } rb

theorem CsAboveX22.refl (rb0 : MachineRegs) : CsAboveX22 rb0 rb0 := CalleeSavedPreserved.refl _

theorem CsAboveX22.of_step {rb0 rb : MachineRegs} (h : CsAboveX22 rb0 rb) (rb' : MachineRegs)
    (h23 : rb'.x23 = rb.x23 := by rfl) (h24 : rb'.x24 = rb.x24 := by rfl)
    (h25 : rb'.x25 = rb.x25 := by rfl) (h26 : rb'.x26 = rb.x26 := by rfl)
    (h27 : rb'.x27 = rb.x27 := by rfl) (h28 : rb'.x28 = rb.x28 := by rfl)
    (hd8 : v64 rb'.simd.v8 = v64 rb.simd.v8 := by rfl) (hd9 : v64 rb'.simd.v9 = v64 rb.simd.v9 := by rfl)
    (hd10 : v64 rb'.simd.v10 = v64 rb.simd.v10 := by rfl) (hd11 : v64 rb'.simd.v11 = v64 rb.simd.v11 := by rfl)
    (hd12 : v64 rb'.simd.v12 = v64 rb.simd.v12 := by rfl) (hd13 : v64 rb'.simd.v13 = v64 rb.simd.v13 := by rfl)
    (hd14 : v64 rb'.simd.v14 = v64 rb.simd.v14 := by rfl) (hd15 : v64 rb'.simd.v15 = v64 rb.simd.v15 := by rfl) :
    CsAboveX22 rb0 rb' :=
  { x23_eq := h23.trans h.x23_eq, x24_eq := h24.trans h.x24_eq, x25_eq := h25.trans h.x25_eq
    x26_eq := h26.trans h.x26_eq, x27_eq := h27.trans h.x27_eq, x28_eq := h28.trans h.x28_eq
    d8_eq := hd8.trans h.d8_eq, d9_eq := hd9.trans h.d9_eq, d10_eq := hd10.trans h.d10_eq
    d11_eq := hd11.trans h.d11_eq, d12_eq := hd12.trans h.d12_eq, d13_eq := hd13.trans h.d13_eq
    d14_eq := hd14.trans h.d14_eq, d15_eq := hd15.trans h.d15_eq }

theorem CsAboveX22.of_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX22 rb0 rb) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX22 rb rb_call := by exact (CsAboveX22.refl _).of_step _) : CsAboveX22 rb0 rb_ret :=
  (h.of_step rb_call hpre.x23_eq hpre.x24_eq hpre.x25_eq hpre.x26_eq hpre.x27_eq hpre.x28_eq
    hpre.d8_eq hpre.d9_eq hpre.d10_eq hpre.d11_eq hpre.d12_eq hpre.d13_eq hpre.d14_eq hpre.d15_eq).of_step
    rb_ret hcs.x23_eq hcs.x24_eq hcs.x25_eq hcs.x26_eq hcs.x27_eq hcs.x28_eq
    hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq

theorem CsAboveX22.of_sym_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX22 rb0 rb) (rbCur : MachineRegs) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX22 rb rb_call := by exact (CsAboveX22.refl _).of_step _)
    (h23 : rbCur.x23 = rb.x23 := by rfl) (h24 : rbCur.x24 = rb.x24 := by rfl)
    (h25 : rbCur.x25 = rb.x25 := by rfl) (h26 : rbCur.x26 = rb.x26 := by rfl)
    (h27 : rbCur.x27 = rb.x27 := by rfl) (h28 : rbCur.x28 = rb.x28 := by rfl)
    (hd8 : rbCur.simd.v8 = rb_ret.simd.v8 := by rfl) (hd9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hd10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl) (hd11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hd12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl) (hd13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hd14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl) (hd15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    CsAboveX22 rb0 rbCur :=
  let hc := h.of_call hcs hpre
  h.of_step rbCur h23 h24 h25 h26 h27 h28
    ((congrArg trunc64 hd8).trans (hc.d8_eq.trans h.d8_eq.symm)) ((congrArg trunc64 hd9).trans (hc.d9_eq.trans h.d9_eq.symm))
    ((congrArg trunc64 hd10).trans (hc.d10_eq.trans h.d10_eq.symm)) ((congrArg trunc64 hd11).trans (hc.d11_eq.trans h.d11_eq.symm))
    ((congrArg trunc64 hd12).trans (hc.d12_eq.trans h.d12_eq.symm)) ((congrArg trunc64 hd13).trans (hc.d13_eq.trans h.d13_eq.symm))
    ((congrArg trunc64 hd14).trans (hc.d14_eq.trans h.d14_eq.symm)) ((congrArg trunc64 hd15).trans (hc.d15_eq.trans h.d15_eq.symm))

@[expose] def CsAboveX23 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23, x29 := rb.x29, sp := rb.sp } rb

theorem CsAboveX23.refl (rb0 : MachineRegs) : CsAboveX23 rb0 rb0 := CalleeSavedPreserved.refl _

theorem CsAboveX23.of_step {rb0 rb : MachineRegs} (h : CsAboveX23 rb0 rb) (rb' : MachineRegs)
    (h24 : rb'.x24 = rb.x24 := by rfl) (h25 : rb'.x25 = rb.x25 := by rfl)
    (h26 : rb'.x26 = rb.x26 := by rfl) (h27 : rb'.x27 = rb.x27 := by rfl) (h28 : rb'.x28 = rb.x28 := by rfl)
    (hd8 : v64 rb'.simd.v8 = v64 rb.simd.v8 := by rfl) (hd9 : v64 rb'.simd.v9 = v64 rb.simd.v9 := by rfl)
    (hd10 : v64 rb'.simd.v10 = v64 rb.simd.v10 := by rfl) (hd11 : v64 rb'.simd.v11 = v64 rb.simd.v11 := by rfl)
    (hd12 : v64 rb'.simd.v12 = v64 rb.simd.v12 := by rfl) (hd13 : v64 rb'.simd.v13 = v64 rb.simd.v13 := by rfl)
    (hd14 : v64 rb'.simd.v14 = v64 rb.simd.v14 := by rfl) (hd15 : v64 rb'.simd.v15 = v64 rb.simd.v15 := by rfl) :
    CsAboveX23 rb0 rb' :=
  { x24_eq := h24.trans h.x24_eq, x25_eq := h25.trans h.x25_eq, x26_eq := h26.trans h.x26_eq
    x27_eq := h27.trans h.x27_eq, x28_eq := h28.trans h.x28_eq, d8_eq := hd8.trans h.d8_eq
    d9_eq := hd9.trans h.d9_eq, d10_eq := hd10.trans h.d10_eq, d11_eq := hd11.trans h.d11_eq
    d12_eq := hd12.trans h.d12_eq, d13_eq := hd13.trans h.d13_eq
    d14_eq := hd14.trans h.d14_eq, d15_eq := hd15.trans h.d15_eq }

theorem CsAboveX23.of_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX23 rb0 rb) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX23 rb rb_call := by exact (CsAboveX23.refl _).of_step _) : CsAboveX23 rb0 rb_ret :=
  (h.of_step rb_call hpre.x24_eq hpre.x25_eq hpre.x26_eq hpre.x27_eq hpre.x28_eq
    hpre.d8_eq hpre.d9_eq hpre.d10_eq hpre.d11_eq hpre.d12_eq hpre.d13_eq hpre.d14_eq hpre.d15_eq).of_step
    rb_ret hcs.x24_eq hcs.x25_eq hcs.x26_eq hcs.x27_eq hcs.x28_eq
    hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq

theorem CsAboveX23.of_sym_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX23 rb0 rb) (rbCur : MachineRegs) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX23 rb rb_call := by exact (CsAboveX23.refl _).of_step _)
    (h24 : rbCur.x24 = rb.x24 := by rfl) (h25 : rbCur.x25 = rb.x25 := by rfl)
    (h26 : rbCur.x26 = rb.x26 := by rfl) (h27 : rbCur.x27 = rb.x27 := by rfl) (h28 : rbCur.x28 = rb.x28 := by rfl)
    (hd8 : rbCur.simd.v8 = rb_ret.simd.v8 := by rfl) (hd9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hd10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl) (hd11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hd12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl) (hd13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hd14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl) (hd15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    CsAboveX23 rb0 rbCur :=
  let hc := h.of_call hcs hpre
  h.of_step rbCur h24 h25 h26 h27 h28
    ((congrArg trunc64 hd8).trans (hc.d8_eq.trans h.d8_eq.symm)) ((congrArg trunc64 hd9).trans (hc.d9_eq.trans h.d9_eq.symm))
    ((congrArg trunc64 hd10).trans (hc.d10_eq.trans h.d10_eq.symm)) ((congrArg trunc64 hd11).trans (hc.d11_eq.trans h.d11_eq.symm))
    ((congrArg trunc64 hd12).trans (hc.d12_eq.trans h.d12_eq.symm)) ((congrArg trunc64 hd13).trans (hc.d13_eq.trans h.d13_eq.symm))
    ((congrArg trunc64 hd14).trans (hc.d14_eq.trans h.d14_eq.symm)) ((congrArg trunc64 hd15).trans (hc.d15_eq.trans h.d15_eq.symm))

abbrev SavedFrame96 (spFrame : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spFrame + 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spFrame + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spFrame + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

abbrev SavedFrame112 (spFrame : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spFrame + 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spFrame + 64#64) .full (leBytes64 rb0.x23) ∗ ptsToUninit (spFrame + 72#64) 8 ∗
  ptsTo (spFrame + 80#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spFrame + 96#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

@[expose] def CsAboveX24 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
               x23 := rb.x23, x24 := rb.x24, x29 := rb.x29, sp := rb.sp } rb

theorem CsAboveX24.refl (rb0 : MachineRegs) : CsAboveX24 rb0 rb0 := CalleeSavedPreserved.refl _

theorem CsAboveX24.of_step {rb0 rb : MachineRegs} (h : CsAboveX24 rb0 rb) (rb' : MachineRegs)
    (h25 : rb'.x25 = rb.x25 := by rfl) (h26 : rb'.x26 = rb.x26 := by rfl)
    (h27 : rb'.x27 = rb.x27 := by rfl) (h28 : rb'.x28 = rb.x28 := by rfl)
    (hd8 : v64 rb'.simd.v8 = v64 rb.simd.v8 := by rfl) (hd9 : v64 rb'.simd.v9 = v64 rb.simd.v9 := by rfl)
    (hd10 : v64 rb'.simd.v10 = v64 rb.simd.v10 := by rfl) (hd11 : v64 rb'.simd.v11 = v64 rb.simd.v11 := by rfl)
    (hd12 : v64 rb'.simd.v12 = v64 rb.simd.v12 := by rfl) (hd13 : v64 rb'.simd.v13 = v64 rb.simd.v13 := by rfl)
    (hd14 : v64 rb'.simd.v14 = v64 rb.simd.v14 := by rfl) (hd15 : v64 rb'.simd.v15 = v64 rb.simd.v15 := by rfl) :
    CsAboveX24 rb0 rb' :=
  { x25_eq := h25.trans h.x25_eq, x26_eq := h26.trans h.x26_eq, x27_eq := h27.trans h.x27_eq
    x28_eq := h28.trans h.x28_eq, d8_eq := hd8.trans h.d8_eq, d9_eq := hd9.trans h.d9_eq
    d10_eq := hd10.trans h.d10_eq, d11_eq := hd11.trans h.d11_eq, d12_eq := hd12.trans h.d12_eq
    d13_eq := hd13.trans h.d13_eq, d14_eq := hd14.trans h.d14_eq, d15_eq := hd15.trans h.d15_eq }

theorem CsAboveX24.of_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX24 rb0 rb) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX24 rb rb_call := by exact (CsAboveX24.refl _).of_step _) : CsAboveX24 rb0 rb_ret :=
  (h.of_step rb_call hpre.x25_eq hpre.x26_eq hpre.x27_eq hpre.x28_eq
    hpre.d8_eq hpre.d9_eq hpre.d10_eq hpre.d11_eq hpre.d12_eq hpre.d13_eq hpre.d14_eq hpre.d15_eq).of_step
    rb_ret hcs.x25_eq hcs.x26_eq hcs.x27_eq hcs.x28_eq
    hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq

theorem CsAboveX24.of_sym_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX24 rb0 rb) (rbCur : MachineRegs) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX24 rb rb_call := by exact (CsAboveX24.refl _).of_step _)
    (h25 : rbCur.x25 = rb.x25 := by rfl) (h26 : rbCur.x26 = rb.x26 := by rfl)
    (h27 : rbCur.x27 = rb.x27 := by rfl) (h28 : rbCur.x28 = rb.x28 := by rfl)
    (hd8 : rbCur.simd.v8 = rb_ret.simd.v8 := by rfl) (hd9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hd10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl) (hd11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hd12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl) (hd13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hd14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl) (hd15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    CsAboveX24 rb0 rbCur :=
  let hc := (h.of_step rb_call hpre.x25_eq hpre.x26_eq hpre.x27_eq hpre.x28_eq
    hpre.d8_eq hpre.d9_eq hpre.d10_eq hpre.d11_eq hpre.d12_eq hpre.d13_eq hpre.d14_eq hpre.d15_eq).of_step
    rb_ret hcs.x25_eq hcs.x26_eq hcs.x27_eq hcs.x28_eq
    hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq
  h.of_step rbCur h25 h26 h27 h28
    ((congrArg trunc64 hd8).trans (hc.d8_eq.trans h.d8_eq.symm)) ((congrArg trunc64 hd9).trans (hc.d9_eq.trans h.d9_eq.symm))
    ((congrArg trunc64 hd10).trans (hc.d10_eq.trans h.d10_eq.symm)) ((congrArg trunc64 hd11).trans (hc.d11_eq.trans h.d11_eq.symm))
    ((congrArg trunc64 hd12).trans (hc.d12_eq.trans h.d12_eq.symm)) ((congrArg trunc64 hd13).trans (hc.d13_eq.trans h.d13_eq.symm))
    ((congrArg trunc64 hd14).trans (hc.d14_eq.trans h.d14_eq.symm)) ((congrArg trunc64 hd15).trans (hc.d15_eq.trans h.d15_eq.symm))

@[expose] def CsAboveX25 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
               x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x29 := rb.x29, sp := rb.sp } rb

theorem CsAboveX25.refl (rb0 : MachineRegs) : CsAboveX25 rb0 rb0 := CalleeSavedPreserved.refl _

theorem CsAboveX25.of_step {rb0 rb : MachineRegs} (h : CsAboveX25 rb0 rb) (rb' : MachineRegs)
    (h26 : rb'.x26 = rb.x26 := by rfl) (h27 : rb'.x27 = rb.x27 := by rfl) (h28 : rb'.x28 = rb.x28 := by rfl)
    (hd8 : v64 rb'.simd.v8 = v64 rb.simd.v8 := by rfl) (hd9 : v64 rb'.simd.v9 = v64 rb.simd.v9 := by rfl)
    (hd10 : v64 rb'.simd.v10 = v64 rb.simd.v10 := by rfl) (hd11 : v64 rb'.simd.v11 = v64 rb.simd.v11 := by rfl)
    (hd12 : v64 rb'.simd.v12 = v64 rb.simd.v12 := by rfl) (hd13 : v64 rb'.simd.v13 = v64 rb.simd.v13 := by rfl)
    (hd14 : v64 rb'.simd.v14 = v64 rb.simd.v14 := by rfl) (hd15 : v64 rb'.simd.v15 = v64 rb.simd.v15 := by rfl) :
    CsAboveX25 rb0 rb' :=
  { x26_eq := h26.trans h.x26_eq, x27_eq := h27.trans h.x27_eq, x28_eq := h28.trans h.x28_eq
    d8_eq := hd8.trans h.d8_eq, d9_eq := hd9.trans h.d9_eq, d10_eq := hd10.trans h.d10_eq
    d11_eq := hd11.trans h.d11_eq, d12_eq := hd12.trans h.d12_eq, d13_eq := hd13.trans h.d13_eq
    d14_eq := hd14.trans h.d14_eq, d15_eq := hd15.trans h.d15_eq }

theorem CsAboveX25.of_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX25 rb0 rb) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX25 rb rb_call := by exact (CsAboveX25.refl _).of_step _) : CsAboveX25 rb0 rb_ret :=
  (h.of_step rb_call hpre.x26_eq hpre.x27_eq hpre.x28_eq
    hpre.d8_eq hpre.d9_eq hpre.d10_eq hpre.d11_eq hpre.d12_eq hpre.d13_eq hpre.d14_eq hpre.d15_eq).of_step
    rb_ret hcs.x26_eq hcs.x27_eq hcs.x28_eq
    hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq

theorem CsAboveX25.of_sym_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX25 rb0 rb) (rbCur : MachineRegs) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX25 rb rb_call := by exact (CsAboveX25.refl _).of_step _)
    (h26 : rbCur.x26 = rb.x26 := by rfl) (h27 : rbCur.x27 = rb.x27 := by rfl) (h28 : rbCur.x28 = rb.x28 := by rfl)
    (hd8 : rbCur.simd.v8 = rb_ret.simd.v8 := by rfl) (hd9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hd10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl) (hd11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hd12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl) (hd13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hd14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl) (hd15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    CsAboveX25 rb0 rbCur :=
  let hc := (h.of_step rb_call hpre.x26_eq hpre.x27_eq hpre.x28_eq
    hpre.d8_eq hpre.d9_eq hpre.d10_eq hpre.d11_eq hpre.d12_eq hpre.d13_eq hpre.d14_eq hpre.d15_eq).of_step
    rb_ret hcs.x26_eq hcs.x27_eq hcs.x28_eq
    hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq
  h.of_step rbCur h26 h27 h28
    ((congrArg trunc64 hd8).trans (hc.d8_eq.trans h.d8_eq.symm)) ((congrArg trunc64 hd9).trans (hc.d9_eq.trans h.d9_eq.symm))
    ((congrArg trunc64 hd10).trans (hc.d10_eq.trans h.d10_eq.symm)) ((congrArg trunc64 hd11).trans (hc.d11_eq.trans h.d11_eq.symm))
    ((congrArg trunc64 hd12).trans (hc.d12_eq.trans h.d12_eq.symm)) ((congrArg trunc64 hd13).trans (hc.d13_eq.trans h.d13_eq.symm))
    ((congrArg trunc64 hd14).trans (hc.d14_eq.trans h.d14_eq.symm)) ((congrArg trunc64 hd15).trans (hc.d15_eq.trans h.d15_eq.symm))

@[expose] def CsAboveX26 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
               x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x29 := rb.x29, sp := rb.sp } rb

theorem CsAboveX26.refl (rb0 : MachineRegs) : CsAboveX26 rb0 rb0 := CalleeSavedPreserved.refl _

theorem CsAboveX26.of_step {rb0 rb : MachineRegs} (h : CsAboveX26 rb0 rb) (rb' : MachineRegs)
    (h27 : rb'.x27 = rb.x27 := by rfl) (h28 : rb'.x28 = rb.x28 := by rfl)
    (hd8 : v64 rb'.simd.v8 = v64 rb.simd.v8 := by rfl) (hd9 : v64 rb'.simd.v9 = v64 rb.simd.v9 := by rfl)
    (hd10 : v64 rb'.simd.v10 = v64 rb.simd.v10 := by rfl) (hd11 : v64 rb'.simd.v11 = v64 rb.simd.v11 := by rfl)
    (hd12 : v64 rb'.simd.v12 = v64 rb.simd.v12 := by rfl) (hd13 : v64 rb'.simd.v13 = v64 rb.simd.v13 := by rfl)
    (hd14 : v64 rb'.simd.v14 = v64 rb.simd.v14 := by rfl) (hd15 : v64 rb'.simd.v15 = v64 rb.simd.v15 := by rfl) :
    CsAboveX26 rb0 rb' :=
  { x27_eq := h27.trans h.x27_eq, x28_eq := h28.trans h.x28_eq, d8_eq := hd8.trans h.d8_eq
    d9_eq := hd9.trans h.d9_eq, d10_eq := hd10.trans h.d10_eq, d11_eq := hd11.trans h.d11_eq
    d12_eq := hd12.trans h.d12_eq, d13_eq := hd13.trans h.d13_eq
    d14_eq := hd14.trans h.d14_eq, d15_eq := hd15.trans h.d15_eq }

theorem CsAboveX26.of_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX26 rb0 rb) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX26 rb rb_call := by exact (CsAboveX26.refl _).of_step _) : CsAboveX26 rb0 rb_ret :=
  (h.of_step rb_call hpre.x27_eq hpre.x28_eq
    hpre.d8_eq hpre.d9_eq hpre.d10_eq hpre.d11_eq hpre.d12_eq hpre.d13_eq hpre.d14_eq hpre.d15_eq).of_step
    rb_ret hcs.x27_eq hcs.x28_eq hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq

theorem CsAboveX26.of_sym_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX26 rb0 rb) (rbCur : MachineRegs) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX26 rb rb_call := by exact (CsAboveX26.refl _).of_step _)
    (h27 : rbCur.x27 = rb.x27 := by rfl) (h28 : rbCur.x28 = rb.x28 := by rfl)
    (hd8 : rbCur.simd.v8 = rb_ret.simd.v8 := by rfl) (hd9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hd10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl) (hd11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hd12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl) (hd13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hd14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl) (hd15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    CsAboveX26 rb0 rbCur :=
  let hc := (h.of_step rb_call hpre.x27_eq hpre.x28_eq
    hpre.d8_eq hpre.d9_eq hpre.d10_eq hpre.d11_eq hpre.d12_eq hpre.d13_eq hpre.d14_eq hpre.d15_eq).of_step
    rb_ret hcs.x27_eq hcs.x28_eq
    hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq
  h.of_step rbCur h27 h28
    ((congrArg trunc64 hd8).trans (hc.d8_eq.trans h.d8_eq.symm)) ((congrArg trunc64 hd9).trans (hc.d9_eq.trans h.d9_eq.symm))
    ((congrArg trunc64 hd10).trans (hc.d10_eq.trans h.d10_eq.symm)) ((congrArg trunc64 hd11).trans (hc.d11_eq.trans h.d11_eq.symm))
    ((congrArg trunc64 hd12).trans (hc.d12_eq.trans h.d12_eq.symm)) ((congrArg trunc64 hd13).trans (hc.d13_eq.trans h.d13_eq.symm))
    ((congrArg trunc64 hd14).trans (hc.d14_eq.trans h.d14_eq.symm)) ((congrArg trunc64 hd15).trans (hc.d15_eq.trans h.d15_eq.symm))

@[expose] def CsAboveX28 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
               x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
               x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } rb

theorem CsAboveX28.refl (rb0 : MachineRegs) : CsAboveX28 rb0 rb0 := CalleeSavedPreserved.refl _

theorem CsAboveX28.of_step {rb0 rb : MachineRegs} (h : CsAboveX28 rb0 rb) (rb' : MachineRegs)
    (hd8 : v64 rb'.simd.v8 = v64 rb.simd.v8 := by rfl) (hd9 : v64 rb'.simd.v9 = v64 rb.simd.v9 := by rfl)
    (hd10 : v64 rb'.simd.v10 = v64 rb.simd.v10 := by rfl) (hd11 : v64 rb'.simd.v11 = v64 rb.simd.v11 := by rfl)
    (hd12 : v64 rb'.simd.v12 = v64 rb.simd.v12 := by rfl) (hd13 : v64 rb'.simd.v13 = v64 rb.simd.v13 := by rfl)
    (hd14 : v64 rb'.simd.v14 = v64 rb.simd.v14 := by rfl) (hd15 : v64 rb'.simd.v15 = v64 rb.simd.v15 := by rfl) :
    CsAboveX28 rb0 rb' :=
  { d8_eq := hd8.trans h.d8_eq, d9_eq := hd9.trans h.d9_eq, d10_eq := hd10.trans h.d10_eq
    d11_eq := hd11.trans h.d11_eq, d12_eq := hd12.trans h.d12_eq, d13_eq := hd13.trans h.d13_eq
    d14_eq := hd14.trans h.d14_eq, d15_eq := hd15.trans h.d15_eq }

theorem CsAboveX28.of_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX28 rb0 rb) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX28 rb rb_call := by exact (CsAboveX28.refl _).of_step _) : CsAboveX28 rb0 rb_ret :=
  (h.of_step rb_call hpre.d8_eq hpre.d9_eq hpre.d10_eq hpre.d11_eq hpre.d12_eq hpre.d13_eq hpre.d14_eq hpre.d15_eq).of_step
    rb_ret hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq

theorem CsAboveX28.of_sym_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveX28 rb0 rb) (rbCur : MachineRegs) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveX28 rb rb_call := by exact (CsAboveX28.refl _).of_step _)
    (hd8 : rbCur.simd.v8 = rb_ret.simd.v8 := by rfl) (hd9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hd10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl) (hd11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hd12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl) (hd13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hd14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl) (hd15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    CsAboveX28 rb0 rbCur :=
  let hc := (h.of_step rb_call hpre.d8_eq hpre.d9_eq hpre.d10_eq hpre.d11_eq
    hpre.d12_eq hpre.d13_eq hpre.d14_eq hpre.d15_eq).of_step rb_ret
    hcs.d8_eq hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq
  h.of_step rbCur
    ((congrArg trunc64 hd8).trans (hc.d8_eq.trans h.d8_eq.symm)) ((congrArg trunc64 hd9).trans (hc.d9_eq.trans h.d9_eq.symm))
    ((congrArg trunc64 hd10).trans (hc.d10_eq.trans h.d10_eq.symm)) ((congrArg trunc64 hd11).trans (hc.d11_eq.trans h.d11_eq.symm))
    ((congrArg trunc64 hd12).trans (hc.d12_eq.trans h.d12_eq.symm)) ((congrArg trunc64 hd13).trans (hc.d13_eq.trans h.d13_eq.symm))
    ((congrArg trunc64 hd14).trans (hc.d14_eq.trans h.d14_eq.symm)) ((congrArg trunc64 hd15).trans (hc.d15_eq.trans h.d15_eq.symm))

abbrev SavedFrame128X24 (spFrame : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spFrame + 64#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spFrame + 80#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spFrame + 96#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spFrame + 112#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

abbrev SavedFrame128X25 (spFrame : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spFrame + 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spFrame + 64#64) .full (leBytes64 rb0.x25) ∗ ptsToUninit (spFrame + 72#64) 8 ∗
  ptsTo (spFrame + 80#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spFrame + 96#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spFrame + 112#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

abbrev SavedFrame128X26 (spFrame : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spFrame + 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spFrame + 64#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (spFrame + 80#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spFrame + 96#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spFrame + 112#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

abbrev SavedFrame144X25 (spFrame : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spFrame + 64#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spFrame + 80#64) .full (leBytes64 rb0.x25) ∗ ptsToUninit (spFrame + 88#64) 8 ∗
  ptsTo (spFrame + 96#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spFrame + 112#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spFrame + 128#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

abbrev SavedFrame160X25 (spFrame : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spFrame + 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spFrame + 96#64) .full (leBytes64 rb0.x25) ∗ ptsToUninit (spFrame + 104#64) 8 ∗
  ptsTo (spFrame + 112#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spFrame + 128#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spFrame + 144#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

theorem regs_x24_norm {rb : MachineRegs} {sp x19 x20 x21 x22 x23 x24 : BitVec 64}
    (hsp : rb.sp = sp) (h19 : rb.x19 = x19) (h20 : rb.x20 = x20) (h21 : rb.x21 = x21)
    (h22 : rb.x22 = x22) (h23 : rb.x23 = x23) (h24 : rb.x24 = x24) :
    rb = { rb with sp := sp, x19 := x19, x20 := x20, x21 := x21, x22 := x22, x23 := x23, x24 := x24 } := by
  cases rb; subst hsp h19 h20 h21 h22 h23 h24; rfl

theorem regs_x25_norm {rb : MachineRegs} {sp x19 x20 x21 x22 x23 x24 x25 : BitVec 64}
    (hsp : rb.sp = sp) (h19 : rb.x19 = x19) (h20 : rb.x20 = x20) (h21 : rb.x21 = x21)
    (h22 : rb.x22 = x22) (h23 : rb.x23 = x23) (h24 : rb.x24 = x24) (h25 : rb.x25 = x25) :
    rb = { rb with sp := sp, x19 := x19, x20 := x20, x21 := x21, x22 := x22,
                   x23 := x23, x24 := x24, x25 := x25 } := by
  cases rb; subst hsp h19 h20 h21 h22 h23 h24 h25; rfl

theorem regs_x26_norm {rb : MachineRegs} {sp x19 x20 x21 x22 x23 x24 x25 x26 : BitVec 64}
    (hsp : rb.sp = sp) (h19 : rb.x19 = x19) (h20 : rb.x20 = x20) (h21 : rb.x21 = x21)
    (h22 : rb.x22 = x22) (h23 : rb.x23 = x23) (h24 : rb.x24 = x24)
    (h25 : rb.x25 = x25) (h26 : rb.x26 = x26) :
    rb = { rb with sp := sp, x19 := x19, x20 := x20, x21 := x21, x22 := x22,
                   x23 := x23, x24 := x24, x25 := x25, x26 := x26 } := by
  cases rb; subst hsp h19 h20 h21 h22 h23 h24 h25 h26; rfl

theorem regs96_norm {rb : MachineRegs} {sp x19 x20 x21 x22 : BitVec 64}
    (hsp : rb.sp = sp) (h19 : rb.x19 = x19) (h20 : rb.x20 = x20)
    (h21 : rb.x21 = x21) (h22 : rb.x22 = x22) :
    rb = { rb with sp := sp, x19 := x19, x20 := x20, x21 := x21, x22 := x22 } := by
  cases rb; subst hsp h19 h20 h21 h22; rfl

theorem regs112_norm {rb : MachineRegs} {sp x19 x20 x21 x22 x23 : BitVec 64}
    (hsp : rb.sp = sp) (h19 : rb.x19 = x19) (h20 : rb.x20 = x20)
    (h21 : rb.x21 = x21) (h22 : rb.x22 = x22) (h23 : rb.x23 = x23) :
    rb = { rb with sp := sp, x19 := x19, x20 := x20, x21 := x21, x22 := x22, x23 := x23 } := by
  cases rb; subst hsp h19 h20 h21 h22 h23; rfl

theorem regs_with_x0 {rb : MachineRegs} {x0 : BitVec 64} (h0 : rb.x0 = x0) :
    rb = { rb with x0 := x0 } := by cases rb; subst h0; rfl

theorem regs_with_x0_x1 {rb : MachineRegs} {x0 x1 : BitVec 64}
    (h0 : rb.x0 = x0) (h1 : rb.x1 = x1) :
    rb = { rb with x0 := x0, x1 := x1 } := by cases rb; subst h0 h1; rfl

/-! ## 2. BitVec Branch Conditions, Stack Scratch Joining, & Cursor Forgetting -/

theorem w_and_ff_eq (x0 : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0) &&& 1095216660735#64) =
      (x0.truncate 8).zeroExtend 32 := by
  have h255 : ∀ j : Fin 32, (255#32)[j.val] = decide (j.val < 8) := by decide
  ext i hi
  have hm : (255#32)[i] = decide (i < 8) := h255 ⟨i, hi⟩
  by_cases h8 : i < 8
  · simp [h8, hm]
  · simp [h8]; rw [hm, decide_eq_false h8]; simp

theorem wt_ne2_of_branch {x0 : BitVec 64} {wt : WireType}
    (hx0 : x0.truncate 8 = wt.toU32.truncate 8)
    (hbr : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0) &&& 1095216660735#64) !=
      BitVec.truncate 32 2#64) = true) :
    wt ≠ .lengthDelimited := by
  rw [w_and_ff_eq, hx0] at hbr
  intro heq; subst heq; simp [WireType.toU32] at hbr

theorem wt_eq2_of_branch {x0 : BitVec 64} {wt : WireType}
    (hx0 : x0.truncate 8 = wt.toU32.truncate 8)
    (hbr : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0) &&& 1095216660735#64) !=
      BitVec.truncate 32 2#64) = false) :
    wt = .lengthDelimited := by
  rw [w_and_ff_eq, hx0] at hbr
  cases wt <;> first | rfl | (simp [WireType.toU32] at hbr)

theorem wt_u64_eq_zero_iff (wt : WireType) :
    wt.toU32.setWidth 64 = 0#64 ↔ wt = .varint := by cases wt <;> decide

theorem wt_u64_eq_two_iff (wt : WireType) :
    wt.toU32.setWidth 64 = 2#64 ↔ wt = .lengthDelimited := by cases wt <;> decide

theorem subs_hs_iff_le {n : Nat} {len : BitVec 64} (hn : n < 2 ^ 64) :
    (len ≤ BitVec.ofNat 64 n) ↔ len.toNat ≤ n := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem ofNat_le_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) ↔ a ≤ b := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this, fun h => h ▸ rfl⟩

theorem wt_not_lt6 {x : BitVec 64} (h : 6#64 ≤ x) : ¬ x.toNat < 6 := by
  rw [BitVec.le_def] at h; change 6 ≤ x.toNat at h; omega

theorem wt_lt6 {x : BitVec 64} (h : ¬ 6#64 ≤ x) : x.toNat < 6 := by
  rw [BitVec.le_def] at h; change ¬ 6 ≤ x.toNat at h; omega

theorem w_lsr3_eq (k : BitVec 64) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 k) >>> 3) = (k.truncate 32) >>> 3 := by
  bv_omega

theorem w_lsr3_trunc_eq (k : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 k) >>> 3) = (k.truncate 32) >>> 3 := by
  bv_omega

theorem err_ptr_ne_zero {block : BitVec 64 → Nat → SepProp} {errPtr : BitVec 64} {k : Nat} :
    ProstDecodeErrOwn block errPtr k ⊢ ⌜errPtr ≠ 0#64⌝ ∗ ProstDecodeErrOwn block errPtr k := by
  unfold ProstDecodeErrOwn
  apply sepExists_elim; intro kb; apply sepExists_elim; intro sc; apply sepExists_elim; intro es
  apply pure_sepConj_elim_left; intro hp
  refine pure_sepConj_intro_left hp.1 ?_
  refine Entails.trans ?_ (sepExists_intro _ kb)
  refine Entails.trans ?_ (sepExists_intro _ sc)
  refine Entails.trans ?_ (sepExists_intro _ es)
  exact pure_sepConj_intro_left hp Entails.rfl

theorem prostBufCursorOwn_forget (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (bs : List (BitVec 8)) :
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ⊢
      |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16) := by
  unfold ProstBufCursorOwn
  apply pure_sepConj_elim_left; rintro ⟨_, _, _⟩
  have hcat := (ptsTo_append (addr := slicePtr) (dq := .full)
    (bs1 := leBytes64 dataPtr) (bs2 := leBytes64 (BitVec.ofNat 64 bs.length))
    (by rw [length_leBytes64, length_leBytes64]; omega)).symm
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 (leBytes64 dataPtr).length := by
    rw [length_leBytes64]
  have h16 : (leBytes64 dataPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)).length = 16 := by
    rw [List.length_append, length_leBytes64, length_leBytes64]
  have hpair : (ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
      |==> ptsToUninit slicePtr 16 := by
    change (ptsTo slicePtr .full _ ∗ ptsTo (slicePtr + 8#64) .full _) ⊢ _
    rw [h8, hcat, ← h16]; exact ptsTo_uninit_of_full slicePtr _
  exact Entails.trans (sepConj_mono_right _ hpair) (bupd_frame_l _ _)

theorem reaches_forget_sub_cursor {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    {bufPtrPtr slicePtr basePtr : BitVec 64} {baseBs cur : List (BitVec 8)}
    (hsplit : P ⊢ ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ R)
    (hk : Reaches onExit pc ((ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hsplit (Entails.trans
      (sepConj_mono_left _ (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr basePtr baseBs cur))
      (bupd_frame_r _ _))) hk

theorem reaches_forget_buf_cursor {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    {bufPtrPtr slicePtr dataPtr : BitVec 64} {bs : List (BitVec 8)}
    (hsplit : P ⊢ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ R)
    (hk : Reaches onExit pc ((ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hsplit (Entails.trans
      (sepConj_mono_left _ (prostBufCursorOwn_forget bufPtrPtr slicePtr dataPtr bs))
      (bupd_frame_r _ _))) hk

theorem refold_sub_cursor (bufPtrPtr slicePtr basePtr : BitVec 64)
    (baseBs cur : List (BitVec 8))
    (h1 : cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧
      cur = baseBs.drop (baseBs.length - cur.length))
    (h2 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
      (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64) :
    (ptsTo bufPtrPtr .full (leBytes64 slicePtr) ∗
     ptsTo slicePtr .full (leBytes64 (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length))) ∗
     ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length))) ⊢
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur :=
  pure_sepConj_intro_left h1 (pure_sepConj_intro_left h2 Entails.rfl)

theorem join_pts_8_8 (p : BitVec 64) (w0 w1 : BitVec 64)
    (_hb : p.toNat + 16 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1)) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) := by
  have h := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 w0) (bs2 := leBytes64 w1)
    (by rw [length_leBytes64, length_leBytes64]; decide)).symm
  rw [length_leBytes64] at h; exact h

theorem join_pts_8_1_1 (p : BitVec 64) (w : BitVec 64) (b0 b1 : BitVec 8)
    (_hb : p.toNat + 10 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full [b0] ∗ ptsTo (p + 9#64) .full [b1]) =
      ptsTo p .full (leBytes64 w ++ [b0, b1]) := by
  have h1 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := [b1]) (by simp)).symm
  have h9 : (p + 8#64) + BitVec.ofNat 64 ([b0] : List (BitVec 8)).length = p + 9#64 := by simp [BitVec.add_assoc]
  have h2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := [b0, b1]) (by rw [length_leBytes64]; simp)).symm
  rw [h9] at h1; rw [length_leBytes64] at h2; rw [h1]; exact h2

theorem uninit_8_eq (p w : BitVec 64) :
    ptsToUninit (p + 8#64) 40 = ptsToUninit (p + BitVec.ofNat 64 (leBytes64 w).length) (48 - (leBytes64 w).length) := by
  rw [length_leBytes64]

theorem uninit_8_8_eq (p w0 w1 : BitVec 64) :
    ptsToUninit (p + 8#64 + 8#64) 32 =
      ptsToUninit (p + BitVec.ofNat 64 (leBytes64 w0 ++ leBytes64 w1).length) (48 - (leBytes64 w0 ++ leBytes64 w1).length) := by
  rw [List.length_append, length_leBytes64, length_leBytes64, BitVec.add_assoc]; rfl

theorem uninit_9_1_eq (p w : BitVec 64) (b0 b1 : BitVec 8) :
    ptsToUninit (p + 9#64 + 1#64) 38 =
      ptsToUninit (p + BitVec.ofNat 64 (leBytes64 w ++ [b0, b1]).length) (48 - (leBytes64 w ++ [b0, b1]).length) := by
  simp only [List.length_append, List.length_cons, List.length_nil, length_leBytes64, BitVec.add_assoc]; rfl

theorem nonown_init_8 (w : BitVec 64) (k : Nat) (hk : k < 11 := by decide)
    (hw : w = 0x8000000000000000#64 + BitVec.ofNat 64 k := by decide) :
    (leBytes64 w).length ≤ 48 ∧ 8 ≤ (leBytes64 w).length ∧
      ∃ j : Nat, j < 11 ∧ (leBytes64 w).take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 j) := by
  rw [length_leBytes64]; exact ⟨by decide, by decide, k, hk, by rw [hw, List.take_of_length_le (by rw [length_leBytes64])]⟩

theorem nonown_init_append (w : BitVec 64) (tail : List (BitVec 8)) (k : Nat) (htail : tail.length ≤ 40)
    (hk : k < 11 := by decide) (hw : w = 0x8000000000000000#64 + BitVec.ofNat 64 k := by decide) :
    (leBytes64 w ++ tail).length ≤ 48 ∧ 8 ≤ (leBytes64 w ++ tail).length ∧
      ∃ j : Nat, j < 11 ∧ (leBytes64 w ++ tail).take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 j) := by
  rw [List.length_append, length_leBytes64]
  exact ⟨by omega, by omega, k, hk, by rw [List.take_append_of_le_length (by rw [length_leBytes64]), hw, List.take_of_length_le (by rw [length_leBytes64])]⟩

theorem spFrame_align16 (frame : Nat) {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) (hsp : frame ≤ sp.toNat)
    (hf48 : 48 ≤ frame := by decide) (hf16 : frame % 16 = 0 := by decide) :
    (sp - BitVec.ofNat 64 frame).toNat % 16 = 0 ∧ (sp - BitVec.ofNat 64 frame).toNat + 48 ≤ 2 ^ 64 ∧
      (sp - BitVec.ofNat 64 frame).toNat + 16 ≤ 2 ^ 64 ∧ (sp - BitVec.ofNat 64 frame).toNat + 10 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hsp),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-! ## 3. Compact 1-Line `LoopBudget` & `mergeMessage` Step Lemmas -/

theorem loopBudget_has_step {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {C E k physAvail limit depth depth' curPhys : Nat} {m0 curM : M} {bs0 cur : List (BitVec 8)}
    (hgt : limit < cur.length) (hb : LoopBudget mf C E k physAvail m0 bs0 depth curM cur limit depth' curPhys) :
    C ≤ curPhys := by
  unfold LoopBudget at hb
  rcases hloop : mergeLoopBin mf (cur.length - limit) curM cur limit depth' with _ | _ <;> rw [hloop] at hb
  · have := Nat.mul_le_mul_left C (show 1 ≤ cur.length by omega); omega
  · have := Nat.mul_le_mul_left C (show 1 ≤ cur.length - limit by omega); omega

theorem mergeMessageBin_of_loop {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {m0 : M} {bs0 rest0 : List (BitVec 8)} {len : BitVec 64} {depth' : Nat}
    (hdv : decodeVarint bs0 = .ok (len, rest0)) (hle : len.toNat ≤ rest0.length) :
    mergeMessageBin mf .lengthDelimited m0 bs0 depth' =
      (mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0
        (rest0.length - len.toNat) depth').map (fun m' => (m', rest0.drop len.toNat)) := by
  unfold mergeMessageBin
  have hnot_lt : ¬ (rest0.length < len.toNat) := by omega
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdv, Except.toOption, hnot_lt]
  rcases mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' with _ | _ <;> rfl

theorem loop_err_of_eof {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots depth depth' : Nat}
    {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hle_lim : cur.length ≤ rest0.length - len.toNat) (hne_lim : cur.length ≠ rest0.length - len.toNat)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hbp : LoopBudget mf Cp Ep k pa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curPhys)
    (hbs : LoopBudget mf Cs Es k sa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    ∃ e, mergeMessage mf .lengthDelimited m0 bs0 depth = .error e ∧
      Ep ≤ curPhys ∧ pa - mergePhysNeed mf Cp Ep k .lengthDelimited m0 bs0 depth ≤ curPhys - Ep ∧
      Es ≤ curSlots ∧ sa - mergeSlotsNeed mf Cs Es k .lengthDelimited m0 bs0 depth ≤ curSlots - Es := by
  subst hd
  have hnone_cur : mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' = none := by
    rw [mergeLoopBin.eq_def]; simp [hle_lim, hne_lim]
  have hnone_bin : mergeMessageBin mf .lengthDelimited m0 bs0 depth' = none := by
    rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hnone_cur]; rfl
  obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none hmf hnone_bin
  have ⟨hep, hpa⟩ := loopBudget_err_direct hnone_cur hbp
  have ⟨hes, hsa⟩ := loopBudget_err_direct hnone_cur hbs
  exact ⟨e, hmm, hep, hpa, hes, hsa⟩

theorem loop_exit_ok {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots depth depth' : Nat}
    {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (heq_lim : cur.length = rest0.length - len.toNat)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hbp : LoopBudget mf Cp Ep k pa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curPhys)
    (hbs : LoopBudget mf Cs Es k sa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    mergeMessage mf .lengthDelimited m0 bs0 depth = .ok (curM, rest0.drop len.toNat) ∧
      pa - mergePhysNeed mf Cp Ep k .lengthDelimited m0 bs0 depth ≤ curPhys ∧
      sa - mergeSlotsNeed mf Cs Es k .lengthDelimited m0 bs0 depth ≤ curSlots := by
  subst hd
  have hsome_cur : mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' = some curM := by
    rw [mergeLoopBin.eq_def]; simp [heq_lim]
  have hsome_bin : mergeMessageBin mf .lengthDelimited m0 bs0 depth' = some (curM, rest0.drop len.toNat) := by
    rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hsome_cur]; rfl
  exact ⟨mergeMessage_of_bin_some hmf hsome_bin, loopBudget_exit_ok heq_lim hbp, loopBudget_exit_ok heq_lim hbs⟩

theorem loop_err_of_dk {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots depth depth' : Nat}
    {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hdk_err : (decodeKey cur).toOption = none)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hbp : LoopBudget mf Cp Ep k pa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curPhys)
    (hbs : LoopBudget mf Cs Es k sa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    ∃ e, mergeMessage mf .lengthDelimited m0 bs0 depth = .error e ∧
      Ep ≤ curPhys ∧ pa - mergePhysNeed mf Cp Ep k .lengthDelimited m0 bs0 depth ≤ curPhys - Ep ∧
      Es ≤ curSlots ∧ sa - mergeSlotsNeed mf Cs Es k .lengthDelimited m0 bs0 depth ≤ curSlots - Es := by
  subst hd
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
  have hnone_cur : mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' = none := by
    rw [hf', mergeLoopBin.eq_def]; simp [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, hdk_err]
  have hnone_bin : mergeMessageBin mf .lengthDelimited m0 bs0 depth' = none := by
    rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hnone_cur]; rfl
  obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none hmf hnone_bin
  have ⟨hep, hpa⟩ := loopBudget_err_direct hnone_cur hbp
  have ⟨hes, hsa⟩ := loopBudget_err_direct hnone_cur hbs
  exact ⟨e, hmm, hep, hpa, hes, hsa⟩

theorem loop_err_of_field {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots depth depth' : Nat}
    {m0 curM : M} {bs0 rest0 cur rest : List (BitVec 8)} {len : BitVec 64} {tag : BitVec 32} {wt_f : WireType} {ef : DecodeErr}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (herr_f : mf curM tag wt_f rest depth' = .error ef)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hbp : LoopBudget mf Cp Ep k pa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curPhys)
    (hbs : LoopBudget mf Cs Es k sa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    ∃ e, mergeMessage mf .lengthDelimited m0 bs0 depth = .error e ∧
      pa - mergePhysNeed mf Cp Ep k .lengthDelimited m0 bs0 depth + Cp * rest.length + Cp + (k + 1) * Ep ≤ curPhys ∧
      sa - mergeSlotsNeed mf Cs Es k .lengthDelimited m0 bs0 depth + Cs * rest.length + Cs + (k + 1) * Es ≤ curSlots := by
  subst hd
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
  have hnone_cur : mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' = none := by
    rw [hf', mergeLoopBin.eq_def]; simp [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, hdk, herr_f, Except.toOption]
  have hnone_bin : mergeMessageBin mf .lengthDelimited m0 bs0 depth' = none := by
    rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hnone_cur]; rfl
  obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none hmf hnone_bin
  exact ⟨e, hmm, loopBudget_step_err hgt hdk herr_f hbp, loopBudget_step_err hgt hdk herr_f hbs⟩

theorem loop_ok_of_field {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots nextPhys nextSlots costP costS depth depth' : Nat}
    {m0 curM nextM : M} {bs0 rest0 cur rest rest' : List (BitVec 8)} {len : BitVec 64} {tag : BitVec 32} {wt_f : WireType}
    (hgt : rest0.length - len.toNat < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hok_f : mf curM tag wt_f rest depth' = .ok (nextM, rest'))
    (hcostP : costP ≤ Cp * (cur.length - rest'.length)) (hafterP : curPhys - costP ≤ nextPhys)
    (hcostS : costS ≤ Cs * (cur.length - rest'.length)) (hafterS : curSlots - costS ≤ nextSlots)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hbp : LoopBudget mf Cp Ep k pa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curPhys)
    (hbs : LoopBudget mf Cs Es k sa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (rest'.length - (rest0.length - len.toNat)) nextM rest' (rest0.length - len.toNat) depth' ∧
      LoopBudget mf Cp Ep k pa m0 bs0 depth nextM rest' (rest0.length - len.toNat) depth' nextPhys ∧
      LoopBudget mf Cs Es k sa m0 bs0 depth nextM rest' (rest0.length - len.toNat) depth' nextSlots := by
  subst hd; have hlt1 := decodeKey_length_lt hdk; have hle2 := (hmf curM tag wt_f depth').length_le hok_f
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
  have hstep : mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (rest'.length - (rest0.length - len.toNat)) nextM rest' (rest0.length - len.toNat) depth' := by
    rw [hf', mergeLoopBin.eq_def]
    simp only [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, ↓reduceIte, hdk, hok_f, Except.toOption]
    exact mergeLoopBin_fuel hmf _ rest' _ f' _ nextM depth' (Nat.le_refl _) (by omega) (Nat.le_refl _)
  exact ⟨hloop_eq.trans hstep, loopBudget_step_ok hmf hgt hdk hok_f hcostP hafterP hbp,
    loopBudget_step_ok hmf hgt hdk hok_f hcostS hafterS hbs⟩

/-! ## 4. `SpqrByteVecOwn` Empty Initializer & `OptProtoAuthenticatorOwn` Niche Helpers -/

theorem spqrByteVecOwn_empty_of_hdr (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hb : ptr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗ ptsToU64 (ptr + 16#64) .full 0#64) ⊢
      SpqrByteVecOwn block ptr .full [] := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
  exact pure_sepConj_intro_left ⟨hb, by decide, by decide, by decide, by simp⟩ (by simp; exact Entails.rfl)

theorem protoAuthenticatorOwn_default_of_stps (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hb : ptr.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (ptr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 32#64) .full (leBytes64 1#64 ++ leBytes64 0#64)) ⊢
      ProtoAuthenticatorOwn block ptr .full default := by
  have hp0 : ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) = (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64) := by
    simpa [ptsToU64, length_leBytes64] using ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  have hp16 : ptsTo (ptr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) = (ptsToU64 (ptr + 16#64) .full 0#64 ∗ ptsToU64 (ptr + 24#64) .full 0#64) := by
    have h := ptsTo_append (addr := ptr + 16#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
    have h24 : (ptr + 16#64) + BitVec.ofNat 64 (leBytes64 0#64).length = ptr + 24#64 := by rw [length_leBytes64, BitVec.add_assoc]; rfl
    rw [h24] at h; exact h
  have hp32 : ptsTo (ptr + 32#64) .full (leBytes64 1#64 ++ leBytes64 0#64) = (ptsToU64 ((ptr + 24#64) + 8#64) .full 1#64 ∗ ptsToU64 ((ptr + 24#64) + 16#64) .full 0#64) := by
    have h32 : ptr + 32#64 = (ptr + 24#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
    have h := ptsTo_append (addr := (ptr + 24#64) + 8#64) (dq := .full) (bs1 := leBytes64 1#64) (bs2 := leBytes64 0#64) (by decide)
    have h40 : ((ptr + 24#64) + 8#64) + BitVec.ofNat 64 (leBytes64 1#64).length = (ptr + 24#64) + 16#64 := by rw [length_leBytes64, BitVec.add_assoc]; rfl
    rw [h40] at h; rw [h32]; exact h
  rw [hp0, hp16, hp32]
  have hb24 : (ptr + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by change ptr.toNat + 24 < 2 ^ 64; omega)]; change ptr.toNat + 24 + 24 ≤ 2 ^ 64; omega
  unfold ProtoAuthenticatorOwn; refine pure_sepConj_intro_left hb ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗ ptsToU64 (ptr + 16#64) .full 0#64) ∗
    (ptsToU64 (ptr + 24#64) .full 0#64 ∗ ptsToU64 ((ptr + 24#64) + 8#64) .full 1#64 ∗ ptsToU64 ((ptr + 24#64) + 16#64) .full 0#64)) ?_
  exact Carbon.sepConj_mono (spqrByteVecOwn_empty_of_hdr block ptr (by omega)) (spqrByteVecOwn_empty_of_hdr block (ptr + 24#64) hb24)

theorem cap_add_one_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  intro heq; have h := congrArg BitVec.toNat heq
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl; have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, h0, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

end LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
