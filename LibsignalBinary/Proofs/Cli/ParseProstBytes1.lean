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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase

/-!
# `libsignal_cli` `prost::encoding::bytes::merge` Spec & Shared Helpers (`Cli.ParseProstBytes1`)

Defines `cliProstBytesMergeSpec` over `CryptoVerification.LibsignalProtoCodec.mergeBytes` and
`RustVecU8Own`, and exports shared `BytesMut` / 224-byte stack-frame helpers (delegated to
`Spqr.ProtoVarintBase` and `Spqr.ProtoVarintBytesMergeBase`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseProstBytes1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  extract_pers sepConj_mono_left sepConj_mono_right sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoVerification.LibsignalProtoCodec (WireType mergeBytes)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (VecU8HeaderOwn)
open LibsignalBinary.Proofs.Cli.ParseProstVarint1 (
  CliProstBufCursorOwn CliProstDecodeErr0Own
)
open LibsignalBinary.Generated.Cli (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom
)

abbrev cliBytesMergeAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs1I412x8Eqqt_13libsignal_cliAtom

/-! ## 1. Budget Constants & `cliProstBytesMergeSpec` -/

@[expose] def bytesMergeStepPhys (maxReq : Nat) : Nat :=
  Nat.max 1081344 (Arm64.Process.pageAlignUp (maxReq + 20) + 16384)

@[expose] def cliBytesMergeSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  176 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

theorem cliBytesMergeSubStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    48 ≤ cliBytesMergeSubStack m ∧
    32 + m.mallocStackNeed ≤ cliBytesMergeSubStack m ∧
    160 + m.mallocStackNeed ≤ cliBytesMergeSubStack m ∧
    112 + m.mallocStackNeed ≤ cliBytesMergeSubStack m ∧
    112 + Nat.max 64 m.reallocStackNeed ≤ cliBytesMergeSubStack m ∧
    48 + m.freeStackNeed ≤ cliBytesMergeSubStack m ∧
    m.mallocStackNeed ≤ cliBytesMergeSubStack m := by
  have h64 : 64 ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_max_left _ _
  have hm : m.mallocStackNeed ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hr : m.reallocStackNeed ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hf : m.freeStackNeed ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hmr : Nat.max 64 m.reallocStackNeed ≤
      Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) :=
    Nat.max_le.mpr ⟨h64, hr⟩
  unfold cliBytesMergeSubStack
  exact ⟨by omega, by omega, by omega, by omega,
    Nat.le_trans (Nat.add_le_add_left hmr 112) (Nat.add_le_add_right (by decide : 112 ≤ 176) _),
    by omega, by omega⟩

attribute [local irreducible] cliBytesMergeSubStack

/-- `AbiSpec` for `prost::encoding::bytes::merge::<Vec<u8>, &[u8]>` (`cliBytesMergeAtom`, `228i`),
stated directly over `CryptoVerification.LibsignalProtoCodec.mergeBytes` and `RustVecU8Own`. -/
@[expose] def cliProstBytesMergeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + cliBytesMergeSubStack m
  pre := fun rb =>
    let stepPhys := bytesMergeStepPhys (Nat.max 72 (2 * bs.length))
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x1 = vecPtr ∧
      rb.x2 = bufPtrPtr ∧
      bs.length < 2 ^ 62 ∧
      Nat.max 72 (2 * bs.length) ≤ MAX_MALLOC_REQ ∧
      2 * stepPhys ≤ physAvail ∧
      72 ≤ slotsAvail⌝ ∗
    RustVecU8Own m.Block vecPtr .full oldBs ∗
    CliProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let stepPhys := bytesMergeStepPhys (Nat.max 72 (2 * bs.length))
    match mergeBytes wt bs with
    | some (valBs, bs') =>
      ⌜rb'.x0 = 0#64⌝ ∗
      RustVecU8Own m.Block vecPtr .full valBs ∗
      CliProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗
      m.Heap (physAvail - 2 * stepPhys) (slotsAvail - 72)
    | none =>
      RustVecU8Own m.Block vecPtr .full oldBs ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗
      CliProstDecodeErr0Own m.Block rb'.x0 ∗
      m.Heap (physAvail - 2 * stepPhys) (slotsAvail - 72)

theorem cliProstBytesMergeSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (pa sa : Nat) :
    (cliProstBytesMergeSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem cliProstBytesMergeSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (pa sa : Nat) :
    (cliProstBytesMergeSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Shared BitVector & 224-Byte Stack-Frame Helpers (Delegated to `Spqr`) -/

theorem bytesMut_data_props (raw : BitVec 64) :
    let q := if raw < 7#64 then raw else 7#64
    let d := 1#64 ||| (q <<< 2)
    (d.truncate 32).getLsbD 0 = true ∧ d >>> 5 = 0#64 :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.bytesMut_data_props raw

theorem csel_min_eq_left {len : BitVec 64} {rlen : Nat}
    (hle : len.toNat ≤ rlen) (hr64 : rlen < 2 ^ 64) :
    (if len < BitVec.ofNat 64 rlen then len else BitVec.ofNat 64 rlen) = len :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.csel_min_eq_left hle hr64

theorem csel_zero_min_eq_zero (rem : BitVec 64) :
    (if (0#64 : BitVec 64) < rem then 0#64 else rem) = 0#64 :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.csel_zero_min_eq_zero rem

theorem even_ptr_lsb_false {p : BitVec 64} (h16 : p.toNat % 16 = 0) :
    p.getLsbD 0 = false :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.even_ptr_lsb_false h16

theorem even_ptr_or1_props {p : BitVec 64} (heven : p.getLsbD 0 = false) :
    (p ||| 1#64).getLsbD 0 = true ∧ ((p ||| 1#64) &&& 0xfffffffffffffffe#64) = p := by
  have he0 : p[0] = false := by
    rw [← BitVec.getLsbD_eq_getElem (by decide : 0 < 64)]; exact heven
  refine ⟨by simp, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases hi0 : i = 0
  · subst hi0; simp [he0]
  · have h1m : (1#64 : BitVec 64)[i] = false ∧ (0xfffffffffffffffe#64 : BitVec 64)[i] = true := by
      have hi64 : i < 64 := hi; have hne0 : i ≠ 0 := hi0
      revert i; decide
    simp [hi, h1m.1, h1m.2]

theorem sp_off_eq (sp0 : BitVec 64) :
    ((sp0 + 160#64) - 72#64 = sp0 + 88#64) ∧
    ((sp0 + 160#64) - 56#64 = sp0 + 104#64) ∧
    ((sp0 + 160#64) - 48#64 = sp0 + 112#64) ∧
    ((sp0 + 160#64) - 32#64 = sp0 + 128#64) ∧
    ((sp0 + 160#64) - 24#64 = sp0 + 136#64) ∧
    ((sp0 + 160#64) - 16#64 = sp0 + 144#64) ∧
    ((sp0 + 88#64) + 8#64 = sp0 + 96#64) ∧
    ((sp0 + 88#64) + 16#64 = sp0 + 104#64) ∧
    ((sp0 + 112#64) + 8#64 = sp0 + 120#64) ∧
    ((sp0 + 112#64) + 16#64 = sp0 + 128#64) ∧
    ((sp0 + 112#64) + 24#64 = sp0 + 136#64) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.sp_off_eq sp0

theorem sp_sub224_bound {sp : BitVec 64} {sub : Nat} (h : 224 + sub ≤ sp.toNat) :
    (sp - 224#64).toNat + 224 ≤ 2 ^ 64 :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.sp_sub224_bound h

theorem bv_add_ofNat_assoc (p : BitVec 64) (a b : Nat) (hab : a + b ≤ 2 ^ 64) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.bv_add_ofNat_assoc p a b hab

theorem uninit_split_at (bufPtr : BitVec 64) (used k cap : Nat)
    (hle : used + k ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    ptsToUninit (bufPtr + BitVec.ofNat 64 used) (cap - used) =
      (ptsToUninit (bufPtr + BitVec.ofNat 64 used) k ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (used + k)) (cap - (used + k))) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.uninit_split_at bufPtr used k cap hle hbd

@[expose] def BytesMergeSavedRegs (rb rCur : MachineRegs) : Prop :=
  rCur.sp = rb.sp - 224#64 ∧
  rCur.x29 = (rb.sp - 224#64) + 160#64 ∧
  CalleeSavedPreserved { rb with
    sp := rb.sp - 224#64,
    x19 := rCur.x19, x20 := rCur.x20, x21 := rCur.x21,
    x22 := rCur.x22, x23 := rCur.x23, x24 := rCur.x24, x29 := rCur.x29 } rCur

theorem bmSavedRegs_step {rb rCur rNext : MachineRegs}
    (hs : BytesMergeSavedRegs rb rCur)
    (hsp : rNext.sp = rb.sp - 224#64 := by rfl)
    (hx29 : rNext.x29 = (rb.sp - 224#64) + 160#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { rCur with x19 := rNext.x19, x20 := rNext.x20, x21 := rNext.x21,
                  x22 := rNext.x22, x23 := rNext.x23, x24 := rNext.x24,
                  x29 := rNext.x29, sp := rNext.sp } rNext := by exact {}) :
    BytesMergeSavedRegs rb rNext :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.bmSavedRegs_step hs hsp hx29 hnext

theorem bmSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : BytesMergeSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 224#64 := by rfl)
    (hx29 : rMid.x29 = (rb.sp - 224#64) + 160#64 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21,
                  x22 := rMid.x22, x23 := rMid.x23, x24 := rMid.x24,
                  x29 := rMid.x29, sp := rMid.sp } rMid := by exact {}) :
    BytesMergeSavedRegs rb
      { rbRet with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
        x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.bmSavedRegs_after_call
    hs hcall hsp hx29 hmid

@[expose] def BytesMergeSavedArea (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 224#64) subStack ∗
  ptsTo (rb.sp - 224#64 + 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 224#64 + 176#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 224#64 + 192#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 224#64 + 208#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

theorem csp_of_epilogue {rb rMid rEnd : MachineRegs}
    (hs : BytesMergeSavedRegs rb rMid)
    (hx19 : rEnd.x19 = rb.x19 := by rfl) (hx20 : rEnd.x20 = rb.x20 := by rfl)
    (hx21 : rEnd.x21 = rb.x21 := by rfl) (hx22 : rEnd.x22 = rb.x22 := by rfl)
    (hx23 : rEnd.x23 = rb.x23 := by rfl) (hx24 : rEnd.x24 = rb.x24 := by rfl)
    (hx25 : rEnd.x25 = rMid.x25 := by rfl) (hx26 : rEnd.x26 = rMid.x26 := by rfl)
    (hx27 : rEnd.x27 = rMid.x27 := by rfl) (hx28 : rEnd.x28 = rMid.x28 := by rfl)
    (hx29 : rEnd.x29 = rb.x29 := by rfl) (hsp : rEnd.sp = rb.sp := by rfl)
    (hsimd : rEnd.simd.v8.truncate 64 = rMid.simd.v8.truncate 64 ∧
      rEnd.simd.v9.truncate 64 = rMid.simd.v9.truncate 64 ∧
      rEnd.simd.v10.truncate 64 = rMid.simd.v10.truncate 64 ∧
      rEnd.simd.v11.truncate 64 = rMid.simd.v11.truncate 64 ∧
      rEnd.simd.v12.truncate 64 = rMid.simd.v12.truncate 64 ∧
      rEnd.simd.v13.truncate 64 = rMid.simd.v13.truncate 64 ∧
      rEnd.simd.v14.truncate 64 = rMid.simd.v14.truncate 64 ∧
      rEnd.simd.v15.truncate 64 = rMid.simd.v15.truncate 64 := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    CalleeSavedPreserved rb rEnd := by
  rcases hs with ⟨_, _, hcs⟩
  rcases hsimd with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
  exact {
    x19_eq := hx19, x20_eq := hx20, x21_eq := hx21, x22_eq := hx22,
    x23_eq := hx23, x24_eq := hx24,
    x25_eq := hx25.trans hcs.x25_eq, x26_eq := hx26.trans hcs.x26_eq,
    x27_eq := hx27.trans hcs.x27_eq, x28_eq := hx28.trans hcs.x28_eq,
    x29_eq := hx29, sp_eq := hsp,
    d8_eq := s8.trans hcs.d8_eq, d9_eq := s9.trans hcs.d9_eq,
    d10_eq := s10.trans hcs.d10_eq, d11_eq := s11.trans hcs.d11_eq,
    d12_eq := s12.trans hcs.d12_eq, d13_eq := s13.trans hcs.d13_eq,
    d14_eq := s14.trans hcs.d14_eq, d15_eq := s15.trans hcs.d15_eq }

theorem reaches_with_vtable_slot {onExit : ProcessOutcome → Prop} {pc vt fnPtr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs} {rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hvt : ctx ⊢ ptsToU64 (vt + 32#64) .discarded fnPtr)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToU64 (vt + 32#64) .discarded fnPtr ∗ rest)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.reaches_with_vtable_slot_raw hvt hk

theorem reaches_drop_vtable_slot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {V rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ (V ∗ rest)) post :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.reaches_drop_vtable_slot hk

theorem pack_rustVecU8Own (block : BitVec 64 → Nat → SepProp)
    (vecPtr dstPtr : BitVec 64) (dstCap : Nat) (outBs : List (BitVec 8))
    (hc_pos : 0 < dstCap) (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hle : outBs.length ≤ dstCap) (h63 : dstCap < 2 ^ 63)
    (hne : dstPtr ≠ 0#64) (hbd : dstPtr.toNat + dstCap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 dstCap) ∗
      ptsToU64 (vecPtr + 8#64) .full dstPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 outBs.length) ∗
      ptsTo dstPtr .full outBs ∗
      ptsToUninit (dstPtr + BitVec.ofNat 64 outBs.length) (dstCap - outBs.length) ∗
      block dstPtr dstCap) ⊢
    RustVecU8Own block vecPtr .full outBs := by
  have hc_ne : dstCap ≠ 0 := by omega
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ dstCap)
  refine Entails.trans ?_ (sepExists_intro _ dstPtr)
  simp only [hc_ne, ↓reduceIte]
  exact pure_sepConj_intro_left ⟨hvec24, hle, h63, hne, hbd⟩ (by sep_perm)

theorem bm_scratch_split (sp0 : BitVec 64) (hbd : sp0.toNat + 160 ≤ 2 ^ 64) :
    ptsToUninit sp0 160 =
      (ptsToUninit sp0 56 ∗
       ptsToUninit (sp0 + 56#64) 16 ∗
       ptsToUninit (sp0 + 72#64) 16 ∗
       ptsToUninit (sp0 + 88#64) 16 ∗
       ptsToUninit (sp0 + 104#64) 8 ∗
       ptsToUninit (sp0 + 112#64) 32 ∗
       ptsToUninit (sp0 + 144#64) 8 ∗
       ptsToUninit (sp0 + 152#64) 8) :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.bm_scratch_split sp0 hbd

theorem reaches_forget_pair_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (addr : BitVec 64) {a b : BitVec 64} {post : BitVec 64 → SepProp}
    (hextract : rest ⊢ ptsTo addr .full (leBytes64 a ++ leBytes64 b) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit addr 16 ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.reaches_forget_pair_u64 addr hextract hk

theorem bm_reaches_forget_scratch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp} (sp0 : BitVec 64)
    (b88 b104 b112 b128 b144 : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hbd : sp0.toNat + 160 ≤ 2 ^ 64)
    (h88 : b88.length = 16) (h104 : b104.length = 8)
    (h112 : b112.length = 16) (h128 : b128.length = 16) (h144 : b144.length = 8)
    (hextract : rest ⊢
      (ptsToUninit sp0 56 ∗
        ptsToUninit (sp0 + 56#64) 16 ∗
        ptsToUninit (sp0 + 72#64) 16 ∗
        ptsTo (sp0 + 88#64) .full b88 ∗
        ptsTo (sp0 + 104#64) .full b104 ∗
        ptsTo (sp0 + 112#64) .full b112 ∗
        ptsTo (sp0 + 128#64) .full b128 ∗
        ptsTo (sp0 + 144#64) .full b144 ∗
        ptsToUninit (sp0 + 152#64) 8) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit sp0 160 ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.bm_reaches_forget_scratch
    sp0 b88 b104 b112 b128 b144 hbd h88 h104 h112 h128 h144 hextract hk

theorem reaches_prep_vec88 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (sp0 : BitVec 64) {a b c a' b' c' : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hextract : rest ⊢
      (ptsTo (sp0 + 88#64) .full (leBytes64 a ++ leBytes64 b) ∗
        ptsTo (sp0 + 104#64) .full (leBytes64 c)) ∗ F)
    (ha : a = a') (hb : b = b') (hc : c = c')
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗ (VecU8HeaderOwn (sp0 + 88#64) .full a' b' c' ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.reaches_prep_vec88
    sp0 hextract ha hb hc (Reaches.mono_pre (by dsimp only [VecU8HeaderOwn]; sep_perm) hk)

theorem reaches_pair_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (p a b : BitVec 64) {p8 : BitVec 64} {post : BitVec 64 → SepProp}
    (hp8 : p + 8#64 = p8)
    (hextract : rest ⊢ (ptsToU64 p .full a ∗ ptsToU64 p8 .full b) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.reaches_pair_u64 p a b hp8 hextract hk

theorem reaches_set_x23 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (v : BitVec 64) (hv : r.x23 = v)
    (hk : Reaches onExit pc (ctx ∗ regsOwn { r with x23 := v } ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase.reaches_set_x23 v hv hk

end LibsignalBinary.Proofs.Cli.ParseProstBytes1
