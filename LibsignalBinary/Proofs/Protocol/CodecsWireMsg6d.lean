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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) Loop Continuations, Error Paths, & `skip_field` (`CodecsWireMsg6d`)

Defines `SmLoopJoinAt3b8` (`+0x3b8`) and `SmLoopContAt0e0` (`+0x0e0`), proves the shared
`DecodeError::push` (`+0x3b0`) and `DecodeError::from` (`+0x2cc`) continuations, `OptVecU8Own` /
`OptU32WordAt` init packers, and the unknown-tag `skip_field` (`+0x0d0`) branch of `P035` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add Reaches sepConj_assoc sepConj_emp
  sepConj_mono sepConj_mono_left sepExists_intro sepExists_sepConj_left
  pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open CryptoGames.LibsignalSession (ProtoSignalMessage)
open CryptoVerification.LibsignalProtoCodec (
  WireType skipField recursionLimit mergeField decodeLoop protoSignalCodec
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord RustVecU8Own
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire ProstPushBudgetOk prostRawVecGrowOneCap ProstGrowBudgetOk SliceRefOwn
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  skipField_some_suffix SmFieldsBounded sm_decodeLoop_fuel_irrel
  smStepPhys smStepSlots smSubStackNeed
  prostKindNonOwning_of_word prostDecodeErrorBox4_of_inner prostDecodeErrorBox4_of_err0
  prostDecodeErrorInner_peek_nz SmCalleeSavedArea SmProtoFieldsOwn Simd9To15Eq
  SmLoopRegs smLoopRegs_after_call
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  ptsToU64_pair_eq reaches_forget_any reaches_materialize_any
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  ProtoDeser4LoopIface deserSubSkipFieldSpec_frameX16 deserSubSkipFieldSpec_frameX30
)
open LibsignalBinary.Generated.Protocol (
  rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom
)

abbrev smTryFromAtom :=
  rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom

/-! ## 1. Loop Continuations (`+0x3b8`, `+0x0e0`) & Spatial Extraction Combinators -/

@[expose] def SmPostLoopRegs (rb0 r : MachineRegs)
    (spF sretPtr slicePtr : BitVec 64) (bsLen : Nat) (verByte : BitVec 8) : Prop :=
  r.sp = spF ∧ r.x29 = spF + 0x150#64 ∧ r.x19 = sretPtr ∧
  r.x20 = BitVec.ofNat 64 bsLen ∧ r.x21 = slicePtr ∧
  r.x26 = verByte.zeroExtend 64 ∧ Simd9To15Eq rb0 r

theorem SmLoopRegs.toPostLoop {rb0 r : MachineRegs}
    {spF sretPtr slicePtr : BitVec 64} {bsLen : Nat} {verByte : BitVec 8}
    (h : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte) :
    SmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

theorem smLoopRegs_preserved {rb0 r r' : MachineRegs}
    {spF sretPtr slicePtr : BitVec 64} {bsLen : Nat} {verByte : BitVec 8}
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (h1 : r'.sp = spF ∧ r'.x29 = spF + 0x150#64 ∧ r'.x19 = r.x19 ∧ r'.x20 = r.x20 ∧
          r'.x21 = r.x21 ∧ r'.x22 = spF + 0x98#64 ∧ r'.x23 = r.x23 ∧ r'.x26 = r.x26 ∧
          r'.simd.v8 = r.simd.v8 ∧ r'.simd.v9 = r.simd.v9 ∧ r'.simd.v10 = r.simd.v10 ∧
          r'.simd.v11 = r.simd.v11 ∧ r'.simd.v12 = r.simd.v12 ∧ r'.simd.v13 = r.simd.v13 ∧
          r'.simd.v14 = r.simd.v14 ∧ r'.simd.v15 = r.simd.v15) :
    SmLoopRegs rb0 r' spF sretPtr slicePtr bsLen verByte := by
  rcases h1 with ⟨e_sp, e29, e19, e20, e21, e22, e23, e26,
    q8, q9, q10, q11, q12, q13, q14, q15⟩
  refine ⟨e_sp, e29, e19.trans hs.2.2.1, e20.trans hs.2.2.2.1,
    e21.trans hs.2.2.2.2.1, e22, e23.trans hs.2.2.2.2.2.2.1,
    e26.trans hs.2.2.2.2.2.2.2.1, by rw [q8]; exact hs.2.2.2.2.2.2.2.2.1, ?_⟩
  rcases hs.2.2.2.2.2.2.2.2.2 with ⟨d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨by rw [q9]; exact d9, by rw [q10]; exact d10, by rw [q11]; exact d11,
    by rw [q12]; exact d12, by rw [q13]; exact d13, by rw [q14]; exact d14,
    by rw [q15]; exact d15⟩

theorem smLoopRegs_after_sym_call {rb0 r rPre rb_ret r' : MachineRegs}
    {spF sretPtr slicePtr : BitVec 64} {bsLen : Nat} {verByte : BitVec 8}
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hcs : CalleeSavedPreserved rPre rb_ret)
    (hpre : rPre.simd.v8 = r.simd.v8 ∧ rPre.simd.v9 = r.simd.v9 ∧
            rPre.simd.v10 = r.simd.v10 ∧ rPre.simd.v11 = r.simd.v11 ∧
            rPre.simd.v12 = r.simd.v12 ∧ rPre.simd.v13 = r.simd.v13 ∧
            rPre.simd.v14 = r.simd.v14 ∧ rPre.simd.v15 = r.simd.v15)
    (h1 : r'.sp = spF ∧ r'.x29 = spF + 0x150#64 ∧ r'.x19 = r.x19 ∧ r'.x20 = r.x20 ∧
          r'.x21 = r.x21 ∧ r'.x22 = r.x22 ∧ r'.x23 = r.x23 ∧ r'.x26 = r.x26 ∧
          r'.simd.v8 = rb_ret.simd.v8 ∧ r'.simd.v9 = rb_ret.simd.v9 ∧
          r'.simd.v10 = rb_ret.simd.v10 ∧ r'.simd.v11 = rb_ret.simd.v11 ∧
          r'.simd.v12 = rb_ret.simd.v12 ∧ r'.simd.v13 = rb_ret.simd.v13 ∧
          r'.simd.v14 = rb_ret.simd.v14 ∧ r'.simd.v15 = rb_ret.simd.v15) :
    SmLoopRegs rb0 r' spF sretPtr slicePtr bsLen verByte := by
  rcases hpre with ⟨p8, p9, p10, p11, p12, p13, p14, p15⟩
  rcases h1 with ⟨e_sp, e29, e19, e20, e21, e22, e23, e26,
    q8, q9, q10, q11, q12, q13, q14, q15⟩
  rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    c8, c9, c10, c11, c12, c13, c14, c15⟩
  refine ⟨e_sp, e29, e19.trans hs.2.2.1, e20.trans hs.2.2.2.1,
    e21.trans hs.2.2.2.2.1, e22.trans hs.2.2.2.2.2.1,
    e23.trans hs.2.2.2.2.2.2.1, e26.trans hs.2.2.2.2.2.2.2.1,
    by rw [q8, c8, p8]; exact hs.2.2.2.2.2.2.2.2.1, ?_⟩
  rcases hs.2.2.2.2.2.2.2.2.2 with ⟨d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨by rw [q9, c9, p9]; exact d9, by rw [q10, c10, p10]; exact d10,
    by rw [q11, c11, p11]; exact d11, by rw [q12, c12, p12]; exact d12,
    by rw [q13, c13, p13]; exact d13, by rw [q14, c14, p14]; exact d14,
    by rw [q15, c15, p15]; exact d15⟩

@[expose] def SmLoopJoinAt3b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (rb0 : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (bsLen : Nat) (verByte : BitVec 8) (protoBs : List (BitVec 8))
    (physOut slotsOut : Nat) (Frame : SepProp) (finalPost : BitVec 64 → SepProp) : Prop :=
  ∀ (r : MachineRegs) (pa sa : Nat),
    SmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte →
    physOut ≤ pa → slotsOut ≤ sa →
    match protoSignalCodec.decode protoBs with
    | some pOut =>
      r.x24 = 0#64 → SmFieldsBounded bsLen pOut →
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x3b8#64)
        (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗
          ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
          SmProtoFieldsOwn m.Block spF pOut ∗
          ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
          ptsTo protoPtr dqSlice protoBs ∗
          m.Heap pa sa ∗ Frame)
        finalPost
    | none =>
      r.x24 ≠ 0#64 → ∀ pErr : ProtoSignalMessage,
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x3b8#64)
        (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗
          ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
          SmProtoFieldsOwn m.Block spF pErr ∗
          ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
          ProstDecodeErrorBoxOwn m.Block 4 r.x24 ∗
          ptsTo protoPtr dqSlice protoBs ∗
          m.Heap pa sa ∗ Frame)
        finalPost

/-- Error-only `+0x3b8` join at `(physOut, slotsOut)` (requiring `0` post-loop allocation headroom). -/
@[expose] def SmErrJoinAt3b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (rb0 : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (bsLen : Nat) (verByte : BitVec 8) (protoBs : List (BitVec 8))
    (physOut slotsOut : Nat) (Frame : SepProp) (finalPost : BitVec 64 → SepProp) : Prop :=
  protoSignalCodec.decode protoBs = none →
  ∀ (r : MachineRegs) (pa sa : Nat),
    SmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte →
    physOut ≤ pa → slotsOut ≤ sa → r.x24 ≠ 0#64 → ∀ pErr : ProtoSignalMessage,
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        SmProtoFieldsOwn m.Block spF pErr ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ProstDecodeErrorBoxOwn m.Block 4 r.x24 ∗
        ptsTo protoPtr dqSlice protoBs ∗
        m.Heap pa sa ∗ Frame)
      finalPost

theorem SmLoopJoinAt3b8.toErrJoin {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {rb0 : MachineRegs} {spF sretPtr slicePtr protoPtr : BitVec 64} {dqSlice : Dfrac}
    {bsLen : Nat} {verByte : BitVec 8} {protoBs : List (BitVec 8)}
    {physOut slotsOut : Nat} {Frame : SepProp} {finalPost : BitVec 64 → SepProp}
    (hjoin : SmLoopJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs physOut slotsOut Frame finalPost) :
    SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs physOut slotsOut Frame finalPost := by
  intro hnone r pa sa hs hpa hsa
  have hj := hjoin r pa sa hs hpa hsa
  rw [hnone] at hj
  exact hj

theorem SmErrJoinAt3b8.toLoopJoin {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {rb0 : MachineRegs} {spF sretPtr slicePtr protoPtr : BitVec 64} {dqSlice : Dfrac}
    {bsLen : Nat} {verByte : BitVec 8} {protoBs : List (BitVec 8)}
    {physOut slotsOut : Nat} {Frame : SepProp} {finalPost : BitVec 64 → SepProp}
    (herr : SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs physOut slotsOut Frame finalPost)
    (hnone : protoSignalCodec.decode protoBs = none) :
    SmLoopJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs physOut slotsOut Frame finalPost := by
  intro r pa sa hs hpa hsa
  rw [hnone]
  exact herr hnone r pa sa hs hpa hsa

/-- Unified `SignalMessage` protobuf stack fields over `ProtoDeser4LoopIface`
(`0=ratchetKey`, `1=ciphertext`, `2=pqRatchet`, `3=addresses`). -/
@[expose] def SmProtoFieldsL {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    (spF : BitVec 64) (s : L.ops.State) (p : ProtoSignalMessage) : SepProp :=
  L.ops.OptVecSlot 0 s (spF + 0x98#64) p.ratchetKey ∗
  L.ops.OptVecSlot 1 s (spF + 0xb0#64) p.ciphertext ∗
  L.ops.OptVecSlot 2 s (spF + 0xc8#64) p.pqRatchet ∗
  L.ops.OptVecSlot 3 s (spF + 0xe0#64) p.addresses ∗
  OptU32WordAt (spF + 0xf8#64) .full p.counter ∗
  OptU32WordAt (spF + 0x100#64) .full p.previousCounter

theorem smProtoFieldsL_to_own {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    (spF : BitVec 64) (s : L.ops.State) (p : ProtoSignalMessage) :
    SmProtoFieldsL L spF s p ⊢ SmProtoFieldsOwn m.Block spF p := by
  unfold SmProtoFieldsL SmProtoFieldsOwn
  exact sepConj_mono (L.optVecSlot_to_own 0 s _ _)
    (sepConj_mono (L.optVecSlot_to_own 1 s _ _)
      (sepConj_mono (L.optVecSlot_to_own 2 s _ _)
        (sepConj_mono (L.optVecSlot_to_own 3 s _ _) Entails.rfl)))

@[expose] def SmLoopContAt0e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okPhysOut okSlotsOut errPhysOut errSlotsOut : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okPhysOut okSlotsOut errPhysOut errSlotsOut)
    (rb0 : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (curLen : Nat) (verByte : BitVec 8) (protoBs : List (BitVec 8))
    (Frame : SepProp) (finalPost : BitVec 64 → SepProp) : Prop :=
  ∀ (r : MachineRegs) (pNext : ProtoSignalMessage) (sNext : L.ops.State)
    (nextBs : List (BitVec 8)),
    nextBs.length < curLen →
    nextBs.length ≤ protoBs.length →
    nextBs = protoBs.drop (protoBs.length - nextBs.length) →
    SmFieldsBounded bsLen pNext →
    decodeLoop nextBs.length pNext nextBs = protoSignalCodec.decode protoBs →
    L.ops.Inv sNext nextBs.length →
    SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte →
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x0e0#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF sNext pNext ∗
        ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
        ptsTo protoPtr dqSlice protoBs ∗
        L.ops.LoopHeap sNext ∗ Frame)
      finalPost

theorem add_off_bd {spF : BitVec 64} {off sz : Nat}
    (h : spF.toNat + (off + sz) ≤ 2 ^ 64) (hsz : 1 ≤ sz := by decide) :
    (spF + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have h1 : off < 2 ^ 64 := by omega
  have h2 : spF.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  omega

theorem spF_off_bounds {spF : BitVec 64} (hspF : spF.toNat + 432 ≤ 2 ^ 64) :
    (spF + 0x150#64) - 0x48#64 = spF + 0x108#64 ∧
    (spF + 0x150#64) - 0x40#64 = spF + 0x110#64 ∧
    (spF + 0x150#64) - 0x38#64 = spF + 0x118#64 ∧
    (spF + 0x150#64) - 0x8#64 = spF + 0x148#64 ∧
    (spF + 0x108#64).toNat + 56 ≤ 2 ^ 64 ∧
    (spF + 0x108#64).toNat + 48 ≤ 2 ^ 64 ∧
    (spF + 0x108#64).toNat + 24 ≤ 2 ^ 64 ∧
    (spF + 0x148#64).toNat + 8 ≤ 2 ^ 64 ∧
    (spF + 0x88#64).toNat + 16 ≤ 2 ^ 64 ∧
    (spF + 0x98#64).toNat + 24 ≤ 2 ^ 64 ∧
    (spF + 0xb0#64).toNat + 24 ≤ 2 ^ 64 ∧
    (spF + 0xc8#64).toNat + 24 ≤ 2 ^ 64 ∧
    (spF + 0xe0#64).toNat + 24 ≤ 2 ^ 64 ∧
    (spF + 0xf8#64).toNat + 8 ≤ 2 ^ 64 ∧
    (spF + 0x100#64).toNat + 8 ≤ 2 ^ 64 :=
  ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega,
    add_off_bd (off := 0x108) (by omega), add_off_bd (off := 0x108) (by omega),
    add_off_bd (off := 0x108) (by omega), add_off_bd (off := 0x148) (by omega),
    add_off_bd (off := 0x88) (by omega), add_off_bd (off := 0x98) (by omega),
    add_off_bd (off := 0xb0) (by omega), add_off_bd (off := 0xc8) (by omega),
    add_off_bd (off := 0xe0) (by omega), add_off_bd (off := 0xf8) (by omega),
    add_off_bd (off := 0x100) (by omega)⟩

theorem reaches_with_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rCur : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ rNow : MachineRegs, rNow = rCur → Reaches onExit pc (ctx ∗ regsOwn rNow ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rCur ∗ Rest) post :=
  hk rCur rfl

theorem reaches_sep_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (Q : Prop) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ⌜Q⌝ ∗ F)
    (hk : Q → Reaches onExit pc F post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hextract (Reaches.pure_left hk)

theorem reaches_sep_exists {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (body : α → SepProp) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ Carbon.sepExists body ∗ F)
    (hk : ∀ x, Reaches onExit pc (body x ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left hk

theorem reaches_forget_sliceRef {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (slicePtr dPtr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ SliceRefOwn slicePtr dPtr len ∗ F)
    (hk : Reaches onExit pc (ptsToUninit slicePtr 16 ∗ F) post) :
    Reaches onExit pc P post := by
  have heq : SliceRefOwn slicePtr dPtr len =
      ptsTo slicePtr .full (leBytes64 dPtr ++ leBytes64 (BitVec.ofNat 64 len)) :=
    (ptsToU64_pair_eq slicePtr dPtr (BitVec.ofNat 64 len)).symm
  exact reaches_forget_any slicePtr (leBytes64 dPtr ++ leBytes64 (BitVec.ofNat 64 len)) 16
    (by simp [leBytes64]) (Entails.trans hextract (sepConj_mono_left F (Entails.of_eq heq))) hk

theorem reaches_forget_cursor {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (bufPtrPtr slicePtr dPtr : BitVec 64) (cur : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ProstBufCursorOwn bufPtrPtr slicePtr dPtr cur ∗ F)
    (hk : Reaches onExit pc (ptsToUninit bufPtrPtr 8 ∗ ptsToUninit slicePtr 16 ∗ F) post) :
    Reaches onExit pc P post := by
  have h1 : ProstBufCursorOwn bufPtrPtr slicePtr dPtr cur ⊢
      ptsTo bufPtrPtr .full (leBytes64 slicePtr) ∗
      ptsTo slicePtr .full (leBytes64 dPtr ++ leBytes64 (BitVec.ofNat 64 cur.length)) := by
    rw [ptsToU64_pair_eq]; unfold ProstBufCursorOwn; dsimp [ptsToU64]; sep_cancel
  refine reaches_forget_any bufPtrPtr (leBytes64 slicePtr) 8 (by simp [leBytes64])
    (Entails.trans hextract
      (Entails.trans (sepConj_mono_left F h1) (Entails.of_eq (sepConj_assoc _ _ _)))) ?_
  exact reaches_forget_any slicePtr (leBytes64 dPtr ++ leBytes64 (BitVec.ofNat 64 cur.length)) 16
    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_frame) hk)

theorem reaches_err0_nz {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {P F : SepProp} (boxPtr : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ProstDecodeErr0Own block boxPtr ∗ F)
    (hk : boxPtr ≠ 0#64 → Reaches onExit pc (ProstDecodeErr0Own block boxPtr ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hextract (sepConj_mono_left F (prostDecodeErr0Own_peek_nz block boxPtr))) ?_
  rw [sepConj_assoc]; exact Reaches.pure_left hk

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  deserSubSkipFieldSpec_frameX16 deserSubSkipFieldSpec_frameX30

theorem sm_subStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    32 + m.mallocStackNeed ≤ smSubStackNeed m ∧
    80 + 32 + m.mallocStackNeed ≤ smSubStackNeed m ∧
    96 + m.mallocStackNeed ≤ smSubStackNeed m ∧
    176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ smSubStackNeed m ∧
    192 + m.mallocStackNeed ≤ smSubStackNeed m ∧
    224 + CodecsProstSpecs.prostBytesMergeSubStack m ≤ smSubStackNeed m ∧
    96 * (recursionLimit + 1) + 192 + m.mallocStackNeed ≤ smSubStackNeed m := by
  unfold smSubStackNeed CodecsProstSpecs.prostBytesMergeSubStack recursionLimit
  have hm0 : Nat.max m.mallocStackNeed m.reallocStackNeed ≤
      m.mallocStackNeed + m.reallocStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm1 : Nat.max (32 + m.mallocStackNeed) (64 + m.reallocStackNeed) ≤
      64 + m.mallocStackNeed + m.reallocStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm2 : Nat.max m.reallocStackNeed m.freeStackNeed ≤
      m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm3 : Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed) ≤
      m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm4 : Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤
      64 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed :=
    Nat.max_le.mpr ⟨by omega, hm3.trans (by omega)⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem sm_step_budget_bounds (bsLen : Nat) :
    mallocPhysCost 72 + mallocPhysCost 128 ≤ smStepPhys bsLen ∧
    mallocSlotsCost 72 + mallocSlotsCost 128 ≤ smStepSlots := by
  unfold smStepPhys smStepSlots; exact ⟨by omega, by omega⟩

attribute [local irreducible] smSubStackNeed smStepPhys smStepSlots

/-! ## 2. Shared Error Continuations (`+0x3b0`, `+0x2cc`) -/

theorem sm_push_err_at_3b0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr protoPtr boxPtr msgPtr fieldPtr fieldLen : BitVec 64)
    (dqSlice : Dfrac) (bsLen pa sa physOut slotsOut : Nat) (verByte : BitVec 8)
    (protoBs : List (BitVec 8)) (pCur : ProtoSignalMessage)
    (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hdec_none : protoSignalCodec.decode protoBs = none)
    (hpa128 : mallocPhysCost 128 ≤ pa) (hsa128 : mallocSlotsCost 128 ≤ sa)
    (hpa_out : physOut ≤ pa - mallocPhysCost 128) (hsa_out : slotsOut ≤ sa - mallocSlotsCost 128)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hr_args : r.x0 = spF + 0x108#64 ∧ r.x1 = msgPtr ∧ r.x2 = 13#64 ∧
      r.x3 = fieldPtr ∧ r.x4 = fieldLen)
    (hjoin : SmLoopJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs physOut slotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x3b0#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        SmProtoFieldsOwn m.Block spF pCur ∗
        ptsToU64 (spF + 0x108#64) .full boxPtr ∗
        ptsToUninit (spF + 0x110#64) 48 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ProstDecodeErr0Own m.Block boxPtr ∗
        ptsTo protoPtr dqSlice protoBs ∗
        m.Heap pa sa ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv3b0 := hpl.no_veneers smTryFromAtom.id 0x3b0
  have hsn := (sm_subStack_bounds m).2.2.2.1
  have hsp_r := hs.1; have hx29_r := hs.2.1
  obtain ⟨hx0, hx1, hx2, hx3, hx4⟩ := hr_args
  have hoff := spF_off_bounds hspF
  unfold ProstDecodeErr0Own
  refine reaches_sep_exists (fun kb => ⌜ProstKindNonOwning kb⌝ ∗
    ProstDecodeErrorInnerOwn m.Block boxPtr kb 0 [])
    (by sep_frame; exact Entails.rfl) fun kindBytes => ?_
  refine reaches_sep_pure (ProstKindNonOwning kindBytes)
    (by sep_frame; exact Entails.rfl) fun hkind => ?_
  let entry : ProstStackEntry :=
    { msgPtr := msgPtr, msgLen := 13#64, fieldPtr := fieldPtr, fieldLen := fieldLen }
  have hbud : ProstPushBudgetOk 0 ([] : List ProstStackEntry).length pa sa := by
    unfold ProstPushBudgetOk prostRawVecGrowOneCap ProstGrowBudgetOk MAX_MALLOC_REQ
    simp only [List.length_nil, Nat.lt_irrefl, ite_false]
    exact ⟨by decide, hpa128, hsa128⟩
  have hpure_push : r.x0 = spF + 0x108#64 ∧ r.x1 = entry.msgPtr ∧ r.x2 = entry.msgLen ∧
      r.x3 = entry.fieldPtr ∧ r.x4 = entry.fieldLen ∧
      ProstPushBudgetOk 0 ([] : List ProstStackEntry).length pa sa :=
    ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩
  have hr_sp : r = { r with x29 := spF + 0x150#64, sp := spF } := by
    cases r; dsimp at hx29_r hsp_r; subst hx29_r hsp_r; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn { r with x29 := spF + 0x150#64, sp := spF } ∗
      StackBelow spF (smSubStackNeed m) ∗ ptsToU64 (spF + 0x108#64) .full boxPtr ∗
      ProstDecodeErrorInnerOwn m.Block boxPtr kindBytes 0 [] ∗ m.Heap pa sa ∗
      SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
      SmProtoFieldsOwn m.Block spF pCur ∗ ptsToUninit (spF + 0x110#64) 48 ∗
      ptsToUninit (spF + 0x148#64) 8 ∗ ptsTo protoPtr dqSlice protoBs ∗ Frame by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_sp)]; sep_frame) ?_
  sym_call (hwire.prost_err_push_ok (spF + 0x108#64) .full boxPtr kindBytes 0 [] entry pa sa)
  have hcs : CalleeSavedPreserved _ _ := ‹_›
  sym_steps
  have hp_nz := prostDecodeErrorInner_peek_nz m.Block boxPtr kindBytes 4 [entry]
  have hp_box := prostDecodeErrorBox4_of_inner (block := m.Block) (boxPtr := boxPtr)
    (cap := 4) (es := [entry]) hkind (by decide)
  have hcap_eq : DefsSpecsWire.prostPushCapAfter 0 0 = 4 := by decide
  have hpa_eq : DefsSpecsWire.prostPushPhysAfter 0 0 pa = pa - mallocPhysCost 128 := by
    unfold DefsSpecsWire.prostPushPhysAfter DefsSpecsWire.prostGrowPhysAfter
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact congrArg (fun n => pa - mallocPhysCost n) (by decide)
  have hsa_eq : DefsSpecsWire.prostPushSlotsAfter 0 0 sa = sa - mallocSlotsCost 128 := by
    unfold DefsSpecsWire.prostPushSlotsAfter DefsSpecsWire.prostGrowSlotsAfter
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact congrArg (fun n => sa - mallocSlotsCost n) (by decide)
  rw [hcap_eq, hpa_eq, hsa_eq]
  refine reaches_sep_pure (boxPtr ≠ 0#64)
    (by sep_rw [hp_nz]; sep_frame; exact Entails.rfl) fun hbox_nz => ?_
  refine reaches_forget_any (spF + 0x108#64) (leBytes64 boxPtr) 8 (by simp [leBytes64])
    (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have hu56 : (ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x110#64) 48) =
      ptsToUninit (spF + 0x108#64) 56 := by
    have h := ptsToUninit_add (addr := spF + 0x108#64) (m := 8) (n := 48) (by decide)
    rw [show (spF + 0x108#64) + 8#64 = spF + 0x110#64 by bv_omega] at h; exact h.symm
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn _ ∗ (StackBelow spF (smSubStackNeed m) ∗
      SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
      SmProtoFieldsOwn m.Block spF pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
      ptsToUninit (spF + 0x148#64) 8 ∗ ProstDecodeErrorBoxOwn m.Block 4 boxPtr ∗
      ptsTo protoPtr dqSlice protoBs ∗
      m.Heap (pa - mallocPhysCost 128) (sa - mallocSlotsCost 128) ∗ Frame) by
      sep_rw [hp_box]; rw [← hu56]; sep_frame) ?_
  refine reaches_with_regs fun rNow hrNow => ?_
  have hx24_now : rNow.x24 = boxPtr := by rw [hrNow]
  have hs_post : SmLoopRegs rb0 rNow spF sretPtr slicePtr bsLen verByte :=
    smLoopRegs_after_sym_call hs hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by rw [hrNow]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have hj := hjoin rNow (pa - mallocPhysCost 128) (sa - mallocSlotsCost 128)
    (SmLoopRegs.toPostLoop hs_post) hpa_out hsa_out
  rw [hdec_none, hx24_now] at hj
  exact Reaches.mono_pre (by sep_frame) (hj (hx24_now ▸ hbox_nz) pCur)

theorem sm_from_err_at_2cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr protoPtr kindWord : BitVec 64) (kTag : Nat)
    (dqSlice : Dfrac) (bsLen pa sa physOut slotsOut : Nat) (verByte : BitVec 8)
    (protoBs : List (BitVec 8)) (pCur : ProtoSignalMessage)
    (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hkTag : kTag < 11) (hkindW : kindWord = speTagBaseWord + BitVec.ofNat 64 kTag)
    (hdec_none : protoSignalCodec.decode protoBs = none)
    (hpa72 : mallocPhysCost 72 ≤ pa) (hsa72 : mallocSlotsCost 72 ≤ sa)
    (hpa_out : physOut ≤ pa - mallocPhysCost 72) (hsa_out : slotsOut ≤ sa - mallocSlotsCost 72)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx8 : r.x8 = kindWord)
    (hjoin : SmLoopJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs physOut slotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x2cc#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        SmProtoFieldsOwn m.Block spF pCur ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ptsTo protoPtr dqSlice protoBs ∗
        m.Heap pa sa ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv2d4 := hpl.no_veneers smTryFromAtom.id 0x2d4
  have hsn := (sm_subStack_bounds m).1
  have hoff := spF_off_bounds hspF
  have h108_48 : (spF + 0x108#64).toNat + 48 ≤ 2 ^ 64 := hoff.2.2.2.2.2.1
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hu56 : ptsToUninit (spF + 0x108#64) 56 =
      (ptsToUninit (spF + 0x108#64) 48 ∗ ptsToUninit (spF + 0x138#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 0x108#64) (m := 48) (n := 8) (by decide),
      show (spF + 0x108#64) + 48#64 = spF + 0x138#64 by bv_omega]
  rw [hu56]
  have hr_eq : r = { r with x8 := kindWord, x29 := spF + 0x150#64, sp := spF } := by
    cases r; dsimp at hx8 hx29_r hsp_r; subst hx8 hx29_r hsp_r; rfl
  sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]
  refine reaches_materialize_any (spF + 0x108#64) 48 (by sep_frame; exact Entails.rfl)
    fun bs48 hbs48 => ?_
  have htl8 : (bs48.take 8).length = 8 := by rw [List.length_take, Nat.min_eq_left (by omega)]
  have hpad40 : (bs48.drop 8).length = 40 := by rw [List.length_drop]; omega
  have hbs48_split : ptsTo (spF + 0x108#64) .full bs48 =
      (ptsTo (spF + 0x108#64) .full (bs48.take 8) ∗
       ptsTo (spF + 0x110#64) .full (bs48.drop 8)) := by
    have hcat := (List.take_append_drop 8 bs48).symm
    conv => lhs; rw [hcat]
    rw [ptsTo_append (by rw [htl8]; omega), htl8,
      show (spF + 0x108#64) + 8#64 = spF + 0x110#64 by bv_omega]
  rw [hbs48_split]
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn { r with x8 := kindWord, x29 := spF + 0x150#64, sp := spF } ∗
      StackBelow spF (smSubStackNeed m) ∗
      ptsTo (spF + 0x108#64) .full (bs48.take 8) ∗ ptsTo (spF + 0x110#64) .full (bs48.drop 8) ∗
      ptsToUninit (spF + 0x138#64) 8 ∗ SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
      ptsToUninit (spF + 0x88#64) 16 ∗ SmProtoFieldsOwn m.Block spF pCur ∗
      ptsToUninit (spF + 0x148#64) 8 ∗ ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa ∗ Frame by
      sep_frame) ?_
  sym_steps
  rw [hoff.1]
  have hmerge48 : (ptsTo (spF + 0x108#64) .full (leBytes64 kindWord) ∗
      ptsTo (spF + 0x110#64) .full (bs48.drop 8)) =
      ptsTo (spF + 0x108#64) .full (leBytes64 kindWord ++ bs48.drop 8) := by
    have hl8 : (leBytes64 kindWord).length = 8 := by simp [leBytes64]
    have h := (ptsTo_append (addr := spF + 0x108#64) (dq := .full)
      (bs1 := leBytes64 kindWord) (bs2 := bs48.drop 8) (by rw [hl8, hpad40]; decide)).symm
    rw [hl8, show (spF + 0x108#64) + 8#64 = spF + 0x110#64 by bv_omega] at h; exact h
  sep_rw [Entails.of_eq hmerge48]
  have hkind := prostKindNonOwning_of_word (bs48.drop 8) hpad40 hkTag hkindW
  sym_call (hwire.prost_err_from_ok (spF + 0x108#64) .full (leBytes64 kindWord ++ bs48.drop 8) pa sa)
  have hcs : CalleeSavedPreserved _ _ := ‹_›
  refine reaches_with_regs fun rCall hrCall => ?_
  refine reaches_forget_any (spF + 0x108#64) (leBytes64 kindWord ++ bs48.drop 8) 48 hkind.1
    (by rw [hrCall]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow spF (smSubStackNeed m) ∗
      ptsToUninit (spF + 0x108#64) 56 ∗
      ProstDecodeErrorInnerOwn m.Block rCall.x0 (leBytes64 kindWord ++ bs48.drop 8) 0 [] ∗
      SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
      SmProtoFieldsOwn m.Block spF pCur ∗ ptsToUninit (spF + 0x148#64) 8 ∗
      ptsTo protoPtr dqSlice protoBs ∗
      m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗ Frame by
      rw [hrCall, hu56]; sep_frame) ?_
  sym_steps
  refine reaches_with_regs fun rEnd hrEnd => ?_
  have hx24_end : rEnd.x24 = rCall.x0 := by rw [hrEnd]
  have hp_nz := prostDecodeErrorInner_peek_nz m.Block rCall.x0
    (leBytes64 kindWord ++ bs48.drop 8) 0 []
  have hp_box := prostDecodeErrorBox4_of_inner (block := m.Block)
    (boxPtr := rCall.x0) (cap := 0) (es := []) hkind (by decide)
  refine reaches_sep_pure (rCall.x0 ≠ 0#64)
    (by sep_rw [hp_nz]; sep_frame; exact Entails.rfl) fun hbox_nz => ?_
  have hs_post : SmLoopRegs rb0 rEnd spF sretPtr slicePtr bsLen verByte :=
    smLoopRegs_after_sym_call hs hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by rw [hrEnd, hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have hj := hjoin rEnd (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)
    (SmLoopRegs.toPostLoop hs_post) hpa_out hsa_out
  rw [hdec_none, hx24_end] at hj
  exact Reaches.mono_pre (by sep_rw [hp_box]; sep_frame) (hj (hx24_end ▸ hbox_nz) pCur)

/-! ## 3. `OptVecU8Own` / `OptU32WordAt` Helpers & `skip_field` (`+0x0d0`) -/

theorem rustVecU8_of_zero_init (block : BitVec 64 → Nat → SepProp) {slot : BitVec 64}
    (hbnd : slot.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo slot .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (slot + 16#64) .full (leBytes64 0#64)) ⊢
    RustVecU8Own block slot .full [] := by
  rw [ptsToU64_pair_eq]; unfold RustVecU8Own
  let body : Nat → BitVec 64 → SepProp := fun cap bufPtr =>
    ⌜slot.toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 slot .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (slot + 8#64) .full bufPtr ∗
    ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full [] ∗
       (if (.full : Dfrac) = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (cap - ([] : List (BitVec 8)).length) ∗
          block bufPtr cap
        else emp))
  refine Entails.trans ?_
    (Entails.trans (sepExists_intro (body 0) 1#64)
      (sepExists_intro (fun c => Carbon.sepExists (body c)) 0))
  dsimp only [body, List.length_nil]; simp only [↓reduceIte, sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbnd, by decide, by decide, by decide, by decide⟩
    (by dsimp [ptsToU64]; sep_frame)

theorem cmn_one_false_of_lt_pow63 {cap : Nat} (hc : cap < 2 ^ 63)
    (h : BitVec.ofNat 64 cap + 1#64 == 0#64) : False := by
  rw [beq_iff_eq] at h
  have hv : BitVec.ofNat 64 cap = 0xffffffffffffffff#64 := by bv_omega
  have ht := congrArg BitVec.toNat hv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
  change cap = 18446744073709551615 at ht; omega

theorem optU32_of_d8_one {slot : BitVec 64} :
    ptsTo slot .full (leBytes64 1#64) =
      (ptsToU32 slot .full 1#32 ∗ ptsToU32 (slot + 4#64) .full 0#32) := by
  have heq : leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 := by decide
  rw [heq, ptsTo_append (by simp [leBytes32]), show (leBytes32 1#32).length = 4 by simp [leBytes32]]
  rfl

theorem pack_optU32_some {slot : BitVec 64} (v : BitVec 32) (hbnd : slot.toNat + 8 ≤ 2 ^ 64) :
    (ptsToU32 slot .full 1#32 ∗ ptsToU32 (slot + 4#64) .full v) ⊢
      OptU32WordAt slot .full (some v) := by
  unfold OptU32WordAt; exact pure_sepConj_intro_left hbnd Entails.rfl

theorem sm_skip_field_at_0d0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okPhysOut okSlotsOut errPhysOut errSlotsOut : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okPhysOut okSlotsOut errPhysOut errSlotsOut)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (curLen tag : Nat) (wt : WireType) (verByte : BitVec 8)
    (protoBs rest : List (BitVec 8)) (pCur : ProtoSignalMessage) (s : L.ops.State)
    (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (htag29 : tag < 2 ^ 29) (htag_hi : 7 ≤ tag)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ protoBs.length)
    (hrest_drop : rest = protoBs.drop (protoBs.length - rest.length))
    (hpbs32 : protoBs.length < 2 ^ 32) (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bsLen pCur)
    (hmf_eq : (match mergeField pCur tag wt rest with
               | none => none
               | some (p', nb) => decodeLoop (curLen - 1) p' nb) = protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv s curLen)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx0 : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx1 : r.x1.truncate 32 = BitVec.ofNat 32 tag)
    (hcont : SmLoopContAt0e0 L rb0 spF sretPtr slicePtr protoPtr dqSlice curLen verByte
      protoBs Frame finalPost)
    (herr : SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs errPhysOut errSlotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x0d0#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv0d8 := hpl.no_veneers smTryFromAtom.id 0x0d8
  have hsn : smSubStackNeed m ≤ smSubStackNeed m := Nat.le_refl _
  have hoff := spF_off_bounds hspF
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have htag_eq : mergeField pCur tag wt rest =
      (skipField (2 * rest.length + 2) recursionLimit tag wt rest).map (fun nb => (pCur, nb)) := by
    obtain ⟨k, rfl⟩ : ∃ k, tag = k + 7 := ⟨tag - 7, by omega⟩; rfl
  rw [htag_eq] at hmf_eq
  have hr_eq : r = { r with x29 := spF + 0x150#64, sp := spF } := by
    cases r; dsimp at hx29_r hsp_r; subst hx29_r hsp_r; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn { r with x29 := spF + 0x150#64, sp := spF } ∗
      StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
      SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
      ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
        (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
      ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps
  rw [hoff.2.2.2.1]
  have hpure_skip : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      r.x1.truncate 32 = BitVec.ofNat 32 tag ∧
      spF + 0x148#64 = spF + 0x148#64 ∧
      (0x64#64 : BitVec 64).truncate 32 = BitVec.ofNat 32 recursionLimit ∧
      tag < 2 ^ 29 ∧ rest.length < curLen ∧ rest.length ≤ protoBs.length ∧
      rest = protoBs.drop (protoBs.length - rest.length) ∧
      protoBs.length < 2 ^ 32 ∧ protoPtr.toNat + protoBs.length ≤ 2 ^ 64 ∧
      L.ops.Inv s curLen :=
    ⟨hx0, hx1, rfl, rfl, htag29, hrest_lt, hrest_le, hrest_drop, hpbs32, hslice_bd, hs_inv⟩
  sym_call (L.skip_field_ok wt tag (spF + 0x148#64) (spF + 0x88#64)
    protoPtr dqSlice protoBs rest curLen s)
  have hcs : CalleeSavedPreserved _ _ := ‹_›
  refine reaches_with_regs fun rCall hrCall => ?_
  cases hsk : skipField (2 * rest.length + 2) recursionLimit tag wt rest with
  | some nextBs =>
    dsimp only
    rw [hsk] at hmf_eq; dsimp only [Option.map] at hmf_eq
    refine reaches_sep_pure
      (rCall.x0 = 0#64 ∧ nextBs.length ≤ protoBs.length ∧
       nextBs = protoBs.drop (protoBs.length - nextBs.length))
      (by rw [hrCall]; dsimp only; sep_frame; exact Entails.rfl)
      fun ⟨hr0, hnb_le, hnb_drop⟩ => ?_
    have hnb_lt : nextBs.length < curLen :=
      Nat.lt_of_le_of_lt (skipField_some_suffix _ _ _ _ _ _ hsk).1 hrest_lt
    have hdec_inv : decodeLoop nextBs.length pCur nextBs = protoSignalCodec.decode protoBs :=
      (sm_decodeLoop_fuel_irrel nextBs.length (curLen - 1) pCur nextBs
        (Nat.le_refl _) (by omega)).trans hmf_eq
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame by
        rw [hrCall]; sep_frame) ?_
    sym_branch hbr
    · exfalso; simp [hr0] at hbr
    · have hs_post : SmLoopRegs rb0 rCall spF sretPtr slicePtr bsLen verByte :=
        smLoopRegs_after_sym_call hs hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre (by sep_frame)
        (hcont rCall pCur s nextBs hnb_lt hnb_le hnb_drop hp_bnd hdec_inv
          (L.inv_shrink hs_inv (by omega)) hs_post)
  | none =>
    dsimp only
    rw [hsk] at hmf_eq; dsimp only [Option.map] at hmf_eq
    refine reaches_sep_exists (fun pa : Nat => ∃ₛ sa : Nat,
      ⌜rCall.x0 ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa⌝ ∗
      ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗ ptsToUninit (spF + 0x88#64) 16 ∗
      ptsTo protoPtr dqSlice protoBs ∗ ProstDecodeErr0Own m.Block rCall.x0 ∗ m.Heap pa sa)
      (by rw [hrCall]; dsimp only; sep_frame; exact Entails.rfl) fun pa => ?_
    refine reaches_sep_exists (fun sa : Nat =>
      ⌜rCall.x0 ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa⌝ ∗
      ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗ ptsToUninit (spF + 0x88#64) 16 ∗
      ptsTo protoPtr dqSlice protoBs ∗ ProstDecodeErr0Own m.Block rCall.x0 ∗ m.Heap pa sa)
      (by sep_frame; exact Entails.rfl) fun sa => ?_
    refine reaches_sep_pure (rCall.x0 ≠ 0#64 ∧ errPhysOut ≤ pa ∧ errSlotsOut ≤ sa)
      (by sep_frame; exact Entails.rfl) fun ⟨hr0_nz, hpa_e, hsa_e⟩ => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow spF (smSubStackNeed m) ∗
        ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        ProstDecodeErr0Own m.Block rCall.x0 ∗ SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 136 ∗ SmProtoFieldsOwn m.Block spF pCur ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ ptsTo protoPtr dqSlice protoBs ∗
        m.Heap pa sa ∗ Frame by
        rw [hrCall]; sep_rw [smProtoFieldsL_to_own L spF s pCur]; sep_frame) ?_
    sym_branch hbr
    · sym_steps
      refine reaches_with_regs fun rEnd hrEnd => ?_
      have hx24_end : rEnd.x24 = rCall.x0 := by rw [hrEnd]
      refine reaches_forget_any (spF + 0x148#64) (leBytes64 (spF + 0x88#64)) 8
        (by simp [leBytes64]) (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      have hp_box := prostDecodeErrorBox4_of_err0 m.Block rCall.x0
      have hs_post : SmLoopRegs rb0 rEnd spF sretPtr slicePtr bsLen verByte :=
        smLoopRegs_after_sym_call hs hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by rw [hrEnd, hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      have hj := herr hmf_eq.symm rEnd pa sa (SmLoopRegs.toPostLoop hs_post) hpa_e hsa_e
      rw [hx24_end] at hj
      exact Reaches.mono_pre (by sep_rw [hp_box]; sep_frame) (hj (hx24_end ▸ hr0_nz) pCur)
    · exfalso; simp [hr0_nz] at hbr

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d
