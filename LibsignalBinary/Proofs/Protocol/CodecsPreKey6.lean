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
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey3 -- proof-setup: allow-public-import

/-!
# Unified `P043` `PreKeyRecord::deserialize` Backend, Field-Merge Arms, & Key Dispatch (`Protocol.CodecsPreKey6`)

Defines `PkrLoopBackend` and `PkrLoopEnv` over heap/field ownership and proves the unified
`+0x064` post-merge continuation, four field-merge arms (`+0x050`, `+0x120`, `+0x108`, `+0x138`),
`+0x0d4` tag/wire-type dispatcher, `+0x0a0` `decode_varint_slice` path, and `+0x150`
`decode_varint_slow` path shared by `MallocngIface` (`Protocol.CodecsPreKey`) and pooled
`Deser2State` (`Protocol.PoolAlloc4g`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPreKey6

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit Reaches
  sepExists sepExists_elim sepConj_mono_left sepConj_mono_right
  ptsToUninit_add pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (SignalProtocolError)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey skipField mergeBytes)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open CryptoVerification.RecordCodecs (
  PreKeyRecord PreKeyRecordStructure decodeFieldsLoop skipUnknown
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolCodecsCtx decodeVarintSlowSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire SliceRefOwn invalidVarintKindWord
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  decodeVarintSliceAtom prostInt32MergeAtom prostBytesMergeVecAtom prostSkipFieldAtom
  ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz mergeVarintField
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP PreKeyRecordResultOwn)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (
  prostDecodeSubStack prostKindNonOwning_of_word prostDecodeErrInner_to_box4
  prostDecodeErr0Own_to_box4 bv64_ofNat_sub cursor_advance_bound cursor_chain_ptr
  ptsTo_split_at_drop decodeVarintAux_suffix varintSlow_some_iff
  decodeVarint_none_of_varintSlow_none drop_chain suffix_of_drop_k
  skipField_some_suffix mergeBytes_some_suffix mergeUint32_some_suffix
  mergeVarintField_eq_mergeUint32 wireType_ofNat_of_lt6 wireType_ofNat_of_ge6
  key_and7_toNat lsr_w_3_toNat pkr_mergeField_some_suffix
  decodeLoop_step_key_none decodeLoop_step_key_some
  lsr32_bne_zero_iff bv32_eq_ofNat_iff trunc32_ze64 ubfm64_lsr32_eq ubfm32_lsr3_eq
  decodeKey_of_ge32 decodeKey_of_wt_none decodeKey_of_tag0 decodeKey_of_valid
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey3 (
  preKeyRecordDeserializeAtom PkrBaseEnv
  PkrSavedRegs PkrSavedArea PkrFieldsStackOwn PkrDeserPost
  pkrSavedRegsX19_step pkrSavedRegs_step pkrSavedRegs_after_call
  pkr_off_eq pkr_sp0_off_bd pkr_regs_full pkr_uninit_split reaches_perm_from_2nd
  pkr_reaches_forget ofNat64_eq_zero_iff
  pkr_err_at_1e0 pkr_push_at_274 pkr_push_at_298 pkr_push_at_2bc
  pkr_from_at_1ac pkr_from_at_1bc pkr_from_at_1c8 pkr_ok_at_24c
)

attribute [local irreducible]
  prostDecodeSubStack decodeFieldsLoop RustVecU8Own PreKeyRecordResultOwn
  ProstDecodeErr0Own ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn

private def callRetRegs {r1 r2 : MachineRegs} (_ : CalleeSavedPreserved r1 r2) : MachineRegs := r2

theorem wt_w0_trunc8 (wt : WireType) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 wt.toNat))).truncate 8 =
      BitVec.ofNat 8 wt.toNat := by cases wt <;> decide

theorem tag_w1_trunc32 (tag32 : BitVec 32) : (BitVec.zeroExtend 64 tag32).truncate 32 = tag32 := by bv_omega

theorem pkr_uninit48_split (sp0 : BitVec 64) (hbd : sp0.toNat + 208 ≤ 2 ^ 64) :
    ptsToUninit sp0 48 = (ptsToUninit sp0 32 ∗ ptsToUninit (sp0 + 32#64) 8 ∗ ptsToUninit (sp0 + 40#64) 8) := by
  rw [show ptsToUninit sp0 48 = ptsToUninit (sp0 + 0#64) (48 - 0) by rw [BitVec.add_zero],
    pkr_uninit_split sp0 0 32 48 (by omega) (by omega), pkr_uninit_split sp0 32 8 48 (by omega) (by omega), BitVec.add_zero]

theorem pkr_cur_pack (sp0 curPtr : BitVec 64) (curBs : List (BitVec 8))
    (hc104 : (sp0 + 104#64).toNat + 8 ≤ 2 ^ 64) (hc32 : (sp0 + 32#64).toNat + 16 ≤ 2 ^ 64)
    (hcData : curPtr.toNat + curBs.length ≤ 2 ^ 64) :
    (ptsTo (sp0 + 104#64) .full (leBytes64 (sp0 + 32#64)) ∗
     ptsTo (sp0 + 32#64) .full (leBytes64 curPtr) ∗
     ptsTo (sp0 + 40#64) .full (leBytes64 (BitVec.ofNat 64 curBs.length))) ⊢
      ProstBufCursorOwn (sp0 + 104#64) (sp0 + 32#64) curPtr curBs := by
  unfold ProstBufCursorOwn
  rw [show (sp0 + 32#64) + 8#64 = sp0 + 40#64 by rw [BitVec.add_assoc]; rfl]
  exact pure_sepConj_intro_left ⟨hc104, hc32, hcData⟩ Entails.rfl

/-! ## 1. Unified Loop Backend & Primitive Specs -/

@[expose] def pkrResOfLoop (o : Option PreKeyRecordStructure) : Except SignalProtocolError PreKeyRecord :=
  match o with | none => .error .invalidProtobufEncoding | some s => .ok ⟨s⟩

section PrimitiveSpecs

variable {State : Type} (heapM : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)

@[expose] def pkrBytesMergeSpec
    (FieldOwn OtherOwn : BitVec 64 → State → List (BitVec 8) → SepProp)
    (Heap : State → SepProp) (Inv : State → Nat → Prop) (subStack physMin slotsMin : Nat)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr restPtr : BitVec 64) (dqSlice : Dfrac)
    (oldBs rest : List (BitVec 8)) (s : State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr⌝ ∗
    FieldOwn vecPtr s oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗
    ptsTo restPtr dqSlice rest ∗ Heap s
  post := fun _ rb' =>
    match mergeBytes wt rest with
    | some (valBs, nextBs) =>
      ∃ₛ s' : State,
        ⌜rb'.x0 = 0#64 ∧ Inv s' nextBs.length ∧ (∀ p bs, OtherOwn p s' bs = OtherOwn p s bs)⌝ ∗
        FieldOwn vecPtr s' valBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (restPtr + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗
        ptsTo restPtr dqSlice rest ∗ Heap s'
    | none =>
      ∃ₛ pa sa : Nat, ⌜physMin + 2200000 ≤ pa ∧ slotsMin + 36 ≤ sa⌝ ∗
        RustVecU8Own block vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo restPtr dqSlice rest ∗ ProstDecodeErr0Own block rb'.x0 ∗ heapM pa sa

@[expose] def pkrInt32MergeSpec (Heap : State → SepProp) (subStack physMin slotsMin : Nat)
    (wt : WireType) (valPtr bufPtrPtr slicePtr restPtr : BitVec 64) (dqSlice : Dfrac)
    (oldVal : BitVec 32) (rest : List (BitVec 8)) (s : State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = valPtr ∧ rb.x2 = bufPtrPtr ∧ valPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsToU32 valPtr .full oldVal ∗ ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗
    ptsTo restPtr dqSlice rest ∗ Heap s
  post := fun _ rb' =>
    match mergeVarintField wt rest with
    | some (val, nextBs) =>
      ⌜rb'.x0 = 0#64⌝ ∗ ptsToU32 valPtr .full (val.truncate 32) ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (restPtr + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗
      ptsTo restPtr dqSlice rest ∗ Heap s
    | none =>
      ∃ₛ pa sa : Nat, ⌜physMin + 2200000 ≤ pa ∧ slotsMin + 36 ≤ sa⌝ ∗
        ptsToU32 valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo restPtr dqSlice rest ∗ ProstDecodeErr0Own block rb'.x0 ∗ heapM pa sa

@[expose] def pkrSkipFieldSpec (Heap : State → SepProp) (subStack physMin slotsMin : Nat)
    (wt : WireType) (tag32 : BitVec 32) (bufPtrPtr slicePtr restPtr : BitVec 64)
    (dqSlice : Dfrac) (rest : List (BitVec 8)) (s : State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1.truncate 32 = tag32 ∧
      rb.x2 = bufPtrPtr ∧ rb.x3.truncate 32 = BitVec.ofNat 32 100⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗ ptsTo restPtr dqSlice rest ∗ Heap s
  post := fun _ rb' =>
    match skipField (2 * rest.length + 2) 100 tag32.toNat wt rest with
    | some nextBs =>
      ⌜rb'.x0 = 0#64⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (restPtr + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗
      ptsTo restPtr dqSlice rest ∗ Heap s
    | none =>
      ∃ₛ pa sa : Nat, ⌜physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo restPtr dqSlice rest ∗ ProstDecodeErr0Own block rb'.x0 ∗ heapM pa sa

@[expose] def pkrDecodeVarintSliceSpec (Heap : State → SepProp) (subStack physMin slotsMin : Nat)
    (sretPtr curPtr : BitVec 64) (dqSlice : Dfrac) (curBs : List (BitVec 8)) (s : State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = curPtr ∧ rb.x2 = BitVec.ofNat 64 curBs.length ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ curPtr.toNat + curBs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo curPtr dqSlice curBs ∗ Heap s
  post := fun _ _ =>
    match decodeVarint curBs with
    | some (val, rest) =>
      ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full val ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (curBs.length - rest.length)) ∗
      ptsTo curPtr dqSlice curBs ∗ Heap s
    | none =>
      ∃ₛ boxPtr : BitVec 64, ∃ₛ pad8 : List (BitVec 8), ∃ₛ pa sa : Nat,
        ⌜pad8.length = 8 ∧ physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗
        ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full boxPtr ∗
        ptsTo (sretPtr + 16#64) .full pad8 ∗ ProstDecodeErr0Own block boxPtr ∗
        ptsTo curPtr dqSlice curBs ∗ heapM pa sa

@[expose] def pkrDecodeVarintSlowSpec (Heap : State → SepProp) (subStack physMin slotsMin : Nat)
    (outerPtr slicePtr curPtr : BitVec 64) (dqSlice : Dfrac) (curBs : List (BitVec 8)) (s : State) : AbiSpec where
  stackNeed := subStack
  pre := fun rb =>
    ⌜rb.x0 = outerPtr ∧ curPtr.toNat + curBs.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 outerPtr .full slicePtr ∗ SliceRefOwn slicePtr curPtr curBs.length ∗
    ptsTo curPtr dqSlice curBs ∗ Heap s
  post := fun _ rb' =>
    match varintSlow curBs with
    | some (val, k) =>
      ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗ ptsToU64 outerPtr .full slicePtr ∗
      SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 k) (curBs.length - k) ∗
      ptsTo curPtr dqSlice curBs ∗ Heap s
    | none =>
      ∃ₛ padBs : List (BitVec 8), ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 1#64 ∧ padBs.length = 40 ∧ physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗
        ptsToU64 outerPtr .full slicePtr ∗
        SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 (min 10 curBs.length)) (curBs.length - min 10 curBs.length) ∗
        ptsTo curPtr dqSlice curBs ∗
        ProstDecodeErrorInnerOwn block rb'.x1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ∗ heapM pa sa

@[simp] theorem pkrBytesMergeSpec_frameX16 (F O H I sn p s w v b sp rp dq ob r st) :
    (pkrBytesMergeSpec (State := State) heapM block F O H I sn p s w v b sp rp dq ob r st).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeBytes w r <;> rfl⟩

@[simp] theorem pkrBytesMergeSpec_frameX30 (F O H I sn p s w v b sp rp dq ob r st) :
    (pkrBytesMergeSpec (State := State) heapM block F O H I sn p s w v b sp rp dq ob r st).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeBytes w r <;> rfl⟩

@[simp] theorem pkrInt32MergeSpec_frameX16 (H sn p s w v b sp rp dq ov r st) :
    (pkrInt32MergeSpec (State := State) heapM block H sn p s w v b sp rp dq ov r st).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeVarintField w r <;> rfl⟩

@[simp] theorem pkrInt32MergeSpec_frameX30 (H sn p s w v b sp rp dq ov r st) :
    (pkrInt32MergeSpec (State := State) heapM block H sn p s w v b sp rp dq ov r st).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeVarintField w r <;> rfl⟩

@[simp] theorem pkrSkipFieldSpec_frameX16 (H sn p s w t b sp rp dq r st) :
    (pkrSkipFieldSpec (State := State) heapM block H sn p s w t b sp rp dq r st).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases skipField (2 * r.length + 2) 100 t.toNat w r <;> rfl⟩

@[simp] theorem pkrSkipFieldSpec_frameX30 (H sn p s w t b sp rp dq r st) :
    (pkrSkipFieldSpec (State := State) heapM block H sn p s w t b sp rp dq r st).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases skipField (2 * r.length + 2) 100 t.toNat w r <;> rfl⟩

@[simp] theorem pkrDecodeVarintSliceSpec_frameX16 (H sn p s sr cp dq cb st) :
    (pkrDecodeVarintSliceSpec (State := State) heapM block H sn p s sr cp dq cb st).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cb <;> rfl⟩

@[simp] theorem pkrDecodeVarintSliceSpec_frameX30 (H sn p s sr cp dq cb st) :
    (pkrDecodeVarintSliceSpec (State := State) heapM block H sn p s sr cp dq cb st).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cb <;> rfl⟩

@[simp] theorem pkrDecodeVarintSlowSpec_frameX16 (H sn p s op sp cp dq cb st) :
    (pkrDecodeVarintSlowSpec (State := State) heapM block H sn p s op sp cp dq cb st).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases varintSlow cb <;> rfl⟩

@[simp] theorem pkrDecodeVarintSlowSpec_frameX30 (H sn p s op sp cp dq cb st) :
    (pkrDecodeVarintSlowSpec (State := State) heapM block H sn p s op sp cp dq cb st).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases varintSlow cb <;> rfl⟩

end PrimitiveSpecs

/-- Allocator-parametric backend for the `P043` `PreKeyRecord::deserialize` decode loop. -/
structure PkrLoopBackend {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (dqSlice : Dfrac) (physMin slotsMin stackCap : Nat) : Type 1 where
  State : Type
  Inv : State → Nat → Prop
  inv_shrink : ∀ {s n k}, Inv s n → k ≤ n → Inv s k
  Heap : State → SepProp
  Field1Own : BitVec 64 → State → List (BitVec 8) → SepProp
  Field2Own : BitVec 64 → State → List (BitVec 8) → SepProp
  field1_to_own : ∀ p s bs, Field1Own p s bs ⊢ RustVecU8Own m.Block p .full bs
  field2_to_own : ∀ p s bs, Field2Own p s bs ⊢ RustVecU8Own m.Block p .full bs
  exit_ok_heap : ∀ s, Inv s 0 →
    Heap s ⊢ ∃ₛ pa sa : Nat, ⌜physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗ m.Heap pa sa
  exit_err_heap : ∀ s curLen, 1 ≤ curLen → Inv s curLen →
    Heap s ⊢ ∃ₛ pa sa : Nat, ⌜physMin + 2200000 ≤ pa ∧ slotsMin + 36 ≤ sa⌝ ∗ m.Heap pa sa
  bytes_merge_1 : ∀ (s : State) (curLen : Nat) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr restPtr : BitVec 64) (oldBs rest : List (BitVec 8)),
    rest.length + 1 ≤ curLen → rest.length ≤ FILE_CAP → Inv s curLen →
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (pkrBytesMergeSpec m.Heap m.Block Field1Own Field2Own Heap Inv (stackCap - 208)
        physMin slotsMin wt vecPtr bufPtrPtr slicePtr restPtr dqSlice oldBs rest s)
  bytes_merge_2 : ∀ (s : State) (curLen : Nat) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr restPtr : BitVec 64) (oldBs rest : List (BitVec 8)),
    rest.length + 1 ≤ curLen → rest.length ≤ FILE_CAP → Inv s curLen →
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (pkrBytesMergeSpec m.Heap m.Block Field2Own Field1Own Heap Inv (stackCap - 208)
        physMin slotsMin wt vecPtr bufPtrPtr slicePtr restPtr dqSlice oldBs rest s)
  int32_merge : ∀ (s : State) (curLen : Nat) (wt : WireType)
    (valPtr bufPtrPtr slicePtr restPtr : BitVec 64) (oldVal : BitVec 32) (rest : List (BitVec 8)),
    rest.length + 1 ≤ curLen → rest.length ≤ FILE_CAP → Inv s curLen →
    AbiCallOk onExit (pl.atomAddr prostInt32MergeAtom.id) ctx
      (pkrInt32MergeSpec m.Heap m.Block Heap (stackCap - 208)
        physMin slotsMin wt valPtr bufPtrPtr slicePtr restPtr dqSlice oldVal rest s)
  skip_field : ∀ (s : State) (curLen : Nat) (wt : WireType) (tag32 : BitVec 32)
    (bufPtrPtr slicePtr restPtr : BitVec 64) (rest : List (BitVec 8)),
    rest.length + 1 ≤ curLen → rest.length ≤ FILE_CAP → Inv s curLen →
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (pkrSkipFieldSpec m.Heap m.Block Heap (stackCap - 208)
        physMin slotsMin wt tag32 bufPtrPtr slicePtr restPtr dqSlice rest s)
  decode_varint_slice : ∀ (s : State) (curLen : Nat)
    (sretPtr curPtr : BitVec 64) (curBs : List (BitVec 8)),
    1 ≤ curBs.length → curBs.length = curLen → curBs.length ≤ FILE_CAP →
    (∃ hne : curBs ≠ [], 11 ≤ curBs.length ∨ (curBs.getLast hne).getLsbD 7 = false) →
    Inv s curLen →
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (pkrDecodeVarintSliceSpec m.Heap m.Block Heap (stackCap - 208)
        physMin slotsMin sretPtr curPtr dqSlice curBs s)
  decode_varint_slow : ∀ (s : State) (curLen : Nat)
    (outerPtr slicePtr curPtr : BitVec 64) (curBs : List (BitVec 8)),
    1 ≤ curBs.length → curBs.length = curLen → curBs.length ≤ FILE_CAP →
    Inv s curLen →
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (pkrDecodeVarintSlowSpec m.Heap m.Block Heap (stackCap - 208)
        physMin slotsMin outerPtr slicePtr curPtr dqSlice curBs s)

@[expose] def PkrGenFieldsOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {dqSlice : Dfrac} {physMin slotsMin stackCap : Nat}
    (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackCap)
    (sp0 : BitVec 64) (s : B.State) (st : PreKeyRecordStructure) : SepProp :=
  B.Field1Own (sp0 + 48#64) s st.publicKey ∗ B.Field2Own (sp0 + 72#64) s st.privateKey ∗
  ptsToU32 (sp0 + 96#64) .full st.id ∗ ptsToUninit (sp0 + 100#64) 4

theorem pkrGenFieldsOwn_to_own {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {dqSlice : Dfrac} {physMin slotsMin stackCap : Nat}
    (B : PkrLoopBackend ctx m dqSlice physMin slotsMin stackCap)
    (sp0 : BitVec 64) (s : B.State) (st : PreKeyRecordStructure) :
    PkrGenFieldsOwn B sp0 s st ⊢ PkrFieldsStackOwn m.Block sp0 st := by
  unfold PkrGenFieldsOwn PkrFieldsStackOwn
  exact Carbon.sepConj_mono (B.field1_to_own _ _ _) (Carbon.sepConj_mono (B.field2_to_own _ _ _) Entails.rfl)

/-- Full loop environment bundling `PkrBaseEnv` and `PkrLoopBackend`. -/
structure PkrLoopEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] : Type 1 where
  base : PkrBaseEnv (onExit := onExit) (pl := pl) ctx
  B : PkrLoopBackend ctx base.m base.dqSlice base.physMin base.slotsMin base.stackCap
  hs_bd : base.slicePtr.toNat + base.bs.length ≤ 2 ^ 64
  hbs_cap : base.bs.length ≤ FILE_CAP

theorem PkrLoopEnv.drop_bd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : PkrLoopEnv (onExit := onExit) (pl := pl) ctx)
    {xs : List (BitVec 8)} (hle : xs.length ≤ E.base.bs.length) :
    (E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - xs.length)).toNat + xs.length ≤ 2 ^ 64 := by
  have h := cursor_advance_bound E.hs_bd (by omega : E.base.bs.length - xs.length ≤ E.base.bs.length)
  rwa [show E.base.bs.length - (E.base.bs.length - xs.length) = xs.length by omega] at h

private theorem pkr_regs_x8 {rb r : MachineRegs} (hs : PkrSavedRegs rb r) {v8 : BitVec 64} (hx8 : r.x8 = v8) :
    r = { r with
      x8 := v8, x19 := rb.x8, x20 := (rb.sp - 208#64) + 48#64,
      x29 := (rb.sp - 208#64) + 160#64, sp := rb.sp - 208#64 } := by
  rcases hs with ⟨h20, hsp, h29, h19, _⟩; cases r; dsimp at *; subst hx8 h20 hsp h29 h19; rfl

private theorem pkr_regs_x0 {rb r : MachineRegs} (hs : PkrSavedRegs rb r) {v0 : BitVec 64} (hx0 : r.x0 = v0) :
    r = { r with
      x0 := v0, x19 := rb.x8, x20 := (rb.sp - 208#64) + 48#64,
      x29 := (rb.sp - 208#64) + 160#64, sp := rb.sp - 208#64 } := by
  rcases hs with ⟨h20, hsp, h29, h19, _⟩; cases r; dsimp at *; subst hx0 h20 hsp h29 h19; rfl

private theorem pkr_forget_cur3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest R : SepProp} {r : MachineRegs} (sp0 pVal lenVal : BitVec 64)
    {post : BitVec 64 → SepProp} (hbd : sp0.toNat + 208 ≤ 2 ^ 64)
    (hperm : rest ⊢ ptsToUninit sp0 32 ∗
      ptsTo (sp0 + 104#64) .full (leBytes64 (sp0 + 32#64)) ∗
      ptsTo (sp0 + 32#64) .full (leBytes64 pVal) ∗
      ptsTo (sp0 + 40#64) .full (leBytes64 lenVal) ∗ R)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit sp0 48 ∗ ptsToUninit (sp0 + 104#64) 8 ∗ R)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) ?_
  refine pkr_reaches_forget (sp0 + 104#64) (leBytes64 (sp0 + 32#64)) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine pkr_reaches_forget (sp0 + 32#64) (leBytes64 pVal) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine pkr_reaches_forget (sp0 + 40#64) (leBytes64 lenVal) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  apply reaches_perm_from_2nd hk; rw [pkr_uninit48_split sp0 hbd]; sep_frame

section LoopBody

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (E : PkrLoopEnv (onExit := onExit) (pl := pl) ctx)

@[expose] def PkrLoopState (r : MachineRegs) (s : E.B.State)
    (st : PreKeyRecordStructure) (curBs : List (BitVec 8)) : SepProp :=
  ctx ∗ regsOwn r ∗ PkrSavedArea E.base.rb (E.base.stackCap - 208) ∗
    ptsToUninit (E.base.rb.sp - 208#64) 32 ∗
    ProstBufCursorOwn (E.base.rb.sp - 208#64 + 104#64) (E.base.rb.sp - 208#64 + 32#64)
      (E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - curBs.length)) curBs ∗
    PkrGenFieldsOwn E.B (E.base.rb.sp - 208#64) s st ∗
    ptsToUninit (E.base.rb.sp - 208#64 + 112#64) 48 ∗
    ptsToUninit E.base.rb.x8 56 ∗ ptsTo E.base.slicePtr E.base.dqSlice E.base.bs ∗ E.B.Heap s

@[expose] def PkrGenLoopIH (curLen : Nat) : Prop :=
  ∀ (nextBs : List (BitVec 8)) (r : MachineRegs) (st' : PreKeyRecordStructure) (s : E.B.State),
    nextBs.length < curLen → 1 ≤ nextBs.length → nextBs.length ≤ E.base.bs.length →
    nextBs = E.base.bs.drop (E.base.bs.length - nextBs.length) →
    E.B.Inv s nextBs.length → PkrSavedRegs E.base.rb r →
    r.x22 = (E.base.rb.sp - 208#64) + 32#64 → r.x21 = (E.base.rb.sp - 208#64) + 40#64 →
    r.x2 = BitVec.ofNat 64 nextBs.length →
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x074#64)
      (PkrLoopState E r s st' nextBs)
      (E.base.post (pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField nextBs.length st' nextBs)))

/-! ## 2. Post-Merge Continuation (`+0x064`) & Field-Merge Arms (`+0x050`/`+0x120`/`+0x108`/`+0x138`) -/

private theorem pkr_cont_gen_at_64 {r : MachineRegs} (st' : PreKeyRecordStructure) (s : E.B.State)
    (res : Except SignalProtocolError PreKeyRecord) (nextBs : List (BitVec 8)) (curLen : Nat)
    (hlt : nextBs.length < curLen) (hnext_le : nextBs.length ≤ E.base.bs.length)
    (hd_next : nextBs = E.base.bs.drop (E.base.bs.length - nextBs.length))
    (hs_inv : E.B.Inv s nextBs.length)
    (hres : res = pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField nextBs.length st' nextBs))
    (hs : PkrSavedRegs E.base.rb r) (hih : PkrGenLoopIH E curLen) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x064#64)
      (PkrLoopState E r s st' nextBs) (E.base.post res) := by
  have hcode := E.base.hcode; have hsp208_bd := E.base.hsp208_bd
  dsimp only [PkrLoopState, PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_full hs]
  sym_open_inv [ProstBufCursorOwn] as ⟨hc104, hc32, hcData⟩
  rw [show (E.base.rb.sp - 208#64 + 32#64) + 8#64 = E.base.rb.sp - 208#64 + 40#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only [ptsToU64]; sym_steps; sym_branch hzero
  · have hnil : nextBs = [] := List.eq_nil_of_length_eq_zero
      ((ofNat64_eq_zero_iff (by have := E.hbs_cap; unfold FILE_CAP at this; omega)).mp hzero)
    subst hnil
    have hres_ok : res = .ok ⟨st'⟩ := by rw [hres]; dsimp only [pkrResOfLoop]; delta decodeFieldsLoop; rfl
    refine pkr_forget_cur3 (E.base.rb.sp - 208#64) _ _ hsp208_bd (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre (by sep_rw [E.B.exit_ok_heap s hs_inv]; sep_rw [pkrGenFieldsOwn_to_own E.B (E.base.rb.sp - 208#64) s st']; exact Entails.rfl) ?_
    sym_open_inv as ⟨pa, sa, hpa, hsa⟩
    refine Reaches.mono_pre (by
        dsimp only [PkrSavedArea]
        rw [pkr_uninit_split (E.base.rb.sp - 208#64) 104 8 160 (by omega) (by omega)]; sep_frame)
      (pkr_ok_at_24c E.base st' res pa sa hres_ok hpa hsa (pkrSavedRegs_step hs))
  · have hpos : 1 ≤ nextBs.length := by
      by_contra hc; have h0 : nextBs.length = 0 := by omega
      simp [h0] at hzero
    subst hres
    apply reaches_perm_from_2nd
      (hih nextBs _ st' s hlt hpos hnext_le hd_next hs_inv (pkrSavedRegs_step hs) rfl rfl rfl)
    dsimp only [PkrLoopState, PkrSavedArea]
    sep_rw [pkr_cur_pack (E.base.rb.sp - 208#64) _ nextBs hc104 hc32 hcData]; sep_frame

private theorem pkr_bm_ok_at_64 {r : MachineRegs} (st' : PreKeyRecordStructure) (s' : E.B.State)
    (wt : WireType) (res : Except SignalProtocolError PreKeyRecord) (rest valBs nextBs : List (BitVec 8))
    (curLen : Nat) (hrest_lt : rest.length + 1 ≤ curLen) (hrest_le : rest.length ≤ E.base.bs.length)
    (hd_rest : rest = E.base.bs.drop (E.base.bs.length - rest.length))
    (hm_eq : mergeBytes wt rest = some (valBs, nextBs)) (hs'_inv : E.B.Inv s' nextBs.length)
    (hres' : res = pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField nextBs.length st' nextBs))
    (hs : PkrSavedRegs E.base.rb r) (hih : PkrGenLoopIH E curLen) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x064#64)
      (ctx ∗ regsOwn r ∗ PkrSavedArea E.base.rb (E.base.stackCap - 208) ∗
        ptsToUninit (E.base.rb.sp - 208#64) 32 ∗
        ProstBufCursorOwn (E.base.rb.sp - 208#64 + 104#64) (E.base.rb.sp - 208#64 + 32#64)
          ((E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - rest.length)) +
            BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗
        PkrGenFieldsOwn E.B (E.base.rb.sp - 208#64) s' st' ∗
        ptsToUninit (E.base.rb.sp - 208#64 + 112#64) 48 ∗ ptsToUninit E.base.rb.x8 56 ∗
        ptsTo E.base.slicePtr E.base.dqSlice (E.base.bs.take (E.base.bs.length - rest.length)) ∗
        ptsTo (E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - rest.length)) E.base.dqSlice rest ∗
        E.B.Heap s') (E.base.post res) := by
  obtain ⟨_, hnext_lt_rest, hd_next_rest⟩ := mergeBytes_some_suffix hm_eq
  obtain ⟨hnext_le, hd_next⟩ := drop_chain hrest_le hd_rest (by omega) hd_next_rest
  have hptr_eq := cursor_chain_ptr E.base.slicePtr (nextLen := nextBs.length)
    (by have := E.hbs_cap; unfold FILE_CAP at this; omega) hrest_le (by omega)
  have hsplit := ptsTo_split_at_drop (dq := E.base.dqSlice) E.hs_bd hrest_le hd_rest
  apply reaches_perm_from_2nd
    (pkr_cont_gen_at_64 E st' s' res nextBs curLen (by omega) hnext_le hd_next hs'_inv hres' hs hih)
  rw [hptr_eq, hsplit]; sep_frame

private theorem pkr_merge_err_finish {r : MachineRegs} (pc : BitVec 64)
    (errPtr : BitVec 64) (st : PreKeyRecordStructure) (rest : List (BitVec 8))
    (pa sa : Nat) (hrest_le : rest.length ≤ E.base.bs.length)
    (hd_rest : rest = E.base.bs.drop (E.base.bs.length - rest.length))
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗ PkrSavedArea E.base.rb (E.base.stackCap - 208) ∗
        ptsToUninit (E.base.rb.sp - 208#64) 48 ∗ PkrFieldsStackOwn E.base.m.Block (E.base.rb.sp - 208#64) st ∗
        ptsToUninit (E.base.rb.sp - 208#64 + 104#64) 8 ∗ ptsToUninit (E.base.rb.sp - 208#64 + 112#64) 48 ∗
        ProstDecodeErr0Own E.base.m.Block errPtr ∗ ptsToUninit E.base.rb.x8 56 ∗
        ptsTo E.base.slicePtr E.base.dqSlice E.base.bs ∗ E.base.m.Heap pa sa)
      (E.base.post (.error .invalidProtobufEncoding))) :
    Reaches onExit pc
      (ctx ∗ regsOwn r ∗ PkrSavedArea E.base.rb (E.base.stackCap - 208) ∗
        ptsToUninit (E.base.rb.sp - 208#64) 32 ∗ ptsToUninit (E.base.rb.sp - 208#64 + 32#64) 16 ∗
        ptsToU64 (E.base.rb.sp - 208#64 + 104#64) .full (E.base.rb.sp - 208#64 + 32#64) ∗
        PkrFieldsStackOwn E.base.m.Block (E.base.rb.sp - 208#64) st ∗
        ptsToUninit (E.base.rb.sp - 208#64 + 112#64) 48 ∗ ptsToUninit E.base.rb.x8 56 ∗
        ptsTo E.base.slicePtr E.base.dqSlice (E.base.bs.take (E.base.bs.length - rest.length)) ∗
        ptsTo (E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - rest.length)) E.base.dqSlice rest ∗
        ProstDecodeErr0Own E.base.m.Block errPtr ∗ E.base.m.Heap pa sa)
      (E.base.post (.error .invalidProtobufEncoding)) := by
  dsimp only [ptsToU64]
  refine pkr_reaches_forget (E.base.rb.sp - 208#64 + 104#64) _ 8 rfl (by sep_frame; exact Entails.rfl) ?_
  apply reaches_perm_from_2nd hk
  rw [ptsToUninit_add (addr := E.base.rb.sp - 208#64) (m := 32) (n := 16) (by decide),
      ptsTo_split_at_drop (dq := E.base.dqSlice) E.hs_bd hrest_le hd_rest]; sep_frame

private theorem pkr_tag2_gen_at_50 {r : MachineRegs} (st : PreKeyRecordStructure) (s : E.B.State)
    (wt : WireType) (res : Except SignalProtocolError PreKeyRecord) (rest : List (BitVec 8))
    (curLen : Nat) (hrest_lt : rest.length + 1 ≤ curLen) (hrest_le : rest.length ≤ E.base.bs.length)
    (hd_rest : rest = E.base.bs.drop (E.base.bs.length - rest.length)) (hs_inv : E.B.Inv s curLen)
    (hres : res = pkrResOfLoop (match PreKeyRecordStructure.mergeField st 2 wt rest with
      | none => none
      | some (st', nextBs) => decodeFieldsLoop PreKeyRecordStructure.mergeField nextBs.length st' nextBs))
    (hs : PkrSavedRegs E.base.rb r) (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat) (hih : PkrGenLoopIH E curLen) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x050#64)
      (PkrLoopState E r s st rest) (E.base.post res) := by
  have hcode := E.base.hcode; have hsp208_al := E.base.hsp208_al
  have hv5c := E.base.hpl.no_veneers preKeyRecordDeserializeAtom.id 0x05c
  have hoff56 := (pkr_off_eq (E.base.rb.sp - 208#64)).1
  have hsplit := ptsTo_split_at_drop (dq := E.base.dqSlice) E.hs_bd hrest_le hd_rest
  let restPtr := E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - rest.length)
  dsimp only [PkrLoopState, PkrSavedArea, PkrGenFieldsOwn]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_x8 hs hx8]
  rw [hsplit]; sym_steps
  have hp1 := wt_w0_trunc8 wt; have hp3 := hoff56
  sym_call (E.B.bytes_merge_1 s curLen wt (E.base.rb.sp - 208#64 + 48#64) (E.base.rb.sp - 208#64 + 104#64)
    (E.base.rb.sp - 208#64 + 32#64) restPtr st.publicKey rest hrest_lt (by have := E.hbs_cap; omega) hs_inv)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := pkrSavedRegs_after_call hs hcs_c
  cases hm_eq : mergeBytes wt rest with
  | some p =>
    obtain ⟨valBs, nextBs⟩ := p; dsimp only; sym_open_inv as ⟨s', hx0_0, hs'_inv, hf2_eq⟩
    rw [hx0_0]; sym_steps
    apply reaches_perm_from_2nd
      (pkr_bm_ok_at_64 E { st with publicKey := valBs } s' wt res rest valBs nextBs curLen hrest_lt hrest_le hd_rest hm_eq hs'_inv
        (by rw [hres]; dsimp only [PreKeyRecordStructure.mergeField]; rw [hm_eq]; rfl) (pkrSavedRegs_step hs_c) hih)
    dsimp only [PkrSavedArea, PkrGenFieldsOwn, restPtr]; rw [hf2_eq (E.base.rb.sp - 208#64 + 72#64) st.privateKey]; sep_frame
  | none =>
    dsimp only; sym_open_inv as ⟨pa, sa, hpa_le, hsa_le⟩
    refine Reaches.mono_pre (by sep_rw [prostDecodeErr0Own_peek_nz E.base.m.Block (callRetRegs hcs_c).x0]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩; sym_branch hcbnz
    · rw [show res = .error .invalidProtobufEncoding by
        rw [hres]; dsimp only [PreKeyRecordStructure.mergeField]; rw [hm_eq]; rfl]
      apply reaches_perm_from_2nd
        (pkr_merge_err_finish E _ _ st rest pa sa hrest_le hd_rest
          (pkr_push_at_2bc E.base _ st pa sa (by omega) (by omega) (by omega) (by omega) (pkrSavedRegsX19_step hs_c.2) rfl))
      dsimp only [PkrSavedArea, PkrFieldsStackOwn]
      sep_rw [E.B.field2_to_own (E.base.rb.sp - 208#64 + 72#64) s st.privateKey]; sep_frame
    · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact herr_nz hcbnz

private theorem pkr_tag3_gen_at_120 {r : MachineRegs} (st : PreKeyRecordStructure) (s : E.B.State)
    (wt : WireType) (res : Except SignalProtocolError PreKeyRecord) (rest : List (BitVec 8))
    (curLen : Nat) (hrest_lt : rest.length + 1 ≤ curLen) (hrest_le : rest.length ≤ E.base.bs.length)
    (hd_rest : rest = E.base.bs.drop (E.base.bs.length - rest.length)) (hs_inv : E.B.Inv s curLen)
    (hres : res = pkrResOfLoop (match PreKeyRecordStructure.mergeField st 3 wt rest with
      | none => none
      | some (st', nextBs) => decodeFieldsLoop PreKeyRecordStructure.mergeField nextBs.length st' nextBs))
    (hs : PkrSavedRegs E.base.rb r) (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat) (hih : PkrGenLoopIH E curLen) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x120#64)
      (PkrLoopState E r s st rest) (E.base.post res) := by
  have hcode := E.base.hcode; have hsp208_al := E.base.hsp208_al
  have hv12c := E.base.hpl.no_veneers preKeyRecordDeserializeAtom.id 0x12c
  rcases pkr_off_eq (E.base.rb.sp - 208#64) with ⟨hoff56, _, _, _, h48_24, _, _, _, _, _, _, _⟩
  have hsplit := ptsTo_split_at_drop (dq := E.base.dqSlice) E.hs_bd hrest_le hd_rest
  let restPtr := E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - rest.length)
  dsimp only [PkrLoopState, PkrSavedArea, PkrGenFieldsOwn]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_x8 hs hx8]
  rw [hsplit]; sym_steps
  have hp1 := wt_w0_trunc8 wt; have hp2 := h48_24; have hp3 := hoff56
  sym_call (E.B.bytes_merge_2 s curLen wt (E.base.rb.sp - 208#64 + 72#64) (E.base.rb.sp - 208#64 + 104#64)
    (E.base.rb.sp - 208#64 + 32#64) restPtr st.privateKey rest hrest_lt (by have := E.hbs_cap; omega) hs_inv)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := pkrSavedRegs_after_call hs hcs_c
  cases hm_eq : mergeBytes wt rest with
  | some p =>
    obtain ⟨valBs, nextBs⟩ := p; dsimp only; sym_open_inv as ⟨s', hx0_0, hs'_inv, hf1_eq⟩
    rw [hx0_0]; sym_steps
    apply reaches_perm_from_2nd
      (pkr_bm_ok_at_64 E { st with privateKey := valBs } s' wt res rest valBs nextBs curLen hrest_lt hrest_le hd_rest hm_eq hs'_inv
        (by rw [hres]; dsimp only [PreKeyRecordStructure.mergeField]; rw [hm_eq]; rfl) (pkrSavedRegs_step hs_c) hih)
    dsimp only [PkrSavedArea, PkrGenFieldsOwn, restPtr]; rw [hf1_eq (E.base.rb.sp - 208#64 + 48#64) st.publicKey]; sep_frame
  | none =>
    dsimp only; sym_open_inv as ⟨pa, sa, hpa_le, hsa_le⟩
    refine Reaches.mono_pre (by sep_rw [prostDecodeErr0Own_peek_nz E.base.m.Block (callRetRegs hcs_c).x0]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩; sym_branch hcbz
    · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
    · sym_step
      rw [show res = .error .invalidProtobufEncoding by
        rw [hres]; dsimp only [PreKeyRecordStructure.mergeField]; rw [hm_eq]; rfl]
      apply reaches_perm_from_2nd
        (pkr_merge_err_finish E _ _ st rest pa sa hrest_le hd_rest
          (pkr_push_at_274 E.base _ st pa sa (by omega) (by omega) (by omega) (by omega) (pkrSavedRegsX19_step hs_c.2) rfl))
      dsimp only [PkrSavedArea, PkrFieldsStackOwn]
      sep_rw [E.B.field1_to_own (E.base.rb.sp - 208#64 + 48#64) s st.publicKey]; sep_frame

private theorem pkr_tag1_gen_at_108 {r : MachineRegs} (st : PreKeyRecordStructure) (s : E.B.State)
    (wt : WireType) (res : Except SignalProtocolError PreKeyRecord) (rest : List (BitVec 8))
    (curLen : Nat) (hrest_lt : rest.length + 1 ≤ curLen) (hrest_le : rest.length ≤ E.base.bs.length)
    (hd_rest : rest = E.base.bs.drop (E.base.bs.length - rest.length)) (hs_inv : E.B.Inv s curLen)
    (hres : res = pkrResOfLoop (match PreKeyRecordStructure.mergeField st 1 wt rest with
      | none => none
      | some (st', nextBs) => decodeFieldsLoop PreKeyRecordStructure.mergeField nextBs.length st' nextBs))
    (hs : PkrSavedRegs E.base.rb r) (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat) (hih : PkrGenLoopIH E curLen) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x108#64)
      (PkrLoopState E r s st rest) (E.base.post res) := by
  have hcode := E.base.hcode; have hsp208_al := E.base.hsp208_al; have hsp208_bd := E.base.hsp208_bd
  have hv114 := E.base.hpl.no_veneers preKeyRecordDeserializeAtom.id 0x114
  rcases pkr_off_eq (E.base.rb.sp - 208#64) with ⟨hoff56, _, _, _, _, _, h48_48, _, _, _, _, _⟩
  have hval_bd : (E.base.rb.sp - 208#64 + 96#64).toNat + 4 ≤ 2 ^ 64 := pkr_sp0_off_bd hsp208_bd (by decide)
  have hsplit := ptsTo_split_at_drop (dq := E.base.dqSlice) E.hs_bd hrest_le hd_rest
  let restPtr := E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - rest.length)
  dsimp only [PkrLoopState, PkrSavedArea, PkrGenFieldsOwn]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_x8 hs hx8]
  rw [hsplit]; sym_steps
  have hp1 := wt_w0_trunc8 wt; have hp2 := h48_48; have hp3 := hoff56
  sym_call (E.B.int32_merge s curLen wt (E.base.rb.sp - 208#64 + 96#64) (E.base.rb.sp - 208#64 + 104#64)
    (E.base.rb.sp - 208#64 + 32#64) restPtr st.id rest hrest_lt (by have := E.hbs_cap; omega) hs_inv)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := pkrSavedRegs_after_call hs hcs_c
  have hmu32 := mergeVarintField_eq_mergeUint32 wt rest
  cases hm_eq : mergeVarintField wt rest with
  | some p =>
    obtain ⟨val, nextBs⟩ := p; dsimp only; simp only [hm_eq, Option.map_some] at hmu32; sym_open_inv as ⟨hx0_0⟩
    obtain ⟨hnext_lt_rest, hd_next_rest⟩ := mergeUint32_some_suffix hmu32.symm
    obtain ⟨hnext_le, hd_next⟩ := drop_chain hrest_le hd_rest (by omega) hd_next_rest
    have hptr_eq := cursor_chain_ptr E.base.slicePtr (nextLen := nextBs.length)
      (by have := E.hbs_cap; unfold FILE_CAP at this; omega) hrest_le (by omega)
    dsimp only [restPtr]; rw [hx0_0, hptr_eq]; sym_steps
    apply reaches_perm_from_2nd
      (pkr_cont_gen_at_64 E { st with id := val.truncate 32 } s res nextBs curLen (by omega) hnext_le hd_next
        (E.B.inv_shrink hs_inv (by omega))
        (by rw [hres]; dsimp only [PreKeyRecordStructure.mergeField]; rw [← hmu32]; rfl) (pkrSavedRegs_step hs_c) hih)
    dsimp only [PkrLoopState, PkrSavedArea, PkrGenFieldsOwn]; rw [hsplit]; sep_frame
  | none =>
    dsimp only; simp only [hm_eq, Option.map_none] at hmu32; sym_open_inv as ⟨pa, sa, hpa_le, hsa_le⟩
    refine Reaches.mono_pre (by sep_rw [prostDecodeErr0Own_peek_nz E.base.m.Block (callRetRegs hcs_c).x0]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩; sym_branch hcbz
    · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
    · sym_step
      rw [show res = .error .invalidProtobufEncoding by
        rw [hres]; dsimp only [PreKeyRecordStructure.mergeField]; rw [← hmu32]; rfl]
      apply reaches_perm_from_2nd
        (pkr_merge_err_finish E _ _ st rest pa sa hrest_le hd_rest
          (pkr_push_at_298 E.base _ st pa sa (by omega) (by omega) (by omega) (by omega) (pkrSavedRegsX19_step hs_c.2) rfl))
      dsimp only [PkrSavedArea, PkrFieldsStackOwn]
      sep_rw [E.B.field1_to_own (E.base.rb.sp - 208#64 + 48#64) s st.publicKey]
      sep_rw [E.B.field2_to_own (E.base.rb.sp - 208#64 + 72#64) s st.privateKey]; sep_frame

private theorem pkr_skip_gen_at_138 {r : MachineRegs} (st : PreKeyRecordStructure) (s : E.B.State)
    (wt : WireType) (tag32 : BitVec 32) (res : Except SignalProtocolError PreKeyRecord)
    (rest : List (BitVec 8)) (curLen : Nat)
    (hrest_lt : rest.length + 1 ≤ curLen) (hrest_le : rest.length ≤ E.base.bs.length)
    (hd_rest : rest = E.base.bs.drop (E.base.bs.length - rest.length)) (hs_inv : E.B.Inv s curLen)
    (hres : res = pkrResOfLoop (match skipUnknown st tag32.toNat wt rest with
      | none => none
      | some (st', nextBs) => decodeFieldsLoop PreKeyRecordStructure.mergeField nextBs.length st' nextBs))
    (hs : PkrSavedRegs E.base.rb r)
    (hx1 : r.x1 = BitVec.zeroExtend 64 tag32) (hx8 : r.x8 = BitVec.ofNat 64 wt.toNat)
    (hih : PkrGenLoopIH E curLen) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x138#64)
      (PkrLoopState E r s st rest) (E.base.post res) := by
  have hcode := E.base.hcode; have hsp208_al := E.base.hsp208_al; have hsp208_bd := E.base.hsp208_bd
  have hv144 := E.base.hpl.no_veneers preKeyRecordDeserializeAtom.id 0x144
  have hoff56 := (pkr_off_eq (E.base.rb.sp - 208#64)).1
  have hsplit := ptsTo_split_at_drop (dq := E.base.dqSlice) E.hs_bd hrest_le hd_rest
  let restPtr := E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - rest.length)
  dsimp only [PkrLoopState, PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x1 := BitVec.zeroExtend 64 tag32, x8 := BitVec.ofNat 64 wt.toNat,
      x19 := E.base.rb.x8, x20 := (E.base.rb.sp - 208#64) + 48#64,
      x29 := (E.base.rb.sp - 208#64) + 160#64, sp := E.base.rb.sp - 208#64 } by
    rcases hs with ⟨h20, hsp, h29, h19, _⟩; cases r; dsimp at *; subst hx1 hx8 h20 hsp h29 h19; rfl]
  rw [hsplit]; sym_steps
  have hp1 := wt_w0_trunc8 wt; have hp2 := tag_w1_trunc32 tag32; have hp3 := hoff56
  have hp4 : (BitVec.zeroExtend 64 (BitVec.truncate 32 100#64)).truncate 32 = BitVec.ofNat 32 100 := rfl
  sym_call (E.B.skip_field s curLen wt tag32 (E.base.rb.sp - 208#64 + 104#64)
    (E.base.rb.sp - 208#64 + 32#64) restPtr rest hrest_lt (by have := E.hbs_cap; omega) hs_inv)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := pkrSavedRegs_after_call hs hcs_c
  cases hm_eq : skipField (2 * rest.length + 2) 100 tag32.toNat wt rest with
  | some nextBs =>
    dsimp only; sym_open_inv as ⟨hx0_0⟩
    obtain ⟨hnext_le_rest, hd_next_rest⟩ := skipField_some_suffix (2 * rest.length + 2) 100 tag32.toNat wt rest nextBs hm_eq
    obtain ⟨hnext_le, hd_next⟩ := drop_chain hrest_le hd_rest hnext_le_rest hd_next_rest
    have hptr_eq := cursor_chain_ptr E.base.slicePtr (nextLen := nextBs.length)
      (by have := E.hbs_cap; unfold FILE_CAP at this; omega) hrest_le hnext_le_rest
    dsimp only [restPtr]; rw [hx0_0, hptr_eq]; sym_steps
    have hrl100 : CryptoVerification.LibsignalProtoCodec.recursionLimit = 100 := rfl
    apply reaches_perm_from_2nd
      (pkr_cont_gen_at_64 E st s res nextBs curLen (by omega) hnext_le hd_next (E.B.inv_shrink hs_inv (by omega))
        (by rw [hres]; dsimp only [skipUnknown]; rw [hrl100, hm_eq]; rfl) (pkrSavedRegs_step hs_c) hih)
    dsimp only [PkrLoopState, PkrSavedArea]; rw [hsplit]; sep_frame
  | none =>
    dsimp only; sym_open_inv as ⟨pa, sa, hpa_le, hsa_le⟩
    refine Reaches.mono_pre (by sep_rw [prostDecodeErr0Own_peek_nz E.base.m.Block (callRetRegs hcs_c).x0]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    refine Reaches.mono_pre (by sep_rw [prostDecodeErr0Own_to_box4 E.base.m.Block (callRetRegs hcs_c).x0]; exact Entails.rfl) ?_
    sym_branch hcbz
    · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
    · sym_step
      have hrl100 : CryptoVerification.LibsignalProtoCodec.recursionLimit = 100 := rfl
      rw [show res = .error .invalidProtobufEncoding by
        rw [hres]; dsimp only [skipUnknown]; rw [hrl100, hm_eq]; rfl]
      dsimp only [ptsToU64]
      refine pkr_reaches_forget (E.base.rb.sp - 208#64 + 104#64) _ 8 rfl (by sep_frame; exact Entails.rfl) ?_
      apply reaches_perm_from_2nd (pkr_err_at_1e0 E.base _ st pa sa hpa_le hsa_le (pkrSavedRegsX19_step hs_c.2) rfl)
      dsimp only [PkrSavedArea]
      rw [ptsToUninit_add (addr := E.base.rb.sp - 208#64) (m := 32) (n := 16) (by decide),
          pkr_uninit_split (E.base.rb.sp - 208#64) 104 8 160 (by decide) (by omega), hsplit]
      sep_rw [pkrGenFieldsOwn_to_own E.B (E.base.rb.sp - 208#64) s st]; sep_frame

/-! ## 3. Key Wire-Type & Tag Dispatcher (`+0x0d4`), `decode_varint_slice` (`+0x0a0`), & `decode_varint_slow` (`+0x150`) -/

private theorem pkr_forget_cursor_gen_to_err {r : MachineRegs} (pc : BitVec 64)
    (st : PreKeyRecordStructure) (s : E.B.State) (rest : List (BitVec 8)) (curLen : Nat)
    (hcur_pos : 1 ≤ curLen) (hs_inv : E.B.Inv s curLen)
    (hk : ∀ pa sa, E.base.physMin + 2200000 ≤ pa → E.base.slotsMin + 36 ≤ sa →
      Reaches onExit pc
        (ctx ∗ regsOwn r ∗ PkrSavedArea E.base.rb (E.base.stackCap - 208) ∗
          ptsToUninit (E.base.rb.sp - 208#64) 48 ∗ PkrFieldsStackOwn E.base.m.Block (E.base.rb.sp - 208#64) st ∗
          ptsToUninit (E.base.rb.sp - 208#64 + 104#64) 8 ∗ ptsToUninit (E.base.rb.sp - 208#64 + 112#64) 48 ∗
          ptsToUninit E.base.rb.x8 56 ∗ ptsTo E.base.slicePtr E.base.dqSlice E.base.bs ∗ E.base.m.Heap pa sa)
        (E.base.post (.error .invalidProtobufEncoding))) :
    Reaches onExit pc (PkrLoopState E r s st rest) (E.base.post (.error .invalidProtobufEncoding)) := by
  have hsp208_bd := E.base.hsp208_bd; dsimp only [PkrLoopState]
  sym_open_inv [ProstBufCursorOwn] as ⟨_, _, _⟩
  rw [show (E.base.rb.sp - 208#64 + 32#64) + 8#64 = E.base.rb.sp - 208#64 + 40#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only [ptsToU64]
  refine pkr_forget_cur3 (E.base.rb.sp - 208#64) _ _ hsp208_bd (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_rw [E.B.exit_err_heap s curLen hcur_pos hs_inv]; sep_rw [pkrGenFieldsOwn_to_own E.B (E.base.rb.sp - 208#64) s st]; exact Entails.rfl) ?_
  sym_open_inv as ⟨pa, sa, hpa, hsa⟩
  exact Reaches.mono_pre (by sep_frame) (hk pa sa hpa hsa)

theorem pkr_dispatch_gen_at_d4 {r : MachineRegs} (key : BitVec 64)
    (st : PreKeyRecordStructure) (s : E.B.State) (curBs rest : List (BitVec 8))
    (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ E.base.bs.length)
    (hd_cur : curBs = E.base.bs.drop (E.base.bs.length - curBs.length))
    (hdec : decodeVarint curBs = some (key, rest)) (hs_inv : E.B.Inv s curBs.length)
    (hs : PkrSavedRegs E.base.rb r) (hx0 : r.x0 = key) (hih : PkrGenLoopIH E curBs.length) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x0d4#64)
      (PkrLoopState E r s st rest)
      (E.base.post (pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField curBs.length st curBs))) := by
  have hcode := E.base.hcode; have hne : curBs ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨k, hk1, hkle, hdrop_k⟩ := decodeVarintAux_suffix curBs 0 0 key rest hdec
  have hrest_lt : rest.length + 1 ≤ curBs.length := by rw [hdrop_k, List.length_drop]; omega
  obtain ⟨hrest_le, hd_rest⟩ := drop_chain hcur_le hd_cur (by omega) (suffix_of_drop_k hkle hdrop_k).2
  dsimp only [PkrLoopState]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_x0 hs hx0]
  sym_steps; sym_branch hhi32
  · rw [ubfm64_lsr32_eq] at hhi32
    rw [decodeLoop_step_key_none PreKeyRecordStructure.mergeField hne (decodeKey_of_ge32 hdec (lsr32_bne_zero_iff.mp hhi32)),
        show pkrResOfLoop none = .error .invalidProtobufEncoding from rfl]
    exact pkr_forget_cursor_gen_to_err E _ st s rest curBs.length hcur_pos hs_inv fun pa sa hpa hsa =>
      pkr_from_at_1ac E.base st pa sa (by omega) (by omega) (by omega) (by omega) (pkrSavedRegsX19_step hs.2)
  · rw [ubfm64_lsr32_eq] at hhi32
    have hlt32 : key.toNat < 2 ^ 32 := by
      by_contra hc; exact absurd ((lsr32_bne_zero_iff (key := key)).mpr (by omega)) (by simp [hhi32])
    sym_steps; sym_branch hwt6
    · have hwt_none : WireType.ofNat? (key.toNat % 8) = none := by
        rw [← key_and7_toNat key]; exact wireType_ofNat_of_ge6 (by simpa using hwt6)
      rw [decodeLoop_step_key_none PreKeyRecordStructure.mergeField hne (decodeKey_of_wt_none hdec hlt32 hwt_none),
          show pkrResOfLoop none = .error .invalidProtobufEncoding from rfl]
      exact pkr_forget_cursor_gen_to_err E _ st s rest curBs.length hcur_pos hs_inv fun pa sa hpa hsa =>
        pkr_from_at_1bc E.base st pa sa (by omega) (by omega) (by omega) (by omega) (pkrSavedRegsX19_step hs.2)
    · have hlt6 : (key &&& 0x7#64) < 6#64 := by
        have hnot : ¬ (6#64 ≤ (key &&& 0x7#64)) := by simpa using hwt6
        rw [BitVec.lt_def]; rw [BitVec.le_def] at hnot
        change (key &&& 0x7#64).toNat < 6; change ¬ (6 ≤ (key &&& 0x7#64).toNat) at hnot; omega
      obtain ⟨wt, hwt_some, hwt_bv⟩ := wireType_ofNat_of_lt6 hlt6
      rw [key_and7_toNat] at hwt_some
      let tag32 : BitVec 32 := (key.truncate 32) >>> 3
      have htag_nat : tag32.toNat = key.toNat / 8 := lsr_w_3_toNat hlt32
      sym_step; rw [ubfm32_lsr3_eq key]; sym_branch htag0
      · have ht0 : tag32.toNat = 0 := (bv32_eq_ofNat_iff tag32 0 (by decide)).mp (by simpa [trunc32_ze64] using htag0)
        rw [decodeLoop_step_key_none PreKeyRecordStructure.mergeField hne (decodeKey_of_tag0 hdec hlt32 hwt_some (by omega)),
            show pkrResOfLoop none = .error .invalidProtobufEncoding from rfl]
        exact pkr_forget_cursor_gen_to_err E _ st s rest curBs.length hcur_pos hs_inv fun pa sa hpa hsa =>
          pkr_from_at_1c8 E.base st pa sa (by omega) (by omega) (by omega) (by omega) (pkrSavedRegsX19_step hs.2)
      · have ht_ne0 : tag32.toNat ≠ 0 := fun h0 =>
          (by simpa [trunc32_ze64] using htag0 : tag32 ≠ 0#32) ((bv32_eq_ofNat_iff tag32 0 (by decide)).mpr h0)
        have hloop_step := decodeLoop_step_key_some PreKeyRecordStructure.mergeField (st := st)
          (fun _ _ _ _ _ _ h => (pkr_mergeField_some_suffix h).1) (decodeKey_of_valid hdec hlt32 hwt_some (by omega) htag_nat)
        let resCur := pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField curBs.length st curBs)
        sym_steps; sym_branch htag3
        · have ht3 : tag32.toNat = 3 := (bv32_eq_ofNat_iff tag32 3 (by decide)).mp (by simpa [trunc32_ze64] using htag3)
          refine pkr_tag3_gen_at_120 E st s wt resCur rest curBs.length hrest_lt hrest_le hd_rest hs_inv
            (by dsimp only [resCur]; rw [hloop_step, ht3]; cases PreKeyRecordStructure.mergeField st 3 wt rest <;> rfl)
            (pkrSavedRegs_step hs) hwt_bv hih
        · have ht_ne3 : tag32.toNat ≠ 3 := fun h3 =>
            (by simpa [trunc32_ze64] using htag3 : tag32 ≠ 3#32) ((bv32_eq_ofNat_iff tag32 3 (by decide)).mpr h3)
          sym_steps; sym_branch htag2
          · have ht2 : tag32.toNat = 2 := (bv32_eq_ofNat_iff tag32 2 (by decide)).mp (by simpa [trunc32_ze64] using htag2)
            refine pkr_tag2_gen_at_50 E st s wt resCur rest curBs.length hrest_lt hrest_le hd_rest hs_inv
              (by dsimp only [resCur]; rw [hloop_step, ht2]; cases PreKeyRecordStructure.mergeField st 2 wt rest <;> rfl)
              (pkrSavedRegs_step hs) hwt_bv hih
          · have ht_ne2 : tag32.toNat ≠ 2 := fun h2 =>
              (by simpa [trunc32_ze64] using htag2 : tag32 ≠ 2#32) ((bv32_eq_ofNat_iff tag32 2 (by decide)).mpr h2)
            sym_steps; sym_branch htag_ne1
            · have ht_ne1 : tag32.toNat ≠ 1 := fun h1 =>
                (by simpa [trunc32_ze64] using htag_ne1 : tag32 ≠ 1#32) ((bv32_eq_ofNat_iff tag32 1 (by decide)).mpr h1)
              have hmf_skip : PreKeyRecordStructure.mergeField st tag32.toNat wt rest = skipUnknown st tag32.toNat wt rest := by
                unfold PreKeyRecordStructure.mergeField
                match hm : tag32.toNat with
                | 0 => exact absurd hm ht_ne0 | 1 => exact absurd hm ht_ne1
                | 2 => exact absurd hm ht_ne2 | 3 => exact absurd hm ht_ne3 | _ + 4 => rfl
              refine pkr_skip_gen_at_138 E st s wt tag32 resCur rest curBs.length hrest_lt hrest_le hd_rest hs_inv
                (by dsimp only [resCur]; rw [hloop_step, hmf_skip]; cases skipUnknown st tag32.toNat wt rest <;> rfl)
                (pkrSavedRegs_step hs) rfl hwt_bv hih
            · have ht1 : tag32.toNat = 1 := (bv32_eq_ofNat_iff tag32 1 (by decide)).mp (by simpa [trunc32_ze64] using htag_ne1)
              refine pkr_tag1_gen_at_108 E st s wt resCur rest curBs.length hrest_lt hrest_le hd_rest hs_inv
                (by dsimp only [resCur]; rw [hloop_step, ht1]; cases PreKeyRecordStructure.mergeField st 1 wt rest <;> rfl)
                (pkrSavedRegs_step hs) hwt_bv hih

theorem pkr_key_slice_gen_at_a0 {r : MachineRegs} (st : PreKeyRecordStructure) (s : E.B.State)
    (curBs : List (BitVec 8)) (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ E.base.bs.length)
    (hd_cur : curBs = E.base.bs.drop (E.base.bs.length - curBs.length))
    (hcond : ∃ hne : curBs ≠ [], 11 ≤ curBs.length ∨ (curBs.getLast hne).getLsbD 7 = false)
    (hs_inv : E.B.Inv s curBs.length) (hs : PkrSavedRegs E.base.rb r)
    (hx1 : r.x1 = E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - curBs.length))
    (hx2 : r.x2 = BitVec.ofNat 64 curBs.length)
    (hx21 : r.x21 = (E.base.rb.sp - 208#64) + 40#64) (hx22 : r.x22 = (E.base.rb.sp - 208#64) + 32#64)
    (hih : PkrGenLoopIH E curBs.length) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x0a0#64)
      (PkrLoopState E r s st curBs)
      (E.base.post (pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField curBs.length st curBs))) := by
  have hcode := E.base.hcode; have hsp208_al := E.base.hsp208_al; have hsp208_bd := E.base.hsp208_bd
  have hva4 := E.base.hpl.no_veneers preKeyRecordDeserializeAtom.id 0x0a4
  have hoff48 := (pkr_off_eq (E.base.rb.sp - 208#64)).2.1
  have hsret24_bd : (E.base.rb.sp - 208#64 + 112#64).toNat + 24 ≤ 2 ^ 64 := pkr_sp0_off_bd hsp208_bd (by decide)
  have hcur_bd := E.drop_bd hcur_le
  have hsplit := ptsTo_split_at_drop (dq := E.base.dqSlice) E.hs_bd hcur_le hd_cur
  let curPtr := E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - curBs.length)
  dsimp only [PkrLoopState, PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x1 := curPtr, x2 := BitVec.ofNat 64 curBs.length, x19 := E.base.rb.x8,
      x20 := (E.base.rb.sp - 208#64) + 48#64, x21 := (E.base.rb.sp - 208#64) + 40#64,
      x22 := (E.base.rb.sp - 208#64) + 32#64, x29 := (E.base.rb.sp - 208#64) + 160#64, sp := E.base.rb.sp - 208#64 } by
    rcases hs with ⟨h20, hsp, h29, h19, _⟩; cases r; dsimp at *; subst hx1 hx2 hx21 hx22 h20 hsp h29 h19; rfl]
  rw [hsplit, pkr_uninit_split (E.base.rb.sp - 208#64) 112 24 160 (by omega) (by omega)]; sym_steps
  have hpure_dvs : (E.base.rb.sp - 208#64 + 160#64) - 48#64 = E.base.rb.sp - 208#64 + 112#64 ∧
      curPtr = curPtr ∧ BitVec.ofNat 64 curBs.length = BitVec.ofNat 64 curBs.length ∧
      (E.base.rb.sp - 208#64 + 112#64).toNat + 24 ≤ 2 ^ 64 ∧ curPtr.toNat + curBs.length ≤ 2 ^ 64 :=
    ⟨hoff48, rfl, rfl, hsret24_bd, hcur_bd⟩
  sym_call (E.B.decode_varint_slice s curBs.length (E.base.rb.sp - 208#64 + 112#64) curPtr curBs
    hcur_pos rfl (by have := E.hbs_cap; omega) hcond hs_inv)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := pkrSavedRegs_after_call hs hcs_c
  have hm48_sret : ptsToUninit (E.base.rb.sp - 208#64 + 112#64) 48 =
      (ptsToUninit (E.base.rb.sp - 208#64 + 112#64) 8 ∗ ptsToUninit (E.base.rb.sp - 208#64 + 120#64) 8 ∗
       ptsToUninit (E.base.rb.sp - 208#64 + 128#64) 8 ∗ ptsToUninit (E.base.rb.sp - 208#64 + 136#64) 24) := by
    rw [pkr_uninit_split (E.base.rb.sp - 208#64) 112 8 160 (by omega) (by omega),
        pkr_uninit_split (E.base.rb.sp - 208#64) 120 8 160 (by omega) (by omega),
        pkr_uninit_split (E.base.rb.sp - 208#64) 128 8 160 (by omega) (by omega)]
  cases hdec : decodeVarint curBs with
  | some p =>
    obtain ⟨key, rest⟩ := p; dsimp only
    obtain ⟨k, hk1, hkle, hdrop_k⟩ := decodeVarintAux_suffix curBs 0 0 key rest hdec
    have hrest_le_cur : rest.length ≤ curBs.length := by rw [hdrop_k, List.length_drop]; omega
    obtain ⟨hrest_le, hd_rest⟩ := drop_chain hcur_le hd_cur hrest_le_cur (suffix_of_drop_k hkle hdrop_k).2
    sym_open_inv [ProstBufCursorOwn] as ⟨hc104, hc32, _⟩
    rw [show (E.base.rb.sp - 208#64 + 32#64) + 8#64 = E.base.rb.sp - 208#64 + 40#64 by rw [BitVec.add_assoc]; rfl]
    dsimp only [ptsToU64]; sym_steps; sym_branch hblo
    · exfalso
      have hlt_bv : BitVec.ofNat 64 curBs.length < BitVec.ofNat 64 (curBs.length - rest.length) := by simpa using hblo
      have := E.hbs_cap; unfold FILE_CAP at this
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlt_bv; omega
    · sym_step; sym_step; sym_step; sym_step; sym_step
      refine pkr_reaches_forget (E.base.rb.sp - 208#64 + 112#64) _ 8 rfl (by sep_frame; exact Entails.rfl) ?_
      refine pkr_reaches_forget (E.base.rb.sp - 208#64 + 120#64) _ 8 rfl (by sep_frame; exact Entails.rfl) ?_
      refine pkr_reaches_forget (E.base.rb.sp - 208#64 + 128#64) _ 8 rfl (by sep_frame; exact Entails.rfl) ?_
      have hptr_add : E.base.bs.length - curBs.length + (curBs.length - rest.length) = E.base.bs.length - rest.length := by omega
      have hlen_sub : BitVec.ofNat 64 curBs.length - BitVec.ofNat 64 (curBs.length - rest.length) = BitVec.ofNat 64 rest.length := by
        rw [bv64_ofNat_sub (by omega) (by have := E.hbs_cap; unfold FILE_CAP at this; omega)]; congr 1; omega
      apply reaches_perm_from_2nd
        (pkr_dispatch_gen_at_d4 E key st s curBs rest hcur_pos hcur_le hd_cur hdec hs_inv (pkrSavedRegs_step hs_c) rfl hih)
      dsimp only [PkrLoopState, PkrSavedArea]; rw [hm48_sret, hsplit, hptr_add, hlen_sub]
      sep_rw [pkr_cur_pack (E.base.rb.sp - 208#64) _ rest hc104 hc32 (E.drop_bd hrest_le)]; sep_frame
  | none =>
    dsimp only; sym_open_inv as ⟨boxPtr, pad8, pa, sa, hpad8, hpa_le, hsa_le⟩
    sym_open_inv [ProstBufCursorOwn] as ⟨_, _, _⟩
    rw [show (E.base.rb.sp - 208#64 + 32#64) + 8#64 = E.base.rb.sp - 208#64 + 40#64 by rw [BitVec.add_assoc]; rfl]
    dsimp only [ptsToU64]
    refine Reaches.mono_pre (by sep_rw [prostDecodeErr0Own_to_box4 E.base.m.Block boxPtr]; exact Entails.rfl) ?_
    sym_step; sym_step; sym_step; sym_step
    rw [decodeLoop_step_key_none PreKeyRecordStructure.mergeField (List.ne_nil_of_length_pos (by omega)) (by simp [decodeKey, hdec]),
        show pkrResOfLoop none = .error .invalidProtobufEncoding from rfl]
    refine pkr_forget_cur3 (E.base.rb.sp - 208#64) _ _ hsp208_bd (by sep_frame; exact Entails.rfl) ?_
    refine pkr_reaches_forget (E.base.rb.sp - 208#64 + 112#64) _ 8 rfl (by sep_frame; exact Entails.rfl) ?_
    refine pkr_reaches_forget (E.base.rb.sp - 208#64 + 120#64) _ 8 rfl (by sep_frame; exact Entails.rfl) ?_
    refine pkr_reaches_forget (E.base.rb.sp - 208#64 + 128#64) pad8 8 hpad8 (by sep_frame; exact Entails.rfl) ?_
    apply reaches_perm_from_2nd (pkr_err_at_1e0 E.base boxPtr st pa sa hpa_le hsa_le (pkrSavedRegsX19_step hs_c.2) rfl)
    dsimp only [PkrSavedArea]
    rw [pkr_uninit_split (E.base.rb.sp - 208#64) 104 8 160 (by omega) (by omega), hm48_sret, hsplit]
    sep_rw [pkrGenFieldsOwn_to_own E.B (E.base.rb.sp - 208#64) s st]; sep_frame

theorem pkr_key_slow_gen_at_150 {r : MachineRegs} (st : PreKeyRecordStructure) (s : E.B.State)
    (curBs : List (BitVec 8)) (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ E.base.bs.length)
    (hd_cur : curBs = E.base.bs.drop (E.base.bs.length - curBs.length))
    (hs_inv : E.B.Inv s curBs.length) (hs : PkrSavedRegs E.base.rb r) (hih : PkrGenLoopIH E curBs.length) :
    Reaches onExit (pl.atomAddr preKeyRecordDeserializeAtom.id + 0x150#64)
      (PkrLoopState E r s st curBs)
      (E.base.post (pkrResOfLoop (decodeFieldsLoop PreKeyRecordStructure.mergeField curBs.length st curBs))) := by
  have hcode := E.base.hcode; have hsp208_al := E.base.hsp208_al; have hsp208_bd := E.base.hsp208_bd
  have hv154 := E.base.hpl.no_veneers preKeyRecordDeserializeAtom.id 0x154
  have hoff56 := (pkr_off_eq (E.base.rb.sp - 208#64)).1
  have hsplit := ptsTo_split_at_drop (dq := E.base.dqSlice) E.hs_bd hcur_le hd_cur
  let curPtr := E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - curBs.length)
  dsimp only [PkrLoopState, PkrSavedArea]
  conv => arg 3; arg 2; arg 1; rw [pkr_regs_full hs]
  sym_open_inv [ProstBufCursorOwn] as ⟨hc104, hc32, hcData⟩
  rw [hsplit]; sym_steps
  have hpure_sl : (E.base.rb.sp - 208#64 + 160#64) - 56#64 = E.base.rb.sp - 208#64 + 104#64 ∧
      curPtr.toNat + curBs.length ≤ 2 ^ 64 := ⟨hoff56, hcData⟩
  have hslice_pack : (ptsToU64 (E.base.rb.sp - 208#64 + 32#64) .full curPtr ∗
      ptsToU64 (E.base.rb.sp - 208#64 + 32#64 + 8#64) .full (BitVec.ofNat 64 curBs.length)) ⊢
      SliceRefOwn (E.base.rb.sp - 208#64 + 32#64) curPtr curBs.length := Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hslice_pack]; exact Entails.rfl) ?_
  sym_call (E.B.decode_varint_slow s curBs.length (E.base.rb.sp - 208#64 + 104#64)
    (E.base.rb.sp - 208#64 + 32#64) curPtr curBs hcur_pos rfl (by have := E.hbs_cap; omega) hs_inv)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := pkrSavedRegs_after_call hs hcs_c
  dsimp only [SliceRefOwn]
  cases hvs : varintSlow curBs with
  | some p =>
    obtain ⟨key, k⟩ := p; dsimp only; sym_open_inv as ⟨hx0_0, hx1_key⟩
    obtain ⟨hk1, hkle, hdec⟩ := (varintSlow_some_iff curBs key k).mp hvs
    let rest := curBs.drop k
    have hrest_len : rest.length = curBs.length - k := List.length_drop
    have hrest_le_cur : rest.length ≤ curBs.length := by rw [hrest_len]; omega
    obtain ⟨hrest_le, hd_rest⟩ := drop_chain hcur_le hd_cur hrest_le_cur (suffix_of_drop_k hkle rfl).2
    have hptr_eq : curPtr + BitVec.ofNat 64 k = E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - rest.length) := by
      dsimp only [curPtr]; rw [show k = curBs.length - rest.length by rw [hrest_len]; omega]
      exact cursor_chain_ptr E.base.slicePtr (nextLen := rest.length)
        (by have := E.hbs_cap; unfold FILE_CAP at this; omega) hcur_le hrest_le_cur
    rw [hx0_0, hx1_key]; sym_step; sym_step; sym_step
    apply reaches_perm_from_2nd
      (pkr_dispatch_gen_at_d4 E key st s curBs rest hcur_pos hcur_le hd_cur hdec hs_inv (pkrSavedRegs_step hs_c) rfl hih)
    dsimp only [PkrLoopState, PkrSavedArea]; rw [hsplit, hptr_eq, ← hrest_len]
    have hcur_pack :
        (ptsToU64 (E.base.rb.sp - 208#64 + 104#64) .full (E.base.rb.sp - 208#64 + 32#64) ∗
         ptsToU64 (E.base.rb.sp - 208#64 + 32#64) .full (E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - rest.length)) ∗
         ptsToU64 (E.base.rb.sp - 208#64 + 32#64 + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢
        ProstBufCursorOwn (E.base.rb.sp - 208#64 + 104#64) (E.base.rb.sp - 208#64 + 32#64)
          (E.base.slicePtr + BitVec.ofNat 64 (E.base.bs.length - rest.length)) rest :=
      pure_sepConj_intro_left ⟨hc104, hc32, E.drop_bd hrest_le⟩ Entails.rfl
    sep_rw [hcur_pack]; sep_frame
  | none =>
    dsimp only; sym_open_inv as ⟨padBs, pa, sa, hx0_1, hpad40, hpa_le, hsa_le⟩
    refine Reaches.mono_pre (by
      sep_rw [prostDecodeErrInner_to_box4 E.base.m.Block (callRetRegs hcs_c).x1 (c := 0) []
        (prostKindNonOwning_of_word padBs hpad40 (k := 1) (by decide) rfl) (by decide)]; exact Entails.rfl) ?_
    rw [hx0_1, show (E.base.rb.sp - 208#64 + 32#64) + 8#64 = E.base.rb.sp - 208#64 + 40#64 by rw [BitVec.add_assoc]; rfl]
    dsimp only [ptsToU64]; sym_step; sym_step; sym_step; sym_step
    rw [decodeLoop_step_key_none PreKeyRecordStructure.mergeField (List.ne_nil_of_length_pos (by omega))
          (by simp [decodeKey, decodeVarint_none_of_varintSlow_none hvs]),
        show pkrResOfLoop none = .error .invalidProtobufEncoding from rfl]
    refine pkr_forget_cur3 (E.base.rb.sp - 208#64) _ _ hsp208_bd (by sep_frame; exact Entails.rfl) ?_
    apply reaches_perm_from_2nd (pkr_err_at_1e0 E.base _ st pa sa hpa_le hsa_le (pkrSavedRegsX19_step hs_c.2) rfl)
    dsimp only [PkrSavedArea]
    rw [pkr_uninit_split (E.base.rb.sp - 208#64) 104 8 160 (by omega) (by omega), hsplit]
    sep_rw [pkrGenFieldsOwn_to_own E.B (E.base.rb.sp - 208#64) s st]; sep_frame

end LoopBody

end LibsignalBinary.Proofs.Protocol.CodecsPreKey6
