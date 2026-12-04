/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import

/-!
# Sub-Slice `prost` Adapters for `PreKeySignalMessage::try_from` (`Protocol.CodecsPksm2b`)

Lifts `decode_varint_slice`, `decode_varint_slow`, `int32::merge`, `bytes::merge`, and `skip_field`
onto suffix sub-slices of `protoBs` (`protoBs.length < 2 ^ 32`) for `P028`
(`PreKeySignalMessage::try_from`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm2b

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved StackBelow regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full bupd_frame_r sepConj_assoc
  sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_mono
  sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint skipField recursionLimit mergeBytes mergeUint32
)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProstKindNonOwning ProstDecodeErrorInnerOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  SliceRefOwn invalidVarintKindWord DecodeVarintSlowPost decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  decodeVarintSliceAtom prostInt32MergeAtom prostBytesMergeVecAtom prostSkipFieldAtom
  ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
  bytesMergeStepPhys prostBytesMergeSubStack mergeVarintField
  decodeVarintSliceSpec prostInt32MergeSpec prostBytesMergeVecSpec prostSkipFieldSpec
  ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  smStepPhys smStepSlots
  decodeVarintAux_suffix varintSlow_some_iff decodeVarint_none_of_varintSlow_none
  drop_chain suffix_of_drop_k mergeBytes_some_suffix skipField_some_suffix
  prostKindNonOwning_of_word
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (bytesMergeStepPhys_mono)

/-! ## 1. Sub-Slice Pointer, Spatial Extraction, & `prost` Primitive Adapters -/

@[expose] def DecodeVarintSlowOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop :=
  ∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
          m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))

theorem sub_ptr_bound {dataPtr : BitVec 64} {bsLen curLen : Nat}
    (hbs : bsLen < 2 ^ 64) (hbnd : dataPtr.toNat + bsLen ≤ 2 ^ 64) (hle : curLen ≤ bsLen) :
    (dataPtr + BitVec.ofNat 64 (bsLen - curLen)).toNat + curLen ≤ 2 ^ 64 := by
  have hlt : bsLen - curLen < 2 ^ 64 := by omega
  by_cases hc0 : curLen = 0
  · subst hc0; simp only [Nat.add_zero]; exact Nat.le_of_lt (dataPtr + _).isLt
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (by omega : dataPtr.toNat + (bsLen - curLen) < 2 ^ 64)]
    omega

theorem cursor_chain_ptr (dataPtr : BitVec 64) {bsLen curLen nextLen : Nat}
    (hbs : bsLen < 2 ^ 64) (h1 : curLen ≤ bsLen) (h2 : nextLen ≤ curLen) :
    dataPtr + BitVec.ofNat 64 (bsLen - curLen) + BitVec.ofNat 64 (curLen - nextLen) =
      dataPtr + BitVec.ofNat 64 (bsLen - nextLen) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem ptsTo_split_at_drop {dataPtr : BitVec 64} {dq : Dfrac} {bs cur : List (BitVec 8)}
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64) (hle : cur.length ≤ bs.length)
    (hdrop : cur = bs.drop (bs.length - cur.length)) :
    ptsTo dataPtr dq bs =
      (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq cur) := by
  have hcat : bs = bs.take (bs.length - cur.length) ++ cur := by
    have ht := (List.take_append_drop (bs.length - cur.length) bs).symm; rwa [← hdrop] at ht
  have htl : (bs.take (bs.length - cur.length)).length = bs.length - cur.length := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  conv => lhs; rw [hcat]
  rw [ptsTo_append (by rw [htl]; omega), htl]

theorem ptsToU64_pair_eq (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 a).length = 8 by simp [leBytes64]]; rfl

theorem reaches_with_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rCur : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ rNow : MachineRegs, rNow = rCur → Reaches onExit pc (ctx ∗ regsOwn rNow ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rCur ∗ Rest) post := hk rCur rfl

theorem reaches_sep_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (Q : Prop) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ⌜Q⌝ ∗ F) (hk : Q → Reaches onExit pc F post) :
    Reaches onExit pc P post := Reaches.mono_pre hextract (Reaches.pure_left hk)

theorem reaches_sep_exists {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (body : α → SepProp) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ Carbon.sepExists body ∗ F)
    (hk : ∀ x, Reaches onExit pc (body x ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hextract ?_; rw [sepExists_sepConj_left]; exact Reaches.exists_left hk

theorem reaches_forget_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    (hlen : bs.length = len) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ptsTo addr .full bs ∗ F)
    (hk : Reaches onExit pc (ptsToUninit addr len ∗ F) post) :
    Reaches onExit pc P post := by
  have hu : ptsTo addr .full bs ⊢ |==> ptsToUninit addr len := by
    rw [← hlen]; exact ptsTo_uninit_of_full addr bs
  exact Reaches.mono_pre hextract
    (Reaches.bupd_left (Entails.trans (sepConj_mono_left F hu) (bupd_frame_r _ F)) hk)

theorem reaches_materialize_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ptsToUninit addr len ∗ F)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ F) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hextract (Reaches.materialize_uninit addr len hk)

theorem reaches_forget_sliceRef {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (slicePtr dPtr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ SliceRefOwn slicePtr dPtr len ∗ F)
    (hk : Reaches onExit pc (ptsToUninit slicePtr 16 ∗ F) post) :
    Reaches onExit pc P post :=
  reaches_forget_any slicePtr (leBytes64 dPtr ++ leBytes64 (BitVec.ofNat 64 len)) 16
    (by simp [leBytes64])
    (Entails.trans hextract (sepConj_mono_left F
      (Entails.of_eq (ptsToU64_pair_eq slicePtr dPtr (BitVec.ofNat 64 len)).symm))) hk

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
    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_frame) hk)

theorem reaches_err0_nz {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {P F : SepProp} (boxPtr : BitVec 64)
    {post : BitVec 64 → SepProp} (hextract : P ⊢ ProstDecodeErr0Own block boxPtr ∗ F)
    (hk : boxPtr ≠ 0#64 → Reaches onExit pc (ProstDecodeErr0Own block boxPtr ∗ F) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hextract (sepConj_mono_left F (prostDecodeErr0Own_peek_nz block boxPtr))) ?_
  rw [sepConj_assoc]; exact Reaches.pure_left hk

theorem reaches_pre_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {P : Prop} {Rest : SepProp}
    {post : BitVec 64 → SepProp}
    (h : P → Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜P⌝ ∗ Rest)) post := by
  rw [show (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜P⌝ ∗ Rest)) =
      (⌜P⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ Rest)) by sep_perm]
  exact Reaches.pure_left h

private theorem abi_conseq_framed {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {rb : MachineRegs} {cap : Nat}
    {Pre' : SepProp} {Post' : MachineRegs → SepProp} (pref : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hle : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hpre : Pre' ⊢ spec.pre rb ∗ pref) (hpost : ∀ rb', spec.post rb rb' ∗ pref ⊢ Post' rb') :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ Pre')
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ Post' rb') :=
  Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre)))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb')))))
    (AbiCallOk.frame pref hok rb cap hsp hle)

/-! ## 2. Sub-Slice `prost` Primitive Specs & Proofs -/

@[expose] def pksmSubDecodeVarintSliceSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 80 + 32 + m.mallocStackNeed
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0 = sretPtr ∧ rb.x1 = curPtr ∧ rb.x2 = BitVec.ofNat 64 cur.length ∧
      (∃ hne : cur ≠ [], 11 ≤ cur.length ∨ (cur.getLast hne).getLsbD 7 = false) ∧
      cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length < 2 ^ 32 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    match decodeVarint cur with
    | some (val, cur') =>
      ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full val ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (cur.length - cur'.length)) ∗
      ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
    | none =>
      ∃ₛ boxPtr : BitVec 64, ∃ₛ pad8 : List (BitVec 8),
        ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64⌝ ∗
        ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full boxPtr ∗
        ptsTo (sretPtr + 16#64) .full pad8 ∗ ProstDecodeErr0Own m.Block boxPtr ∗
        ptsTo dataPtr dq bs ∗
        m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

@[simp] theorem pksmSubDecodeVarintSliceSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (pksmSubDecodeVarintSliceSpec m sretPtr dataPtr dq bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cur <;> rfl⟩

@[simp] theorem pksmSubDecodeVarintSliceSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (pksmSubDecodeVarintSliceSpec m sretPtr dataPtr dq bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cur <;> rfl⟩

theorem pksm_sub_decode_varint_slice_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (pksmSubDecodeVarintSliceSpec m sretPtr dataPtr dq bs cur pa sa) := by
  let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
  let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
  intro rb cap hsp hle
  unfold pksmSubDecodeVarintSliceSpec at hle ⊢; dsimp only at hle ⊢
  refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hcond, hcur_le, hdrop, hbs32, hsret, hbnd, hpa, hsa⟩ => ?_
  have hbs64 : bs.length < 2 ^ 64 := Nat.lt_trans hbs32 (by decide)
  have hcur64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs64
  have hcur_bd := sub_ptr_bound hbs64 hbnd hcur_le
  have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
  refine abi_conseq_framed pref hsp hle
    (hprost.decode_varint_slice_ok sretPtr curPtr dq cur pa sa) ?_ (fun _ => ?_)
  · dsimp only [decodeVarintSliceSpec, pref]; rw [hsplit]
    rw [show (ptsToUninit sretPtr 24 ∗ (pref ∗ ptsTo curPtr dq cur) ∗ m.Heap pa sa) =
      ((ptsToUninit sretPtr 24 ∗ ptsTo curPtr dq cur ∗ m.Heap pa sa) ∗ pref) by sep_perm]
    exact sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨hx0, hx1, hx2, hcond, hcur64, hsret, hcur_bd, hpa, hsa⟩ Entails.rfl)
  · dsimp only [decodeVarintSliceSpec, pref]
    cases decodeVarint cur with
    | some p => rcases p with ⟨_, _⟩; dsimp only [curPtr]; rw [hsplit]; sep_frame
    | none =>
      rw [sepExists_sepConj_left]; refine sepExists_mono fun boxPtr => ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun pad8 => ?_
      simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun hpad => ?_
      rw [show (ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full boxPtr ∗
          ptsTo (sretPtr + 16#64) .full pad8 ∗ ProstDecodeErr0Own m.Block boxPtr ∗
          ptsTo curPtr dq cur ∗ m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗ pref) =
          (ProstDecodeErr0Own m.Block boxPtr ∗ ptsToU64 sretPtr .full 1#64 ∗
            ptsToU64 (sretPtr + 8#64) .full boxPtr ∗ ptsTo (sretPtr + 16#64) .full pad8 ∗
            (pref ∗ ptsTo curPtr dq cur) ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) by sep_perm, ← hsplit]
      refine Entails.trans (sepConj_mono_left _ (prostDecodeErr0Own_peek_nz m.Block boxPtr)) ?_
      simp only [sepConj_assoc]
      exact pure_sepConj_elim_left fun hnz => pure_sepConj_intro_left ⟨hpad, hnz⟩ (by sep_frame)

@[expose] def pksmSubDecodeVarintSlowSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 96 + m.mallocStackNeed
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0 = bufPtrPtr ∧ cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length < 2 ^ 32 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    match decodeVarint cur with
    | some (val, cur') =>
      ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val ∧
        cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
    | none =>
      ⌜rb'.x0 = 1#64 ∧ rb'.x1 ≠ 0#64⌝ ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 (min 10 cur.length))
        (cur.length - min 10 cur.length) ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block rb'.x1 ∗
      m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

@[simp] theorem pksmSubDecodeVarintSlowSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (pksmSubDecodeVarintSlowSpec m bufPtrPtr slicePtr dataPtr dq bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cur <;> rfl⟩

@[simp] theorem pksmSubDecodeVarintSlowSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (pksmSubDecodeVarintSlowSpec m bufPtrPtr slicePtr dataPtr dq bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cur <;> rfl⟩

theorem pksm_sub_decode_varint_slow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hslow : DecodeVarintSlowOk ctx m)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (pksmSubDecodeVarintSlowSpec m bufPtrPtr slicePtr dataPtr dq bs cur pa sa) := by
  let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
  let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
  intro rb cap hsp hle
  unfold pksmSubDecodeVarintSlowSpec at hle ⊢; dsimp only at hle ⊢
  refine reaches_pre_pure fun ⟨hx0, hcur_le, hdrop, hbs32, hbnd, hpa, hsa⟩ => ?_
  unfold ProstBufCursorOwn; simp only [sepConj_assoc]
  refine reaches_pre_pure fun ⟨hbp8, hsl16, hcur_bd⟩ => ?_
  have hbs64 : bs.length < 2 ^ 64 := Nat.lt_trans hbs32 (by decide)
  have hcur64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs64
  have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
  refine abi_conseq_framed pref hsp hle
    (hslow bufPtrPtr slicePtr curPtr .full dq cur pa sa) ?_ (fun rb' => ?_)
  · unfold decodeVarintSlowCallSpec SliceRefOwn; dsimp only [pref]; rw [hsplit]
    rw [show (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗
        (pref ∗ ptsTo curPtr dq cur) ∗ m.Heap pa sa) =
        ((ptsToU64 bufPtrPtr .full slicePtr ∗
          (ptsToU64 slicePtr .full curPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ∗
          ptsTo curPtr dq cur ∗ m.Heap pa sa) ∗ pref) by sep_perm]
    refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hx0, hcur64, hcur_bd⟩ ?_)
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl)))
  · unfold decodeVarintSlowCallSpec DecodeVarintSlowPost; dsimp only [pref]
    cases hvs : varintSlow cur with
    | some p =>
      rcases p with ⟨val, k⟩
      obtain ⟨_, hkl, hd⟩ := (varintSlow_some_iff cur val k).mp hvs
      rw [hd]; dsimp only [SliceRefOwn]
      let cur' := cur.drop k
      obtain ⟨hc'_le, hc'_drop⟩ := suffix_of_drop_k hkl (rfl : cur' = cur.drop k)
      obtain ⟨hbs'_le, hbs'_drop⟩ := drop_chain hcur_le hdrop hc'_le hc'_drop
      have hk_eq : k = cur.length - cur'.length := by dsimp [cur']; rw [List.length_drop]; omega
      have hptr_eq : curPtr + BitVec.ofNat 64 k =
          dataPtr + BitVec.ofNat 64 (bs.length - cur'.length) := by
        dsimp only [curPtr]; rw [hk_eq]; exact cursor_chain_ptr dataPtr hbs64 hcur_le hc'_le
      have hlen_eq : cur.length - k = cur'.length := by dsimp [cur']; rw [List.length_drop]
      have hbd' := sub_ptr_bound hbs64 hbnd hbs'_le
      dsimp only [cur'] at hk_eq hptr_eq hlen_eq hbs'_le hbs'_drop hbd'
      rw [hptr_eq, hlen_eq]; simp only [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
      rw [show (ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (cur.drop k).length)) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (cur.drop k).length) ∗ ptsTo curPtr dq cur ∗
          ⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa ∗ pref) =
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
           (ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (cur.drop k).length)) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (cur.drop k).length) ∗
            (pref ∗ ptsTo curPtr dq cur) ∗ m.Heap pa sa)) by sep_perm]
      refine pure_sepConj_elim_left fun _ => ?_; rw [← hsplit]
      exact pure_sepConj_intro_left ⟨hr0, hr1, hbs'_le, hbs'_drop⟩
        (pure_sepConj_intro_left ⟨hbp8, hsl16, hbd'⟩ (by sep_frame))
    | none =>
      rw [decodeVarint_none_of_varintSlow_none hvs]; dsimp only
      simp only [sepConj_assoc, sepExists_sepConj_right, sepExists_sepConj_left]
      refine sepExists_elim fun padBs => ?_
      rw [show (ptsToU64 bufPtrPtr .full slicePtr ∗
          SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 (min 10 cur.length)) (cur.length - min 10 cur.length) ∗
          ptsTo curPtr dq cur ∗ ⌜rb'.x0 = 1#64 ∧ padBs.length = 40⌝ ∗
          ProstDecodeErrorInnerOwn m.Block rb'.x1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗ pref) =
          (⌜rb'.x0 = 1#64 ∧ padBs.length = 40⌝ ∗
           ProstDecodeErrorInnerOwn m.Block rb'.x1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ∗
           ptsToU64 bufPtrPtr .full slicePtr ∗
           SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 (min 10 cur.length)) (cur.length - min 10 cur.length) ∗
           (pref ∗ ptsTo curPtr dq cur) ∗
           m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) by sep_perm, ← hsplit]
      refine pure_sepConj_elim_left fun ⟨hr0, hpad⟩ => ?_
      have hkind := prostKindNonOwning_of_word (k := 1) padBs hpad (by decide) rfl
      have herr_nz : ProstDecodeErrorInnerOwn m.Block rb'.x1
          (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ⊢
          ⌜rb'.x1 ≠ 0#64⌝ ∗ ProstDecodeErr0Own m.Block rb'.x1 :=
        Entails.trans (Entails.trans (pure_sepConj_intro_left hkind Entails.rfl)
          (sepExists_intro (fun kb => ⌜ProstKindNonOwning kb⌝ ∗
            ProstDecodeErrorInnerOwn m.Block rb'.x1 kb 0 []) _))
          (prostDecodeErr0Own_peek_nz m.Block rb'.x1)
      refine Entails.trans (sepConj_mono_left _ herr_nz) ?_
      simp only [sepConj_assoc]
      exact pure_sepConj_elim_left fun hnz =>
        pure_sepConj_intro_left ⟨hr0, hnz⟩ (by dsimp only [curPtr]; sep_frame)

private theorem mergeVarintField_eq_mergeUint32 (wt : WireType) (cur : List (BitVec 8)) :
    (mergeVarintField wt cur).map (fun (v, r) => (v.truncate 32, r)) = mergeUint32 wt cur := by
  unfold mergeVarintField mergeUint32; cases wt <;> simp [BitVec.truncate]
  cases decodeVarint cur <;> rfl

@[expose] def pksmSubInt32MergeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldVal : BitVec 32) (bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 192 + m.mallocStackNeed
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = valPtr ∧ rb.x2 = bufPtrPtr ∧
      valPtr.toNat + 4 ≤ 2 ^ 64 ∧ cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length < 2 ^ 32 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    ptsToU32 valPtr .full oldVal ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeUint32 wt cur with
    | some (v, cur') =>
      ⌜rb'.x0 = 0#64 ∧ cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
      ptsToU32 valPtr .full v ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
    | none =>
      ptsToU32 valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block rb'.x0 ∗
      m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

@[simp] theorem pksmSubInt32MergeSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldVal : BitVec 32) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (pksmSubInt32MergeSpec m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeUint32 wt cur <;> rfl⟩

@[simp] theorem pksmSubInt32MergeSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldVal : BitVec 32) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (pksmSubInt32MergeSpec m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeUint32 wt cur <;> rfl⟩

theorem pksm_sub_int32_merge_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hprost : ProtocolProstPrimitives onExit pl ctx m) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldVal : BitVec 32) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr prostInt32MergeAtom.id) ctx
      (pksmSubInt32MergeSpec m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa) := by
  let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
  let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
  intro rb cap hsp hle
  unfold pksmSubInt32MergeSpec at hle ⊢; dsimp only at hle ⊢
  refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hval4, hcur_le, hdrop, hbs32, hbnd, hpa, hsa⟩ => ?_
  have hbs64 : bs.length < 2 ^ 64 := Nat.lt_trans hbs32 (by decide)
  have hcur64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs64
  have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
  refine abi_conseq_framed pref hsp hle
    (hprost.int32_merge_ok wt valPtr bufPtrPtr slicePtr curPtr dq oldVal cur pa sa) ?_ (fun _ => ?_)
  · dsimp only [prostInt32MergeSpec, pref]; rw [hsplit]
    rw [show (ptsToU32 valPtr .full oldVal ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
        (pref ∗ ptsTo curPtr dq cur) ∗ m.Heap pa sa) =
        ((ptsToU32 valPtr .full oldVal ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
          ptsTo curPtr dq cur ∗ m.Heap pa sa) ∗ pref) by sep_perm]
    exact sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨hx0, hx1, hx2, hval4, hcur64, hpa, hsa⟩ Entails.rfl)
  · rw [← mergeVarintField_eq_mergeUint32 wt cur]
    unfold prostInt32MergeSpec; dsimp only [pref]
    cases hm : mergeVarintField wt cur with
    | some p =>
      rcases p with ⟨val, cur'⟩; simp only [Option.map, sepConj_assoc]
      have hwt_v : wt = .varint := by
        unfold mergeVarintField at hm; by_cases h : wt == .varint
        · exact beq_iff_eq.mp h
        · simp [h] at hm
      subst hwt_v; unfold mergeVarintField at hm; simp only [beq_self_eq_true, ite_true] at hm
      obtain ⟨k, _, hkl, hc'⟩ := decodeVarintAux_suffix cur 0 0 val cur' hm
      obtain ⟨hc'_le, hc'_drop⟩ := suffix_of_drop_k hkl hc'
      obtain ⟨hbs'_le, hbs'_drop⟩ := drop_chain hcur_le hdrop hc'_le hc'_drop
      rw [show curPtr + BitVec.ofNat 64 (cur.length - cur'.length) =
            dataPtr + BitVec.ofNat 64 (bs.length - cur'.length) from
          cursor_chain_ptr dataPtr hbs64 hcur_le hc'_le]
      refine pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left ⟨hr0, hbs'_le, hbs'_drop⟩ ?_
      rw [hsplit]; dsimp only [curPtr, BitVec.truncate]; sep_frame
    | none => simp only [Option.map]; rw [hsplit]; dsimp only [curPtr]; sep_frame

@[expose] def pksmSubBytesMergeVecSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldBs bs cur : List (BitVec 8)) (bsMax physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + prostBytesMergeSubStack m
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ bsMax ∧ bsMax < 2 ^ 32 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      smStepPhys bsMax ≤ physAvail ∧ smStepSlots ≤ slotsAvail⌝ ∗
    RustVecU8Own m.Block vecPtr .full oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeBytes wt cur with
    | some (valBs, cur') =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 0#64 ∧ physAvail - smStepPhys bsMax ≤ pa ∧ slotsAvail - smStepSlots ≤ sa ∧
          cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
        RustVecU8Own m.Block vecPtr .full valBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
        ptsTo dataPtr dq bs ∗ m.Heap pa sa
    | none =>
      ∃ₛ pa sa : Nat,
        ⌜mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa ∧
          physAvail - smStepPhys bsMax ≤ pa - mallocPhysCost 128 ∧
          slotsAvail - smStepSlots ≤ sa - mallocSlotsCost 128⌝ ∗
        RustVecU8Own m.Block vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block rb'.x0 ∗ m.Heap pa sa

@[simp] theorem pksmSubBytesMergeVecSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldBs bs cur : List (BitVec 8)) (bsMax pa sa : Nat) :
    (pksmSubBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur bsMax pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeBytes wt cur <;> rfl⟩

@[simp] theorem pksmSubBytesMergeVecSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldBs bs cur : List (BitVec 8)) (bsMax pa sa : Nat) :
    (pksmSubBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur bsMax pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeBytes wt cur <;> rfl⟩

theorem pksm_sub_bytes_merge_vec_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hprost : ProtocolProstPrimitives onExit pl ctx m) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldBs bs cur : List (BitVec 8)) (bsMax pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (pksmSubBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur bsMax pa sa) := by
  let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
  let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
  intro rb cap hsp hle
  unfold pksmSubBytesMergeVecSpec at hle ⊢; dsimp only at hle ⊢
  refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hcur_le, hdrop, hbs_max, hmax32, hbnd, hpa, hsa⟩ => ?_
  have hbs64 : bs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hbs_max (Nat.lt_trans hmax32 (by decide))
  have hcur62 : cur.length < 2 ^ 62 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hcur_le hbs_max) (Nat.lt_trans hmax32 (by decide))
  have hmax_req : Nat.max 72 (2 * cur.length) ≤ MAX_MALLOC_REQ := by
    unfold MAX_MALLOC_REQ; simp only [Nat.max_def]; split <;> omega
  have hm2 : Nat.max 72 (2 * cur.length) ≤ Nat.max 72 (2 * bsMax) := by
    simp only [Nat.max_def]; split <;> split <;> omega
  have hstep_le := bytesMergeStepPhys_mono hm2
  have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
  unfold smStepPhys at hpa; unfold smStepSlots at hsa
  refine abi_conseq_framed pref hsp hle
    (hprost.bytes_merge_vec_ok wt vecPtr bufPtrPtr slicePtr curPtr dq oldBs cur pa sa) ?_ (fun _ => ?_)
  · dsimp only [prostBytesMergeVecSpec, pref]; rw [hsplit]
    rw [show (RustVecU8Own m.Block vecPtr .full oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
        (pref ∗ ptsTo curPtr dq cur) ∗ m.Heap pa sa) =
        ((RustVecU8Own m.Block vecPtr .full oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
          ptsTo curPtr dq cur ∗ m.Heap pa sa) ∗ pref) by sep_perm]
    exact sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨hx0, hx1, hx2, hcur62, hmax_req, by omega, by omega⟩ Entails.rfl)
  · unfold prostBytesMergeVecSpec smStepPhys smStepSlots; dsimp only [pref]
    cases hm : mergeBytes wt cur with
    | some p =>
      rcases p with ⟨valBs, cur'⟩; dsimp only
      obtain ⟨_, hc'_le, hc'_drop⟩ := mergeBytes_some_suffix hm
      obtain ⟨hbs'_le, hbs'_drop⟩ := drop_chain hcur_le hdrop hc'_le hc'_drop
      rw [show curPtr + BitVec.ofNat 64 (cur.length - cur'.length) =
            dataPtr + BitVec.ofNat 64 (bs.length - cur'.length) from
          cursor_chain_ptr dataPtr hbs64 hcur_le hc'_le]
      rw [sepExists_sepConj_left]; refine sepExists_mono fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun sa' => ?_
      simp only [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hr0, hp', hs'⟩ =>
        pure_sepConj_intro_left ⟨hr0, by omega, by omega, hbs'_le, hbs'_drop⟩ ?_
      rw [hsplit]; dsimp only [curPtr]; sep_frame
    | none =>
      rw [sepExists_sepConj_left]; refine sepExists_mono fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun sa' => ?_
      simp only [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hp', hs'⟩ =>
        pure_sepConj_intro_left ⟨by omega, by omega, by omega, by omega⟩ ?_
      rw [hsplit]; dsimp only [curPtr]; sep_frame

@[expose] def pksmSubSkipFieldSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (tag : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 96 * (recursionLimit + 1) + 192 + m.mallocStackNeed
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1.truncate 32 = BitVec.ofNat 32 tag ∧
      rb.x2 = bufPtrPtr ∧ rb.x3.truncate 32 = BitVec.ofNat 32 recursionLimit ∧
      tag < 2 ^ 29 ∧ cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length < 2 ^ 32 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match skipField (2 * cur.length + 2) recursionLimit tag wt cur with
    | some cur' =>
      ⌜rb'.x0 = 0#64 ∧ cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
    | none =>
      ⌜rb'.x0 ≠ 0#64⌝ ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block rb'.x0 ∗
      m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

@[simp] theorem pksmSubSkipFieldSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (tag : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (pksmSubSkipFieldSpec m wt tag bufPtrPtr slicePtr dataPtr dq bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases skipField (2 * cur.length + 2) recursionLimit tag wt cur <;> rfl⟩

@[simp] theorem pksmSubSkipFieldSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (tag : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (pksmSubSkipFieldSpec m wt tag bufPtrPtr slicePtr dataPtr dq bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases skipField (2 * cur.length + 2) recursionLimit tag wt cur <;> rfl⟩

theorem pksm_sub_skip_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hprost : ProtocolProstPrimitives onExit pl ctx m) (wt : WireType) (tag : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (pksmSubSkipFieldSpec m wt tag bufPtrPtr slicePtr dataPtr dq bs cur pa sa) := by
  let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
  let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
  intro rb cap hsp hle
  unfold pksmSubSkipFieldSpec at hle ⊢; dsimp only at hle ⊢
  refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hx3, htag29, hcur_le, hdrop, hbs32, hbnd, hpa, hsa⟩ => ?_
  have hbs64 : bs.length < 2 ^ 64 := Nat.lt_trans hbs32 (by decide)
  have hcur64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs64
  have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
  have htag32 : tag < 2 ^ 32 := Nat.lt_trans htag29 (by decide)
  have htag_tn : (BitVec.ofNat 32 tag).toNat = tag := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htag32]
  have hrl32 : recursionLimit < 2 ^ 32 := by unfold recursionLimit; decide
  refine abi_conseq_framed pref hsp hle
    (hprost.skip_field_ok wt (BitVec.ofNat 32 tag) recursionLimit bufPtrPtr slicePtr curPtr dq cur pa sa)
    ?_ (fun rb' => ?_)
  · dsimp only [prostSkipFieldSpec, pref]; rw [hsplit]
    rw [show (ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
        (pref ∗ ptsTo curPtr dq cur) ∗ m.Heap pa sa) =
        ((ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗ ptsTo curPtr dq cur ∗ m.Heap pa sa) ∗ pref) by
      sep_perm]
    exact sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨hx0, hx1, hx2, hx3, hrl32, hcur64, hpa, hsa⟩ Entails.rfl)
  · unfold prostSkipFieldSpec; dsimp only [pref]; rw [htag_tn]
    cases hm : skipField (2 * cur.length + 2) recursionLimit tag wt cur with
    | some cur' =>
      simp only [sepConj_assoc]
      obtain ⟨hc'_le, hc'_drop⟩ := skipField_some_suffix _ _ _ _ _ _ hm
      obtain ⟨hbs'_le, hbs'_drop⟩ := drop_chain hcur_le hdrop hc'_le hc'_drop
      rw [show curPtr + BitVec.ofNat 64 (cur.length - cur'.length) =
            dataPtr + BitVec.ofNat 64 (bs.length - cur'.length) from
          cursor_chain_ptr dataPtr hbs64 hcur_le hc'_le]
      refine pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left ⟨hr0, hbs'_le, hbs'_drop⟩ ?_
      rw [hsplit]; dsimp only [curPtr]; sep_frame
    | none =>
      rw [show ((ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo curPtr dq cur ∗ ProstDecodeErr0Own m.Block rb'.x0 ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) ∗ pref) =
          (ProstDecodeErr0Own m.Block rb'.x0 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToUninit slicePtr 16 ∗ (pref ∗ ptsTo curPtr dq cur) ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) by sep_perm, ← hsplit]
      refine Entails.trans (sepConj_mono_left _ (prostDecodeErr0Own_peek_nz m.Block rb'.x0)) ?_
      simp only [sepConj_assoc]
      exact pure_sepConj_elim_left fun hnz => pure_sepConj_intro_left hnz (by sep_frame)

end LibsignalBinary.Proofs.Protocol.CodecsPksm2b
