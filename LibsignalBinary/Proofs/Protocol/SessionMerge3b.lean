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
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# Sub-Slice `prost` Call Adapters (`Protocol.SessionMerge3b`)

Lifts `decode_varint_slice`, `decode_varint_slow`, `int32::merge`, `uint64::merge`,
`bytes::merge`, and `skip_field` onto suffix sub-slices `(bs, cur)` of an outer buffer
`ptsTo dataPtr dq bs` so caller proofs across `SessionMerge*` and `SessionRecord*` never
manually split or recombine `ptsTo dataPtr dq bs`, for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes skipField)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  SliceRefOwn invalidVarintKindWord decodeVarintSlowCallSpec DecodeVarintSlowPost
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  decodeVarintSliceAtom prostInt32MergeAtom prostUint64MergeAtom
  prostBytesMergeVecAtom prostSkipFieldAtom
  ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
  decodeVarintSliceSpec mergeVarintField prostInt32MergeSpec prostUint64MergeSpec
  prostBytesMergeSubStack prostBytesMergeVecSpec prostSkipFieldSpec ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP mergeInt32 mergeUint64 skipUnknownAt
  varintErrPhys varintErrSlots bytesFieldPhys bytesFieldSlots
  mergeVarintField_some_drop mergeBytes_some_drop skipField_some_drop
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  varintSlow_some_iff decodeVarint_none_of_varintSlow_none
  suffix_of_drop_k drop_chain cursor_chain_ptr ptsTo_split_at_drop
  ptsToU64_pair_eq prostKindNonOwning_of_word
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps reaches_forget_any)

/-! ## 1. Sub-Slice Bounds & Framing Combinators -/

theorem proto_cap_lt64 {n : Nat} (h : n ≤ PROTO_LEN_CAP) : n < 2 ^ 64 := by
  have hc : PROTO_LEN_CAP = 67108864 := rfl
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega

theorem sub_ptr_bound {dataPtr : BitVec 64} {bsLen curLen : Nat}
    (hbs : bsLen < 2 ^ 64) (hbnd : dataPtr.toNat + bsLen ≤ 2 ^ 64) (hle : curLen ≤ bsLen) :
    (dataPtr + BitVec.ofNat 64 (bsLen - curLen)).toNat + curLen ≤ 2 ^ 64 := by
  have hlt : bsLen - curLen < 2 ^ 64 := by omega
  by_cases hc0 : curLen = 0
  · subst hc0; simp only [Nat.add_zero]; exact Nat.le_of_lt (dataPtr + _).isLt
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (by omega : dataPtr.toNat + (bsLen - curLen) < 2 ^ 64)]; omega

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

private theorem reaches_pre_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : Carbon.MachineRegs} {cap : Nat} {P : Prop} {Rest : SepProp}
    {post : BitVec 64 → SepProp}
    (h : P → Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ Rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜P⌝ ∗ Rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left h)

private theorem abi_conseq_framed {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {rb : Carbon.MachineRegs} {cap : Nat}
    {Pre' : SepProp} {Post' : Carbon.MachineRegs → SepProp} (pref : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hle : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hpre : Pre' ⊢ spec.pre rb ∗ pref)
    (hpost : ∀ rb', spec.post rb rb' ∗ pref ⊢ Post' rb') :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ Pre')
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜Carbon.CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ Post' rb') :=
  Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre)))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb')))))
    (AbiCallOk.frame pref hok rb cap hsp hle)

private theorem sub_pre_pack {A H : SepProp} {dataPtr : BitVec 64} {dq : Dfrac}
    {bs cur : List (BitVec 8)} {P : Prop}
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length)) (hp : P) :
    (A ∗ ptsTo dataPtr dq bs ∗ H) ⊢
      (⌜P⌝ ∗ A ∗ ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq cur ∗ H) ∗
      ptsTo dataPtr dq (bs.take (bs.length - cur.length)) := by
  rw [ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop]
  have heq : (A ∗ (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗
      ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq cur) ∗ H) =
      ((A ∗ ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq cur ∗ H) ∗
       ptsTo dataPtr dq (bs.take (bs.length - cur.length))) := by sep_perm
  rw [heq]; exact sepConj_mono_left _ (pure_sepConj_intro_left hp Entails.rfl)

private theorem sub_pre_pack2 {A B H : SepProp} {dataPtr : BitVec 64} {dq : Dfrac}
    {bs cur : List (BitVec 8)} {P : Prop}
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length)) (hp : P) :
    (A ∗ B ∗ ptsTo dataPtr dq bs ∗ H) ⊢
      (⌜P⌝ ∗ A ∗ B ∗ ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq cur ∗ H) ∗
      ptsTo dataPtr dq (bs.take (bs.length - cur.length)) := by
  rw [ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop]
  have heq : (A ∗ B ∗ (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗
      ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq cur) ∗ H) =
      ((A ∗ B ∗ ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq cur ∗ H) ∗
       ptsTo dataPtr dq (bs.take (bs.length - cur.length))) := by sep_perm
  rw [heq]; exact sepConj_mono_left _ (pure_sepConj_intro_left hp Entails.rfl)

private theorem sub_post_cur_ok {Val H : SepProp} {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {dq : Dfrac} {bs cur cur' : List (BitVec 8)} {r0 : BitVec 64} {k : Nat}
    (hbs_lt64 : bs.length < 2 ^ 64) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length))
    (hkl : k ≤ cur.length) (hc' : cur' = cur.drop k) :
    ((⌜r0 = 0#64⌝ ∗ Val ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        ((dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) + BitVec.ofNat 64 (cur.length - cur'.length)) cur' ∗
      ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq cur ∗ H) ∗
      ptsTo dataPtr dq (bs.take (bs.length - cur.length))) ⊢
    (⌜r0 = 0#64 ∧ cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗ Val ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ H) := by
  obtain ⟨hc'_le, hc'_drop⟩ := suffix_of_drop_k hkl hc'
  obtain ⟨hbs'_le, hbs'_drop⟩ := drop_chain hcur_le hdrop hc'_le hc'_drop
  rw [cursor_chain_ptr dataPtr hbs_lt64 hcur_le hc'_le]
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left ⟨hr0, hbs'_le, hbs'_drop⟩ ?_
  rw [ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop]; sep_frame

/-! ## 2. `subDecodeVarintSliceSpec` & `subDecodeVarintSlowSpec` -/

@[expose] def subDecodeVarintSliceSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 80 + 32 + m.mallocStackNeed
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0 = sretPtr ∧ rb.x1 = curPtr ∧ rb.x2 = BitVec.ofNat 64 cur.length ∧
      (∃ hne : cur ≠ [], 11 ≤ cur.length ∨ (cur.getLast hne).getLsbD 7 = false) ∧
      cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      varintErrPhys ≤ physAvail ∧ varintErrSlots ≤ slotsAvail⌝ ∗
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
        ptsTo dataPtr dq bs ∗ m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

@[simp] theorem subDecodeVarintSliceSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (subDecodeVarintSliceSpec m sretPtr dataPtr dq bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cur <;> rfl⟩

@[simp] theorem subDecodeVarintSliceSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (subDecodeVarintSliceSpec m sretPtr dataPtr dq bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cur <;> rfl⟩

theorem sub_decode_varint_slice_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (subDecodeVarintSliceSpec m sretPtr dataPtr dq bs cur pa sa) := by
  let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
  let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
  intro rb cap hsp hle
  unfold subDecodeVarintSliceSpec at hle ⊢; dsimp only at hle ⊢
  refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hcond, hcur_le, hdrop, hbs_cap, hsret, hbnd, hpa, hsa⟩ => ?_
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  have hcur_bd := sub_ptr_bound hbs_lt64 hbnd hcur_le
  have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
  unfold varintErrPhys at hpa; unfold varintErrSlots at hsa
  refine abi_conseq_framed pref hsp hle (hprost.decode_varint_slice_ok sretPtr curPtr dq cur pa sa)
    (sub_pre_pack hbnd hcur_le hdrop ⟨hx0, hx1, hx2, hcond, hcur_lt64, hsret, hcur_bd, by omega, by omega⟩)
    (fun _ => ?_)
  dsimp only [decodeVarintSliceSpec, pref]
  cases decodeVarint cur with
  | some p => rcases p with ⟨_, _⟩; dsimp only [curPtr]; rw [hsplit]; sep_frame
  | none =>
    rw [sepExists_sepConj_left]; refine sepExists_mono fun boxPtr => ?_
    rw [sepExists_sepConj_left]; refine sepExists_mono fun pad8 => ?_
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun hpad => ?_
    have hp : (ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full boxPtr ∗
        ptsTo (sretPtr + 16#64) .full pad8 ∗ ProstDecodeErr0Own m.Block boxPtr ∗
        ptsTo curPtr dq cur ∗ m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗
        ptsTo dataPtr dq (bs.take (bs.length - cur.length))) =
        (ProstDecodeErr0Own m.Block boxPtr ∗ ptsToU64 sretPtr .full 1#64 ∗
          ptsToU64 (sretPtr + 8#64) .full boxPtr ∗ ptsTo (sretPtr + 16#64) .full pad8 ∗
          (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗ ptsTo curPtr dq cur) ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) := by sep_perm
    rw [hp, ← hsplit]
    refine Entails.trans (sepConj_mono_left _ (prostDecodeErr0Own_peek_nz m.Block boxPtr)) ?_
    simp only [sepConj_assoc]
    exact pure_sepConj_elim_left fun hnz => pure_sepConj_intro_left ⟨hpad, hnz⟩ (by sep_frame)

@[expose] def subDecodeVarintSlowSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 96 + m.mallocStackNeed
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0 = bufPtrPtr ∧ cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      varintErrPhys ≤ physAvail ∧ varintErrSlots ≤ slotsAvail⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    match decodeVarint cur with
    | some (val, cur') =>
      ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val ∧
        cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
    | none =>
      ⌜rb'.x0 = 1#64 ∧ rb'.x1 ≠ 0#64⌝ ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 (min 10 cur.length)) (cur.length - min 10 cur.length) ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block rb'.x1 ∗
      m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

@[simp] theorem subDecodeVarintSlowSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (subDecodeVarintSlowSpec m bufPtrPtr slicePtr dataPtr dq bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cur <;> rfl⟩

@[simp] theorem subDecodeVarintSlowSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (subDecodeVarintSlowSpec m bufPtrPtr slicePtr dataPtr dq bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases decodeVarint cur <;> rfl⟩

theorem sub_decode_varint_slow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hext : ProtocolMergeExtDeps onExit pl ctx m)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (subDecodeVarintSlowSpec m bufPtrPtr slicePtr dataPtr dq bs cur pa sa) := by
  let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
  let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
  intro rb cap hsp hle
  unfold subDecodeVarintSlowSpec at hle ⊢; dsimp only at hle ⊢
  refine reaches_pre_pure fun ⟨hx0, hcur_le, hdrop, hbs_cap, hbnd, hpa, hsa⟩ => ?_
  unfold ProstBufCursorOwn; simp only [sepConj_assoc]
  refine reaches_pre_pure fun ⟨hbp8, hsl16, hcur_bd⟩ => ?_
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
  unfold varintErrPhys at hpa; unfold varintErrSlots at hsa
  refine abi_conseq_framed pref hsp hle
    (hext.decode_varint_slow_ok bufPtrPtr slicePtr curPtr .full dq cur pa sa) ?_ (fun rb' => ?_)
  · unfold decodeVarintSlowCallSpec SliceRefOwn; dsimp only [pref]; rw [hsplit]
    have hp : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full curPtr ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗
        (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗ ptsTo curPtr dq cur) ∗ m.Heap pa sa) =
        ((ptsToU64 bufPtrPtr .full slicePtr ∗
          (ptsToU64 slicePtr .full curPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ∗
          ptsTo curPtr dq cur ∗ m.Heap pa sa) ∗ pref) := by sep_perm
    rw [hp]; refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hx0, hcur_lt64, hcur_bd⟩ ?_)
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)))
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
      have hptr_eq : curPtr + BitVec.ofNat 64 k = dataPtr + BitVec.ofNat 64 (bs.length - cur'.length) := by
        dsimp only [curPtr]; rw [hk_eq]; exact cursor_chain_ptr dataPtr hbs_lt64 hcur_le hc'_le
      have hlen_eq : cur.length - k = cur'.length := by dsimp [cur']; rw [List.length_drop]
      have hbd' := sub_ptr_bound hbs_lt64 hbnd hbs'_le
      dsimp only [cur'] at hk_eq hptr_eq hlen_eq hbs'_le hbs'_drop hbd'
      rw [hptr_eq, hlen_eq]; simp only [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
      have hp0 : (ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (cur.drop k).length)) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (cur.drop k).length) ∗ ptsTo curPtr dq cur ∗
          ⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa ∗
          ptsTo dataPtr dq (bs.take (bs.length - cur.length))) =
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
           (ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (cur.drop k).length)) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (cur.drop k).length) ∗
            (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗ ptsTo curPtr dq cur) ∗
            m.Heap pa sa)) := by sep_perm
      rw [hp0, ← hsplit]
      exact pure_sepConj_elim_left fun _ =>
        pure_sepConj_intro_left ⟨hr0, hr1, hbs'_le, hbs'_drop⟩
          (pure_sepConj_intro_left ⟨hbp8, hsl16, hbd'⟩ (by sep_frame))
    | none =>
      rw [decodeVarint_none_of_varintSlow_none hvs]; dsimp only
      simp only [sepConj_assoc, sepExists_sepConj_right, sepExists_sepConj_left]
      refine sepExists_elim fun padBs => ?_
      have hp1 : (ptsToU64 bufPtrPtr .full slicePtr ∗
          SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 (min 10 cur.length)) (cur.length - min 10 cur.length) ∗
          ptsTo curPtr dq cur ∗ ⌜rb'.x0 = 1#64 ∧ padBs.length = 40⌝ ∗
          ProstDecodeErrorInnerOwn m.Block rb'.x1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗
          ptsTo dataPtr dq (bs.take (bs.length - cur.length))) =
          (⌜rb'.x0 = 1#64 ∧ padBs.length = 40⌝ ∗
           ProstDecodeErrorInnerOwn m.Block rb'.x1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ∗
           ptsToU64 bufPtrPtr .full slicePtr ∗
           SliceRefOwn slicePtr (curPtr + BitVec.ofNat 64 (min 10 cur.length)) (cur.length - min 10 cur.length) ∗
           (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗ ptsTo curPtr dq cur) ∗
           m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) := by sep_perm
      rw [hp1, ← hsplit]; refine pure_sepConj_elim_left fun ⟨hr0, hpad⟩ => ?_
      have hkind := prostKindNonOwning_of_word (k := 1) padBs hpad (by decide) rfl
      have herr_nz : ProstDecodeErrorInnerOwn m.Block rb'.x1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ⊢
          ⌜rb'.x1 ≠ 0#64⌝ ∗ ProstDecodeErr0Own m.Block rb'.x1 :=
        Entails.trans (Entails.trans (pure_sepConj_intro_left hkind Entails.rfl)
            (sepExists_intro (fun kb => ⌜_⌝ ∗ ProstDecodeErrorInnerOwn m.Block rb'.x1 kb 0 []) _))
          (prostDecodeErr0Own_peek_nz m.Block rb'.x1)
      refine Entails.trans (sepConj_mono_left _ herr_nz) ?_; simp only [sepConj_assoc]
      exact pure_sepConj_elim_left fun hnz => pure_sepConj_intro_left ⟨hr0, hnz⟩ (by dsimp only [curPtr]; sep_frame)

/-! ## 3. `subInt32MergeSpec`, `subUint64MergeSpec`, `subBytesMergeVecSpec`, `subSkipFieldSpec` -/

@[expose] def subInt32MergeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldVal : BitVec 32) (bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 192 + m.mallocStackNeed
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = valPtr ∧ rb.x2 = bufPtrPtr ∧
      valPtr.toNat + 4 ≤ 2 ^ 64 ∧ cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      varintErrPhys ≤ physAvail ∧ varintErrSlots ≤ slotsAvail⌝ ∗
    ptsToU32 valPtr .full oldVal ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeInt32 wt cur with
    | some (v, cur') =>
      ⌜rb'.x0 = 0#64 ∧ cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
      ptsToU32 valPtr .full v ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
    | none =>
      ptsToU32 valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block rb'.x0 ∗
      m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

@[simp] theorem subInt32MergeSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldVal : BitVec 32) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (subInt32MergeSpec m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeInt32 wt cur <;> rfl⟩

@[simp] theorem subInt32MergeSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldVal : BitVec 32) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (subInt32MergeSpec m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeInt32 wt cur <;> rfl⟩

theorem sub_int32_merge_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hprost : ProtocolProstPrimitives onExit pl ctx m) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldVal : BitVec 32) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr prostInt32MergeAtom.id) ctx
      (subInt32MergeSpec m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa) := by
  let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
  let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
  intro rb cap hsp hle
  unfold subInt32MergeSpec at hle ⊢; dsimp only at hle ⊢
  refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hval4, hcur_le, hdrop, hbs_cap, hbnd, hpa, hsa⟩ => ?_
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
  unfold varintErrPhys at hpa; unfold varintErrSlots at hsa
  refine abi_conseq_framed pref hsp hle
    (hprost.int32_merge_ok wt valPtr bufPtrPtr slicePtr curPtr dq oldVal cur pa sa)
    (sub_pre_pack2 hbnd hcur_le hdrop ⟨hx0, hx1, hx2, hval4, hcur_lt64, by omega, by omega⟩)
    (fun _ => ?_)
  unfold prostInt32MergeSpec mergeInt32; dsimp only [pref]
  cases hm : mergeVarintField wt cur with
  | some p =>
    rcases p with ⟨val, cur'⟩; simp only [Option.map]
    obtain ⟨k, _, hkl, hc'⟩ := mergeVarintField_some_drop hm
    exact sub_post_cur_ok hbs_lt64 hbnd hcur_le hdrop hkl hc'
  | none => simp only [Option.map]; rw [hsplit]; dsimp only [curPtr]; sep_frame

@[expose] def subUint64MergeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldVal : BitVec 64) (bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 192 + m.mallocStackNeed
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = valPtr ∧ rb.x2 = bufPtrPtr ∧
      valPtr.toNat + 8 ≤ 2 ^ 64 ∧ cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      varintErrPhys ≤ physAvail ∧ varintErrSlots ≤ slotsAvail⌝ ∗
    ptsToU64 valPtr .full oldVal ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeUint64 wt cur with
    | some (v, cur') =>
      ⌜rb'.x0 = 0#64 ∧ cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
      ptsToU64 valPtr .full v ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
    | none =>
      ptsToU64 valPtr .full oldVal ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block rb'.x0 ∗
      m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

@[simp] theorem subUint64MergeSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldVal : BitVec 64) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (subUint64MergeSpec m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeUint64 wt cur <;> rfl⟩

@[simp] theorem subUint64MergeSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldVal : BitVec 64) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (subUint64MergeSpec m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeUint64 wt cur <;> rfl⟩

theorem sub_uint64_merge_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hprost : ProtocolProstPrimitives onExit pl ctx m) (wt : WireType)
    (valPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldVal : BitVec 64) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr prostUint64MergeAtom.id) ctx
      (subUint64MergeSpec m wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs cur pa sa) := by
  let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
  let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
  intro rb cap hsp hle
  unfold subUint64MergeSpec at hle ⊢; dsimp only at hle ⊢
  refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hval8, hcur_le, hdrop, hbs_cap, hbnd, hpa, hsa⟩ => ?_
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
  unfold varintErrPhys at hpa; unfold varintErrSlots at hsa
  refine abi_conseq_framed pref hsp hle
    (hprost.uint64_merge_ok wt valPtr bufPtrPtr slicePtr curPtr dq oldVal cur pa sa)
    (sub_pre_pack2 hbnd hcur_le hdrop ⟨hx0, hx1, hx2, hval8, hcur_lt64, by omega, by omega⟩)
    (fun _ => ?_)
  unfold prostUint64MergeSpec mergeUint64; dsimp only [pref]
  cases hm : mergeVarintField wt cur with
  | some p =>
    rcases p with ⟨val, cur'⟩
    obtain ⟨k, _, hkl, hc'⟩ := mergeVarintField_some_drop hm
    exact sub_post_cur_ok hbs_lt64 hbnd hcur_le hdrop hkl hc'
  | none => rw [hsplit]; dsimp only [curPtr]; sep_frame

@[expose] def subBytesMergeVecSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldBs bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + prostBytesMergeSubStack m
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bytesFieldPhys cur.length ≤ physAvail ∧ bytesFieldSlots ≤ slotsAvail⌝ ∗
    RustVecU8Own m.Block vecPtr .full oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeBytes wt cur with
    | some (valBs, cur') =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 0#64 ∧ physAvail - bytesFieldPhys cur.length ≤ pa ∧
          slotsAvail - bytesFieldSlots ≤ sa ∧
          cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
        RustVecU8Own m.Block vecPtr .full valBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
        ptsTo dataPtr dq bs ∗ m.Heap pa sa
    | none =>
      ∃ₛ pa sa : Nat,
        ⌜mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa ∧
          physAvail - bytesFieldPhys cur.length ≤ pa - mallocPhysCost 128 ∧
          slotsAvail - bytesFieldSlots ≤ sa - mallocSlotsCost 128⌝ ∗
        RustVecU8Own m.Block vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block rb'.x0 ∗ m.Heap pa sa

@[simp] theorem subBytesMergeVecSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs cur : List (BitVec 8)) (pa sa : Nat) :
    (subBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeBytes wt cur <;> rfl⟩

@[simp] theorem subBytesMergeVecSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs cur : List (BitVec 8)) (pa sa : Nat) :
    (subBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeBytes wt cur <;> rfl⟩

theorem sub_bytes_merge_vec_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hprost : ProtocolProstPrimitives onExit pl ctx m) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (oldBs bs cur : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (subBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa) := by
  let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
  let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
  intro rb cap hsp hle
  unfold subBytesMergeVecSpec at hle ⊢; dsimp only at hle ⊢
  refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hcur_le, hdrop, hbs_cap, hbnd, hpa, hsa⟩ => ?_
  have hc_val : PROTO_LEN_CAP = 67108864 := rfl
  have h62 : (2 : Nat) ^ 62 = 4611686018427387904 := rfl
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hmax_req : Nat.max 72 (2 * cur.length) ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; rw [Nat.max_le]; omega
  have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
  unfold bytesFieldPhys varintErrPhys at hpa; unfold bytesFieldSlots varintErrSlots at hsa
  refine abi_conseq_framed pref hsp hle
    (hprost.bytes_merge_vec_ok wt vecPtr bufPtrPtr slicePtr curPtr dq oldBs cur pa sa)
    (sub_pre_pack2 hbnd hcur_le hdrop ⟨hx0, hx1, hx2, by omega, hmax_req, by omega, by omega⟩)
    (fun _ => ?_)
  unfold prostBytesMergeVecSpec bytesFieldPhys varintErrPhys bytesFieldSlots varintErrSlots; dsimp only [pref]
  cases hm : mergeBytes wt cur with
  | some p =>
    rcases p with ⟨valBs, cur'⟩; dsimp only
    obtain ⟨k, _, hkl, hc'⟩ := mergeBytes_some_drop hm
    obtain ⟨hc'_le, hc'_drop⟩ := suffix_of_drop_k hkl hc'
    obtain ⟨hbs'_le, hbs'_drop⟩ := drop_chain hcur_le hdrop hc'_le hc'_drop
    rw [cursor_chain_ptr dataPtr hbs_lt64 hcur_le hc'_le]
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

@[expose] def subSkipFieldSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (tag subDepth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 96 * (subDepth + 1) + 192 + m.mallocStackNeed
  pre := fun rb =>
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1.truncate 32 = BitVec.ofNat 32 tag ∧
      rb.x2 = bufPtrPtr ∧ rb.x3.truncate 32 = BitVec.ofNat 32 subDepth ∧
      tag < 2 ^ 29 ∧ subDepth < 2 ^ 32 ∧
      cur.length ≤ bs.length ∧ cur = bs.drop (bs.length - cur.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      varintErrPhys ≤ physAvail ∧ varintErrSlots ≤ slotsAvail⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr curPtr cur ∗
    ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match skipUnknownAt subDepth tag wt cur with
    | some cur' =>
      ⌜rb'.x0 = 0#64 ∧ cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length)⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur'.length)) cur' ∗
      ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
    | none =>
      ⌜rb'.x0 ≠ 0#64⌝ ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErr0Own m.Block rb'.x0 ∗
      m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

@[simp] theorem subSkipFieldSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (tag subDepth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (subSkipFieldSpec m wt tag subDepth bufPtrPtr slicePtr dataPtr dq bs cur pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases skipUnknownAt subDepth tag wt cur <;> rfl⟩

@[simp] theorem subSkipFieldSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (tag subDepth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    (subSkipFieldSpec m wt tag subDepth bufPtrPtr slicePtr dataPtr dq bs cur pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases skipUnknownAt subDepth tag wt cur <;> rfl⟩

theorem sub_skip_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hprost : ProtocolProstPrimitives onExit pl ctx m) (wt : WireType) (tag subDepth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (subSkipFieldSpec m wt tag subDepth bufPtrPtr slicePtr dataPtr dq bs cur pa sa) := by
  let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
  let pref := ptsTo dataPtr dq (bs.take (bs.length - cur.length))
  intro rb cap hsp hle
  unfold subSkipFieldSpec at hle ⊢; dsimp only at hle ⊢
  refine reaches_pre_pure fun ⟨hx0, hx1, hx2, hx3, htag29, hsd32, hcur_le, hdrop, hbs_cap, hbnd, hpa, hsa⟩ => ?_
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  have hsplit := ptsTo_split_at_drop (dq := dq) hbnd hcur_le hdrop
  have htag_toNat : (BitVec.ofNat 32 tag).toNat = tag := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans htag29 (by decide))]
  unfold varintErrPhys at hpa; unfold varintErrSlots at hsa
  refine abi_conseq_framed pref hsp hle
    (hprost.skip_field_ok wt (BitVec.ofNat 32 tag) subDepth bufPtrPtr slicePtr curPtr dq cur pa sa)
    (sub_pre_pack hbnd hcur_le hdrop ⟨hx0, hx1, hx2, hx3, hsd32, hcur_lt64, by omega, by omega⟩)
    (fun rb' => ?_)
  unfold prostSkipFieldSpec skipUnknownAt; dsimp only [pref]; rw [htag_toNat]
  cases hm : skipField (2 * cur.length + 2) subDepth tag wt cur with
  | some cur' =>
    dsimp only [curPtr]
    obtain ⟨k, hkl, hc'⟩ := skipField_some_drop _ subDepth tag wt cur cur' hm
    obtain ⟨hc'_le, hc'_drop⟩ := suffix_of_drop_k hkl hc'
    obtain ⟨hbs'_le, hbs'_drop⟩ := drop_chain hcur_le hdrop hc'_le hc'_drop
    rw [cursor_chain_ptr dataPtr hbs_lt64 hcur_le hc'_le]; simp only [sepConj_assoc]
    refine pure_sepConj_elim_left fun hr0 => pure_sepConj_intro_left ⟨hr0, hbs'_le, hbs'_drop⟩ ?_
    rw [hsplit]; sep_frame
  | none =>
    have hp1 : ((ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo curPtr dq cur ∗ ProstDecodeErr0Own m.Block rb'.x0 ∗
        m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) ∗ pref) =
        (ProstDecodeErr0Own m.Block rb'.x0 ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToUninit slicePtr 16 ∗ (pref ∗ ptsTo curPtr dq cur) ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) := by sep_perm
    rw [hp1, ← hsplit]
    refine Entails.trans (sepConj_mono_left _ (prostDecodeErr0Own_peek_nz m.Block rb'.x0)) ?_
    simp only [sepConj_assoc]
    exact pure_sepConj_elim_left fun hnz => pure_sepConj_intro_left hnz (by sep_frame)

end LibsignalBinary.Proofs.Protocol.SessionMerge3b
