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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst9 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst10 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.CodecsProst2

/-!
# `prost::encoding::bytes::merge` Copy-In, Alloc, & Post-Varint Join (`Protocol.CodecsProst11`)

Proves the unified `BytesMut` allocation/copy-in stages (`+0x130..+0x278`), error epilogue wrapper
(`+0x0f8`), and post-varint length-check join point (`+0x0e0`) for `prostBytesMergeVecAtom`
(`P038`, `248i`), parameterized over `BytesMergeBackend` so both `MallocngIface` and pooled
`DeserPoolHeap` share one symbolic execution proof.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst11

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk AbiSpec MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepExists sepExists_elim sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustAllocSym rawVecGrowCapGen
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore bytesFromVecSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire VecU8HeaderOwn BytesValOwn
  bytesFromVecEvenCallSpec bytesFromVecEvenCallSpec_frameX16 bytesFromVecEvenCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostBytesMergeVecAtom prostBytesMergeSubStack ProstBufCursorOwn ProstDecodeErr0Own
)
open LibsignalBinary.Proofs.Protocol.CodecsProst2 (
  prostKindNonOwning_of_word ptsToU64_pair_eq reaches_perm_from_2nd decodeVarintAux_suffix
)
open LibsignalBinary.Proofs.Protocol.CodecsProst9 (
  prostBytesMergeSubStack_bounds
  mergeBytes_of_underflow mergeBytes_of_ok
  bytesMut_data_props csel_min_eq_left csel_zero_min_eq_zero
  even_ptr_lsb_false sp_off_eq bv_add_ofNat_assoc
  BytesMergeSavedRegs bmSavedRegs_step bmSavedRegs_after_call BytesMergeSavedArea
  bytes_merge_err_from_at_f8
  bm_scratch_split reaches_forget_pair_u64
  reaches_prep_vec88 reaches_pair_u64 reaches_set_x23
)
open LibsignalBinary.Proofs.Protocol.CodecsProst10 (
  BmVecCapOwn bmVecCapOwn_to_own BytesMergeAppendOps BmCallEnv
  bytes_merge_gen_ok_zero_at_164 bytes_merge_gen_append_at_278
)

attribute [local irreducible] prostBytesMergeSubStack

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  bytesFromVecEvenCallSpec_frameX16 bytesFromVecEvenCallSpec_frameX30

/-! ## 1. Cursor & Slice Framing Helpers -/

private def callRetRegs {r0 r1 : MachineRegs} (_ : CalleeSavedPreserved r0 r1) : MachineRegs := r1

theorem len_bit63_false {len : BitVec 64} (hlt : len.toNat < 2 ^ 63) :
    len.getLsbD 63 = false := by
  rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat,
    Nat.testBit_lt_two_pow hlt]

theorem drop_offset_of_decodeVarint_some {bs rest : List (BitVec 8)} {len : BitVec 64}
    (hok : decodeVarint bs = some (len, rest)) :
    bs.length - rest.length ≤ bs.length ∧ rest = bs.drop (bs.length - rest.length) := by
  obtain ⟨k, _, hk_le, hrest_eq⟩ := decodeVarintAux_suffix bs 0 0 len rest hok
  have hr_len : rest.length = bs.length - k := by rw [hrest_eq, List.length_drop]
  rw [show bs.length - rest.length = k by omega]; exact ⟨hk_le, hrest_eq⟩

theorem ptsTo_append_at (addr : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo addr .full bs1 ∗ ptsTo (addr + BitVec.ofNat 64 bs1.length) .full bs2) =
      ptsTo addr .full (bs1 ++ bs2) :=
  (ptsTo_append (addr := addr) (dq := .full) (bs1 := bs1) (bs2 := bs2) hbnd).symm

theorem reaches_materialize_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp} (addr : BitVec 64) (n : Nat)
    {post : BitVec 64 → SepProp}
    (hextract : rest ⊢ ptsToUninit addr n ∗ F)
    (hk : ∀ bs : List (BitVec 8), bs.length = n →
      Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsTo addr .full bs ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hextract)) (by sep_perm))
    (Reaches.materialize_uninit addr n fun bs hbs => Reaches.mono_pre (by sep_perm) (hk bs hbs))

theorem reaches_stack_bound {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {cap : Nat} {P F : SepProp} {post : BitVec 64 → SepProp}
    (hextract : P ⊢ StackBelow sp cap ∗ F)
    (hk : cap ≤ sp.toNat → Reaches onExit pc (StackBelow sp cap ∗ F) post) :
    Reaches onExit pc P post := by
  have hdup : StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
    unfold StackBelow
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  exact Reaches.mono_pre
    (Entails.trans hextract (Entails.trans (sepConj_mono_left F hdup) (by sep_perm)))
    (Reaches.pure_left hk)

theorem reaches_cursor_bounds {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {bufPtrPtr slicePtr dataPtr : BitVec 64} {bs : List (BitVec 8)}
    {P F : SepProp} {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ F)
    (hk : bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        dataPtr.toNat + bs.length ≤ 2 ^ 64 →
      Reaches onExit pc (ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ F) post) :
    Reaches onExit pc P post := by
  have hdup : ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ⊢
      ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs := by
    unfold ProstBufCursorOwn
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  exact Reaches.mono_pre
    (Entails.trans hextract (Entails.trans (sepConj_mono_left F hdup) (by sep_perm)))
    (Reaches.pure_left hk)

private theorem reaches_split_pair_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (p a b : BitVec 64) {p8 : BitVec 64} {post : BitVec 64 → SepProp} (hp8 : p + 8#64 = p8)
    (hextract : rest ⊢ ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ ((ptsToU64 p .full a ∗ ptsToU64 p8 .full b) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  rw [ptsToU64_pair_eq p a b, hp8]; exact hk

private theorem ptsTo_split_rest_take (dataPtr : BitVec 64) (dq : Dfrac)
    (bs rest : List (BitVec 8)) (k n : Nat)
    (hk : k ≤ bs.length) (hrest : rest = bs.drop k)
    (hn : n ≤ rest.length) (hbd : dataPtr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo dataPtr dq bs =
      (ptsTo dataPtr dq (bs.take k) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 k) dq (rest.take n) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 (k + n)) dq (rest.drop n)) := by
  have hbs : bs = bs.take k ++ rest := by rw [hrest, List.take_append_drop]
  have hrt : rest = rest.take n ++ rest.drop n := (List.take_append_drop n rest).symm
  have htk_len : (bs.take k).length = k := List.length_take_of_le hk
  have hrn_len : (rest.take n).length = n := List.length_take_of_le hn
  have hk_sum : bs.length = k + rest.length := by conv => lhs; rw [hbs]; rw [List.length_append, htk_len]
  have hn_sum : rest.length = n + (rest.drop n).length := by conv => lhs; rw [hrt]; rw [List.length_append, hrn_len]
  conv => lhs; rw [hbs]
  rw [ptsTo_append (by rw [htk_len]; omega), htk_len]
  conv => lhs; arg 2; rw [hrt, ptsTo_append (by rw [hrn_len]; omega), hrn_len]
  rw [bv_add_ofNat_assoc dataPtr k n (by omega)]

private theorem pack_prostBufCursor_drop (bufPtrPtr slicePtr dataPtr restPtr len : BitVec 64)
    (bs rest : List (BitVec 8)) (k : Nat)
    (hbpp_bd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl_bd : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbs62 : bs.length < 2 ^ 62) (hdata_bd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hk_le : k ≤ bs.length) (hrest_drop : rest = bs.drop k)
    (hrest_ptr : restPtr = dataPtr + BitVec.ofNat 64 k) (hlen_le : len.toNat ≤ rest.length) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsTo slicePtr .full (leBytes64 (restPtr + len) ++ leBytes64 (BitVec.ofNat 64 rest.length - len))) ⊢
    ProstBufCursorOwn bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length)) (rest.drop len.toNat) := by
  have hk_sum : bs.length = k + rest.length := by rw [hrest_drop, List.length_drop]; omega
  have hn_sum : rest.length = len.toNat + (rest.drop len.toNat).length := by rw [List.length_drop]; omega
  have hoff_eq : bs.length - (rest.drop len.toNat).length = k + len.toNat := by omega
  have hptr_eq : restPtr + len = dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length) := by
    rw [hrest_ptr, hoff_eq, ← bv_add_ofNat_assoc dataPtr k len.toNat (by omega), show BitVec.ofNat 64 len.toNat = len by simp]
  have hsub_eq : BitVec.ofNat 64 rest.length - len = BitVec.ofNat 64 (rest.drop len.toNat).length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rest.drop len.toNat).length < 2 ^ 64)]
    · omega
    · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)]; exact hlen_le
  have hnew_bd : (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length)).toNat +
      (rest.drop len.toNat).length ≤ 2 ^ 64 := by
    by_cases hdrop0 : (rest.drop len.toNat).length = 0
    · rw [hdrop0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
    · rw [hoff_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k + len.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : dataPtr.toNat + (k + len.toNat) < 2 ^ 64)]; omega
  rw [hptr_eq, hsub_eq, ptsToU64_pair_eq]; unfold ProstBufCursorOwn
  exact pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hnew_bd⟩ (by sep_perm)

/-! ## 2. Unified Backend & Spec for `prost::encoding::bytes::merge` -/

/-- Generic `__rust_alloc` step spec (`align = 1`) with pointer-dependent intermediate heap
`heapMid : BitVec 64 → SepProp` (accommodating both plain budgets and slotted `DeserPairedMid`). -/
@[expose] def bmAllocStepSpec (block : BitVec 64 → Nat → SepProp) (stackNeed req : Nat)
    (heapIn : SepProp) (heapMid : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = 1#64⌝ ∗ heapIn
  post := fun _ rb' =>
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗ heapMid ptr

@[simp] theorem bmAllocStepSpec_frameX16 (b sn r hi hm) :
    (bmAllocStepSpec b sn r hi hm).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem bmAllocStepSpec_frameX30 (b sn r hi hm) :
    (bmAllocStepSpec b sn r hi hm).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Per-length positive-path allocator plan (`+0x130..+0x304`). -/
structure BytesMergePosPlan (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (block : BitVec 64 → Nat → SepProp) (subStack : Nat)
    (vecPtr len : BitVec 64) (oldCap : Nat) (heapIn heapOut : SepProp) : Type where
  vtEven : BitVec 64
  fnDropEven : BitVec 64
  hvt_even : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven
  hfrom_even : ∀ vp bp sp l dq,
    AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
      (bytesFromVecEvenCallSpec vtEven 48 vp bp sp l dq)
  heapMid1 : BitVec 64 → SepProp
  halloc_step : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
    (bmAllocStepSpec block subStack len.toNat heapIn heapMid1)
  append_ops : ∀ allocPtr,
    allocPtr ≠ 0#64 → allocPtr.getLsbD 0 = false → allocPtr.toNat + len.toNat ≤ 2 ^ 64 →
    BytesMergeAppendOps onExit pl ctx block subStack fnDropEven vecPtr allocPtr len oldCap
      (heapMid1 allocPtr) heapOut

/-- Full backend interface for unified `prost::encoding::bytes::merge` (`P038`). -/
structure BytesMergeBackend {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (mErr : MallocngIface onExit pl) (wt : WireType)
    (vecPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (heapIn : SepProp) (heapOk : Nat → SepProp) (heapErr : SepProp) : Type where
  paErr : Nat
  saErr : Nat
  hpaErr : mallocPhysCost 72 ≤ paErr
  hsaErr : mallocSlotsCost 72 ≤ saErr
  hwireErr : ProtocolExtWire onExit pl ctx mErr
  h_to_err : heapIn ⊢ mErr.Heap paErr saErr
  h_from_err : mErr.Heap paErr saErr ⊢ heapIn
  h_err_out : ∀ pa sa,
    paErr - mallocPhysCost 72 ≤ pa → saErr - mallocSlotsCost 72 ≤ sa →
    mErr.Heap pa sa ⊢ heapErr
  h_zero_heap : heapIn ⊢ heapOk 0
  pos_plan : wt = .lengthDelimited → ∀ (len : BitVec 64) (rest : List (BitVec 8)),
    decodeVarint bs = some (len, rest) → len ≠ 0#64 → len.toNat ≤ rest.length →
    BytesMergePosPlan onExit pl ctx mErr.Block (prostBytesMergeSubStack mErr) vecPtr len oldCap
      heapIn (heapOk len.toNat)

/-- Unified capacity-tracked `AbiSpec` for `prost::encoding::bytes::merge::<Vec<u8>, &mut &[u8]>`. -/
@[expose] def prostBytesMergeVecGenSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (mErr : MallocngIface onExit pl) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (oldCap : Nat)
    (heapIn : SepProp) (heapOk : Nat → SepProp) (heapErr : SepProp) : AbiSpec where
  stackNeed := 224 + prostBytesMergeSubStack mErr
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧ bs.length < 2 ^ 62⌝ ∗
    BmVecCapOwn mErr.Block vecPtr .full oldCap oldBs ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    heapIn
  post := fun _ rb' =>
    match mergeBytes wt bs with
    | some (valBs, bs') =>
      let len := valBs.length
      let outCap := if oldCap < len then rawVecGrowCapGen 1 oldCap len else oldCap
      ⌜rb'.x0 = 0#64⌝ ∗
      BmVecCapOwn mErr.Block vecPtr .full outCap valBs ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗
      heapOk len
    | none =>
      RustVecU8Own mErr.Block vecPtr .full oldBs ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗
      ProstDecodeErr0Own mErr.Block rb'.x0 ∗
      heapErr

/-- Full `P038` call environment bundling `mErr`, `BytesMergeBackend`, and cursor/stack facts. -/
structure BmFullEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (wt : WireType) : Type where
  mErr : MallocngIface onExit pl
  vecPtr : BitVec 64
  bufPtrPtr : BitVec 64
  slicePtr : BitVec 64
  dataPtr : BitVec 64
  dq : Dfrac
  oldBs : List (BitVec 8)
  bs : List (BitVec 8)
  oldCap : Nat
  heapIn : SepProp
  heapOk : Nat → SepProp
  heapErr : SepProp
  B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn heapOk heapErr
  rb : MachineRegs
  hsp : rb.sp.toNat % 16 = 0
  hsp224 : 224 + prostBytesMergeSubStack mErr ≤ rb.sp.toNat
  hpl : ProtocolPlacementCore pl
  hcode : ctx ⊢ CodeAtomLoaded prostBytesMergeVecAtom pl

abbrev BmFullEnv.toCallEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {wt : WireType}
    (E : BmFullEnv (onExit := onExit) (pl := pl) ctx wt) : BmCallEnv (onExit := onExit) (pl := pl) ctx :=
  ⟨E.mErr.Block, prostBytesMergeSubStack E.mErr, E.vecPtr, E.bufPtrPtr, E.slicePtr, E.dataPtr,
    E.dq, E.oldBs, E.bs, E.oldCap, E.rb, E.hsp, E.hsp224, E.hpl, E.hcode⟩

abbrev BmFullEnv.errPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {wt : WireType}
    (E : BmFullEnv (onExit := onExit) (pl := pl) ctx wt) : BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = E.rb.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved E.rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow E.rb.sp (224 + prostBytesMergeSubStack E.mErr) ∗
    (RustVecU8Own E.mErr.Block E.vecPtr .full E.oldBs ∗
      ptsToU64 E.bufPtrPtr .full E.slicePtr ∗ ptsToUninit E.slicePtr 16 ∗
      ptsTo E.dataPtr E.dq E.bs ∗ ProstDecodeErr0Own E.mErr.Block rb'.x0 ∗ E.heapErr)

abbrev BmFullEnv.genPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {wt : WireType}
    (E : BmFullEnv (onExit := onExit) (pl := pl) ctx wt) : BitVec 64 → SepProp := fun pc' =>
  ⌜pc' = E.rb.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved E.rb rb'⌝ ∗ regsOwn rb' ∗
    StackBelow E.rb.sp (224 + prostBytesMergeSubStack E.mErr) ∗
    (prostBytesMergeVecGenSpec E.mErr wt E.vecPtr E.bufPtrPtr E.slicePtr E.dataPtr E.dq
      E.oldBs E.bs E.oldCap E.heapIn E.heapOk E.heapErr).post E.rb rb'

/-! ## 3. Unified Error Epilogue (`+0x0f8`), Copy-In (`+0x1d8`), & Alloc (`+0x130`) -/

theorem bytes_merge_gen_err_from_at_f8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {wt : WireType} {rCur : MachineRegs}
    (E : BmFullEnv (onExit := onExit) (pl := pl) ctx wt)
    (curDataPtr curLenWord : BitVec 64) (kindBytes : List (BitVec 8))
    (hvfc : pl.veneerAt prostBytesMergeVecAtom.id 0x0fc = none)
    (hkind_len : kindBytes.length = 48) (hkind_ok : DefsLayout.ProstKindNonOwning kindBytes)
    (hs : BytesMergeSavedRegs E.rb rCur) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x0f8#64)
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea E.rb (prostBytesMergeSubStack E.mErr) ∗
        ptsToUninit (E.rb.sp - 224#64) 8 ∗ ptsTo (E.rb.sp - 224#64 + 8#64) .full kindBytes ∗
        ptsToUninit (E.rb.sp - 224#64 + 56#64) 104 ∗
        BmVecCapOwn E.mErr.Block E.vecPtr .full E.oldCap E.oldBs ∗
        ptsToU64 E.bufPtrPtr .full E.slicePtr ∗ ptsToU64 E.slicePtr .full curDataPtr ∗
        ptsToU64 (E.slicePtr + 8#64) .full curLenWord ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heapIn)
      E.errPost := by
  have herr := bytes_merge_err_from_at_f8 E.mErr E.vecPtr E.bufPtrPtr E.slicePtr E.dataPtr
    curDataPtr curLenWord E.dq E.oldBs E.bs kindBytes
    E.B.paErr E.B.saErr (E.B.paErr - mallocPhysCost 72) (E.B.saErr - mallocSlotsCost 72)
    E.rb E.hsp E.hsp224 E.hcode hvfc E.B.hwireErr hkind_len hkind_ok
    E.B.hpaErr E.B.hsaErr (Nat.le_refl _) (Nat.le_refl _) hs
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ herr)
  · sep_rw [bmVecCapOwn_to_own (block := E.mErr.Block) (hdrPtr := E.vecPtr) (cap := E.oldCap) (bs := E.oldBs)]
    sep_rw [E.B.h_to_err]; sep_perm
  · intro pc'
    refine sepConj_mono_right _ (Carbon.sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepExists_elim fun pa0 => sepExists_elim fun sa0 => pure_sepConj_elim_left fun ⟨hpa0, hsa0⟩ => ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (E.B.h_err_out pa0 sa0 hpa0 hsa0)))))

theorem bytes_merge_gen_err_word_at_f8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {wt : WireType} {rCur : MachineRegs}
    (E : BmFullEnv (onExit := onExit) (pl := pl) ctx wt)
    (curDataPtr curLenWord tagWord : BitVec 64) (k : Nat)
    (hk11 : k < 11) (htag : tagWord = DefsLayout.speTagBaseWord + BitVec.ofNat 64 k)
    (hvfc : pl.veneerAt prostBytesMergeVecAtom.id 0x0fc = none)
    (hs : BytesMergeSavedRegs E.rb rCur) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x0f8#64)
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea E.rb (prostBytesMergeSubStack E.mErr) ∗
        ptsToUninit (E.rb.sp - 224#64) 8 ∗ ptsTo (E.rb.sp - 224#64 + 8#64) .full (leBytes64 tagWord) ∗
        ptsToUninit (E.rb.sp - 224#64 + 16#64) 40 ∗ ptsToUninit (E.rb.sp - 224#64 + 56#64) 104 ∗
        BmVecCapOwn E.mErr.Block E.vecPtr .full E.oldCap E.oldBs ∗
        ptsToU64 E.bufPtrPtr .full E.slicePtr ∗ ptsToU64 E.slicePtr .full curDataPtr ∗
        ptsToU64 (E.slicePtr + 8#64) .full curLenWord ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heapIn)
      E.errPost := by
  refine reaches_materialize_from_2nd (E.rb.sp - 224#64 + 16#64) 40 (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
  have hcomb := ptsTo_append_at (E.rb.sp - 224#64 + 8#64) (leBytes64 tagWord) pad40 (by simp [leBytes64, hpad40])
  rw [show (E.rb.sp - 224#64 + 8#64) + BitVec.ofNat 64 (leBytes64 tagWord).length = E.rb.sp - 224#64 + 16#64 by
    rw [show (leBytes64 tagWord).length = 8 by simp [leBytes64]]; rw [BitVec.add_assoc]; rfl] at hcomb
  apply reaches_perm_from_2nd
  · exact bytes_merge_gen_err_from_at_f8 E curDataPtr curLenWord (leBytes64 tagWord ++ pad40) hvfc
      (by simp [leBytes64, hpad40]) (prostKindNonOwning_of_word pad40 hpad40 hk11 (by rw [htag])) hs
  · refine Entails.trans (show _ ⊢
        (ptsTo (E.rb.sp - 224#64 + 8#64) .full (leBytes64 tagWord) ∗ ptsTo (E.rb.sp - 224#64 + 16#64) .full pad40) ∗ _ by
      sep_frame; exact Entails.rfl) ?_
    rw [hcomb]; sep_perm

section PosCopyAlloc

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (E : BmCallEnv (onExit := onExit) (pl := pl) ctx)

private theorem bytes_merge_gen_copy_in_at_1d8 {r1 : MachineRegs}
    (hsub48 : 48 ≤ E.subStack) (vtEven : BitVec 64)
    (hfrom_even : ∀ vecPtr bufPtr sretPtr len dq,
      AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
        (bytesFromVecEvenCallSpec vtEven 48 vecPtr bufPtr sretPtr len dq))
    (restPtr allocPtr len dWord : BitVec 64) (rest : List (BitVec 8))
    (k : Nat) (heapMid : SepProp) {post : BitVec 64 → SepProp}
    (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length)
    (hk_le : k ≤ E.bs.length) (hrest_drop : rest = E.bs.drop k)
    (hrest_ptr : restPtr = E.dataPtr + BitVec.ofNat 64 k)
    (hbpp_bd : E.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl_bd : E.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbs62 : E.bs.length < 2 ^ 62) (hdata_bd : E.dataPtr.toNat + E.bs.length ≤ 2 ^ 64)
    (hallocEven : allocPtr.getLsbD 0 = false) (hallocBd : allocPtr.toNat + len.toNat ≤ 2 ^ 64)
    (hd_lsb : (dWord.truncate 32).getLsbD 0 = true) (hd_shr : dWord >>> 5 = 0#64)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hs : BytesMergeSavedRegs E.rb r1)
    (hx0 : r1.x0 = len) (hx19 : r1.x19 = E.vecPtr) (hx20 : r1.x20 = 0#64)
    (hx21 : r1.x21 = restPtr) (hx22 : r1.x22 = len) (hx23 : r1.x23 = len) (hx24 : r1.x24 = E.slicePtr)
    (hk_278 : ∀ {r2 : MachineRegs},
      BytesMergeSavedRegs E.rb r2 → r2.x19 = E.vecPtr → r2.x23 = 0#64 →
      Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x278#64)
        (ctx ∗ regsOwn r2 ∗ BytesMergeSavedArea E.rb E.subStack ∗
          ptsToUninit (E.rb.sp - 224#64) 56 ∗
          ptsToUninit (E.rb.sp - 224#64 + 56#64) 16 ∗ ptsToUninit (E.rb.sp - 224#64 + 72#64) 16 ∗
          ptsToU64 (E.rb.sp - 224#64 + 88#64) .full len ∗
          ptsToU64 (E.rb.sp - 224#64 + 96#64) .full allocPtr ∗
          ptsToU64 (E.rb.sp - 224#64 + 104#64) .full len ∗
          ptsTo (E.rb.sp - 224#64 + 112#64) .full (leBytes64 vtEven ++ leBytes64 allocPtr) ∗
          ptsToU64 (E.rb.sp - 224#64 + 128#64) .full len ∗
          ptsToU64 (E.rb.sp - 224#64 + 136#64) .full (allocPtr ||| 1#64) ∗
          ptsToUninit (E.rb.sp - 224#64 + 144#64) 8 ∗ ptsToUninit (E.rb.sp - 224#64 + 152#64) 8 ∗
          BmVecCapOwn E.block E.vecPtr .full E.oldCap E.oldBs ∗
          ptsTo allocPtr .full (rest.take len.toNat) ∗ E.block allocPtr len.toNat ∗
          ProstBufCursorOwn E.bufPtrPtr E.slicePtr
            (E.dataPtr + BitVec.ofNat 64 (E.bs.length - (rest.drop len.toNat).length))
            (rest.drop len.toNat) ∗
          ptsTo E.dataPtr E.dq E.bs ∗ heapMid)
        post) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x1d8#64)
      (ctx ∗ regsOwn r1 ∗ BytesMergeSavedArea E.rb E.subStack ∗
        ptsToUninit (E.rb.sp - 224#64) 56 ∗
        ptsTo (E.rb.sp - 224#64 + 56#64) .full (leBytes64 allocPtr ++ leBytes64 0#64) ∗
        ptsTo (E.rb.sp - 224#64 + 72#64) .full (leBytes64 len ++ leBytes64 dWord) ∗
        ptsToUninit (E.rb.sp - 224#64 + 88#64) 16 ∗ ptsToUninit (E.rb.sp - 224#64 + 104#64) 8 ∗
        ptsToUninit (E.rb.sp - 224#64 + 112#64) 32 ∗
        ptsToUninit (E.rb.sp - 224#64 + 144#64) 8 ∗ ptsToUninit (E.rb.sp - 224#64 + 152#64) 8 ∗
        BmVecCapOwn E.block E.vecPtr .full E.oldCap E.oldBs ∗
        ptsToUninit allocPtr len.toNat ∗ E.block allocPtr len.toNat ∗
        ptsToU64 E.bufPtrPtr .full E.slicePtr ∗ ptsToU64 E.slicePtr .full restPtr ∗
        ptsToU64 (E.slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
        ptsTo E.dataPtr E.dq E.bs ∗ heapMid)
      post := by
  have hcode := E.hcode; have hsp := E.hsp; have hsp0_224 := E.hsp0_224
  have hsp88_bd := E.hsp88_bd; have hsp112_bd := E.hsp112_bd
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hv1e8 := E.hpl.no_veneers prostBytesMergeVecAtom.id 0x1e8
  have hv274 := E.hpl.no_veneers prostBytesMergeVecAtom.id 0x274
  have hk_sum : E.bs.length = k + rest.length := by rw [hrest_drop, List.length_drop]; omega
  have htk_len : (rest.take len.toNat).length = len.toNat := List.length_take_of_le hlen_le
  rcases sp_off_eq (E.rb.sp - 224#64) with ⟨hoff72, _, hoff48, _, _, _, h88_8, h88_16, h112_8, h112_16, h112_24⟩
  have h56_8 : (E.rb.sp - 224#64 + 56#64) + 8#64 = E.rb.sp - 224#64 + 64#64 := by rw [BitVec.add_assoc]; rfl
  have h64_8 : (E.rb.sp - 224#64 + 64#64) + 8#64 = E.rb.sp - 224#64 + 72#64 := by rw [BitVec.add_assoc]; rfl
  have h72_8 : (E.rb.sp - 224#64 + 72#64) + 8#64 = E.rb.sp - 224#64 + 80#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r1 = { r1 with
      x0 := len, x19 := E.vecPtr, x20 := 0#64, x21 := restPtr, x22 := len,
      x23 := len, x24 := E.slicePtr, x29 := (E.rb.sp - 224#64) + 160#64, sp := E.rb.sp - 224#64 } by
    cases r1; dsimp at hx0 hx19 hx20 hx21 hx22 hx23 hx24 hsp_r hx29_r
    subst hx0 hx19 hx20 hx21 hx22 hx23 hx24 hsp_r hx29_r; rfl]
  refine reaches_split_pair_u64 (E.rb.sp - 224#64 + 56#64) allocPtr 0#64 h56_8 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_pair_u64 (E.rb.sp - 224#64 + 72#64) len dWord h72_8 (by sep_frame; exact Entails.rfl) ?_
  rw [ptsTo_split_rest_take E.dataPtr E.dq E.bs rest k len.toNat hk_le hrest_drop hlen_le hdata_bd, ← hrest_ptr]
  sym_steps
  have hlen_pos : 1 ≤ len.toNat := by
    by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
  have hrp : restPtr.toNat = E.dataPtr.toNat + k := by
    rw [hrest_ptr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : E.dataPtr.toNat + k < 2 ^ 64)]
  have hm_src_bd : restPtr.toNat + len.toNat ≤ 2 ^ 64 := by omega
  sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok E.dq (rest.take len.toNat) E.hpl.runtime.sym_memcpy))
  have hcs_m : CalleeSavedPreserved _ _ := ‹_›
  have hs_m := bmSavedRegs_after_call hs hcs_m
  sym_open_inv as ⟨_⟩; rw [hrest_ptr]
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
    (show _ ⊢ (ptsTo E.dataPtr E.dq (E.bs.take k) ∗
        ptsTo (E.dataPtr + BitVec.ofNat 64 k) E.dq (rest.take len.toNat) ∗
        ptsTo (E.dataPtr + BitVec.ofNat 64 (k + len.toNat)) E.dq (rest.drop len.toNat)) ∗ _ by
      sep_frame; exact Entails.rfl))) ?_
  rw [(ptsTo_split_rest_take E.dataPtr E.dq E.bs rest k len.toNat hk_le hrest_drop hlen_le hdata_bd).symm, ← hrest_ptr]
  refine reaches_pair_u64 (E.rb.sp - 224#64 + 64#64) 0#64 len h64_8 (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_branch hblo_6c
  · exfalso; simp [BitVec.not_lt_zero] at hblo_6c
  · sym_steps; sym_branch hbhi_78
    · exfalso; simp [BitVec.lt_irrefl] at hbhi_78
    · sym_steps; sym_branch hbhs_80
      · exfalso
        have hhs : 2 ^ 64 ≤ (0#64 : BitVec 64).toNat + len.toNat := by simpa using hbhs_80
        have := len.isLt; change 2 ^ 64 ≤ 0 + len.toNat at hhs; omega
      · refine reaches_split_pair_u64 (E.rb.sp - 224#64 + 64#64) 0#64 len h64_8 (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_branch hblo_90
        · exfalso
          have hlt : BitVec.ofNat 64 rest.length < len := by simpa using hblo_90
          rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)] at hlt; omega
        · sym_steps to 0x22c
          refine reaches_pair_u64 E.slicePtr restPtr (BitVec.ofNat 64 rest.length) rfl (by sep_frame; exact Entails.rfl) ?_
          sym_steps; sym_branch hcbnz_ac
          · exfalso
            simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, csel_zero_min_eq_zero] at hcbnz_ac
            exact hcbnz_ac trivial
          · sym_steps; sym_branch htbnz_b8
            · sym_steps to 0x250
              apply reaches_set_x23 0#64 hd_shr
              sym_steps to 0x274
              refine reaches_prep_vec88 (E.rb.sp - 224#64) (a' := len) (b' := allocPtr) (c' := len)
                (by sep_frame; exact Entails.rfl) (by simp) (by simp) (by simp) ?_
              have hx0_from := hoff72; have hx8_from := hoff48
              sym_call (hfrom_even (E.rb.sp - 224#64 + 88#64) allocPtr (E.rb.sp - 224#64 + 112#64) len .full)
              have hcs_from : CalleeSavedPreserved _ _ := ‹_›
              have hs_from := bmSavedRegs_after_call hs_m hcs_from
              dsimp only [VecU8HeaderOwn, BytesValOwn]; rw [h88_8, h88_16, h112_16, h112_24]
              refine reaches_pair_u64 (E.rb.sp - 224#64 + 112#64) vtEven allocPtr h112_8 (by sep_frame; exact Entails.rfl) ?_
              refine reaches_pair_u64 (E.rb.sp - 224#64 + 56#64) allocPtr _ h56_8 (by sep_frame; exact Entails.rfl) ?_
              refine reaches_forget_pair_u64 (E.rb.sp - 224#64 + 56#64) (by sep_frame; exact Entails.rfl) ?_
              refine reaches_pair_u64 (E.rb.sp - 224#64 + 72#64) len dWord h72_8 (by sep_frame; exact Entails.rfl) ?_
              refine reaches_forget_pair_u64 (E.rb.sp - 224#64 + 72#64) (by sep_frame; exact Entails.rfl) ?_
              apply reaches_perm_from_2nd (hk_278 hs_from rfl rfl)
              dsimp only [BytesMergeSavedArea]
              sep_rw [pack_prostBufCursor_drop E.bufPtrPtr E.slicePtr E.dataPtr restPtr len
                E.bs rest k hbpp_bd hsl_bd hbs62 hdata_bd hk_le hrest_drop hrest_ptr hlen_le]; sep_perm
            · exfalso
              have hd0 : dWord.getLsbD 0 = true := by simpa [BitVec.truncate] using hd_lsb
              have hd0' := (BitVec.getLsbD_eq_getElem (x := dWord) (by decide : 0 < 64)).symm.trans hd0
              simp [hd0'] at htbnz_b8

private theorem bytes_merge_gen_ok_pos_at_130 {r0 : MachineRegs}
    (hsub48 : 48 ≤ E.subStack) (restPtr len : BitVec 64) (rest : List (BitVec 8))
    (k : Nat) (heapIn heapOut : SepProp)
    (plan : BytesMergePosPlan onExit pl ctx E.block E.subStack E.vecPtr len E.oldCap heapIn heapOut)
    (hlen_ne : len ≠ 0#64) (hlen_le : len.toNat ≤ rest.length)
    (hk_le : k ≤ E.bs.length) (hrest_drop : rest = E.bs.drop k)
    (hrest_ptr : restPtr = E.dataPtr + BitVec.ofNat 64 k)
    (hbs62 : E.bs.length < 2 ^ 62) (hdata_bd : E.dataPtr.toNat + E.bs.length ≤ 2 ^ 64)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hs : BytesMergeSavedRegs E.rb r0)
    (hx0 : r0.x0 = len) (hx19 : r0.x19 = E.vecPtr) (hx24 : r0.x24 = E.slicePtr) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x130#64)
      (ctx ∗ regsOwn r0 ∗ BytesMergeSavedArea E.rb E.subStack ∗
        ptsToUninit (E.rb.sp - 224#64) 160 ∗
        BmVecCapOwn E.block E.vecPtr .full E.oldCap E.oldBs ∗
        ProstBufCursorOwn E.bufPtrPtr E.slicePtr restPtr rest ∗
        ptsTo E.dataPtr E.dq E.bs ∗ heapIn)
      (E.okPost len rest
        (if E.oldCap < len.toNat then rawVecGrowCapGen 1 E.oldCap len.toNat else E.oldCap) heapOut) := by
  have hcode := E.hcode; have hsp := E.hsp; have hsp0_224 := E.hsp0_224
  have hv138 := E.hpl.no_veneers prostBytesMergeVecAtom.id 0x138
  have hv14c := E.hpl.no_veneers prostBytesMergeVecAtom.id 0x14c
  have hr_le : rest.length ≤ E.bs.length := by rw [hrest_drop, List.length_drop]; omega
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r0 = { r0 with
      x0 := len, x19 := E.vecPtr, x24 := E.slicePtr,
      x29 := (E.rb.sp - 224#64) + 160#64, sp := E.rb.sp - 224#64 } by
    cases r0; dsimp at hx0 hx19 hx24 hsp_r hx29_r; subst hx0 hx19 hx24 hsp_r hx29_r; rfl]
  sym_branch hcbz_ac
  · exfalso; exact hlen_ne (eq_of_beq hcbz_ac)
  · sym_open_inv [ProstBufCursorOwn] as ⟨hbpp_bd, hsl_bd, _⟩
    sym_steps
    sym_call (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) E.hpl.runtime hrt)
    have hcs_s : CalleeSavedPreserved _ _ := ‹_›; have hs_s := bmSavedRegs_after_call hs hcs_s
    sym_steps
    have ha_x0 : len = BitVec.ofNat 64 len.toNat := by simp
    have ha_x1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
    sym_call plan.halloc_step
    have hcs_a : CalleeSavedPreserved _ _ := ‹_›; have hs_a := bmSavedRegs_after_call hs_s hcs_a
    sym_open_inv as ⟨hallocNe, halloc16, hallocBd⟩
    sym_branch hcbz_ptr
    · exfalso; exact hallocNe (eq_of_beq hcbz_ptr)
    · rw [bm_scratch_split (E.rb.sp - 224#64) (by omega)]
      sym_steps; sym_branch hcbz_23
      · exfalso
        have hz := eq_of_beq hcbz_23; simp only [decide_eq_true_eq] at hz
        rw [csel_min_eq_left hlen_le (by omega)] at hz; exact hlen_ne hz
      · sym_steps; sym_branch hblo_2c
        · exfalso; simp [BitVec.not_lt_zero] at hblo_2c
        · sym_steps; sym_branch hbls_34
          · let raw9 := if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then len >>> 10
              else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then len.sshiftRight 10
              else len >>> 10 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 54 - 1)
            let sub9 := BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) - BitVec.ofNat 64 (countLeadingZeros raw9)
            let dExpr := BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) |||
              ((if decide (sub9 < 7#64) = true then sub9 else BitVec.zeroExtend 64 (BitVec.truncate 32 7#64)) <<< 2)
            have hd_eq : dExpr = 1#64 ||| ((if sub9 < 7#64 then sub9 else 7#64) <<< 2) := by
              dsimp only [dExpr]; simp only [decide_eq_true_eq]; rfl
            have hd_props := bytesMut_data_props sub9
            apply reaches_perm_from_2nd
            · refine bytes_merge_gen_copy_in_at_1d8 E hsub48 plan.vtEven plan.hfrom_even
                restPtr (callRetRegs hcs_a).x0 len dExpr rest k (plan.heapMid1 (callRetRegs hcs_a).x0)
                hlen_ne hlen_le hk_le hrest_drop hrest_ptr hbpp_bd hsl_bd hbs62 hdata_bd
                (even_ptr_lsb_false halloc16) hallocBd
                (by rw [hd_eq]; exact hd_props.1) (by rw [hd_eq]; exact hd_props.2) hrt
                (bmSavedRegs_step hs_a) rfl rfl rfl rfl rfl
                (by simp only [decide_eq_true_eq]; exact csel_min_eq_left hlen_le (by omega)) rfl
                (fun hs2 h19 h23 => bytes_merge_gen_append_at_278 E plan.vtEven plan.fnDropEven plan.hvt_even
                  (callRetRegs hcs_a).x0 len rest (plan.heapMid1 (callRetRegs hcs_a).x0) heapOut
                  (plan.append_ops (callRetRegs hcs_a).x0 hallocNe (even_ptr_lsb_false halloc16) hallocBd)
                  hlen_ne hlen_le hr_le hbs62 hallocNe (even_ptr_lsb_false halloc16) hallocBd hrt hs2 h19 h23)
            · dsimp only [BytesMergeSavedArea, callRetRegs]; sep_perm
          · exfalso
            simp only [decide_eq_true_eq] at hbls_34
            rw [csel_min_eq_left hlen_le (by omega)] at hbls_34; simp at hbls_34

end PosCopyAlloc

/-! ## 4. Unified Post-Varint Join Point (`+0x0e0`) -/

theorem bytes_merge_gen_after_varint_at_0e0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (E : BmFullEnv (onExit := onExit) (pl := pl) ctx .lengthDelimited)
    (len : BitVec 64) (rest : List (BitVec 8))
    (hbpp_bd : E.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl_bd : E.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbs62 : E.bs.length < 2 ^ 62) (hdata_bd : E.dataPtr.toNat + E.bs.length ≤ 2 ^ 64)
    (hdec_res : decodeVarint E.bs = some (len, rest))
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hs : BytesMergeSavedRegs E.rb rCur)
    (hx0 : rCur.x0 = len) (hx2 : rCur.x2 = E.bufPtrPtr) (hx19 : rCur.x19 = E.vecPtr) :
    Reaches onExit (pl.atomAddr prostBytesMergeVecAtom.id + 0x0e0#64)
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea E.rb (prostBytesMergeSubStack E.mErr) ∗
        ptsToUninit (E.rb.sp - 224#64) 160 ∗
        BmVecCapOwn E.mErr.Block E.vecPtr .full E.oldCap E.oldBs ∗
        ptsToU64 E.bufPtrPtr .full E.slicePtr ∗
        ptsToU64 E.slicePtr .full (E.dataPtr + BitVec.ofNat 64 (E.bs.length - rest.length)) ∗
        ptsToU64 (E.slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
        ptsTo E.dataPtr E.dq E.bs ∗ E.heapIn)
      E.genPost := by
  have hcode := E.hcode; have hsp0_bd : (E.rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := E.toCallEnv.hsp0_224
  have hvfc := E.hpl.no_veneers prostBytesMergeVecAtom.id 0x0fc
  have hsub48 : 48 ≤ prostBytesMergeSubStack E.mErr := (prostBytesMergeSubStack_bounds E.mErr).1
  obtain ⟨vtEmpty, fnDropEmpty, _, _, hvt_empty, _, hfrom_empty, _, hdrop_empty, _⟩ :=
    E.B.hwireErr.bytes_empty_and_even
  obtain ⟨hk_le, hrest_drop⟩ := drop_offset_of_decodeVarint_some hdec_res
  have hr_le : rest.length ≤ E.bs.length := by rw [hrest_drop, List.length_drop]; omega
  have hrest_bd : (E.dataPtr + BitVec.ofNat 64 (E.bs.length - rest.length)).toNat + rest.length ≤ 2 ^ 64 := by
    by_cases hr0 : rest.length = 0
    · rw [hr0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : E.bs.length - rest.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : E.dataPtr.toNat + (E.bs.length - rest.length) < 2 ^ 64)]; omega
  unfold BmFullEnv.genPost
  dsimp only [BytesMergeSavedArea, prostBytesMergeVecGenSpec]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x0 := len, x2 := E.bufPtrPtr, x19 := E.vecPtr,
      x29 := (E.rb.sp - 224#64) + 160#64, sp := E.rb.sp - 224#64 } by
    cases rCur; dsimp at hx0 hx2 hx19 hsp_r hx29_r; subst hx0 hx2 hx19 hsp_r hx29_r; rfl]
  sym_steps; sym_branch hbhs_len
  · have hlen_le : len.toNat ≤ rest.length := by
      have hge : len ≤ BitVec.ofNat 64 rest.length := by simpa using hbhs_len
      rwa [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)] at hge
    rw [mergeBytes_of_ok hdec_res hlen_le]; dsimp only
    rw [List.length_take_of_le hlen_le]
    have hpack_cur :
        (ptsToU64 E.bufPtrPtr .full E.slicePtr ∗
          ptsToU64 E.slicePtr .full (E.dataPtr + BitVec.ofNat 64 (E.bs.length - rest.length)) ∗
          ptsToU64 (E.slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢
        ProstBufCursorOwn E.bufPtrPtr E.slicePtr (E.dataPtr + BitVec.ofNat 64 (E.bs.length - rest.length)) rest :=
      pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hrest_bd⟩ Entails.rfl
    sym_branch htbz_63
    · by_cases hlen0 : len = 0#64
      · have htk0 : rest.take len.toNat = [] := by simp [hlen0]
        have hdr0 : rest.drop len.toNat = rest := by simp [hlen0]
        have hl0_nat : len.toNat = 0 := by simp [hlen0]
        rw [htk0, hdr0, hl0_nat]; simp only [Nat.not_lt_zero, ↓reduceIte]
        sym_branch hcbz0
        · apply reaches_perm_from_2nd
            (bytes_merge_gen_ok_zero_at_164 E.toCallEnv hsub48 vtEmpty fnDropEmpty
              hvt_empty hfrom_empty hdrop_empty (E.dataPtr + BitVec.ofNat 64 (E.bs.length - rest.length)) rest
              E.heapIn (E.heapOk 0) E.B.h_zero_heap rfl (bmSavedRegs_step hs) hlen0 rfl rfl rfl)
          dsimp only [BytesMergeSavedArea]; sep_rw [hpack_cur]; sep_perm
        · exfalso; simp only [beq_eq_false_iff_ne, ne_eq] at hcbz0; exact hcbz0 hlen0
      · apply reaches_perm_from_2nd
          (bytes_merge_gen_ok_pos_at_130 E.toCallEnv hsub48
            (E.dataPtr + BitVec.ofNat 64 (E.bs.length - rest.length)) len rest (E.bs.length - rest.length)
            E.heapIn (E.heapOk len.toNat) (E.B.pos_plan rfl len rest hdec_res hlen0 hlen_le)
            hlen0 hlen_le hk_le hrest_drop rfl hbs62 hdata_bd hrt (bmSavedRegs_step hs) rfl rfl rfl)
        dsimp only [BytesMergeSavedArea]; sep_rw [hpack_cur]; sep_perm
    · exfalso; rw [len_bit63_false (by omega)] at htbz_63; cases htbz_63
  · have hlen_gt : rest.length < len.toNat := by
      have hnot : ¬ (len ≤ BitVec.ofNat 64 rest.length) := by simpa using hbhs_len
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)] at hnot; omega
    rw [mergeBytes_of_underflow hdec_res hlen_gt]
    have hu160 : ptsToUninit (E.rb.sp - 224#64) 160 = ptsToUninit ((E.rb.sp - 224#64) + 0#64) (160 - 0) := by
      rw [BitVec.add_zero]
    rw [hu160,
      CodecsProst9.uninit_split_at (E.rb.sp - 224#64) 0 8 160 (by omega) (by omega),
      CodecsProst9.uninit_split_at (E.rb.sp - 224#64) 8 8 160 (by omega) (by omega),
      CodecsProst9.uninit_split_at (E.rb.sp - 224#64) 16 40 160 (by omega) (by omega),
      BitVec.add_zero, show BitVec.ofNat 64 (16 + 40) = 56#64 from rfl]
    sym_steps to 0x0f8
    apply reaches_perm_from_2nd
      (bytes_merge_gen_err_word_at_f8 E (E.dataPtr + BitVec.ofNat 64 (E.bs.length - rest.length))
        (BitVec.ofNat 64 rest.length) 0x8000000000000007#64 7 (by decide) (by decide) hvfc (bmSavedRegs_step hs))
    dsimp only [BytesMergeSavedArea]; sep_perm

end LibsignalBinary.Proofs.Protocol.CodecsProst11
