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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.BytesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1State -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeState -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc4b1 -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms
import GeneratedLean.WireAtoms
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Spqr.Poly

/-!
# Pooled `spqr::decode_state` Context Bundle & `SpqrZeroCapByteVecOwn` (`Spqr.PoolAlloc4a1`)

Part of [LibsignalBinary](../../../README.md).

Provides `SpqrDecodePoolDeps`, persistent `Spqr`/`Runtime`/`Wire` projections, `bytesFromVecDeps`,
`decode_varint_ok`, `SpqrZeroCapByteVecOwn`, and `prostBytesMergeFreshPoolSpec`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc4a1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk AbiSpec Dfrac Entails GName SepPersistent SepProp emp
  extract_pers length_leBytes64 pers_dup ptsTo ptsToU64 ptsTo_va_bound
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc sepConj_emp sepConj_mono
  sepExists_elim sepExists_intro
)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngBlock MallocngIface)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType decodeVarint encodeVarint)
open LibsignalBinary.Generated.Wire (
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom
  rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Wire.Spec (
  WireLoadedCtx WirePlacement WireSatisfiesModule wireLoadedCtx_to_bytes
)
open LibsignalBinary.Proofs.Wire.Top (wire_satisfies)
open LibsignalBinary.Proofs.Wire.Prost (ProstCodeCtx)
open LibsignalBinary.Proofs.Wire.BytesDefs (
  BytesVtableSlotsLoaded PromotableEvenVtableLoaded StaticVtableLoaded
  WireBytesLoadedCtx bytesFromVecEmptySpec bytesFromVecEvenSpec bytesFromVecSym
  promotableDropInlineSpec promotableEvenDropSym promotableEvenVtableSym staticDropSpec
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn extBytesFromVecSym)
open LibsignalBinary.Proofs.Spqr.RawVec (SpqrRawVecCodeCtx)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrExtRoCtx SpqrFullLoadedCtx SpqrFullPlacement
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  ProtoVarintCodeCtx SpqrBytesFromVecDeps decodeVarintAtom
  spqrBytesDropEmptySpec spqrBytesDropEvenSpec
  spqrBytesFromVecEmptySpec spqrBytesFromVecEvenSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  ProstSubCursorOwn decodeVarint_suffix prostSubCursorOwn_advance prostSubCursorOwn_split
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1State (ProtoMergeV1CodeCtx)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeState (
  ProtoDecodeCodeCtx ProtoDecodeCrossROData
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  SpqrPoolEnv prostDecodeVarintOkPoolSpec prost_decode_varint_ok_deserHeap0
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4b1 (
  bytesFreshPoolPhys bytesFreshPoolSlots6400 decodeVarint_encodeVarint
)

/-! ## 1. `SpqrDecodePoolDeps` & Persistent Context / `Wire` Projections -/

/-- Shared context bundle for pooled `spqr::decode_state` proofs on `DeserHeap0` and `mShared`. -/
structure SpqrDecodePoolDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (γ : GName) where
  env : SpqrPoolEnv onExit pl ctx γ
  hpl : SpqrFullPlacement pl
  hctx : ctx ⊢ SpqrFullLoadedCtx pl
  hro : ctx ⊢ SpqrExtRoCtx pl
  hplW : WirePlacement pl
  hwctx : ctx ⊢ WireLoadedCtx pl

theorem conseq_of {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {spec spec' : AbiSpec} (hok : AbiCallOk onExit entry ctx spec)
    (hstack : spec.stackNeed ≤ spec'.stackNeed)
    (hpre : ∀ rb, spec'.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ spec'.post rb rb') :
    AbiCallOk onExit entry ctx spec' :=
  AbiCallOk.conseq hstack hpre hpost hok

private theorem dup_ctx {ctx A B : SepProp} [SepPersistent ctx]
    (ha : ctx ⊢ A) (hb : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono ha hb)

private theorem ptsToU64_with_bound (addr v : BitVec 64) :
    ptsToU64 addr .discarded v ⊢
      ⌜addr.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU64 addr .discarded v := by
  have hlen : (leBytes64 v).length = 8 := length_leBytes64 v
  have hne : leBytes64 v ≠ [] := by intro h; simp [h] at hlen
  unfold ptsToU64
  refine Entails.trans (extract_pers (ptsTo_va_bound hne)) ?_
  refine pure_sepConj_elim_left fun hva => pure_sepConj_intro_left ?_ Entails.rfl
  rw [hlen] at hva
  exact Nat.le_trans hva (by decide : USER_VA_LIMIT ≤ 2 ^ 64)

private theorem or1_and_mask_even {p : BitVec 64} (heven : p.getLsbD 0 = false) :
    ((p ||| 1#64) &&& 0xfffffffffffffffe#64) = p := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  by_cases h0 : i = 0
  · subst h0
    rw [BitVec.getLsbD_eq_getElem (by decide)] at heven
    have hm0 : (0xfffffffffffffffe#64)[0] = false := by decide +revert
    simp [heven, hm0]
  · have h1 : (1#64)[i] = false := by
      have hfin : (⟨i, hi⟩ : Fin 64).val ≠ 0 := h0
      revert hfin; generalize (⟨i, hi⟩ : Fin 64) = j; decide +revert
    have hm : (0xfffffffffffffffe#64)[i] = true := by
      have hfin : (⟨i, hi⟩ : Fin 64).val ≠ 0 := h0
      revert hfin; generalize (⟨i, hi⟩ : Fin 64) = j; decide +revert
    simp [h1, hm]

theorem SpqrDecodePoolDeps.wireMod {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ) : WireSatisfiesModule pl :=
  wire_satisfies D.hplW

theorem SpqrDecodePoolDeps.prostCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ) : ctx ⊢ ProstCodeCtx pl :=
  Entails.trans D.hwctx (by unfold WireLoadedCtx; sep_cancel)

theorem SpqrDecodePoolDeps.bytesCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ) : ctx ⊢ WireBytesLoadedCtx pl :=
  wireLoadedCtx_to_bytes D.hwctx

theorem SpqrDecodePoolDeps.mergeV1Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ) : ctx ⊢ ProtoMergeV1CodeCtx pl :=
  Entails.trans D.hctx (by unfold SpqrFullLoadedCtx; sep_cancel)

theorem SpqrDecodePoolDeps.rawVecCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ) : ctx ⊢ SpqrRawVecCodeCtx pl :=
  Entails.trans D.hctx (by
    unfold SpqrFullLoadedCtx LibsignalBinary.Proofs.Spqr.Poly.PolyLoadedCtx
    sep_cancel)

theorem SpqrDecodePoolDeps.varintCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ) : ctx ⊢ ProtoVarintCodeCtx pl :=
  Entails.trans D.hctx (by
    unfold SpqrFullLoadedCtx LibsignalBinary.Proofs.Spqr.Poly.PolyLoadedCtx
      SpqrRawVecCodeCtx LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrPrimaryExtra0
      ProtoVarintCodeCtx
    sep_cancel)

theorem SpqrDecodePoolDeps.memcpyCodeCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ) : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
  Entails.trans D.env.hrt (by unfold RuntimeLoadedCtx; sep_cancel)

theorem SpqrDecodePoolDeps.decodeCodeCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ) : ctx ⊢ ProtoDecodeCodeCtx pl := by
  unfold ProtoDecodeCodeCtx
  refine dup_ctx (Entails.trans D.hctx (by
    unfold SpqrFullLoadedCtx LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrPrimaryExtra0
      LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrPrimaryExtra1
      LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrPrimaryExtra2
    sep_cancel)) ?_
  refine dup_ctx (Entails.trans D.hctx (by
    unfold SpqrFullLoadedCtx LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrPrimaryExtra0
      LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrPrimaryExtra1
      LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrPrimaryExtra2
    sep_cancel)) ?_
  refine dup_ctx (Entails.trans D.hctx (by
    unfold SpqrFullLoadedCtx LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrPrimaryExtra0
      LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrPrimaryExtra1
      LibsignalBinary.Proofs.Spqr.BundleLoadedCtx.SpqrPrimaryExtra2
    sep_cancel)) ?_
  exact dup_ctx D.mergeV1Ctx (dup_ctx D.rawVecCtx (dup_ctx D.prostCtx D.memcpyCodeCtx))

theorem SpqrDecodePoolDeps.decodeRoCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ) : ProtoDecodeCrossROData pl ctx where
  h_ro_cst8_0 := Entails.trans D.hro (by unfold SpqrExtRoCtx; sep_cancel)
  v1 := {
    h_ro_cst8_48 := Entails.trans D.hro (by unfold SpqrExtRoCtx; sep_cancel)
    h_ro_cst16_0 := Entails.trans D.hro (by unfold SpqrExtRoCtx; sep_cancel)
    h_ro_cst16_10 := Entails.trans D.hro (by unfold SpqrExtRoCtx; sep_cancel)
    h_ro_cst16_20 := Entails.trans D.hro (by unfold SpqrExtRoCtx; sep_cancel)
    h_ro_cst16_30 := Entails.trans D.hro (by unfold SpqrExtRoCtx; sep_cancel)
    h_ro_cst16_40 := Entails.trans D.hro (by unfold SpqrExtRoCtx; sep_cancel)
    h_ro_cst16_50 := Entails.trans D.hro (by unfold SpqrExtRoCtx; sep_cancel)
    h_ro_cst16_60 := Entails.trans D.hro (by unfold SpqrExtRoCtx; sep_cancel)
    h_ro_cst16_70 := Entails.trans D.hro (by unfold SpqrExtRoCtx; sep_cancel)
  }

theorem SpqrDecodePoolDeps.memcpy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ) (dq : Dfrac) (src : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
  AbiCallOk.mono_ctx D.memcpyCodeCtx (memcpy_uninit_sym_ok dq src D.hpl.protoDecode.sym_memcpy)

/-- Instantiates `SpqrBytesFromVecDeps` on any `m : MallocngIface onExit pl` backed by `ctx ⊢ m.Ctx`. -/
theorem SpqrDecodePoolDeps.bytesFromVecDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ)
    (m : MallocngIface onExit pl) (hm : ctx ⊢ m.Ctx) :
    SpqrBytesFromVecDeps onExit pl ctx m.Heap m.Block
      (pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom.id)
      (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom.id)
      (pl.symAddr promotableEvenVtableSym)
      (pl.symAddr promotableEvenDropSym)
      48 (48 + m.freeStackNeed) := by
  have hw := D.wireMod
  have hb := D.bytesCtx
  have hsym_eq : extBytesFromVecSym = bytesFromVecSym := rfl
  refine
    { vt_empty_slot := ?_
      vt_even_slot := ?_
      from_empty_ok := fun vecHdrPtr bufPtr sretPtr => ?_
      from_even_ok := fun vecHdrPtr bufPtr sretPtr len => ?_
      drop_empty_ok := ?_
      drop_even_ok := fun bufPtr cap pa sa => ?_ }
  · refine Entails.trans (Entails.trans hb hw.bytes.static_vtable_ok) ?_
    refine Entails.trans ?_ (ptsToU64_with_bound _ _)
    unfold StaticVtableLoaded BytesVtableSlotsLoaded; sep_cancel
  · refine Entails.trans (Entails.trans hb hw.bytes.promotable_even_vtable_ok) ?_
    refine Entails.trans ?_ (ptsToU64_with_bound _ _)
    unfold PromotableEvenVtableLoaded BytesVtableSlotsLoaded; sep_cancel
  · rw [hsym_eq]
    refine conseq_of (hw.bytes.from_vec_empty_ok (onExit := onExit) vecHdrPtr bufPtr sretPtr .full hb)
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    · dsimp only [spqrBytesFromVecEmptySpec, bytesFromVecEmptySpec,
        LibsignalBinary.Proofs.Wire.BytesDefs.VecU8HeaderOwn]; sep_perm
    · dsimp only [spqrBytesFromVecEmptySpec, bytesFromVecEmptySpec,
        LibsignalBinary.Proofs.Wire.BytesDefs.VecU8HeaderOwn,
        LibsignalBinary.Proofs.Wire.BytesDefs.BytesValOwn]; sep_perm
  · rw [hsym_eq]
    refine conseq_of (hw.bytes.from_vec_even_ok (onExit := onExit) vecHdrPtr bufPtr sretPtr len .full hb)
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    · dsimp only [spqrBytesFromVecEvenSpec, bytesFromVecEvenSpec,
        LibsignalBinary.Proofs.Wire.BytesDefs.VecU8HeaderOwn]; sep_perm
    · dsimp only [spqrBytesFromVecEvenSpec, bytesFromVecEvenSpec,
        LibsignalBinary.Proofs.Wire.BytesDefs.VecU8HeaderOwn,
        LibsignalBinary.Proofs.Wire.BytesDefs.BytesValOwn]; sep_perm
  · refine conseq_of (hw.bytes.static_drop_ok (onExit := onExit) hb)
      (by dsimp [staticDropSpec, spqrBytesDropEmptySpec]; omega)
      (fun _ => by dsimp only [spqrBytesDropEmptySpec, staticDropSpec]; sep_perm)
      (fun _ _ => Entails.rfl)
  · refine conseq_of (hw.bytes.promotable_even_drop_inline_ok m.Heap m.Block
      (bufPtr ||| 1#64) (bufPtr + BitVec.ofNat 64 cap) cap 0 pa sa m.freeStackNeed hb
      (rust_dealloc_block_in_runtime_ctx m ((bufPtr ||| 1#64) &&& 0xfffffffffffffffe#64)
        (cap + 0) pa sa D.env.hplR D.env.hrt hm))
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    · simp only [spqrBytesDropEvenSpec, promotableDropInlineSpec, ↓reduceIte, Nat.add_zero]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, heven, hne, h1, h63, hbd⟩ => ?_
      have hmask := or1_and_mask_even heven
      rw [hmask]
      refine pure_sepConj_intro_left ⟨hx0, hx1, hx2, ?_, hne, rfl, h1, h63, hbd⟩ Entails.rfl
      simp
    · simp only [spqrBytesDropEvenSpec, promotableDropInlineSpec, Nat.add_zero]
      exact Entails.rfl

theorem SpqrDecodePoolDeps.decode_varint_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs bs' : List (BitVec 8)) (val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat)
    (hbs_lt : bs.length < 2 ^ 64) (hdv : decodeVarint bs = .ok (val, bs')) :
    AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (prostDecodeVarintOkPoolSpec γ pl bufPtrPtr slicePtr dataPtr dq bs bs' val
        gid0 ma0 m0 paFloor saFloor remP remS) :=
  prost_decode_varint_ok_deserHeap0 D.env bufPtrPtr slicePtr dataPtr dq bs bs' val
    gid0 ma0 m0 paFloor saFloor remP remS hbs_lt hdv D.hpl.protoEncode D.hpl.prostErr
    D.varintCtx D.prostCtx

/-! ## 2. Fresh (`cap = 0`) `Vec<u8>` Ownership & `prostBytesMergeFreshPoolSpec` -/

/-- Freshly zero-initialized `Vec<u8>` header (`cap = 0, ptr = oldPtr ≠ 0, len = 0`). -/
@[expose] def SpqrZeroCapByteVecOwn (vecPtr : BitVec 64) : SepProp :=
  ∃ₛ oldPtr : BitVec 64,
    ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ oldPtr ≠ 0#64⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64

theorem zeroCapByteVec_of_words (vecPtr oldPtr : BitVec 64)
    (hb : vecPtr.toNat + 24 ≤ 2 ^ 64) (hne : oldPtr ≠ 0#64) :
    (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64) ⊢ SpqrZeroCapByteVecOwn vecPtr := by
  unfold SpqrZeroCapByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ oldPtr)
  exact pure_sepConj_intro_left ⟨hb, hne⟩ Entails.rfl

theorem zeroCapByteVec_to_spqrByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (vecPtr : BitVec 64) :
    SpqrZeroCapByteVecOwn vecPtr ⊢ SpqrByteVecOwn block vecPtr .full [] := by
  unfold SpqrZeroCapByteVecOwn SpqrByteVecOwn
  refine sepExists_elim fun oldPtr => pure_sepConj_elim_left fun ⟨hb, hne⟩ => ?_
  have hob : oldPtr.toNat + 0 ≤ 2 ^ 64 := by have := oldPtr.isLt; omega
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ oldPtr)
  refine pure_sepConj_intro_left ⟨hb, by simp, by decide, hne, hob⟩ ?_
  simp only [List.length_nil, ↓reduceIte, sepConj_emp]
  exact Entails.rfl

/-- Pooled `AbiSpec` for `prost::encoding::bytes::merge` on a `cap = 0` `Vec<u8>` at `vecPtr`
when `decodeVarint bs = .ok (len, rest)` and `len.toNat ≤ rest.length`. -/
@[expose] def prostBytesMergeFreshPoolSpec (γ : GName) (pl : LinkPlacement)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs rest : List (BitVec 8)) (len : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat) : AbiSpec where
  stackNeed := 5264
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = WireType.lengthDelimited.toU32.truncate 8 ∧
      rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      bytesFreshPoolPhys len.toNat ≤ remP ∧
      bytesFreshPoolSlots6400 len.toNat ≤ remS⌝ ∗
    SpqrZeroCapByteVecOwn vecPtr ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS
  post := fun _ rb' =>
    let bs' := rest.drop len.toNat
    ⌜rb'.x0 = 0#64⌝ ∗
    SpqrByteVecOwn (MallocngBlock γ) vecPtr .full (rest.take len.toNat) ∗
    ProstBufCursorOwn bufPtrPtr slicePtr
      (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
    ptsTo dataPtr dq bs ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remP - bytesFreshPoolPhys len.toNat) (remS - bytesFreshPoolSlots6400 len.toNat)

@[simp] theorem prostBytesMergeFreshPoolSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs rest : List (BitVec 8)) (len : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat) :
    (prostBytesMergeFreshPoolSpec γ pl vecPtr bufPtrPtr slicePtr dataPtr dq bs rest len
      gid0 ma0 m0 paFloor saFloor remP remS).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem prostBytesMergeFreshPoolSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs rest : List (BitVec 8)) (len : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat) :
    (prostBytesMergeFreshPoolSpec γ pl vecPtr bufPtrPtr slicePtr dataPtr dq bs rest len
      gid0 ma0 m0 paFloor saFloor remP remS).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. `ProstSubCursorOwn` Varint Sub-Cursor Wrappers on `DeserHeap0` -/

/-- Sub-cursor `AbiSpec` for `prost::encoding::varint::decode_varint` on `DeserHeap0`. -/
@[expose] def subDecodeVarintOkPoolSpec (γ : GName) (pl : LinkPlacement)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac)
    (baseBs cur cur' : List (BitVec 8)) (val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat) : AbiSpec where
  stackNeed := 5040
  pre := fun rb =>
    ⌜rb.x0 = bufPtrPtr⌝ ∗
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗
    ptsTo basePtr dq baseBs ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗
    ptsTo basePtr dq baseBs ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS

@[simp] theorem subDecodeVarintOkPoolSpec_frameX16 (γ : GName) (pl : LinkPlacement)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac)
    (baseBs cur cur' : List (BitVec 8)) (val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat) :
    (subDecodeVarintOkPoolSpec γ pl bufPtrPtr slicePtr basePtr dq baseBs cur cur' val
      gid0 ma0 m0 paFloor saFloor remP remS).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem subDecodeVarintOkPoolSpec_frameX30 (γ : GName) (pl : LinkPlacement)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac)
    (baseBs cur cur' : List (BitVec 8)) (val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat) :
    (subDecodeVarintOkPoolSpec γ pl bufPtrPtr slicePtr basePtr dq baseBs cur cur' val
      gid0 ma0 m0 paFloor saFloor remP remS).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sub_decode_varint_ok_deserHeap0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac)
    (baseBs cur cur' : List (BitVec 8)) (val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat)
    (hcur_lt : cur.length < 2 ^ 64) (hdv : decodeVarint cur = .ok (val, cur')) :
    AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (subDecodeVarintOkPoolSpec γ pl bufPtrPtr slicePtr basePtr dq baseBs cur cur' val
        gid0 ma0 m0 paFloor saFloor remP remS) := by
  let k := baseBs.length - cur.length
  let R : SepProp :=
    ptsTo basePtr dq (baseBs.take k) ∗
      ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧
        cur = baseBs.drop k⌝
  have hok := AbiCallOk.frame R
    (D.decode_varint_ok bufPtrPtr slicePtr (basePtr + BitVec.ofNat 64 k) dq cur cur' val
      gid0 ma0 m0 paFloor saFloor remP remS hcur_lt hdv)
  have ⟨hcur'_lt, hcur'_drop⟩ := decodeVarint_suffix hdv
  refine conseq_of hok (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
  · dsimp only [subDecodeVarintOkPoolSpec, prostDecodeVarintOkPoolSpec, AbiSpec.frame, R]
    sep_rw [prostSubCursorOwn_split bufPtrPtr slicePtr basePtr dq baseBs cur]
    dsimp only [k]
    sep_perm
  · dsimp only [subDecodeVarintOkPoolSpec, prostDecodeVarintOkPoolSpec, AbiSpec.frame, R]
    simp only [sepConj_assoc]
    refine pure_sepConj_elim_left fun hret => ?_
    refine pure_sepConj_intro_left hret ?_
    have hpull :
        (ProstBufCursorOwn bufPtrPtr slicePtr
            ((basePtr + BitVec.ofNat 64 k) + BitVec.ofNat 64 (cur.length - cur'.length)) cur' ∗
          ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS ∗
          ptsTo basePtr dq (baseBs.take k) ∗
          ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧
            cur = baseBs.drop k⌝) ⊢
        (⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧
          cur = baseBs.drop k⌝ ∗
          ((ProstBufCursorOwn bufPtrPtr slicePtr
              ((basePtr + BitVec.ofNat 64 k) + BitVec.ofNat 64 (cur.length - cur'.length)) cur' ∗
            ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗
            ptsTo basePtr dq (baseBs.take k)) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remP remS)) := by sep_perm
    refine Entails.trans hpull (pure_sepConj_elim_left fun ⟨hle1, hbnd, hcur1⟩ => ?_)
    have hadv : (_ ⊢ _) := prostSubCursorOwn_advance bufPtrPtr slicePtr basePtr dq baseBs cur cur'
      hle1 hbnd hcur1 (Nat.le_of_lt hcur'_lt) hcur'_drop
    sep_rw [hadv]
    sep_perm

theorem sub_decode_varint_canonical_deserHeap0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (D : SpqrDecodePoolDeps onExit pl ctx γ)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac)
    (baseBs tail : List (BitVec 8)) (val : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remP remS : Nat)
    (htail_lt : (encodeVarint val ++ tail).length < 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (subDecodeVarintOkPoolSpec γ pl bufPtrPtr slicePtr basePtr dq
        baseBs (encodeVarint val ++ tail) tail val gid0 ma0 m0 paFloor saFloor remP remS) :=
  sub_decode_varint_ok_deserHeap0 D bufPtrPtr slicePtr basePtr dq baseBs
    (encodeVarint val ++ tail) tail val gid0 ma0 m0 paFloor saFloor remP remS htail_lt
    (decodeVarint_encodeVarint val tail)

end LibsignalBinary.Proofs.Spqr.PoolAlloc4a1
