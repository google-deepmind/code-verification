/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.BytesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# Shared External `Wire` & `Spqr` Re-Heaping Bridges (`Common.PoolPotentialCoreWire`)

Part of [LibsignalBinary](../../../README.md) —
Phase 2 (Subsystem Proofs).

Provides the shared `protocolExtWire_reheap` and `decodeVarintSlow_reheap` bridges lifting
`ProtocolExtWire` and `Spqr.Varint.decode_varint_slow_sym_ok` to any `MallocngIface onExit pl`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Common.PoolPotentialCoreWire

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails AbiCallOk ptsTo pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rdlAllocSpec rdlReallocGrowSpec rustNoAllocShimSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx rust_realloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Wire.BytesDefs (WireBytesLoadedCtx
  PromotableEvenVtableLoaded promotableEvenVtableSym promotableEvenDropSym
  bytesFromVecEvenSpec promotableDropInlineSpec)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym
  prostErrFromCallSpec decodeVarintSlowSpec decode_varint_slow_sym_ok)
open LibsignalBinary.Proofs.Protocol.Placement (decodeErrorFromKindSym decodeErrorPushSym
  bytesFromVecSym decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn ProstStackEntry)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire prostDecodeErrorFromCallSpec
  prostDecodeErrorPushCallSpec bytesFromVecEvenCallSpec promotableEvenDropInlineCallSpec
  decodeVarintSlowCallSpec)

private theorem prostInnerOwn_wire_iff (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat)
    (es : List ProstStackEntry) :
    Wire.Prost.ProstDecodeErrorInnerOwn block boxPtr kindBytes cap
      (es.map fun e => ⟨e.msgPtr, e.msgLen, e.fieldPtr, e.fieldLen⟩) =
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es := by
  unfold Wire.Prost.ProstDecodeErrorInnerOwn ProstDecodeErrorInnerOwn
    Wire.Prost.ProstStackBufOwn Protocol.DefsLayout.ProstStackBufOwn
  have hbs : Wire.Prost.prostStackBytes
      (es.map fun e => ⟨e.msgPtr, e.msgLen, e.fieldPtr, e.fieldLen⟩) =
      Protocol.DefsLayout.prostStackBytes es := by
    induction es with
    | nil => rfl
    | cons e tl ih =>
      dsimp only [List.map, Wire.Prost.prostStackBytes, Protocol.DefsLayout.prostStackBytes,
        Wire.Prost.prostStackEntryBytes, Protocol.DefsLayout.prostStackEntryBytes]
      rw [ih]
  simp only [List.length_map, List.map_eq_nil_iff, hbs]

theorem protocolExtWire_reheap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m m' : MallocngIface onExit pl}
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm' : ctx ⊢ m'.Ctx) (h64 : 64 ≤ m'.reallocStackNeed) :
    ProtocolExtWire onExit pl ctx m' := by
  have hbCtx : ctx ⊢ WireBytesLoadedCtx pl :=
    Entails.trans hwireCtx (by unfold WireLoadedCtx; sep_cancel)
  have hshim : AbiCallOk onExit (pl.symAddr Wire.Prost.rustNoAllocShimSym) ctx rustNoAllocShimSpec :=
    rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  refine
    { uuid_try_parse_ok := hwire.uuid_try_parse_ok
      prost_err_from_ok := fun kindPtr dq kindBytes pa sa => ?_
      prost_err_push_ok := fun selfPtr dq boxPtr kindBytes cap es entry pa sa => ?_
      bytes_empty_and_even := ?_ }
  · have halloc : AbiCallOk onExit (pl.symAddr Wire.Prost.rustAllocSym) ctx
        (rdlAllocSpec m'.Heap m'.Block pa sa m'.mallocStackNeed) :=
      rust_alloc_in_runtime_ctx m' pa sa hplR hrt hm'
    have hok : AbiCallOk onExit (pl.symAddr decodeErrorFromKindSym) ctx
        (Wire.Prost.prostDecodeErrorFromSpec m'.Heap m'.Block kindPtr dq kindBytes
          pa sa m'.mallocStackNeed) :=
      hwireMod.prost_decode_error_from_ok m'.Heap m'.Block kindPtr dq kindBytes
        pa sa m'.mallocStackNeed hwireCtx hshim halloc
    refine AbiCallOk.conseq ?_ ?_ (fun _ rb' => ?_) hok
    · exact Nat.le_refl _
    · intro _; exact Entails.rfl
    · dsimp only [Wire.Prost.prostDecodeErrorFromSpec, prostDecodeErrorFromCallSpec]
      have heq := prostInnerOwn_wire_iff m'.Block rb'.x0 kindBytes 0 []
      dsimp only [List.map] at heq; rw [heq]; exact Entails.rfl
  · let fMap : ProstStackEntry → Wire.Prost.ProstStackEntry :=
      fun e => ⟨e.msgPtr, e.msgLen, e.fieldPtr, e.fieldLen⟩
    have hr_ok : ∀ oldPtr, AbiCallOk onExit (pl.symAddr Wire.Prost.rustReallocSym) ctx
        (rdlReallocGrowSpec m'.Heap m'.Block oldPtr
          (Wire.Prost.prostStackBytes (es.map fMap)) (32 * cap) pa sa m'.reallocStackNeed) :=
      fun oldPtr => by
        have h1 := rust_realloc_in_runtime_ctx m' oldPtr
          (Wire.Prost.prostStackBytes (es.map fMap)) (32 * cap) pa sa hplR hrt hm'
        rw [show Nat.max 64 m'.reallocStackNeed = m'.reallocStackNeed from by
          unfold Nat.max; omega] at h1
        exact h1
    have halloc : AbiCallOk onExit (pl.symAddr Wire.Prost.rustAllocSym) ctx
        (rdlAllocSpec m'.Heap m'.Block pa sa m'.mallocStackNeed) :=
      rust_alloc_in_runtime_ctx m' pa sa hplR hrt hm'
    have hok : AbiCallOk onExit (pl.symAddr decodeErrorPushSym) ctx
        (Wire.Prost.prostDecodeErrorPushSpec m'.Heap m'.Block selfPtr dq boxPtr kindBytes
          cap (es.map fMap) (fMap entry) pa sa m'.mallocStackNeed m'.reallocStackNeed) :=
      hwireMod.prost_decode_error_push_ok m'.Heap m'.Block selfPtr dq boxPtr kindBytes
        cap (es.map fMap) (fMap entry) pa sa m'.mallocStackNeed m'.reallocStackNeed
        hwireCtx hshim halloc hr_ok
    refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_) hok
    · exact Nat.le_refl _
    · dsimp only [Wire.Prost.prostDecodeErrorPushSpec, prostDecodeErrorPushCallSpec,
        Wire.Prost.ProstPushBudgetOk, Protocol.DefsSpecsWire.ProstPushBudgetOk,
        Wire.Prost.prostRawVecGrowOneCap, Protocol.DefsSpecsWire.prostRawVecGrowOneCap]
      rw [List.length_map, prostInnerOwn_wire_iff]; exact Entails.rfl
    · dsimp only [Wire.Prost.prostDecodeErrorPushSpec, prostDecodeErrorPushCallSpec,
        Wire.Prost.prostPushCapAfter, Protocol.DefsSpecsWire.prostPushCapAfter,
        Wire.Prost.prostPushPhysAfter, Protocol.DefsSpecsWire.prostPushPhysAfter,
        Wire.Prost.prostPushSlotsAfter, Protocol.DefsSpecsWire.prostPushSlotsAfter,
        Wire.Prost.prostRawVecGrowOneCap, Protocol.DefsSpecsWire.prostRawVecGrowOneCap]
      have hmap_app : es.map fMap ++ [fMap entry] = (es ++ [entry]).map fMap := by simp
      rw [List.length_map, hmap_app, prostInnerOwn_wire_iff]; exact Entails.rfl
  · obtain ⟨vtE, fnE, _, _, hvtE, _, hfromE, _, hdropE, _⟩ := hwire.bytes_empty_and_even
    refine ⟨vtE, fnE, pl.symAddr promotableEvenVtableSym, pl.symAddr promotableEvenDropSym,
      hvtE, ?_, hfromE, ?_, hdropE, ?_⟩
    · refine Entails.trans (Entails.trans hbCtx hwireMod.bytes.promotable_even_vtable_ok) ?_
      unfold PromotableEvenVtableLoaded Wire.BytesDefs.BytesVtableSlotsLoaded; sep_cancel
    · intro vecPtr bufPtr sretPtr len dq
      have hok : AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
          (bytesFromVecEvenSpec pl vecPtr bufPtr sretPtr len dq) :=
        hwireMod.bytes.from_vec_even_ok vecPtr bufPtr sretPtr len dq hbCtx
      refine AbiCallOk.conseq (by dsimp only [bytesFromVecEvenSpec, bytesFromVecEvenCallSpec]; omega)
        (fun _ => by
          dsimp only [bytesFromVecEvenSpec, bytesFromVecEvenCallSpec,
            Wire.BytesDefs.VecU8HeaderOwn, Protocol.DefsSpecsWire.VecU8HeaderOwn]; exact Entails.rfl)
        (fun _ _ => by
          dsimp only [bytesFromVecEvenSpec, bytesFromVecEvenCallSpec,
            Wire.BytesDefs.VecU8HeaderOwn, Protocol.DefsSpecsWire.VecU8HeaderOwn,
            Wire.BytesDefs.BytesValOwn, Protocol.DefsSpecsWire.BytesValOwn]; exact Entails.rfl) hok
    · intro dataVal slicePtr off len pa sa
      have hok := hwireMod.bytes.promotable_even_drop_inline_ok m'.Heap m'.Block
        dataVal slicePtr off len pa sa m'.freeStackNeed hbCtx
        (rust_dealloc_block_in_runtime_ctx m' (dataVal &&& 0xfffffffffffffffe#64)
          (off + len) pa sa hplR hrt hm')
      exact AbiCallOk.conseq (Nat.le_refl _)
        (fun _ => by dsimp only [promotableDropInlineSpec, promotableEvenDropInlineCallSpec]; exact Entails.rfl)
        (fun _ _ => Entails.rfl) hok

theorem decodeVarintSlow_reheap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m' : MallocngIface onExit pl}
    (hwire' : ProtocolExtWire onExit pl ctx m')
    (hcode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hsym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id)
    (hven : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none) :
    ∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs pa sa,
      AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
        (decodeVarintSlowCallSpec (96 + m'.mallocStackNeed) outerPtr sliceCellPtr dataPtr
          dqOuter dqData bs
          (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m'.Heap pa sa)
          (fun kindBs boxPtr =>
            ProstDecodeErrorInnerOwn m'.Block boxPtr kindBs 0 [] ∗
            m'.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))) := by
  intro outerPtr sliceCellPtr dataPtr dqOuter dqData bs pa sa
  have hok : AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        (32 + m'.mallocStackNeed)
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m'.Heap pa sa)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m'.Block boxPtr kindBs 0 [] ∗
          m'.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))) :=
    decode_varint_slow_sym_ok outerPtr sliceCellPtr dataPtr dqOuter dqData bs
      (32 + m'.mallocStackNeed)
      (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m'.Heap pa sa)
      (fun kindBs boxPtr =>
        ProstDecodeErrorInnerOwn m'.Block boxPtr kindBs 0 [] ∗
        m'.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))
      hsym hcode hven fun kindPtr kindBytes => by
        have herr : AbiCallOk onExit (pl.symAddr Spqr.Varint.prostDecodeErrorFromSym) ctx
            (prostDecodeErrorFromCallSpec m'.Heap m'.Block kindPtr .full kindBytes
              pa sa (32 + m'.mallocStackNeed)) :=
          hwire'.prost_err_from_ok kindPtr .full kindBytes pa sa
        refine AbiCallOk.conseq
          (by dsimp only [prostErrFromCallSpec, prostDecodeErrorFromCallSpec]; exact Nat.le_refl _)
          (fun _ => ?_)
          (fun _ _ => by dsimp only [prostErrFromCallSpec, prostDecodeErrorFromCallSpec]; exact Entails.rfl) herr
        dsimp only [prostErrFromCallSpec, prostDecodeErrorFromCallSpec]
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => Entails.trans
          (by sep_perm : (ptsTo kindPtr .full kindBytes ∗
              (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m'.Heap pa sa)) ⊢
            ⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
            (ptsTo kindPtr .full kindBytes ∗ m'.Heap pa sa))
          (pure_sepConj_elim_left fun ⟨hp72, hs72⟩ =>
            pure_sepConj_intro_left ⟨h1, h2, h3, hp72, hs72⟩ Entails.rfl)
  refine AbiCallOk.conseq (by dsimp only [decodeVarintSlowSpec, decodeVarintSlowCallSpec]; omega)
    (fun _ => by
      dsimp only [decodeVarintSlowSpec, decodeVarintSlowCallSpec,
        Spqr.Varint.SliceRefOwn, Protocol.DefsSpecsWire.SliceRefOwn]; exact Entails.rfl)
    (fun _ _ => by
      dsimp only [decodeVarintSlowSpec, decodeVarintSlowCallSpec,
        Spqr.Varint.DecodeVarintSlowPost, Protocol.DefsSpecsWire.DecodeVarintSlowPost,
        Spqr.Varint.SliceRefOwn, Protocol.DefsSpecsWire.SliceRefOwn,
        Spqr.Varint.invalidVarintKindWord, Protocol.DefsSpecsWire.invalidVarintKindWord]
      cases CryptoVerification.LibsignalTripleRatchet.varintSlow bs <;> exact Entails.rfl) hok

end LibsignalBinary.Proofs.Common.PoolPotentialCoreWire
