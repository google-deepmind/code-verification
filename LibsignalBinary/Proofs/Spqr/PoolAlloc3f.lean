/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase
import LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPb
import LibsignalBinary.Proofs.Spqr.PolyCodec
import LibsignalBinary.Proofs.Spqr.Poly
import LibsignalBinary.Proofs.Spqr.PoolAlloc3a1
import LibsignalBinary.Proofs.Spqr.PoolAlloc3a

/-!
# Pooled `PolyDecoder::from_pb` Contract (`Spqr.PoolAlloc3f`)

Part of [LibsignalBinary](../../../README.md).

Re-exports `PoolAlloc3f1a` and proves `poly_decoder_from_pb_shared_ok` over
`(env.mShared gid0 ma0 m0 paFloor saFloor)` by instantiating
`PolyCodecDecFromPb.poly_decoder_from_pb_unified_atom_ok` at `deserHeap0TightAllocIface` with zero
duplicated assembly steps.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc3f

export LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a (
  polyDecFromPbSmallB polyDecFromPbPoolPhys polyDecFromPbPoolSlots polyDecFromPbPoolSN
)
export LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a (
  polyDecFromPbPoolPhys_le polyDecFromPbPoolSlots_le polyDecoderResOwn_entails_outOwn
)

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails GName
  ptsToUninit sepConj_mono_right sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.MuslRust (memsetUninitSpec memmoveInBufSpec)
open CryptoVerification.LibsignalSpqrV1 (
  PolyDecoder ProtoPolynomialDecoder PolynomialError
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (keep_pure)
open LibsignalBinary.Proofs.Spqr.Defs (ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderFromPbAtom)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  SpqrPolyFromPbCodeCtx SpqrFromPbDeps
  decFromPbPhysCost decFromPbSlotsCost decFromPbExactCost PolyDecFromPbExactMaxOk
)
open LibsignalBinary.Proofs.Spqr.PolyCodecDecFromPb (
  polyDecoderFromPbUnifiedSpec polyDecoderFromPbSpec
  poly_decoder_from_pb_unified_atom_ok poly_decoder_from_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PolyCodec (SpqrPolyCodecCodeCtx)
open LibsignalBinary.Proofs.Spqr.Poly (PolyLoadedCtx)
open LibsignalBinary.Proofs.Spqr.StatesDefs (polyDecoderFromPbCallSpec)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullPlacement SpqrFullLoadedCtx)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  SpqrPoolEnv sharedPool_to_deserHeap0 deserHeap0_to_sharedPool
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3a1 (tightPoolPhys tightPoolSlots6400)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3a (
  spqrFull_to_poly env_shim_ok env_memcpy_ok mk_poly_ext_deps_shared
  mShared_heap_le_max deserHeap0TightAllocIface
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3f1a (
  decFromPbTightPhys_eq_sum decFromPbTightSlots6400_eq_sum
)

/-- Pooled `PolyDecoder::from_pb` contract on `(env.mShared gid0 ma0 m0 paFloor saFloor)` matching
`SpqrStatesFromPbDeps.dec_from_pb_ok`. -/
theorem poly_decoder_from_pb_shared_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (outPtr pbPtr : BitVec 64) (pb : ProtoPolynomialDecoder)
    (res : Except PolynomialError PolyDecoder) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr polyDecoderFromPbAtom.id) ctx
      (polyDecoderFromPbCallSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) outPtr pbPtr pb res
        pa sa (polyDecFromPbPoolPhys pb) (polyDecFromPbPoolSlots pb) polyDecFromPbPoolSN) := by
  let m := env.mShared gid0 ma0 m0 paFloor saFloor
  have hcodec_ctx : ctx ⊢ SpqrPolyCodecCodeCtx pl :=
    Entails.trans (spqrFull_to_poly hctx) PolyLoadedCtx.toCodec
  have hfrom_ctx : ctx ⊢ SpqrPolyFromPbCodeCtx pl :=
    Entails.trans hcodec_ctx (by unfold SpqrPolyCodecCodeCtx; sep_cancel)
  by_cases hsm : polyDecFromPbSmallB pb = true
  · let pNeed := polyDecFromPbPoolPhys pb
    let sNeed := polyDecFromPbPoolSlots pb
    have hp_exact : decFromPbExactCost tightPoolPhys pb = pNeed := by
      unfold decFromPbExactCost pNeed polyDecFromPbPoolPhys
      simp only [hsm, ↓reduceIte, decFromPbTightPhys_eq_sum]
    have hs_exact : decFromPbExactCost tightPoolSlots6400 pb ≤ 6400 * sNeed := by
      unfold decFromPbExactCost sNeed polyDecFromPbPoolSlots
      simp only [hsm, ↓reduceIte, decFromPbTightSlots6400_eq_sum]
      split <;> omega
    have hmax : PolyDecFromPbExactMaxOk (2 ^ 30) pb := by
      intro h16 bs hbs
      unfold polyDecFromPbSmallB at hsm
      rcases Bool.or_eq_true_iff.mp hsm with hne | hall
      · exact absurd h16 (of_decide_eq_true hne)
      · have hle := of_decide_eq_true (List.all_eq_true.mp hall bs hbs)
        omega
    let D : SpqrFromPbDeps onExit pl ctx := {
      A := deserHeap0TightAllocIface env gid0 ma0 m0 (paFloor + (pa - pNeed)) (saFloor + (sa - sNeed))
      shim_ok := env_shim_ok env
      memcpy_ok := env_memcpy_ok env
      memmove_ok := hmemmove
    }
    have hraw := poly_decoder_from_pb_unified_atom_ok D outPtr pbPtr pb res pNeed (6400 * sNeed)
      hpl.poly.codec.toFromPb hfrom_ctx
    refine AbiCallOk.conseq
      (spec := polyDecoderFromPbUnifiedSpec D.A.Heap D.A.Block D.A.maxReq D.A.allocPhys
        D.A.allocSlots outPtr pbPtr pb res pNeed (6400 * sNeed) D.A.allocStackNeed D.A.freeStackNeed)
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hraw
    · dsimp only [polyDecoderFromPbCallSpec, polyDecoderFromPbUnifiedSpec, D,
        deserHeap0TightAllocIface]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hfrom, hout_b, hpb_b, hp_bud, hs_bud⟩ => ?_
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hfrom, hout_b, hpb_b, hmax, by omega, hs_exact⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sharedPool_to_deserHeap0 env hp_bud hs_bud))
    · dsimp only [polyDecoderFromPbCallSpec, polyDecoderFromPbUnifiedSpec, D,
        deserHeap0TightAllocIface]
      refine Entails.trans ?_ (sepExists_intro _ (pa - pNeed))
      refine Entails.trans ?_ (sepExists_intro _ (sa - sNeed))
      refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
      sep_rw [polyDecoderResOwn_entails_outOwn (MallocngBlock γ) outPtr res,
        deserHeap0_to_sharedPool env gid0 ma0 m0 paFloor saFloor (pa - pNeed) (sa - sNeed)
          (pNeed - decFromPbExactCost tightPoolPhys pb)
          (6400 * sNeed - decFromPbExactCost tightPoolSlots6400 pb)]
      sep_perm
  · -- Fallback (`polyDecFromPbSmallB pb = false`): delegate directly to `poly_decoder_from_pb_atom_ok`
    have hsm_f : polyDecFromPbSmallB pb = false := Bool.eq_false_iff.mpr hsm
    have hdeps := mk_poly_ext_deps_shared env gid0 ma0 m0 paFloor saFloor hmemset hmemmove
    have hraw := poly_decoder_from_pb_atom_ok m outPtr pbPtr pb res pa sa 4880 1680 4960
      hpl.poly.codec.toFromPb hfrom_ctx hdeps
    refine AbiCallOk.conseq
      (spec := polyDecoderFromPbSpec m.Heap m.Block outPtr pbPtr pb res pa sa 4880 1680)
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hraw
    · dsimp only [polyDecoderFromPbCallSpec, polyDecoderFromPbSpec, m]
      unfold polyDecFromPbPoolPhys polyDecFromPbPoolSlots
      simp only [hsm_f, Bool.false_eq_true, ↓reduceIte, SpqrPoolEnv.mShared_block]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hfrom, hout_b, hpb_b, hp, hs⟩ => ?_
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _
          (keep_pure (mShared_heap_le_max env gid0 ma0 m0 paFloor saFloor pa sa)))) ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜pa ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ⌝ ∗
        (ptsToUninit outPtr 0x190 ∗ ProtoPolyDecoderOwn (MallocngBlock γ) pbPtr .full pb ∗
          (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa)) ?_
      refine pure_sepConj_elim_left fun hpa_max => ?_
      exact pure_sepConj_intro_left ⟨hx0, hx1, hfrom, hout_b, hpb_b, Or.inr hpa_max, hp, hs⟩
        Entails.rfl
    · dsimp only [polyDecoderFromPbCallSpec, polyDecoderFromPbSpec, m]
      unfold polyDecFromPbPoolPhys polyDecFromPbPoolSlots
      simp only [hsm_f, Bool.false_eq_true, ↓reduceIte, SpqrPoolEnv.mShared_block]
      refine Entails.trans ?_ (sepExists_intro _ (pa - decFromPbPhysCost pb))
      refine Entails.trans ?_ (sepExists_intro _ (sa - decFromPbSlotsCost pb))
      refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
      sep_rw [polyDecoderResOwn_entails_outOwn (MallocngBlock γ) outPtr res]
      sep_perm

end LibsignalBinary.Proofs.Spqr.PoolAlloc3f
