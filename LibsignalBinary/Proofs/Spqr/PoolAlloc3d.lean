/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyCodec
import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase
import LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb
import LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb
import LibsignalBinary.Proofs.Spqr.Poly
import LibsignalBinary.Proofs.Spqr.PoolAlloc3a
import GeneratedLean.SpqrAtoms

/-!
# Pooled `Poly{Encoder,Decoder}::into_pb` Contracts (`Spqr.PoolAlloc3d`)

Part of [LibsignalBinary](../../../README.md).

Defines tight pooled budgets (`≤ 500,000` B, `≤ 64` slots) for `PolyDecoder::into_pb` and
`PolyEncoder::into_pb` and proves `poly_decoder_into_pb_shared_ok` and
`poly_encoder_into_pb_shared_ok` over `(env.mShared gid0 ma0 m0 paFloor saFloor)` by instantiating
`PolyCodecDecIntoPb.poly_decoder_into_pb_alloc_ok` and
`PolyCodecEncIntoPb.poly_encoder_into_pb_alloc_ok` at `deserHeap0TightAllocIface` with zero
duplicated assembly steps.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc3d

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails GName
  ptsToUninit sepConj_mono sepConj_mono_right sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (PolyDecoder PolyEncoder)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (keep_pure)
open LibsignalBinary.Proofs.Spqr.Defs (
  PolyDecoderOwn PolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyDecoderIntoPbAtom polyEncoderIntoPbAtom dropGlueSortedSet16Atom dropGluePoly16Atom
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (SpqrDropCodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyCodec (SpqrPolyCodecCodeCtx)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (req_le_max_of_cost)
open LibsignalBinary.Proofs.Spqr.PolyCodecIntoPbBase (
  intoPbCostGen intoPbPhysCost intoPbSlotsCost decIntoPbReqs
)
open LibsignalBinary.Proofs.Spqr.PolyCodecDecIntoPb (
  polyDecoderIntoPbUnifiedSpec polyDecoderIntoPbSpec
  poly_decoder_into_pb_alloc_ok poly_decoder_into_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPbBase (encIntoPbReqs)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncIntoPb (
  polyEncoderIntoPbUnifiedSpec polyEncoderIntoPbSpec
  poly_encoder_into_pb_alloc_ok poly_encoder_into_pb_atom_ok
)
open LibsignalBinary.Proofs.Spqr.Poly (PolyLoadedCtx)
open LibsignalBinary.Proofs.Spqr.StatesDefs (polyDecoderIntoPbCallSpec polyEncoderIntoPbCallSpec)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullPlacement SpqrFullLoadedCtx)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  SpqrPoolEnv sharedPool_to_deserHeap0 deserHeap0_to_sharedPool
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3a1 (
  tightPoolPhys tightPoolSlots6400 tightPoolSlots6400_le_12928
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3a (
  spqrFull_to_poly env_shim_ok env_alloc_lend_ok env_dealloc_lend_ok mShared_heap_le_max
  deserHeap0TightAllocIface
)
open LibsignalBinary.Generated.Spqr (cst16_off190Atom)

/-! ## 1. Tight Pooled `into_pb` Cost Accumulators & Bounds -/

/-- Tight `DeserHeap0` physical-byte cost across a sequence of `Vec<u8>` allocations. -/
@[expose] def intoPbTightPhys : List Nat → Nat
  | [] => 0
  | r :: rs => tightPoolPhys r + intoPbTightPhys rs

/-- Tight `DeserHeap0` `1/6400`-slot cost across a sequence of `Vec<u8>` allocations. -/
@[expose] def intoPbTightSlots6400 : List Nat → Nat
  | [] => 0
  | r :: rs => tightPoolSlots6400 r + intoPbTightSlots6400 rs

private theorem intoPbCostGen_tightPhys :
    ∀ rs : List Nat, intoPbCostGen tightPoolPhys rs = intoPbTightPhys rs
  | [] => rfl
  | r :: rs => by
    simp only [intoPbCostGen, intoPbTightPhys, intoPbCostGen_tightPhys rs]
    split
    · subst_vars; rfl
    · rfl

private theorem intoPbCostGen_tightSlots :
    ∀ rs : List Nat, intoPbCostGen tightPoolSlots6400 rs = intoPbTightSlots6400 rs
  | [] => rfl
  | r :: rs => by
    simp only [intoPbCostGen, intoPbTightSlots6400, intoPbCostGen_tightSlots rs]
    split
    · subst_vars; rfl
    · rfl

private theorem tightPoolPhys_le_of_le12000 {r : Nat} (hr : r ≤ 12000) :
    tightPoolPhys r ≤ 28160 := by
  unfold tightPoolPhys; repeat (first | split | omega)

private theorem intoPbTightPhys_le_of_all_le12000 :
    ∀ {rs : List Nat}, (∀ r ∈ rs, r ≤ 12000) → intoPbTightPhys rs ≤ rs.length * 28160
  | [], _ => by simp [intoPbTightPhys]
  | r :: rs, h => by
    simp only [intoPbTightPhys, List.length_cons]
    have hr := tightPoolPhys_le_of_le12000 (h r (List.Mem.head _))
    have hrs := intoPbTightPhys_le_of_all_le12000 (fun x hx => h x (List.Mem.tail _ hx))
    omega

private theorem intoPbTightSlots6400_le :
    ∀ (rs : List Nat), intoPbTightSlots6400 rs ≤ rs.length * 12928
  | [] => by simp [intoPbTightSlots6400]
  | r :: rs => by
    simp only [intoPbTightSlots6400, List.length_cons]
    have hr := tightPoolSlots6400_le_12928 r
    have hrs := intoPbTightSlots6400_le rs
    omega

private theorem intoPbReqs_le_max_of_cost :
    ∀ {rs : List Nat} {pa : Nat}, intoPbPhysCost rs ≤ pa → pa ≤ MAX_MALLOC_REQ →
      ∀ r ∈ rs, r ≤ MAX_MALLOC_REQ
  | [], _, _, _, _, hm => nomatch hm
  | r :: rs, pa, hcost, hpa, x, hx => by
    simp only [intoPbPhysCost] at hcost
    rcases List.mem_cons.mp hx with rfl | hx'
    · by_cases hr0 : x = 0
      · subst hr0; unfold MAX_MALLOC_REQ; decide
      · simp only [hr0, ↓reduceIte] at hcost
        exact req_le_max_of_cost (Nat.le_trans (Nat.le_add_right _ _) hcost) (Or.inr hpa)
    · exact intoPbReqs_le_max_of_cost (Nat.le_trans (Nat.le_add_left _ _) hcost) hpa x hx'

/-- Boolean guard for pooled `PolyDecoder::into_pb` (`≤ 3000` `Pt`s = `≤ 12000` B per bucket). -/
@[expose] def polyDecIntoPbSmallB (dec : PolyDecoder) : Bool :=
  dec.pts.all (fun b => decide (b.vec.length ≤ 3000))

/-- Pooled physical-byte budget for `PolyDecoder::into_pb`. -/
@[expose] def polyDecIntoPbPoolPhys (dec : PolyDecoder) : Nat :=
  if polyDecIntoPbSmallB dec then
    tightPoolPhys 384 + intoPbTightPhys ((decIntoPbReqs dec.pts).take 16)
  else
    mallocPhysCost 384 + intoPbPhysCost (decIntoPbReqs dec.pts)

/-- Pooled VMA-slot budget for `PolyDecoder::into_pb`. -/
@[expose] def polyDecIntoPbPoolSlots (dec : PolyDecoder) : Nat :=
  if polyDecIntoPbSmallB dec then
    (tightPoolSlots6400 384 + intoPbTightSlots6400 ((decIntoPbReqs dec.pts).take 16) + 6399) / 6400
  else
    mallocSlotsCost 384 + intoPbSlotsCost (decIntoPbReqs dec.pts)

/-- Stack requirement (`5040` B) of pooled `PolyDecoder::into_pb`. -/
@[expose] def polyDecIntoPbPoolSN : Nat := 160 + Nat.max 4880 (32 + 1680)

theorem polyDecIntoPbPoolPhys_le (dec : PolyDecoder)
    (h : ∀ b ∈ dec.pts, b.vec.length ≤ 3000) :
    polyDecIntoPbPoolPhys dec ≤ 500000 := by
  have hsm : polyDecIntoPbSmallB dec = true := by
    unfold polyDecIntoPbSmallB; rw [List.all_eq_true]
    intro b hb; exact decide_eq_true (h b hb)
  unfold polyDecIntoPbPoolPhys; rw [hsm]; simp only [↓reduceIte]
  have hall : ∀ r ∈ (decIntoPbReqs dec.pts).take 16, r ≤ 12000 := by
    intro r hr
    rcases List.mem_map.mp (List.mem_of_mem_take hr) with ⟨b, hb, rfl⟩
    have := h b hb; omega
  have hlen : ((decIntoPbReqs dec.pts).take 16).length ≤ 16 := List.length_take_le 16 _
  have htight := intoPbTightPhys_le_of_all_le12000 hall
  have h384 : tightPoolPhys 384 = 4928 := by decide
  omega

theorem polyDecIntoPbPoolSlots_le (dec : PolyDecoder)
    (h : ∀ b ∈ dec.pts, b.vec.length ≤ 3000) :
    polyDecIntoPbPoolSlots dec ≤ 64 := by
  have hsm : polyDecIntoPbSmallB dec = true := by
    unfold polyDecIntoPbSmallB; rw [List.all_eq_true]
    intro b hb; exact decide_eq_true (h b hb)
  unfold polyDecIntoPbPoolSlots; rw [hsm]; simp only [↓reduceIte]
  have hlen : ((decIntoPbReqs dec.pts).take 16).length ≤ 16 := List.length_take_le 16 _
  have htight := intoPbTightSlots6400_le ((decIntoPbReqs dec.pts).take 16)
  have h384 : tightPoolSlots6400 384 = 12928 := by decide
  omega

/-- Boolean guard for pooled `PolyEncoder::into_pb` (`≤ 6000` `GF16`s = `≤ 12000` B per polynomial). -/
@[expose] def polyEncIntoPbSmallB (enc : PolyEncoder) : Bool :=
  (encIntoPbReqs enc).all (fun r => decide (r ≤ 12000))

/-- Pooled physical-byte budget for `PolyEncoder::into_pb`. -/
@[expose] def polyEncIntoPbPoolPhys (enc : PolyEncoder) : Nat :=
  if polyEncIntoPbSmallB enc then
    2 * tightPoolPhys 384 + intoPbTightPhys ((encIntoPbReqs enc).take 16)
  else
    2 * mallocPhysCost 384 + intoPbPhysCost (encIntoPbReqs enc)

/-- Pooled VMA-slot budget for `PolyEncoder::into_pb`. -/
@[expose] def polyEncIntoPbPoolSlots (enc : PolyEncoder) : Nat :=
  if polyEncIntoPbSmallB enc then
    (2 * tightPoolSlots6400 384 + intoPbTightSlots6400 ((encIntoPbReqs enc).take 16) + 6399) / 6400
  else
    2 * mallocSlotsCost 384 + intoPbSlotsCost (encIntoPbReqs enc)

/-- Stack requirement (`5104` B) of pooled `PolyEncoder::into_pb`. -/
@[expose] def polyEncIntoPbPoolSN : Nat := 224 + Nat.max 4880 (32 + 1680)

theorem polyEncIntoPbPoolPhys_le (enc : PolyEncoder)
    (h : ∀ r ∈ encIntoPbReqs enc, r ≤ 12000) :
    polyEncIntoPbPoolPhys enc ≤ 500000 := by
  have hsm : polyEncIntoPbSmallB enc = true := by
    unfold polyEncIntoPbSmallB; rw [List.all_eq_true]
    intro r hr; exact decide_eq_true (h r hr)
  unfold polyEncIntoPbPoolPhys; rw [hsm]; simp only [↓reduceIte]
  have hall : ∀ r ∈ (encIntoPbReqs enc).take 16, r ≤ 12000 :=
    fun r hr => h r (List.mem_of_mem_take hr)
  have hlen : ((encIntoPbReqs enc).take 16).length ≤ 16 := List.length_take_le 16 _
  have htight := intoPbTightPhys_le_of_all_le12000 hall
  have h384 : tightPoolPhys 384 = 4928 := by decide
  omega

theorem polyEncIntoPbPoolSlots_le (enc : PolyEncoder)
    (h : ∀ r ∈ encIntoPbReqs enc, r ≤ 12000) :
    polyEncIntoPbPoolSlots enc ≤ 64 := by
  have hsm : polyEncIntoPbSmallB enc = true := by
    unfold polyEncIntoPbSmallB; rw [List.all_eq_true]
    intro r hr; exact decide_eq_true (h r hr)
  unfold polyEncIntoPbPoolSlots; rw [hsm]; simp only [↓reduceIte]
  have hlen : ((encIntoPbReqs enc).take 16).length ≤ 16 := List.length_take_le 16 _
  have htight := intoPbTightSlots6400_le ((encIntoPbReqs enc).take 16)
  have h384 : tightPoolSlots6400 384 = 12928 := by decide
  omega

/-! ## 2. Pooled `PolyDecoder::into_pb` & `PolyEncoder::into_pb` on `env.mShared` -/

private theorem polyDecoderOwn_len16 (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block selfPtr .full dec ⊢
      ⌜dec.pts.length = 16⌝ ∗ PolyDecoderOwn block selfPtr .full dec := by
  unfold PolyDecoderOwn
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
  refine pure_sepConj_intro_left h2 ?_
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ Entails.rfl

private theorem polyEncoderOwn_reqs_len16 (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderOwn block selfPtr .full enc ⊢
      ⌜(encIntoPbReqs enc).length = 16⌝ ∗ PolyEncoderOwn block selfPtr .full enc := by
  unfold PolyEncoderOwn encIntoPbReqs
  refine sepExists_elim fun pad0 => sepExists_elim fun pad1 =>
    pure_sepConj_elim_left fun hp => ?_
  cases enc.s with
  | points pts =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗
      (AtomSep.ptsTo (selfPtr + 4#64) .full pad0 ∗ AtomSep.ptsToU32 (selfPtr + 392#64) .full enc.idx ∗
        AtomSep.ptsTo (selfPtr + 396#64) .full pad1 ∗ AtomSep.ptsToU32 selfPtr .full 0#32 ∗
        Defs.PointSliceOwn block (selfPtr + 8#64) .full pts))
      (pure_sepConj_elim_left fun hl => ?_)
    refine pure_sepConj_intro_left (by simp [hl]) ?_
    refine Entails.trans ?_ (sepExists_intro _ pad0)
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_intro_left hp ?_
    refine Entails.trans (pure_sepConj_intro_left hl Entails.rfl) (by sep_perm)
  | polys polys =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗
      (AtomSep.ptsTo (selfPtr + 4#64) .full pad0 ∗ AtomSep.ptsToU32 (selfPtr + 392#64) .full enc.idx ∗
        AtomSep.ptsTo (selfPtr + 396#64) .full pad1 ∗ AtomSep.ptsToU32 selfPtr .full 1#32 ∗
        Defs.PolySliceOwn block (selfPtr + 8#64) .full polys))
      (pure_sepConj_elim_left fun hl => ?_)
    refine pure_sepConj_intro_left (by simp [hl]) ?_
    refine Entails.trans ?_ (sepExists_intro _ pad0)
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_intro_left hp ?_
    refine Entails.trans (pure_sepConj_intro_left hl Entails.rfl) (by sep_perm)

/-- Pooled `PolyDecoder::into_pb` contract on `(env.mShared gid0 ma0 m0 paFloor saFloor)` matching
`StatesIntoPbDeps.dec_into_pb_ok`. -/
theorem poly_decoder_into_pb_shared_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (outPtr selfPtr : BitVec 64) (dec : PolyDecoder) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr polyDecoderIntoPbAtom.id) ctx
      (polyDecoderIntoPbCallSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) outPtr selfPtr dec
        pa sa (polyDecIntoPbPoolPhys dec) (polyDecIntoPbPoolSlots dec) polyDecIntoPbPoolSN) := by
  let m := env.mShared gid0 ma0 m0 paFloor saFloor
  have hpoly := spqrFull_to_poly hctx
  have hcodec_ctx : ctx ⊢ SpqrPolyCodecCodeCtx pl := Entails.trans hpoly PolyLoadedCtx.toCodec
  have hcode : ctx ⊢ CodeAtomLoaded polyDecoderIntoPbAtom pl :=
    Entails.trans hcodec_ctx (by unfold SpqrPolyCodecCodeCtx; sep_cancel)
  have hcode_drop : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl :=
    Entails.trans hpoly (Entails.trans PolyLoadedCtx.toDrop (by unfold SpqrDropCodeCtx; sep_cancel))
  by_cases hsm : polyDecIntoPbSmallB dec = true
  · let pNeed := polyDecIntoPbPoolPhys dec
    let sNeed := polyDecIntoPbPoolSlots dec
    let A := deserHeap0TightAllocIface env gid0 ma0 m0 (paFloor + (pa - pNeed)) (saFloor + (sa - sNeed))
    have hall_le3000 : ∀ b ∈ dec.pts, b.vec.length ≤ 3000 := by
      unfold polyDecIntoPbSmallB at hsm; rw [List.all_eq_true] at hsm
      intro b hb; exact of_decide_eq_true (hsm b hb)
    have hraw := poly_decoder_into_pb_alloc_ok A outPtr selfPtr dec pNeed (6400 * sNeed)
      (by dsimp [A, deserHeap0TightAllocIface]; decide)
      hpl.poly.codec.dec_into_pb hcode hcode_drop (env_shim_ok env)
    refine AbiCallOk.conseq
      (spec := polyDecoderIntoPbUnifiedSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
        outPtr selfPtr dec pNeed (6400 * sNeed) A.allocStackNeed A.freeStackNeed)
      (by dsimp [polyDecoderIntoPbCallSpec, polyDecoderIntoPbUnifiedSpec,
          polyDecIntoPbPoolSN, A, deserHeap0TightAllocIface]; decide)
      (fun rb => ?_) (fun _ _ => ?_) hraw
    · dsimp only [polyDecoderIntoPbCallSpec, polyDecoderIntoPbUnifiedSpec, A, deserHeap0TightAllocIface]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hout_bnd, _, hp_bud, hs_bud⟩ => ?_
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono (polyDecoderOwn_len16 (MallocngBlock γ) selfPtr dec) Entails.rfl)) ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜dec.pts.length = 16⌝ ∗
        (ptsToUninit outPtr 0x28 ∗ PolyDecoderOwn (MallocngBlock γ) selfPtr .full dec ∗
          (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa))
        (pure_sepConj_elim_left fun hpts16 => ?_)
      have htake16 : (decIntoPbReqs dec.pts).take 16 = decIntoPbReqs dec.pts :=
        List.take_of_length_le (by simp [decIntoPbReqs, hpts16])
      have hp_le : tightPoolPhys 384 + intoPbCostGen tightPoolPhys (decIntoPbReqs dec.pts) ≤ pNeed := by
        rw [intoPbCostGen_tightPhys]; dsimp [pNeed]
        unfold polyDecIntoPbPoolPhys; simp [hsm, htake16]
      have hs_le : tightPoolSlots6400 384 + intoPbCostGen tightPoolSlots6400 (decIntoPbReqs dec.pts) ≤
          6400 * sNeed := by
        rw [intoPbCostGen_tightSlots]; dsimp [sNeed]
        unfold polyDecIntoPbPoolSlots; simp only [hsm, ↓reduceIte, htake16]; omega
      refine pure_sepConj_intro_left ⟨hx0, hx1, hout_bnd,
        fun s hs => by have := hall_le3000 s hs; omega, hp_le, hs_le⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sharedPool_to_deserHeap0 env hp_bud hs_bud))
    · dsimp only [polyDecoderIntoPbCallSpec, polyDecoderIntoPbUnifiedSpec, A, deserHeap0TightAllocIface]
      refine Entails.trans ?_ (sepExists_intro _ (pa - pNeed))
      refine Entails.trans ?_ (sepExists_intro _ (sa - sNeed))
      refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _
        (deserHeap0_to_sharedPool env gid0 ma0 m0 paFloor saFloor (pa - pNeed) (sa - sNeed) _ _))
  · have hsm_f : polyDecIntoPbSmallB dec = false := Bool.eq_false_iff.mpr hsm
    have hraw := poly_decoder_into_pb_atom_ok m outPtr selfPtr dec pa sa 4880 1680
      hpl.poly.codec.dec_into_pb hcode hcode_drop (env_shim_ok env)
      (fun pa0 sa0 => env_alloc_lend_ok env gid0 ma0 m0 paFloor saFloor 0 0 0 0 pa0 sa0)
      (fun ptr req pa0 sa0 =>
        env_dealloc_lend_ok env gid0 ma0 m0 paFloor saFloor 0 0 0 0 ptr req pa0 sa0)
    refine AbiCallOk.conseq
      (spec := polyDecoderIntoPbSpec m outPtr selfPtr dec pa sa 4880 1680)
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hraw
    · dsimp only [polyDecoderIntoPbCallSpec, polyDecoderIntoPbSpec, m]
      unfold polyDecIntoPbPoolPhys polyDecIntoPbPoolSlots
      simp only [hsm_f, Bool.false_eq_true, ↓reduceIte, SpqrPoolEnv.mShared_block]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hout_bnd, _, hp, hs⟩ => ?_
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _
          (keep_pure (mShared_heap_le_max env gid0 ma0 m0 paFloor saFloor pa sa)))) ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝ ∗
        (ptsToUninit outPtr 0x28 ∗ PolyDecoderOwn (MallocngBlock γ) selfPtr .full dec ∗
          (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa)) ?_
      refine pure_sepConj_elim_left fun hpa_max => ?_
      have hmax : ∀ s ∈ dec.pts, s.vec.length * 4 ≤ MAX_MALLOC_REQ := by
        intro s hs
        exact intoPbReqs_le_max_of_cost (Nat.le_trans (Nat.le_add_left _ _) hp) hpa_max
          (s.vec.length * 4) (List.mem_map_of_mem hs)
      exact pure_sepConj_intro_left ⟨hx0, hx1, hout_bnd, hmax, hp, hs⟩ Entails.rfl
    · dsimp only [polyDecoderIntoPbCallSpec, polyDecoderIntoPbSpec, m]
      unfold polyDecIntoPbPoolPhys polyDecIntoPbPoolSlots
      simp only [hsm_f, Bool.false_eq_true, ↓reduceIte, SpqrPoolEnv.mShared_block]
      refine Entails.trans ?_
        (sepExists_intro _ (pa - (mallocPhysCost 384 + intoPbPhysCost (decIntoPbReqs dec.pts))))
      refine Entails.trans ?_
        (sepExists_intro _ (sa - (mallocSlotsCost 384 + intoPbSlotsCost (decIntoPbReqs dec.pts))))
      exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ (by sep_cancel)

/-- Pooled `PolyEncoder::into_pb` contract on `(env.mShared gid0 ma0 m0 paFloor saFloor)` matching
`StatesIntoPbDeps.enc_into_pb_ok`. -/
theorem poly_encoder_into_pb_shared_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (outPtr selfPtr : BitVec 64) (enc : PolyEncoder) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr polyEncoderIntoPbAtom.id) ctx
      (polyEncoderIntoPbCallSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) outPtr selfPtr enc
        pa sa (polyEncIntoPbPoolPhys enc) (polyEncIntoPbPoolSlots enc) polyEncIntoPbPoolSN) := by
  let m := env.mShared gid0 ma0 m0 paFloor saFloor
  have hpoly := spqrFull_to_poly hctx
  have hcodec_ctx : ctx ⊢ SpqrPolyCodecCodeCtx pl := Entails.trans hpoly PolyLoadedCtx.toCodec
  have hcode : ctx ⊢ CodeAtomLoaded polyEncoderIntoPbAtom pl :=
    Entails.trans hcodec_ctx (by unfold SpqrPolyCodecCodeCtx; sep_cancel)
  have hcode_drop : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl :=
    Entails.trans hpoly (Entails.trans PolyLoadedCtx.toDrop (by unfold SpqrDropCodeCtx; sep_cancel))
  have hro_190 : ctx ⊢ RODataAtomLoaded cst16_off190Atom pl :=
    Entails.trans hpoly (by unfold PolyLoadedCtx; sep_cancel)
  by_cases hsm : polyEncIntoPbSmallB enc = true
  · let pNeed := polyEncIntoPbPoolPhys enc
    let sNeed := polyEncIntoPbPoolSlots enc
    let A := deserHeap0TightAllocIface env gid0 ma0 m0 (paFloor + (pa - pNeed)) (saFloor + (sa - sNeed))
    have hall_le12000 : ∀ r ∈ encIntoPbReqs enc, r ≤ 12000 := by
      unfold polyEncIntoPbSmallB at hsm; rw [List.all_eq_true] at hsm
      intro r hr; exact of_decide_eq_true (hsm r hr)
    have hraw := poly_encoder_into_pb_alloc_ok A outPtr selfPtr enc pNeed (6400 * sNeed)
      (by dsimp [A, deserHeap0TightAllocIface]; decide)
      hpl.poly.codec.enc_into_pb hcode hcode_drop hro_190 (env_shim_ok env)
    refine AbiCallOk.conseq
      (spec := polyEncoderIntoPbUnifiedSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
        outPtr selfPtr enc pNeed (6400 * sNeed) A.allocStackNeed A.freeStackNeed)
      (by dsimp [polyEncoderIntoPbCallSpec, polyEncoderIntoPbUnifiedSpec,
          polyEncIntoPbPoolSN, A, deserHeap0TightAllocIface]; decide)
      (fun rb => ?_) (fun _ _ => ?_) hraw
    · dsimp only [polyEncoderIntoPbCallSpec, polyEncoderIntoPbUnifiedSpec, A, deserHeap0TightAllocIface]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hout_bnd, _, hp_bud, hs_bud⟩ => ?_
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono (polyEncoderOwn_reqs_len16 (MallocngBlock γ) selfPtr enc) Entails.rfl)) ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(encIntoPbReqs enc).length = 16⌝ ∗
        (ptsToUninit outPtr 0x38 ∗ PolyEncoderOwn (MallocngBlock γ) selfPtr .full enc ∗
          (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa))
        (pure_sepConj_elim_left fun hreqs16 => ?_)
      have htake16 : (encIntoPbReqs enc).take 16 = encIntoPbReqs enc :=
        List.take_of_length_le (by omega)
      have hp_le : 2 * tightPoolPhys 384 + intoPbCostGen tightPoolPhys (encIntoPbReqs enc) ≤ pNeed := by
        rw [intoPbCostGen_tightPhys]; dsimp [pNeed]
        unfold polyEncIntoPbPoolPhys; simp [hsm, htake16]
      have hs_le : 2 * tightPoolSlots6400 384 + intoPbCostGen tightPoolSlots6400 (encIntoPbReqs enc) ≤
          6400 * sNeed := by
        rw [intoPbCostGen_tightSlots]; dsimp [sNeed]
        unfold polyEncIntoPbPoolSlots; simp only [hsm, ↓reduceIte, htake16]; omega
      refine pure_sepConj_intro_left ⟨hx0, hx1, hout_bnd,
        fun r hr => by have := hall_le12000 r hr; omega, hp_le, hs_le⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sharedPool_to_deserHeap0 env hp_bud hs_bud))
    · dsimp only [polyEncoderIntoPbCallSpec, polyEncoderIntoPbUnifiedSpec, A, deserHeap0TightAllocIface]
      refine Entails.trans ?_ (sepExists_intro _ (pa - pNeed))
      refine Entails.trans ?_ (sepExists_intro _ (sa - sNeed))
      refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _
        (deserHeap0_to_sharedPool env gid0 ma0 m0 paFloor saFloor (pa - pNeed) (sa - sNeed) _ _))
  · have hsm_f : polyEncIntoPbSmallB enc = false := Bool.eq_false_iff.mpr hsm
    have hraw := poly_encoder_into_pb_atom_ok m outPtr selfPtr enc pa sa 4880 1680
      hpl.poly.codec.enc_into_pb hcode hcode_drop hro_190 (env_shim_ok env)
      (fun pa0 sa0 => env_alloc_lend_ok env gid0 ma0 m0 paFloor saFloor 0 0 0 0 pa0 sa0)
      (fun ptr req pa0 sa0 =>
        env_dealloc_lend_ok env gid0 ma0 m0 paFloor saFloor 0 0 0 0 ptr req pa0 sa0)
    refine AbiCallOk.conseq
      (spec := polyEncoderIntoPbSpec m outPtr selfPtr enc pa sa 4880 1680)
      (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hraw
    · dsimp only [polyEncoderIntoPbCallSpec, polyEncoderIntoPbSpec, m]
      unfold polyEncIntoPbPoolPhys polyEncIntoPbPoolSlots
      simp only [hsm_f, Bool.false_eq_true, ↓reduceIte, SpqrPoolEnv.mShared_block]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hout_bnd, _, hp, hs⟩ => ?_
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _
          (keep_pure (mShared_heap_le_max env gid0 ma0 m0 paFloor saFloor pa sa)))) ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜pa ≤ MAX_MALLOC_REQ⌝ ∗
        (ptsToUninit outPtr 0x38 ∗ PolyEncoderOwn (MallocngBlock γ) selfPtr .full enc ∗
          (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa)) ?_
      refine pure_sepConj_elim_left fun hpa_max => ?_
      have hmax : ∀ r ∈ encIntoPbReqs enc, r ≤ MAX_MALLOC_REQ :=
        intoPbReqs_le_max_of_cost (Nat.le_trans (Nat.le_add_left _ _) hp) hpa_max
      exact pure_sepConj_intro_left ⟨hx0, hx1, hout_bnd, hmax, hp, hs⟩ Entails.rfl
    · dsimp only [polyEncoderIntoPbCallSpec, polyEncoderIntoPbSpec, m]
      unfold polyEncIntoPbPoolPhys polyEncIntoPbPoolSlots
      simp only [hsm_f, Bool.false_eq_true, ↓reduceIte, SpqrPoolEnv.mShared_block]
      refine Entails.trans ?_
        (sepExists_intro _ (pa - (2 * mallocPhysCost 384 + intoPbPhysCost (encIntoPbReqs enc))))
      refine Entails.trans ?_
        (sepExists_intro _ (sa - (2 * mallocSlotsCost 384 + intoPbSlotsCost (encIntoPbReqs enc))))
      exact pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ (by sep_cancel)

end LibsignalBinary.Proofs.Spqr.PoolAlloc3d
