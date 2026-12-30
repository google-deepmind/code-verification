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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3c1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.PolySortedSet
import LibsignalBinary.Proofs.Spqr.PolyAddChunk
import LibsignalBinary.Proofs.Spqr.Poly
import LibsignalBinary.Proofs.Spqr.PoolAlloc3a

/-!
# Pooled `<PolyDecoder as Decoder>::add_chunk` on `SpqrPoolEnv.mShared` (`Spqr.PoolAlloc3c`)

Part of [LibsignalBinary](../../../README.md).

Instantiates `PolyAddChunk.poly_decoder_add_chunk_unified_atom_ok` at `deserHeap0TightAllocIface`
to prove `poly_add_chunk_shared_ok` over `(env.mShared gid0 ma0 m0 paFloor saFloor)` within
`polyAddChunkPoolPhys = 8,520,448 ≤ 9,000,000` B and `polyAddChunkPoolSlots = 33 ≤ 64` slots
unconditionally for every `PolyDecoderWf dec`, with zero duplicated assembly steps.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc3c

export LibsignalBinary.Proofs.Spqr.PoolAlloc3c1 (
  polyAddChunkPoolPhys polyAddChunkPoolSlots polyAddChunkPoolSN
  polyAddChunkPoolPhys_le polyAddChunkPoolSlots_le
)

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails GName Reaches regsOwn StackBelow
  sepConj_mono_right pure_sepConj_intro_left sepExists_intro sepExists_mono
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.MuslRust (memmoveInBufSpec)
open CryptoVerification.LibsignalSpqrV1 (PolyDecoder Chunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  ChunkOwn PolyDecoderOwn spqrPolyDecoderAddChunkSym reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderWf)
open LibsignalBinary.Proofs.Spqr.PolySortedSet (
  polyAddChunkVal addChunk_eq_ok polyAddChunkVal_wf polyAddChunkVal_fields
)
open LibsignalBinary.Proofs.Spqr.PolyAddChunk (
  SpqrPolyAddChunkCodeCtx polyDecoderAddChunkUnifiedSpec poly_decoder_add_chunk_unified_atom_ok
)
open LibsignalBinary.Proofs.Spqr.Poly (PolyLoadedCtx)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (polyDecoderAddChunkCallSpec)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullPlacement SpqrFullLoadedCtx)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  SpqrPoolEnv sharedPool_to_deserHeap0 deserHeap0_to_sharedPool
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3a (
  spqrFull_to_poly env_shim_ok deserHeap0TightAllocIface
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3c1 (
  polyAddChunkBucketPhys polyAddChunkBucketSlots6400
  fresh_pt_tight_cost_le grow_pt_tight_cost_le
)

/-- Pooled `<PolyDecoder as Decoder>::add_chunk` contract on `(env.mShared gid0 ma0 m0 paFloor saFloor)`
matching `SpqrRecvDeps.poly_add_chunk_ok`. -/
theorem poly_add_chunk_shared_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (dec dec' : PolyDecoder) (chunk : Chunk)
    (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrPolyDecoderAddChunkSym) ctx
      (polyDecoderAddChunkCallSpec (env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) selfPtr chunkPtr dqChunk dec dec' chunk
        pa sa polyAddChunkPoolPhys polyAddChunkPoolSlots polyAddChunkPoolSN) := by
  rw [hpl.poly.add_chunk.sym_add_chunk]
  have hadd_ctx : ctx ⊢ SpqrPolyAddChunkCodeCtx pl :=
    Entails.trans (spqrFull_to_poly hctx) PolyLoadedCtx.toAddChunk
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [polyDecoderAddChunkCallSpec, polyAddChunkPoolSN]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hadd, hwf, _, _, _, hp_bud, hs_bud⟩ => ?_
  let pNeed := polyAddChunkPoolPhys
  let sNeed := polyAddChunkPoolSlots
  let A := deserHeap0TightAllocIface env gid0 ma0 m0 (paFloor + (pa - pNeed)) (saFloor + (sa - sNeed))
  have hpts16_pull : PolyDecoderOwn (MallocngBlock γ) selfPtr .full dec ⊢
      ⌜dec.pts.length = 16⌝ ∗ PolyDecoderOwn (MallocngBlock γ) selfPtr .full dec := by
    unfold PolyDecoderOwn
    refine AtomSep.sepExists_elim fun pad => ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
    refine pure_sepConj_intro_left h2 ?_
    refine Entails.trans ?_ (sepExists_intro _ pad)
    exact pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ Entails.rfl
  refine Reaches.mono_pre (P' := ⌜dec.pts.length = 16⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (0x60 + (112 + 4960)) ∗
        PolyDecoderOwn (MallocngBlock γ) selfPtr .full dec ∗
        ChunkOwn chunkPtr dqChunk chunk ∗
        (env.mShared gid0 ma0 m0 paFloor saFloor).Heap pa sa))
    (by sep_rw [hpts16_pull]; sep_perm) ?_
  refine Reaches.pure_left fun hpts16 => ?_
  have hdec' : dec' = polyAddChunkVal dec chunk := by
    rw [addChunk_eq_ok dec chunk hpts16] at hadd; exact (Except.ok.inj hadd).symm
  have hwf_out : PolyDecoderWf dec' := by rw [hdec']; exact polyAddChunkVal_wf chunk hwf
  have hout_nec : dec'.ptsNeeded = dec.ptsNeeded := by
    rw [hdec']; exact (polyAddChunkVal_fields dec chunk hpts16).2.1
  have hcall := poly_decoder_add_chunk_unified_atom_ok A
    polyAddChunkBucketPhys polyAddChunkBucketSlots6400
    selfPtr chunkPtr dqChunk dec chunk pNeed (6400 * sNeed)
    hpl.poly.add_chunk hadd_ctx (env_shim_ok env) hmemmove
    fresh_pt_tight_cost_le (fun _ hc => grow_pt_tight_cost_le hc)
    rb (0x60 + (112 + 4960)) hsp
    (by dsimp [polyDecoderAddChunkUnifiedSpec, A, deserHeap0TightAllocIface]; decide)
  refine Reaches.conseq ?_ (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))) hcall
  · dsimp only [polyDecoderAddChunkUnifiedSpec, A, deserHeap0TightAllocIface]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine pure_sepConj_intro_left ⟨hx0, hx1, hwf, by decide, by decide⟩ ?_
    sep_rw [sharedPool_to_deserHeap0 env hp_bud hs_bud]; sep_cancel
  · dsimp only [polyDecoderAddChunkUnifiedSpec, A, deserHeap0TightAllocIface]
    rw [← hdec']
    refine Entails.trans ?_ (sepExists_intro _ (pa - pNeed))
    refine Entails.trans ?_ (sepExists_intro _ (sa - sNeed))
    refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _, hwf_out, hout_nec⟩ ?_
    exact sepConj_mono_right _ (sepConj_mono_right _
      (deserHeap0_to_sharedPool env gid0 ma0 m0 paFloor saFloor (pa - pNeed) (sa - sNeed) _ _))

end LibsignalBinary.Proofs.Spqr.PoolAlloc3c
