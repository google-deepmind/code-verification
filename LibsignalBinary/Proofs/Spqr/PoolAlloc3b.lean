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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc3b1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.Poly
import LibsignalBinary.Proofs.Spqr.PolyEncodeBytes

/-!
# Pooled `<PolyEncoder as Encoder>::encode_bytes` Contract (`Spqr.PoolAlloc3b`)

Part of [LibsignalBinary](../../../README.md).

Instantiates `PolyEncodeBytes.poly_encoder_encode_bytes_unified_atom_ok` at
`deserHeap0TightAllocIface` to prove `poly_encode_bytes_shared_ok` over `env.mShared`
(`≤ 197,632 ≤ 500,000` B and `≤ 33 ≤ 64` slots for `msgLen ≤ 4096`) with zero duplicated
assembly steps and zero `memset`/`memmove` assumptions.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc3b

export LibsignalBinary.Proofs.Spqr.PoolAlloc3b1 (
  polyEncodeBytesPoolPhys polyEncodeBytesPoolSlots polyEncodeBytesPoolSN
  polyEncodeBytesPoolPhys_le polyEncodeBytesPoolSlots_le
)

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails GName Reaches
  sepConj_mono_right pure_sepConj_intro_left sepExists_intro sepExists_mono
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngBlock)
open CryptoVerification.LibsignalSpqrV1 (PolyEncoder EncodingError)
open LibsignalBinary.Proofs.Spqr.Defs (spqrPolyEncoderEncodeBytesSym reaches_pull_pure_4)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderEncodeBytesAtom)
open LibsignalBinary.Proofs.Spqr.Poly (PolyLoadedCtx)
open LibsignalBinary.Proofs.Spqr.PolyEncodeBytes (
  encodeBytesPhysCostGen encodeBytesSlotsCostGen polyEncodeBytesVal encodeBytes_eq_ok
  polyEncoderEncodeBytesUnifiedSpec poly_encoder_encode_bytes_unified_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (polyEncoderEncodeBytesCallSpec)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (SpqrFullPlacement SpqrFullLoadedCtx)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  SpqrPoolEnv sharedPool_to_deserHeap0 deserHeap0_to_sharedPool
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc3a (
  spqrFull_to_poly env_shim_ok env_memcpy_ok deserHeap0TightAllocIface
)

/-- Pooled `<PolyEncoder as Encoder>::encode_bytes` (`spqrPolyEncoderEncodeBytesSym`) on `env.mShared`. -/
theorem poly_encode_bytes_shared_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (env : SpqrPoolEnv onExit pl ctx γ)
    (gid0 ma0 m0 paFloor saFloor : Nat)
    (hpl : SpqrFullPlacement pl) (hctx : ctx ⊢ SpqrFullLoadedCtx pl)
    (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (res : Except EncodingError PolyEncoder) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
      (polyEncoderEncodeBytesCallSpec
        (env.mShared gid0 ma0 m0 paFloor saFloor).Heap (MallocngBlock γ)
        sretPtr msgPtr dqMsg msg res pa sa
        (polyEncodeBytesPoolPhys msg.length)
        (polyEncodeBytesPoolSlots msg.length)
        polyEncodeBytesPoolSN) := by
  have hcode : ctx ⊢ CodeAtomLoaded polyEncoderEncodeBytesAtom pl :=
    Entails.trans (spqrFull_to_poly hctx) PolyLoadedCtx.toEncodeBytes
  rw [hpl.poly.encode_bytes.sym_encode_bytes]
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [polyEncoderEncodeBytesCallSpec, polyEncodeBytesPoolSN]
  refine reaches_pull_pure_4
    fun ⟨hx8, hx0, hx1, hres_ok, _, hsret_bnd, hmsg_lt64, hmsg_bnd, hp_bud, hs_bud⟩ => ?_
  have hres_eq : res = polyEncodeBytesVal msg := by
    rw [encodeBytes_eq_ok] at hres_ok; injection hres_ok with heq; exact heq.symm
  subst hres_eq
  let pNeed := polyEncodeBytesPoolPhys msg.length
  let sNeed := polyEncodeBytesPoolSlots msg.length
  let A := deserHeap0TightAllocIface env gid0 ma0 m0 (paFloor + (pa - pNeed)) (saFloor + (sa - sNeed))
  have hp_le : encodeBytesPhysCostGen A.allocPhys msg.length ≤ pNeed := by
    dsimp [pNeed, polyEncodeBytesPoolPhys, encodeBytesPhysCostGen, A, deserHeap0TightAllocIface]
    split <;> omega
  have hs_le : encodeBytesSlotsCostGen A.allocSlots msg.length ≤ 6400 * sNeed := by
    dsimp [sNeed, polyEncodeBytesPoolSlots, encodeBytesSlotsCostGen, A, deserHeap0TightAllocIface]
    split <;> omega
  have hcall := poly_encoder_encode_bytes_unified_atom_ok A sretPtr msgPtr dqMsg msg
    pNeed (6400 * sNeed) hpl.poly.encode_bytes hcode (env_shim_ok env) (env_memcpy_ok env)
    (by dsimp [A, deserHeap0TightAllocIface]; decide)
    rb (0x230 + 4880) hsp (Nat.le_refl _)
  refine Reaches.conseq ?_ (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))) hcall
  · dsimp only [polyEncoderEncodeBytesUnifiedSpec, A, deserHeap0TightAllocIface]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine pure_sepConj_intro_left
      ⟨hx8, hx0, hx1, hsret_bnd, hmsg_lt64, hmsg_bnd, hp_le, hs_le⟩ ?_
    sep_rw [sharedPool_to_deserHeap0 env hp_bud hs_bud]; sep_cancel
  · dsimp only [polyEncoderEncodeBytesUnifiedSpec, A, deserHeap0TightAllocIface]
    refine Entails.trans ?_ (sepExists_intro _ (pa - pNeed))
    refine Entails.trans ?_ (sepExists_intro _ (sa - sNeed))
    refine pure_sepConj_intro_left ⟨Nat.le_refl _, Nat.le_refl _⟩ ?_
    exact sepConj_mono_right _ (sepConj_mono_right _
      (deserHeap0_to_sharedPool env gid0 ma0 m0 paFloor saFloor (pa - pNeed) (sa - sNeed) _ _))

end LibsignalBinary.Proofs.Spqr.PoolAlloc3b
