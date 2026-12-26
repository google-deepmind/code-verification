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
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4i5 -- proof-setup: allow-public-import

/-!
# Pooled `P028` (`PreKeySignalMessage::try_from`) Top-Level Symbol Contracts (`Protocol.PoolAlloc4i`)

Re-exports `TRY_FROM_POOL_PHYS`, `TRY_FROM_POOL_SLOTS`, `pksmTryFromCapSpec`, and proves
`pksm_try_from_cap_pool_sym_ok` and `pksm_try_from_pool_sym_ok` (`bs.length ≤ FILE_CAP`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4i

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails GName SepPersistent SepProp
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement mkMallocngIfaceGib2)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolMergedRoCtx
  ProtocolPlacementCore maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (RdlReallocShrinkOk)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (
  pksmTryFromAtom pksmTryFromSpec pksmTryFromSym
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3 (pksmTryFromWiredStackNeed)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a (TRY_FROM_POOL_PHYS TRY_FROM_POOL_SLOTS)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4i5 (
  pksmTryFromCapSpec pksmTryFromCapSpec_frameX16 pksmTryFromCapSpec_frameX30
  pksm_try_from_cap_pool_atom_ok
)

export LibsignalBinary.Proofs.Protocol.PoolAlloc4a (TRY_FROM_POOL_PHYS TRY_FROM_POOL_SLOTS)
export LibsignalBinary.Proofs.Protocol.PoolAlloc4i5 (
  pksmTryFromCapSpec pksmTryFromCapSpec_frameX16 pksmTryFromCapSpec_frameX30
  pksm_try_from_cap_pool_atom_ok
)

theorem pksm_try_from_cap_pool_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : TRY_FROM_POOL_PHYS ≤ physNeed) (hsn : TRY_FROM_POOL_SLOTS ≤ slotsNeed)
    (hst : pksmTryFromWiredStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hshrink : RdlReallocShrinkOk ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
      (pksmTryFromCapSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m
  rw [show pl.symAddr pksmTryFromSym = pl.atomAddr pksmTryFromAtom.id from hpl.sym_56]
  exact pksm_try_from_cap_pool_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
    hpn hsn hst hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm hwire hwireMod hwireCtx
    hslowCode hshrink hslowSym hslowVen hlog_align hlog_bnd

theorem pksm_try_from_pool_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hbs : bs.length ≤ FILE_CAP)
    (hpn : TRY_FROM_POOL_PHYS ≤ physNeed) (hsn : TRY_FROM_POOL_SLOTS ≤ slotsNeed)
    (hst : pksmTryFromWiredStackNeed
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hshrink : RdlReallocShrinkOk ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
      (pksmTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m
  refine AbiCallOk.conseq
    (spec := pksmTryFromCapSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
      physAvail slotsAvail physNeed slotsNeed stackNeed)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.rfl)
    (pksm_try_from_cap_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
      hpn hsn hst hpl hcore hcodecs halloc hratchet hmerged hlog hrt hm hwire hwireMod hwireCtx
      hslowCode hshrink hslowSym hslowVen hlog_align hlog_bnd)
  dsimp only [pksmTryFromSpec, pksmTryFromCapSpec]
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3, _, h5, h6, h7, hp, hs⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, h3, hbs, h5, h6, h7, hp, hs⟩ Entails.rfl

end LibsignalBinary.Proofs.Protocol.PoolAlloc4i
