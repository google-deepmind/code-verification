/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c3b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionRecord6
import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Base

/-!
# Pooled `SessionRecord::deserialize` (`P055`) in `128 MiB / 16,384 Slots` (`Protocol.PoolAlloc5`)

Instantiates the unified `SessionRecord6.session_record_deserialize_unified_atom_ok` proof over the
amortized `.gib2` `DeserHeap0` / `DeserErr` pool (`AutoArm64W1S7Base.RecordDeserEnv.ofDeserHeap0`),
exporting `session_record_deserialize_pool_atom_ok` and `session_record_deserialize_pool_sym_ok`
under `PoolDeserializeBounded bs`, `CODEC_POOL_PHYS ≤ codecPhys`, and
`CODEC_POOL_SLOTS ≤ codecSlots`, for [LibsignalBinary](../../../README.md) —
Phase 2 (Subsystem Proofs).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5

export LibsignalBinary.Proofs.Protocol.PoolAlloc3 (CODEC_POOL_PHYS CODEC_POOL_SLOTS)
export LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
export LibsignalBinary.Proofs.Protocol.PoolAlloc5a1 (
  sessDec_encodeRecordStructure poolDeserializeBounded_encodeRecordStructure
)
export LibsignalBinary.Proofs.Protocol.PoolAlloc5c3b (DeserExtDeps)

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk GName Dfrac SepProp SepPersistent Entails Reaches
  sepExists_sepConj_left sepConj_mono_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngHeapPAt Gib2IfacePred mkMallocngIfaceGib2)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  sessionRecordDeserializeSym sessionRecordDeserializeAtom sessDec
)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (sessionRecordDeserializeSpec)
open LibsignalBinary.Proofs.Protocol.SessionRecord6d (RecordDeserEnv)
open LibsignalBinary.Proofs.Protocol.SessionRecord6 (session_record_deserialize_unified_atom_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (
  recordPoolDecodePhys recordPoolDecodeSlots64
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 enter_deserPoolHeap)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Base (
  ofDeserHeap0_Heap ofDeserHeap0_floorP ofDeserHeap0_floorS
  ofDeserHeap0_recordDecodeP_eq ofDeserHeap0_recordDecodeS_eq
)

private theorem reaches_enter_deser {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {γ : GName} {bs : List (BitVec 8)}
    {physAvail slotsAvail codecPhys codecSlots : Nat}
    {pre frame : SepProp} {post : BitVec 64 → SepProp}
    (hbnd : PoolDeserializeBounded bs)
    (hcp : CODEC_POOL_PHYS ≤ codecPhys) (hcs : CODEC_POOL_SLOTS ≤ codecSlots)
    (hp_av : codecPhys ≤ physAvail) (hs_av : codecSlots ≤ slotsAvail)
    (hent : pre ⊢ MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail ∗ frame)
    (hk : ∀ gid0 ma0 m0, Reaches onExit pc
      (DeserHeap0 γ pl gid0 ma0 m0 (physAvail - codecPhys) (slotsAvail - codecSlots)
        (recordPoolDecodePhys bs) (100 * recordPoolDecodeSlots64 bs) ∗ frame) post) :
    Reaches onExit pc pre post := by
  refine Reaches.mono_pre (Entails.trans hent
    (sepConj_mono_left frame (enter_deserPoolHeap γ pl hbnd hcp hcs hp_av hs_av))) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun gid0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun ma0 => ?_
  rw [sepExists_sepConj_left]; exact Reaches.exists_left (hk gid0 ma0)

/-- Pooled atom-addressed `0-sorry` contract for `P055` `SessionRecord::deserialize` over
`mkMallocngIfaceGib2`, under `PoolDeserializeBounded bs`, `CODEC_POOL_PHYS ≤ codecPhys`, and
`CODEC_POOL_SLOTS ≤ codecSlots`. -/
theorem session_record_deserialize_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hd : DeserExtDeps onExit pl ctx)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hext_m : ProtocolMergeExtDeps onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hbnd_p : PoolDeserializeBounded bs)
    (hcp : CODEC_POOL_PHYS ≤ codecPhys) (hcs : CODEC_POOL_SLOTS ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  intro m
  refine session_record_deserialize_unified_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail codecPhys codecSlots
    (fun _ _ _ _ _ _ _ _ hpa_in hsa_in hex hk =>
      reaches_enter_deser hbnd_p hcp hcs hpa_in hsa_in hex fun gid0 ma0 m0 =>
        let R := AutoArm64W1S7Base.RecordDeserEnv.ofDeserHeap0 hd hplM muslDeps auxvPtr pairs randPtr rand16
          secureByte γ gid0 ma0 m0 (physAvail - codecPhys) (slotsAvail - codecSlots)
          hpl halloc hrt hm hext_m hsess hro
        have hH := ofDeserHeap0_Heap hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          gid0 ma0 m0 (physAvail - codecPhys) (slotsAvail - codecSlots)
          hpl halloc hrt hm hext_m hsess hro
        have hfp := ofDeserHeap0_floorP hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          gid0 ma0 m0 (physAvail - codecPhys) (slotsAvail - codecSlots)
          hpl halloc hrt hm hext_m hsess hro
        have hfs := ofDeserHeap0_floorS hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          gid0 ma0 m0 (physAvail - codecPhys) (slotsAvail - codecSlots)
          hpl halloc hrt hm hext_m hsess hro
        have hdp := ofDeserHeap0_recordDecodeP_eq hd hplM muslDeps auxvPtr pairs randPtr rand16
          secureByte γ gid0 ma0 m0 (physAvail - codecPhys) (slotsAvail - codecSlots)
          hpl halloc hrt hm hext_m hsess hro bs
        have hds := ofDeserHeap0_recordDecodeS_eq hd hplM muslDeps auxvPtr pairs randPtr rand16
          secureByte γ gid0 ma0 m0 (physAvail - codecPhys) (slotsAvail - codecSlots)
          hpl halloc hrt hm hext_m hsess hro bs
        Reaches.mono_pre (by rw [hH]; exact Entails.rfl)
          (hk R (recordPoolDecodePhys bs) (100 * recordPoolDecodeSlots64 bs)
            (by rw [hdp]) (by rw [hds])
            (by rw [hfp]; exact Nat.zero_le _) (by rw [hfs]; exact Nat.zero_le _)))
    hpl halloc hsess hro hrt hm

/-- Pooled symbol-addressed `0-sorry` contract for `P055` (`pl.symAddr sessionRecordDeserializeSym`),
under `PoolDeserializeBounded bs`, `CODEC_POOL_PHYS ≤ codecPhys`, and `CODEC_POOL_SLOTS ≤ codecSlots`. -/
theorem session_record_deserialize_pool_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hd : DeserExtDeps onExit pl ctx)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hext_m : ProtocolMergeExtDeps onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hbnd : PoolDeserializeBounded bs)
    (hcp : CODEC_POOL_PHYS ≤ codecPhys) (hcs : CODEC_POOL_SLOTS ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  intro m
  unfold sessionRecordDeserializeSym; rw [hpl.sym_29]
  exact session_record_deserialize_pool_atom_ok hd hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hext_m sretPtr slicePtr dqSlice bs physAvail slotsAvail codecPhys codecSlots
    hbnd hcp hcs hpl halloc hsess hro hrt hm

end LibsignalBinary.Proofs.Protocol.PoolAlloc5
