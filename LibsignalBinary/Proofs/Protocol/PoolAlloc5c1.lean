/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5d -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d

/-!
# Spatial `DeserPoolHeap`, `mkDeserPoolIface`, & External Lifting (`Protocol.PoolAlloc5c1`)

Part of [LibsignalBinary](../../../README.md).

Constructs the `.gib2` spatial `DeserPoolHeap` / `DeserHeap0` predicate, `9.5 MiB` / `200`-slot
cushion lending & absorption, `mkDeserPoolIface`, and external `Wire`/`Spqr`/`Prost` lifting.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5c1

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails GName AbiCallOk
  ptsTo sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt LibcPostInitCtx)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngDepsIfaceAt MallocngIface
  Gib2IfacePred MallocngBlock MallocngHeapPAt MallocngHeapCorePAt
  MallocngHeapPAt_eq_errno_sep
  MallocngHeapPAt_imp MallocngHeapPAt_mono MallocngHeapCorePAt_mono maxHeapPhysInit
  MallocngCodeRodataCtx MallocngLibcAuxvCtx need_locks_zero_of_libcCtx mkMallocngIfaceGib2
  mallocNonOomSpec freeBlockBudgetSpec
  malloc_pq_fullrange_sym_ok_at libc_malloc_impl_pq_fullrange_sym_ok_at
  libc_free_block_pq_sym_ok_at free_p_sym_ok_at libc_free_p_sym_ok_at
  reallocAtom libc_reallocAtom freeAtom libc_freeAtom nontrivial_freeAtom
  malloc_size_classesAtom debruijn32_5048Atom)
open VerifiedLibraries.Mallocng.Pure (GroupDesc)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (spqrDecodeVarintSlowSym decodeVarintSlowAtom)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (freeMetaSupply gib2IfacePred_slot_bound
  mallocngHeapP_rebudget libc_realloc_null_p_gib2_sym_ok realloc_null_p_gib2_sym_ok
  libc_realloc_grow_p_gib2_sym_ok realloc_grow_p_gib2_sym_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (CODEC_POOL_PHYS CODEC_POOL_SLOTS)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (protocolExtWire_reheap decodeVarintSlowOk_of_atom)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (DESER_WARMUP_PHYS DESER_WARMUP_SLOTS64
  recordPoolDecodePhys recordPoolDecodeSlots64 PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (DeserPoolBPred
  deserPoolPredCore_init deserPoolPredCore_pe_se_floor deserPoolPredCore_mono
  deserPoolBPred_shiftMono
  deserPoolPred_slotted_bfloor deserPoolPred_mmap_bfloor deserPoolPred_free_bfloor
  deserPoolPred_inplace_bfloor deserPoolPred_mremap_bfloor)

/-! ## 1. `DeserPoolHeap` Entry, Cushion Lending/Absorption, Monotonicity, & Exit -/

@[expose] def DeserPoolHeap (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    Nat → Nat → SepProp :=
  MallocngHeapPAt .gib2
    (DeserPoolBPred gid0 ma0 m0 bPhys bSlots (paFloor + remPhys) (6400 * saFloor + remSlots6400))
    γ pl

@[expose] def DeserPoolHeapCore (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    Nat → Nat → SepProp :=
  MallocngHeapCorePAt .gib2
    (DeserPoolBPred gid0 ma0 m0 bPhys bSlots (paFloor + remPhys) (6400 * saFloor + remSlots6400))
    γ pl

@[expose] def DeserHeap0 (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : SepProp :=
  DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor 0 0 remPhys remSlots6400 0 0

theorem enter_deserPoolHeap (γ : GName) (pl : LinkPlacement) {bs : List (BitVec 8)}
    {physAvail slotsAvail codecPhys codecSlots : Nat}
    (hbnd : PoolDeserializeBounded bs)
    (hcp : CODEC_POOL_PHYS ≤ codecPhys) (hcs : CODEC_POOL_SLOTS ≤ codecSlots)
    (hp_av : codecPhys ≤ physAvail) (hs_av : codecSlots ≤ slotsAvail) :
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail ⊢
      ∃ₛ gid0 ma0 m0 : Nat,
        DeserHeap0 γ pl gid0 ma0 m0 (physAvail - codecPhys) (slotsAvail - codecSlots)
          (recordPoolDecodePhys bs) (100 * recordPoolDecodeSlots64 bs) := by
  unfold DeserHeap0 DeserPoolHeap MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds =>
      pure_sepConj_elim_left fun ⟨hinv, hcap, hgib⟩ => ?_
  obtain ⟨_, hbp, hbs⟩ := hbnd
  have hwp : DESER_WARMUP_PHYS = 25165824 := rfl
  have hws : DESER_WARMUP_SLOTS64 = 32768 := rfl
  have hcp_c : CODEC_POOL_PHYS = 114294784 := rfl
  have hcs_c : CODEC_POOL_SLOTS = 12960 := rfl
  let paFloor := physAvail - codecPhys
  let saFloor := slotsAvail - codecSlots
  let remP := recordPoolDecodePhys bs
  let remS := 100 * recordPoolDecodeSlots64 bs
  have hp_need : DESER_WARMUP_PHYS + (paFloor + remP) ≤ physAvail := by
    dsimp only [paFloor, remP]; omega
  have hs_need : 512 + (6400 * saFloor + remS + 6399) / 6400 ≤ slotsAvail := by
    dsimp only [saFloor, remS]; omega
  let pe1 := pe + (physAvail - (DESER_WARMUP_PHYS + (paFloor + remP)))
  let se1 := se + (slotsAvail - (512 + (6400 * saFloor + remS + 6399) / 6400))
  let pe2 := pe1 + DESER_WARMUP_PHYS + (paFloor + remP)
  let se2 := se1 + 512 + (6400 * saFloor + remS + 6399) / 6400
  have hP : DeserPoolBPred st.nextGroupId st.metaAreas.length
      (st.groups.length + freeMetaSupply st) 0 0 (paFloor + remP) (6400 * saFloor + remS)
      st 0 pe2 0 se2 := by
    unfold DeserPoolBPred; rw [Nat.add_zero, Nat.add_zero]
    exact ⟨deserPoolPredCore_init hinv, by unfold Gib2IfacePred at hgib ⊢; omega⟩
  refine Entails.trans ?_ (sepExists_intro _ st.nextGroupId)
  refine Entails.trans ?_ (sepExists_intro _ st.metaAreas.length)
  refine Entails.trans ?_ (sepExists_intro _ (st.groups.length + freeMetaSupply st))
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe2)
  refine Entails.trans ?_ (sepExists_intro _ se2)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  have hcap' : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
      0 + pe2 ≤ maxHeapPhysInit .gib2 := by omega
  refine pure_sepConj_intro_left ⟨hinv, hcap', hP⟩ ?_
  rw [show 0 + pe2 = physAvail + pe by omega, show 0 + se2 = slotsAvail + se by omega]
  exact Entails.rfl

theorem deserHeap0_mono (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor remPhys remPhys' remSlots6400 remSlots6400' : Nat}
    (hp : remPhys' ≤ remPhys) (hs : remSlots6400' ≤ remSlots6400) :
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ⊢
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys' remSlots6400' :=
  MallocngHeapPAt_imp fun _ _ _ _ hP =>
    ⟨deserPoolPredCore_mono (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _) hP.1, hP.2⟩

theorem deserHeap0_lend (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat}
    (hbp : bPhys ≤ 9000000) (hbs : bSlots ≤ 180) :
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ⊢
      DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 bPhys bSlots := by
  refine mallocngHeapP_rebudget fun st pe1 se1 _ hP => ?_
  unfold DeserPoolBPred at hP
  rw [Nat.add_zero, Nat.add_zero] at hP
  obtain ⟨hpe, hse⟩ := deserPoolPredCore_pe_se_floor hP.1
  refine ⟨pe1 - bPhys, se1 - bSlots, by omega, by omega, ?_⟩
  unfold DeserPoolBPred
  rw [show pe1 - bPhys + bPhys = pe1 by omega, show se1 - bSlots + bSlots = se1 by omega]
  exact ⟨deserPoolPredCore_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hP.1,
    by have := hP.2; unfold Gib2IfacePred at *; omega⟩

theorem deserPoolHeap_absorb (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 pa sa : Nat}
    (hpa : bPhys ≤ pa) (hsa : bSlots ≤ sa) :
    DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 pa sa ⊢
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 := by
  refine mallocngHeapP_rebudget fun st pe1 se1 _ hP => ?_
  refine ⟨pa + pe1, sa + se1, by omega, by omega, ?_⟩
  unfold DeserPoolBPred at hP ⊢
  exact ⟨deserPoolPredCore_mono (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) hP.1,
    by have := hP.2; unfold Gib2IfacePred at *; omega⟩

theorem exit_deserPoolHeap (γ : GName) (pl : LinkPlacement)
    {gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 pa sa : Nat}
    (hbp : bPhys ≤ 9000000) (hbs : bSlots ≤ 180) :
    DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 pa sa ⊢
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl (paFloor + pa) (saFloor + sa) := by
  refine mallocngHeapP_rebudget (Q := Gib2IfacePred) fun _ pe1 se1 _ hP => ?_
  obtain ⟨hpe, hse⟩ := deserPoolPredCore_pe_se_floor hP.1
  exact ⟨pe1 - paFloor, se1 - saFloor, by omega, by omega,
    by have := hP.2; unfold Gib2IfacePred at *; omega⟩

theorem exit_deserHeap0 (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ⊢
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl paFloor saFloor := by
  unfold DeserHeap0
  have h := exit_deserPoolHeap γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
    (paFloor := paFloor) (saFloor := saFloor) (bPhys := 0) (bSlots := 0)
    (remPhys := remPhys) (remSlots6400 := remSlots6400) (pa := 0) (sa := 0)
    (Nat.zero_le _) (Nat.zero_le _)
  rwa [Nat.add_zero, Nat.add_zero] at h

/-! ## 2. `mkDeserPoolIface` & External `Wire` / `Spqr` / `Prost` Lifting -/

abbrev deserPoolCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) : SepProp :=
  MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps).Ctx
    auxvPtr pairs randPtr rand16 secureByte

theorem deserPool_ctx_atoms {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    let ctx := deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte
    (ctx ⊢ CodeAtomLoaded reallocAtom pl) ∧ (ctx ⊢ CodeAtomLoaded libc_reallocAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded freeAtom pl) ∧ (ctx ⊢ CodeAtomLoaded libc_freeAtom pl) ∧
    (ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl) ∧
    (ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl) ∧
    (ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl) ∧
    (ctx ⊢ (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps).Ctx) ∧
    (ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold deserPoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold deserPoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold deserPoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold deserPoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold deserPoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold deserPoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold deserPoolCtx MallocngCodeRodataCtx; sep_frame
  · unfold deserPoolCtx MallocngCodeRodataCtx; sep_frame
  · exact Entails.trans (show deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte ⊢
        LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte by
      unfold deserPoolCtx MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame)
      need_locks_zero_of_libcCtx

theorem deserPool_libc_malloc_P {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl")
      (deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
      (mallocNonOomSpec
        (DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
        (MallocngBlock γ) pa sa 4880) :=
  libc_malloc_impl_pq_fullrange_sym_ok_at (vg := .gib2)
    (P := DeserPoolBPred gid0 ma0 m0 bPhys bSlots (paFloor + remPhys) (6400 * saFloor + remSlots6400))
    (Q := DeserPoolBPred gid0 ma0 m0 bPhys bSlots (paFloor + remPhys) (6400 * saFloor + remSlots6400))
    hpl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps) Entails.rfl pa sa
    (fun _ _ _ _ _ _ _ h1 hlt hpc hsc hinv _ hP hstep =>
      deserPoolPred_slotted_bfloor gid0 ma0 m0 bPhys bSlots _ _ h1 hlt hpc hsc hinv hP hstep)
    (fun _ _ _ _ _ _ _ _ hge _ hpc hsc hinv _ hP hstep =>
      deserPoolPred_mmap_bfloor gid0 ma0 m0 bPhys bSlots _ _ hge hpc hsc hinv hP hstep)
    (hP_slot := fun _ _ _ _ _ _ hP => gib2IfacePred_slot_bound hP.2)
    (hmeta_guard := fun _ _ _ _ _ _ => trivial)

theorem deserPool_malloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "malloc")
      (deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
      (mallocNonOomSpec
        (DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
        (MallocngBlock γ) pa sa 4880) :=
  malloc_pq_fullrange_sym_ok_at (vg := .gib2)
    (P := DeserPoolBPred gid0 ma0 m0 bPhys bSlots (paFloor + remPhys) (6400 * saFloor + remSlots6400))
    (Q := DeserPoolBPred gid0 ma0 m0 bPhys bSlots (paFloor + remPhys) (6400 * saFloor + remSlots6400))
    (γ := γ) hpl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps) Entails.rfl pa sa
    (fun _ _ _ _ _ _ _ h1 hlt hpc hsc hinv _ hP hstep =>
      deserPoolPred_slotted_bfloor gid0 ma0 m0 bPhys bSlots _ _ h1 hlt hpc hsc hinv hP hstep)
    (fun _ _ _ _ _ _ _ _ hge _ hpc hsc hinv _ hP hstep =>
      deserPoolPred_mmap_bfloor gid0 ma0 m0 bPhys bSlots _ _ hge hpc hsc hinv hP hstep)
    (hP_slot := fun _ _ _ _ _ _ hP => gib2IfacePred_slot_bound hP.2)
    (hmeta_guard := fun _ _ _ _ _ _ => trivial)

theorem deserPool_libc_free_blk_P {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (p : BitVec 64) (r pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free")
      (deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
      (freeBlockBudgetSpec
        (DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
        (MallocngBlock γ) p r pa sa 1680) := by
  obtain ⟨_, _, _, hc_lf, hc_nf, hsc, _, hd, hnl0⟩ :=
    deserPool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
  exact libc_free_block_pq_sym_ok_at (vg := .gib2)
    (P := DeserPoolBPred gid0 ma0 m0 bPhys bSlots (paFloor + remPhys) (6400 * saFloor + remSlots6400))
    (Q := DeserPoolBPred gid0 ma0 m0 bPhys bSlots (paFloor + remPhys) (6400 * saFloor + remSlots6400))
    hpl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps) hc_lf hc_nf hsc hnl0 hd p r pa sa
    (fun _ _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl _ hpost =>
      deserPoolPred_free_bfloor gid0 ma0 m0 bPhys bSlots _ _ hgPos hidx hinv hP hsl hpost)

/-- Full `.gib2` `MallocngIface` backed by `DeserPoolHeap`. -/
@[expose] def mkDeserPoolIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    MallocngIface onExit pl where
  Ctx := deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte
  Heap := DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
  HeapCore := DeserPoolHeapCore γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
  Block := MallocngBlock γ
  heap_eq_errno_sep := MallocngHeapPAt_eq_errno_sep .gib2
    (DeserPoolBPred gid0 ma0 m0 bPhys bSlots (paFloor + remPhys) (6400 * saFloor + remSlots6400)) γ pl
  Heap_mono := MallocngHeapPAt_mono
    (deserPoolBPred_shiftMono gid0 ma0 m0 bPhys bSlots (paFloor + remPhys) (6400 * saFloor + remSlots6400))
  HeapCore_mono := MallocngHeapCorePAt_mono
    (deserPoolBPred_shiftMono gid0 ma0 m0 bPhys bSlots (paFloor + remPhys) (6400 * saFloor + remSlots6400))
  mallocStackNeed := 4880
  reallocStackNeed := 4960
  freeStackNeed := 1680
  mallocStackNeed_le := by decide
  reallocStackNeed_le := by decide
  freeStackNeed_le := by decide
  malloc_ok := deserPool_malloc_ok hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
  libc_malloc_impl_ok := deserPool_libc_malloc_P hpl muslDeps auxvPtr pairs randPtr rand16
    secureByte γ gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
  realloc_null_ok := fun pa sa => by
    obtain ⟨hc1, hc2, _⟩ := deserPool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
    exact realloc_null_p_gib2_sym_ok hpl hc1 hc2
      (deserPool_libc_malloc_P hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) pa sa
  libc_realloc_null_ok := fun pa sa => by
    obtain ⟨_, hc2, _⟩ := deserPool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
    exact libc_realloc_null_p_gib2_sym_ok hpl hc2
      (deserPool_libc_malloc_P hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) pa sa
  realloc_ok := fun ptr bs oldReq pa sa => by
    obtain ⟨hc1, hc2, _, _, _, hsc, hdeb, hd, _⟩ :=
      deserPool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
    exact realloc_grow_p_gib2_sym_ok hpl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps)
      (deserPoolBPred_shiftMono gid0 ma0 m0 bPhys bSlots _ _) hc1 hc2 hsc hdeb hd
      (deserPool_libc_malloc_P hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
      (deserPool_libc_free_blk_P hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
      ptr bs oldReq pa sa
      (deserPoolPred_inplace_bfloor gid0 ma0 m0 bPhys bSlots _ _ oldReq pa sa)
      (deserPoolPred_mremap_bfloor gid0 ma0 m0 bPhys bSlots _ _ oldReq pa sa)
      (fun _ _ _ _ _ hP => gib2IfacePred_slot_bound hP.2)
  libc_realloc_ok := fun ptr bs oldReq pa sa => by
    obtain ⟨_, hc2, _, _, _, hsc, hdeb, hd, _⟩ :=
      deserPool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
    exact libc_realloc_grow_p_gib2_sym_ok hpl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps)
      (deserPoolBPred_shiftMono gid0 ma0 m0 bPhys bSlots _ _) hc2 hsc hdeb hd
      (deserPool_libc_malloc_P hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
      (deserPool_libc_free_blk_P hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400)
      ptr bs oldReq pa sa
      (deserPoolPred_inplace_bfloor gid0 ma0 m0 bPhys bSlots _ _ oldReq pa sa)
      (deserPoolPred_mremap_bfloor gid0 ma0 m0 bPhys bSlots _ _ oldReq pa sa)
      (fun _ _ _ _ _ hP => gib2IfacePred_slot_bound hP.2)
  free_ok := fun rf pa sa => by
    obtain ⟨_, _, hc1, hc2, hc3, hsc, _, hd, hnl0⟩ :=
      deserPool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
    exact free_p_sym_ok_at (vg := .gib2) (γ := γ) hpl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps)
      hc1 hc2 hc3 hsc hnl0 hd rf pa sa
      (fun _ _ _ _ _ _ _ _ _ _ _ hgPos hidx _ hinv _ hP hsl _ hpost =>
        deserPoolPred_free_bfloor gid0 ma0 m0 bPhys bSlots _ _ hgPos hidx hinv hP hsl hpost)
  libc_free_ok := fun rf pa sa => by
    obtain ⟨_, _, _, hc2, hc3, hsc, _, hd, hnl0⟩ :=
      deserPool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
    exact libc_free_p_sym_ok_at (vg := .gib2) (γ := γ) hpl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps)
      hc2 hc3 hsc hnl0 hd rf pa sa
      (fun _ _ _ _ _ _ _ _ _ _ _ hgPos hidx _ hinv _ hP hsl _ hpost =>
        deserPoolPred_free_bfloor gid0 ma0 m0 bPhys bSlots _ _ hgPos hidx hinv hP hsl hpost)

@[simp] theorem mkDeserPoolIface_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400).Block = MallocngBlock γ := rfl

@[simp] theorem mkDeserPoolIface_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400).Heap =
      DeserPoolHeap γ pl gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 := rfl

@[simp] theorem mkDeserPoolIface_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400).Ctx =
      (mkMallocngIfaceGib2 hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx := rfl

@[simp] theorem mkDeserPoolIface_mallocStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400).mallocStackNeed = 4880 := rfl

@[simp] theorem mkDeserPoolIface_reallocStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400).reallocStackNeed = 4960 := rfl

@[simp] theorem mkDeserPoolIface_freeStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat) :
    (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400).freeStackNeed = 1680 := rfl

theorem protocolExtWire_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    ProtocolExtWire onExit pl ctx
      (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) :=
  protocolExtWire_reheap hwire hwireMod hwireCtx hplR hrt hm (by simp)

theorem decodeVarintSlowOk_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hcode_vs : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hsym_vs : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id)
    (hven_vs : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none) :
    DecodeVarintSlowOk onExit pl ctx
      (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) :=
  decodeVarintSlowOk_of_atom
    (protocolExtWire_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
      hwire hwireMod hwireCtx hplR hrt hm)
    hcode_vs hsym_vs hven_vs

theorem protocolProstPrimitives_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hcode_vs : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hsym_vs : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id)
    (hven_vs : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none) :
    ProtocolProstPrimitives onExit pl ctx
      (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) :=
  protocolProstPrimitives_ok _ hpl hcodecs halloc hrt hm
    (protocolExtWire_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
      hwire hwireMod hwireCtx hpl.runtime hrt hm)
    (decodeVarintSlowOk_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
      hwire hwireMod hwireCtx hpl.runtime hrt hm hcode_vs hsym_vs hven_vs)

theorem protocolMergeExtDeps_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hcode_vs : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hsym_vs : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id)
    (hven_vs : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none) :
    ProtocolMergeExtDeps onExit pl ctx
      (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) := by
  have hw := protocolExtWire_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
    hwire hwireMod hwireCtx hpl.runtime hrt hm
  have hs := decodeVarintSlowOk_of_atom hw hcode_vs hsym_vs hven_vs
  exact ⟨protocolProstPrimitives_ok _ hpl hcodecs halloc hrt hm hw hs,
    hw.prost_err_from_ok, hw.prost_err_push_ok, hs⟩

end LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
