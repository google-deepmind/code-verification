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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.BytesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4b1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4d -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.PoolPotentialCore

/-!
# Paired Slotted `rust_alloc` + `promotable_even_drop` (`Protocol.PoolAlloc4d1`)

Part of [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4d1

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk AbiSpec MachineRegs GName SepProp SepPersistent Entails
  ptsToUninit ghostNatMap_lookup assert_pure_left pure_intro sepExists_intro sepExists_elim
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_left sepConj_mono_right sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngDepsIfaceAt mkMallocngIfaceGib2
  MallocngBlock MallocngBlockWithId MallocngBlockWithId_to_block MallocngHeapPAt maxHeapPhysInit
  SlottedOpenIdStepAt mallocImplSlottedOpenIdSpecAt freeBlockOpenSpecAt freeBlockStepSpec
  allocMetaStateSepAt mmapOpenHeapSepAt mmapOpenHeapSepAt_to_heapPAt freeBlockOpenPostSepAt
  malloc_wrap_sym_ok libc_malloc_impl_slotted_id_open_ok_at free_block_open_ok_at
  sepList groupSepAt)
open VerifiedLibraries.Mallocng.Pure (MallocngState MallocngStateInv GroupDesc
  MMAP_THRESHOLD mallocPhysCost mallocSlotsCost userAllocIds lookupUserAlloc
  nodup_filterMap_unique nodup_flatMap_unique)
open VerifiedLibraries.RustStd (rustAllocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.BytesDefs (WireBytesPlacement WireBytesLoadedCtx promotableEvenDropSym)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (gib2Pool_ctx_atoms)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4b1 (DeserPoolPred deserPoolPred_pe_se_floor)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 (DeserPoolHeap
  deserPoolPred_paired_slotted_free userAlloc_slot_unique_of_groupsSep)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (evenDropStepSpec
  promotable_even_drop_of_free_ok abiCallOk_conseq abiCallOk_conseq_with_pre abiCallOk_sepExists_pre
  mallocPtrOutSpec rust_alloc_of_malloc_ptr_ok)

/-! ## 1. Pure Slot-Uniqueness Extraction -/

private theorem entails_pure_fin {P : SepProp} :
    ∀ {n : Nat} {φ : Fin n → Prop}, (∀ i : Fin n, P ⊢ ⌜φ i⌝) → (P ⊢ ⌜∀ i : Fin n, φ i⌝)
  | 0, _, _ => pure_intro fun i => i.elim0
  | _ + 1, _, h =>
    Entails.trans (assert_pure_left (h 0))
      (pure_sepConj_elim_left fun h0 =>
        Entails.trans (assert_pure_left (entails_pure_fin fun j => h j.succ))
          (pure_sepConj_elim_left fun htl => pure_intro (Fin.cases h0 htl)))

private theorem flatMap_nodup_of_mem {α β : Type} {f : α → List β} {xs : List α}
    (hnd : (xs.flatMap f).Nodup) {x : α} (hx : x ∈ xs) : (f x).Nodup := by
  induction xs with
  | nil => cases hx
  | cons _ _ ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hx with rfl | htl
    · exact hnd.1
    · exact ih hnd.2.1 htl

private theorem userAlloc_unique_of_aid {st : MallocngState} (hinv : MallocngStateInv st)
    {gPos0 idx0 off0 req0 gPos1 idx1 off1 req1 aid : Nat}
    (hg0 : gPos0 < st.groups.length) (hi0 : idx0 < (st.groups[gPos0]'hg0).slots.length)
    (hsl0 : (st.groups[gPos0]'hg0).slots[idx0]'hi0 = .userAlloc aid req0 off0)
    (hg1 : gPos1 < st.groups.length) (hi1 : idx1 < (st.groups[gPos1]'hg1).slots.length)
    (hsl1 : (st.groups[gPos1]'hg1).slots[idx1]'hi1 = .userAlloc aid req1 off1) :
    gPos0 = gPos1 ∧ idx0 = idx1 := by
  have hnd : (st.groups.flatMap userAllocIds).Nodup :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hm0 : aid ∈ userAllocIds (st.groups[gPos0]'hg0) := List.mem_filterMap.mpr ⟨_, List.getElem_mem hi0, by simp [hsl0]⟩
  have hm1 : aid ∈ userAllocIds (st.groups[gPos1]'hg1) := List.mem_filterMap.mpr ⟨_, List.getElem_mem hi1, by simp [hsl1]⟩
  have hgp := nodup_flatMap_unique hnd hg0 hg1 hm0 hm1; subst hgp
  exact ⟨rfl, nodup_filterMap_unique (flatMap_nodup_of_mem hnd (List.getElem_mem hg0)) hi0 hi1 (a := aid) (by simp [hsl0]) (by simp [hsl1])⟩

private theorem extract_slot_uniq_from_groupsSep {st : MallocngState} {ptr : BitVec 64}
    {gPos0 idx0 allocId1 req off0 : Nat}
    (hg0 : gPos0 < st.groups.length) (hi0 : idx0 < (st.groups[gPos0]'hg0).slots.length)
    (hsl0 : (st.groups[gPos0]'hg0).slots[idx0]'hi0 = .userAlloc allocId1 req off0)
    (hp0 : ptr = (st.groups[gPos0]'hg0).slotAddr idx0 + BitVec.ofNat 64 (16 * off0)) :
    sepList (groupSepAt .gib2) st.groups ⊢
      ⌜∀ (gPos2 : Nat) (hg2 : gPos2 < st.groups.length)
         (idx2 : Nat) (hi2 : idx2 < (st.groups[gPos2]'hg2).slots.length) (aid2 off2 : Nat),
         (st.groups[gPos2]'hg2).slots[idx2]'hi2 = .userAlloc aid2 req off2 →
         ptr = (st.groups[gPos2]'hg2).slotAddr idx2 + BitVec.ofNat 64 (16 * off2) →
         gPos2 = gPos0 ∧ idx2 = idx0⌝ := by
  have hfin : sepList (groupSepAt .gib2) st.groups ⊢
      ⌜∀ (g2 : Fin st.groups.length) (i2 : Fin (st.groups[g2.1]'g2.2).slots.length) (aid2 off2 : Nat),
        (st.groups[g2.1]'g2.2).slots[i2.1]'i2.2 = .userAlloc aid2 req off2 →
        ptr = (st.groups[g2.1]'g2.2).slotAddr i2.1 + BitVec.ofNat 64 (16 * off2) →
        g2.1 = gPos0 ∧ i2.1 = idx0⌝ :=
    entails_pure_fin (P := sepList (groupSepAt .gib2) st.groups) fun (g2 : Fin st.groups.length) =>
      entails_pure_fin fun (i2 : Fin (st.groups[g2.1]'g2.2).slots.length) => by
        by_cases hex : ∃ aid2 off2,
            (st.groups[g2.1]'g2.2).slots[i2.1]'i2.2 = .userAlloc aid2 req off2 ∧
            ptr = (st.groups[g2.1]'g2.2).slotAddr i2.1 + BitVec.ofNat 64 (16 * off2)
        · obtain ⟨aid2, off2, hs2, hp2⟩ := hex
          exact Entails.trans (userAlloc_slot_unique_of_groupsSep hg0 hi0 hsl0 hp0 g2.2 i2.2 hs2 hp2)
            (pure_sepConj_elim_left fun heq => pure_intro fun _ _ _ _ => heq)
        · exact pure_intro fun aid2 off2 hs2 hp2 => absurd ⟨aid2, off2, hs2, hp2⟩ hex
  exact Entails.trans (assert_pure_left hfin)
    (pure_sepConj_elim_left fun hf =>
      pure_intro fun gPos2 hg2 idx2 hi2 aid2 off2 hs2 hp2 => hf ⟨gPos2, hg2⟩ ⟨idx2, hi2⟩ aid2 off2 hs2 hp2)

/-! ## 2. Paired Slotted `DeserPairedMid`, `rust_alloc_paired_slotted_ok`, & `promotable_even_drop_paired_ok` -/

private structure PairedMidWitness where
  st0 : MallocngState
  st1 : MallocngState
  pe : Nat
  se : Nat
  allocId1 : Nat
  physRem1 : Nat
  slotsRem1 : Nat
  retiredIds : List Nat
  gPos0 : Nat
  idx0 : Nat
  hgPos0 : gPos0 < st1.groups.length
  hidx0 : idx0 < (st1.groups[gPos0]'hgPos0).slots.length
  off0 : Nat

private def PairedMidProp (ptr : BitVec 64) (req gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMp remMp liveMc remMc : Nat) (w : PairedMidWitness) : Prop :=
  req < MMAP_THRESHOLD ∧ MallocngStateInv w.st0 ∧
  DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMp remMp liveMc remMc w.st0 0 w.pe 0 w.se ∧
  SlottedOpenIdStepAt .gib2 false req w.pe w.se w.st0 w.st1 w.allocId1 w.physRem1 w.slotsRem1 ∧
  (w.st1.groups[w.gPos0]'w.hgPos0).slots[w.idx0]'w.hidx0 = .userAlloc w.allocId1 req w.off0 ∧
  ptr = (w.st1.groups[w.gPos0]'w.hgPos0).slotAddr w.idx0 + BitVec.ofNat 64 (16 * w.off0) ∧
  (∀ (gPos2 : Nat) (hg2 : gPos2 < w.st1.groups.length)
     (idx2 : Nat) (hi2 : idx2 < (w.st1.groups[gPos2]'hg2).slots.length) (aid2 off2 : Nat),
     (w.st1.groups[gPos2]'hg2).slots[idx2]'hi2 = .userAlloc aid2 req off2 →
     ptr = (w.st1.groups[gPos2]'hg2).slotAddr idx2 + BitVec.ofNat 64 (16 * off2) →
     gPos2 = w.gPos0 ∧ idx2 = w.idx0)

def DeserPairedMid (γ : GName) (pl : LinkPlacement) (ptr : BitVec 64) (req : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) : SepProp :=
  ∃ₛ (w : PairedMidWitness),
    ⌜PairedMidProp ptr req gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc w⌝ ∗
    mmapOpenHeapSepAt .gib2 γ pl w.st1 w.retiredIds w.physRem1 w.slotsRem1

@[expose] def rdlAllocPairedSlottedSpec (γ : GName) (pl : LinkPlacement) (req : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) : AbiSpec where
  stackNeed := 4880
  pre := fun rb =>
    ⌜rb.x0.toNat = req ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ req ∧
      1 ≤ req ∧ req < MMAP_THRESHOLD ∧ 1085440 ≤ paFloor ∧ 64 ≤ saFloor⌝ ∗
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc 0 0
  post := fun _ rb' =>
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
    DeserPairedMid γ pl ptr req gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc

@[simp] theorem rdlAllocPairedSlottedSpec_frameX16 (γ : GName) (pl : LinkPlacement) (req : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    (rdlAllocPairedSlottedSpec γ pl req gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rdlAllocPairedSlottedSpec_frameX30 (γ : GName) (pl : LinkPlacement) (req : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    (rdlAllocPairedSlottedSpec γ pl req gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private structure OpenPreWitness where
  st0 : MallocngState
  pe : Nat
  se : Nat
  retiredIds : List Nat

theorem rust_alloc_paired_slotted_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (req gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocPairedSlottedSpec γ pl req gid0 uCap wCap maxExtra paFloor saFloor
        remW remCnt remSlack liveMp remMp liveMc remMc) := by
  let deps := MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps
  have hw_m : ctx ⊢ Carbon.ObjLink.CodeAtomLoaded VerifiedLibraries.Mallocng.mallocAtom pl :=
    Entails.trans hm (by unfold mkMallocngIfaceGib2 VerifiedLibraries.Mallocng.MallocngCodeRodataCtx; dsimp only; sep_frame)
  let φ (r : Nat) : Prop := r = req ∧ 1 ≤ req ∧ req < MMAP_THRESHOLD ∧ 1085440 ≤ paFloor ∧ 64 ≤ saFloor
  let heapIn := DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMp remMp liveMc remMc 0 0
  let postPtr (ptr : BitVec 64) : SepProp :=
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
    DeserPairedMid γ pl ptr req gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc
  have hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx (mallocPtrOutSpec φ heapIn postPtr) := by
    let preP (w : OpenPreWitness) (r : MachineRegs) : Prop :=
      r.x0.toNat = req ∧ 1 ≤ req ∧ req < MMAP_THRESHOLD ∧ 1085440 ≤ paFloor ∧ 64 ≤ saFloor ∧
      MallocngStateInv w.st0 ∧
      4096 * w.st0.metaAreas.length + (w.st0.groups.map GroupDesc.physBytes).sum + 0 + w.pe ≤ maxHeapPhysInit .gib2 ∧
      DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
        remW remCnt remSlack liveMp remMp liveMc remMc w.st0 0 w.pe 0 w.se
    let preF (w : OpenPreWitness) (r : MachineRegs) : SepProp :=
      ⌜preP w r⌝ ∗ mmapOpenHeapSepAt .gib2 γ pl w.st0 w.retiredIds w.pe w.se
    refine abiCallOk_conseq
      (abiCallOk_sepExists_pre (preF := preF) (post := fun _ rb' => postPtr rb'.x0) fun w => ?_)
      (Nat.le_refl _) (fun r => ?_) (fun _ _ => Entails.rfl)
    · have himpl := malloc_wrap_sym_ok hplM hw_m
        (libc_malloc_impl_slotted_id_open_ok_at (vg := .gib2) (γ := γ) hplM deps hm
          w.st0 w.retiredIds w.pe w.se 4880 false)
      exact abiCallOk_conseq_with_pre himpl (φ := preP w) (Nat.le_refl _)
        (fun _ => Entails.trans (sepConj_elim_left _ _) (Carbon.pure_elim pure_intro))
        (fun r ⟨hxr, h1, hlt, hpfl, hsfl, hi0, hc0, hP0⟩ => by
          dsimp only [preF, mallocImplSlottedOpenIdSpecAt]; rw [hxr]
          obtain ⟨hpe, hse⟩ := deserPoolPred_pe_se_floor hP0
          have hmp : mallocPhysCost req ≤ 1081344 := by
            unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
          have hms : mallocSlotsCost req = 32 := by unfold mallocSlotsCost; simp [hlt]
          exact pure_sepConj_elim_left fun _ =>
            pure_sepConj_intro_left ⟨h1, hlt, hi0, by omega, by omega, by omega,
              by simp [VerifiedLibraries.Mallocng.metaShiftGuardAt_gib2]⟩ Entails.rfl)
        (fun r rb' ⟨hxr, _, hlt, _, _, hi0, _, hP0⟩ => by
          dsimp only [mallocImplSlottedOpenIdSpecAt, postPtr, DeserPairedMid]; rw [hxr]
          refine sepExists_elim fun allocId1 => sepExists_elim fun st1 =>
            sepExists_elim fun physRem1 => sepExists_elim fun slotsRem1 =>
            pure_sepConj_elim_left fun ⟨hp_nz, hp_al, hp_va, hp_64, hstep1⟩ => ?_
          unfold MallocngBlockWithId mmapOpenHeapSepAt
          rw [sepExists_sepConj_left, sepExists_sepConj_right]
          refine sepExists_elim fun info => ?_
          refine Entails.trans (assert_pure_left (φ := (info.ptr = rb'.x0 ∧ info.reqSize = req) ∧
              st1.allocTable allocId1 = some (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info))
              (Entails.trans (by sep_frame : _ ⊢
                  ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + req ≤ 2 ^ 64 ∧
                    info.ptr = rb'.x0 ∧ info.reqSize = req⌝ ∗
                  (Carbon.ghostNatMapAuth γ st1.allocTable ∗
                    Carbon.ghostNatMapFrag γ allocId1 .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info)))
                (pure_sepConj_elim_left fun ⟨_, _, _, hip, hir⟩ =>
                  Entails.trans ghostNatMap_lookup (Carbon.pure_elim fun htbl => pure_intro ⟨⟨hip, hir⟩, htbl⟩))))
            (pure_sepConj_elim_left fun ⟨⟨hip, hir⟩, htbl⟩ => ?_)
          obtain ⟨gPos0, idx0, hgPos0, hidx0, off0, _, hsl0_raw, hp0_raw, _⟩ :=
            lookupUserAlloc hstep1.1 (by rw [hir]; omega) htbl
          have hsl0 : (st1.groups[gPos0]'hgPos0).slots[idx0]'hidx0 = .userAlloc allocId1 req off0 := by rwa [hir] at hsl0_raw
          have hp0 : rb'.x0 = (st1.groups[gPos0]'hgPos0).slotAddr idx0 + BitVec.ofNat 64 (16 * off0) := by rwa [hip] at hp0_raw
          refine Entails.trans (assert_pure_left (Entails.trans (by sep_frame : _ ⊢ sepList (groupSepAt .gib2) st1.groups)
              (extract_slot_uniq_from_groupsSep hgPos0 hidx0 hsl0 hp0)))
            (pure_sepConj_elim_left fun huniq => ?_)
          have hblk : (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + req ≤ 2 ^ 64 ∧
                info.ptr = rb'.x0 ∧ info.reqSize = req⌝ ∗
              Carbon.ghostNatMapFrag γ allocId1 .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info)) ⊢
              MallocngBlock γ rb'.x0 req :=
            Entails.trans (Q := MallocngBlockWithId γ allocId1 rb'.x0 req)
              (by unfold MallocngBlockWithId
                  exact sepExists_intro (fun i =>
                    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + req ≤ 2 ^ 64 ∧
                      i.ptr = rb'.x0 ∧ i.reqSize = req⌝ ∗
                    Carbon.ghostNatMapFrag γ allocId1 .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo i)) info)
              MallocngBlockWithId_to_block
          refine pure_sepConj_intro_left ⟨hp_nz, hp_al, hp_va, hp_64⟩ ?_
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hblk)) ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ (Entails.trans ?_
            (sepExists_intro _ ⟨w.st0, st1, w.pe, w.se, allocId1, physRem1, slotsRem1, w.retiredIds,
              gPos0, idx0, hgPos0, hidx0, off0⟩)))
          exact pure_sepConj_intro_left ⟨hlt, hi0, hP0, hstep1, hsl0, hp0, huniq⟩ Entails.rfl)
    · dsimp only [mallocPtrOutSpec, φ, heapIn, DeserPoolHeap]; unfold MallocngHeapPAt
      rw [sepExists_sepConj_right]; refine sepExists_elim fun st0 => ?_
      rw [sepExists_sepConj_right]; refine sepExists_elim fun pe => ?_
      rw [sepExists_sepConj_right]; refine sepExists_elim fun se => ?_
      rw [sepExists_sepConj_right]; refine sepExists_elim fun rIds => ?_
      refine Entails.trans ?_ (sepExists_intro _ ⟨st0, pe, se, rIds⟩)
      dsimp only [preF, preP]; unfold mmapOpenHeapSepAt allocMetaStateSepAt
      refine pure_sepConj_elim_left fun hA => pure_sepConj_elim_left fun ⟨hi, hc, hP⟩ =>
        pure_sepConj_intro_left ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, hi, hc, hP⟩
          (by simp only [Nat.zero_add]; sep_perm)
  refine abiCallOk_conseq (rust_alloc_of_malloc_ptr_ok hplR hrt
      (fun r ⟨hr, h1, hlt, _, _⟩ => ⟨hr ▸ h1, by dsimp [MMAP_THRESHOLD] at hlt; omega⟩) hmalloc)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
  dsimp only [rdlAllocPairedSlottedSpec, φ]
  exact pure_sepConj_elim_left fun ⟨hx0, hal16, halReq, h1, hlt, hpfl, hsfl⟩ =>
    pure_sepConj_intro_left ⟨hal16, hx0.symm ▸ halReq, hx0, h1, hlt, hpfl, hsfl⟩ Entails.rfl

theorem promotable_even_drop_paired_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplB : WireBytesPlacement pl) (hbCtx : ctx ⊢ WireBytesLoadedCtx pl)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (dataVal slicePtr : BitVec 64) (off len : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    AbiCallOk onExit (pl.symAddr promotableEvenDropSym) ctx
      (evenDropStepSpec
        (DeserPairedMid γ pl (dataVal &&& 0xfffffffffffffffe#64) (off + len)
          gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc)
        (DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc 0 0)
        (MallocngBlock γ) dataVal slicePtr off len) := by
  obtain ⟨_, _, hwf, hlf, hnf, hsc, _, hdc, hnl⟩ :=
    gib2Pool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
  let ptr := dataVal &&& 0xfffffffffffffffe#64
  let req := off + len
  refine promotable_even_drop_of_free_ok dataVal slicePtr off len hplB hbCtx hplR hrt ?_
  let postF : MachineRegs → MachineRegs → SepProp :=
    fun _ _ => DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc 0 0
  let preP (w : PairedMidWitness) (r : MachineRegs) : Prop :=
    r.x0 = ptr ∧ ptr ≠ 0#64 ∧ PairedMidProp ptr req gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc w
  let preF (w : PairedMidWitness) (r : MachineRegs) : SepProp :=
    ⌜preP w r⌝ ∗ ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
    mmapOpenHeapSepAt .gib2 γ pl w.st1 w.retiredIds w.physRem1 w.slotsRem1
  refine abiCallOk_conseq (abiCallOk_sepExists_pre (preF := preF) (post := postF) fun w => ?_)
    (Nat.le_refl _) (fun r => ?_) (fun _ _ => Entails.rfl)
  · have hopen := free_block_open_ok_at (vg := .gib2) (γ := γ) hplM
      (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps)
      (Entails.trans hm hwf) (Entails.trans hm hlf) (Entails.trans hm hnf)
      (Entails.trans hm hsc) (Entails.trans hm hnl) (Entails.trans hm hdc)
      ptr req w.st1 w.retiredIds w.physRem1 w.slotsRem1
    exact abiCallOk_conseq_with_pre hopen (φ := preP w) (Nat.le_refl _)
      (fun _ => Entails.trans (sepConj_elim_left _ _) (Carbon.pure_elim pure_intro))
      (fun _ ⟨hxr, hnz, _, _, _, hstep1, _, _, _⟩ => by
        dsimp only [preF, freeBlockOpenSpecAt]; unfold mmapOpenHeapSepAt
        exact pure_sepConj_elim_left fun _ => pure_sepConj_intro_left ⟨hxr, hnz, hstep1.1⟩ (by sep_perm))
      (fun _ _ ⟨_, _, hlt, hinv0, hP0, hstep1, hsl0, _, huniq⟩ => by
        dsimp only [freeBlockOpenSpecAt, postF, DeserPoolHeap]
        refine sepExists_elim fun allocId2 => ?_; unfold freeBlockOpenPostSepAt
        refine sepExists_elim fun gPos2 => sepExists_elim fun idx2 => sepExists_elim fun off2 =>
          sepExists_elim fun hgPos2 => sepExists_elim fun hidx2 => sepExists_elim fun st2 =>
          sepExists_elim fun unmapPages => pure_sepConj_elim_left fun ⟨hsl2, hptr2, hpost2⟩ => ?_
        have hsame : ∀ (gPos1 : Nat) (hg1 : gPos1 < w.st1.groups.length)
            (idx1 : Nat) (hi1 : idx1 < (w.st1.groups[gPos1]'hg1).slots.length) (off1 : Nat),
            (w.st1.groups[gPos1]'hg1).slots[idx1]'hi1 = .userAlloc w.allocId1 req off1 →
            gPos2 = gPos1 ∧ idx2 = idx1 := fun gPos1 hg1 idx1 hi1 off1 hsl1 => by
          obtain ⟨hg20, hi20⟩ := huniq gPos2 hgPos2 idx2 hidx2 allocId2 off2 hsl2 hptr2
          obtain ⟨hg01, hi01⟩ := userAlloc_unique_of_aid hstep1.1 w.hgPos0 w.hidx0 hsl0 hg1 hi1 hsl1
          exact ⟨hg20.trans hg01, hi20.trans hi01⟩
        have hP2 := deserPoolPred_paired_slotted_free hlt hinv0 hP0
          (by rwa [Nat.zero_add, Nat.zero_add]) hgPos2 hidx2 hsl2 hpost2 hsame
        have := hstep1.2.1; have := hpost2.meta_next.1; have := hpost2.phys_sum
        have hcap2 : 4096 * st2.metaAreas.length + (st2.groups.map GroupDesc.physBytes).sum +
            0 + (w.physRem1 + unmapPages * 4096) ≤ maxHeapPhysInit .gib2 := by omega
        refine Entails.trans (show _ ⊢ mmapOpenHeapSepAt .gib2 γ pl st2 (allocId2 :: w.retiredIds)
            (0 + (w.physRem1 + unmapPages * 4096)) (0 + (w.slotsRem1 + (if 0 < unmapPages then 2 else 0))) by
          unfold mmapOpenHeapSepAt; simp only [Nat.zero_add]; sep_perm) ?_
        exact mmapOpenHeapSepAt_to_heapPAt hpost2.inv hcap2 hP2)
  · dsimp only [freeBlockStepSpec, VerifiedLibraries.Mallocng.freeBlockBudgetSpec]; unfold DeserPairedMid
    rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
    refine sepExists_elim fun w => Entails.trans ?_ (sepExists_intro _ w)
    dsimp only [preF, preP]
    refine pure_sepConj_elim_left fun ⟨hxr, hnz⟩ => ?_
    refine Entails.trans (by sep_perm : (ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
        (⌜PairedMidProp ptr req gid0 uCap wCap maxExtra paFloor saFloor
            remW remCnt remSlack liveMp remMp liveMc remMc w⌝ ∗
          mmapOpenHeapSepAt .gib2 γ pl w.st1 w.retiredIds w.physRem1 w.slotsRem1)) ⊢
        (⌜PairedMidProp ptr req gid0 uCap wCap maxExtra paFloor saFloor
            remW remCnt remSlack liveMp remMp liveMc remMc w⌝ ∗
          (ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
            mmapOpenHeapSepAt .gib2 γ pl w.st1 w.retiredIds w.physRem1 w.slotsRem1))) ?_
    exact pure_sepConj_elim_left fun hm => pure_sepConj_intro_left ⟨hxr, hnz, hm⟩ Entails.rfl

end LibsignalBinary.Proofs.Protocol.PoolAlloc4d1
