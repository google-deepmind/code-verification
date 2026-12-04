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
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.PoolPotentialCore
import LibsignalBinary.Proofs.Common.PoolPotentialCoreWire

/-! # Spatial `DeserPoolHeap`, `mkDeserPoolIface`, & Small-64 Allocators (`Cli.SmallDeserPool3`)

Constructs the single-`MallocngIface` `.gib2` pool `DeserPoolHeap` / `mkDeserPoolIface` (`0` phys
and `0` slot loss on `free`, `2,212` B and `2` VMA slots on `1 ≤ req ≤ 64` `rust_alloc` and
`handshake_do_reserve`), plus `protocolExtWire_reheap` and `decodeVarintSlow_reheap` in
[LibsignalBinary](../../../README.md). -/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.SmallDeserPool3

open Arm64 (BitfieldOp USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails Dfrac GName AbiSpec AbiCallOk Reaches
  StackBelow ptsTo ptsToU64 ptsToUninit regsOwn
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_right)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (Gib2IfacePred MallocngPlacement MallocngDepsIfaceAt MallocngIface
  MallocngBlock MallocngHeapPAt MallocngHeapCorePAt maxHeapPhysInit maxMallocReqAt
  MallocngCodeRodataCtx mkMallocngIfaceGib2 mallocNonOomSpec freeBlockBudgetSpec
  mallocOpenPoolStepSpecAt reallocAtom libc_reallocAtom freeAtom libc_freeAtom nontrivial_freeAtom
  malloc_size_classesAtom debruijn32_5048Atom)
open VerifiedLibraries.Mallocng.Pure (GroupDesc mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap rawVecGrowCap_ge_req rawVecGrowCap_ge_eight)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire decodeVarintSlowCallSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeFinishGrowAtom handshakeDoReserveAtom
  hrm_ctx_finish_grow hrm_ctx_do_reserve getLsbD_63_false_of_toNat_lt
  reaches_contradict_false reaches_pure_4th ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (mallocngHeapP_rebudget gib2PoolCtx
  gib2Pool_ctx_atoms gib2Pool_libc_malloc_ok gib2Pool_malloc_ok gib2Pool_libc_free_blk_ok
  mkGib2PoolIface rust_alloc_of_malloc_open_ok)
open LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet (RatchetPoolPred
  ratchetPoolPred_init_gen ratchetPoolPred_laws malloc_ratchet_seed32_sym_ok)

/-! ## 1. `DeserPoolHeap` Entry, Exit, & Single-`MallocngIface` Construction -/

@[expose] def DESER_POOL_WARMUP_PHYS : Nat := 256000
@[expose] def DESER_POOL_WARMUP_SLOTS : Nat := 124
@[expose] def DESER_SMALL_ALLOC_PHYS : Nat := 2212
@[expose] def DESER_SMALL_ALLOC_SLOTS : Nat := 2

@[expose] def DeserPoolHeap (γ : GName) (pl : LinkPlacement) (gid0 : Nat) :
    Nat → Nat → SepProp := MallocngHeapPAt .gib2 (RatchetPoolPred gid0 0 0 0) γ pl

@[expose] def DeserPoolHeapCore (γ : GName) (pl : LinkPlacement) (gid0 : Nat) :
    Nat → Nat → SepProp := MallocngHeapCorePAt .gib2 (RatchetPoolPred gid0 0 0 0) γ pl

theorem enter_deserPoolHeap (γ : GName) (pl : LinkPlacement)
    {physAvail slotsAvail pa sa : Nat}
    (hp : DESER_POOL_WARMUP_PHYS + pa ≤ physAvail)
    (hs : DESER_POOL_WARMUP_SLOTS + sa ≤ slotsAvail) :
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail ⊢
      ∃ₛ gid0 : Nat, DeserPoolHeap γ pl gid0 pa sa := by
  unfold DeserPoolHeap MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds =>
      pure_sepConj_elim_left fun ⟨hinv, hcap, hgib⟩ => ?_
  unfold DESER_POOL_WARMUP_PHYS at hp; unfold DESER_POOL_WARMUP_SLOTS at hs
  let pe2 := pe + (physAvail - pa); let se2 := se + (slotsAvail - sa)
  have hgib_pa : Gib2IfacePred st pa pe2 sa se2 := by unfold Gib2IfacePred at hgib ⊢; omega
  have hP0 : RatchetPoolPred st.nextGroupId 0 0 0 st pa pe2 sa se2 :=
    ratchetPoolPred_init_gen (remSeeds := 0) hinv (by omega) (by omega) hgib_pa
  refine Entails.trans ?_ (sepExists_intro _ st.nextGroupId)
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe2)
  refine Entails.trans ?_ (sepExists_intro _ se2)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  have hcap' : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum + pa + pe2 ≤ maxHeapPhysInit .gib2 := by omega
  refine pure_sepConj_intro_left ⟨hinv, hcap', hP0⟩ ?_
  rw [show pa + pe2 = physAvail + pe by omega, show sa + se2 = slotsAvail + se by omega]; exact Entails.rfl

theorem exit_deserPoolHeap (γ : GName) (pl : LinkPlacement) (gid0 pa sa : Nat) :
    DeserPoolHeap γ pl gid0 pa sa ⊢ MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa :=
  mallocngHeapP_rebudget fun _ pe1 se1 _ ⟨_, _, hgib, _⟩ => ⟨pe1, se1, rfl, rfl, hgib⟩

abbrev deserPoolCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) : SepProp :=
  MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps).Ctx auxvPtr pairs randPtr rand16 secureByte

theorem deserPool_libc_malloc_P {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl")
      (deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
      (mallocNonOomSpec (DeserPoolHeap γ pl gid0) (MallocngBlock γ) pa sa 4880) :=
  gib2Pool_libc_malloc_ok hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    (ratchetPoolPred_laws gid0 0 0 0) pa sa

theorem deserPool_malloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "malloc")
      (deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
      (mallocNonOomSpec (DeserPoolHeap γ pl gid0) (MallocngBlock γ) pa sa 4880) :=
  gib2Pool_malloc_ok hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    (ratchetPoolPred_laws gid0 0 0 0) pa sa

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
    (ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) :=
  gib2Pool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte

theorem deserPool_libc_free_blk_P {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 : Nat) (p : BitVec 64) (r pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free")
      (deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
      (freeBlockBudgetSpec (DeserPoolHeap γ pl gid0) (MallocngBlock γ) p r pa sa 1680) :=
  gib2Pool_libc_free_blk_ok hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    (ratchetPoolPred_laws gid0 0 0 0) p r pa sa

@[expose] def mkDeserPoolIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 : Nat) : MallocngIface onExit pl :=
  mkGib2PoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    (RatchetPoolPred gid0 0 0 0) (ratchetPoolPred_laws gid0 0 0 0)

@[simp] theorem mkDeserPoolIface_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (gid0 : Nat) :
    (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0).Block = MallocngBlock γ := rfl
@[simp] theorem mkDeserPoolIface_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (gid0 : Nat) :
    (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0).Heap = DeserPoolHeap γ pl gid0 := rfl
@[simp] theorem mkDeserPoolIface_mallocStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (gid0 : Nat) :
    (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0).mallocStackNeed = 4880 := rfl
@[simp] theorem mkDeserPoolIface_reallocStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (gid0 : Nat) :
    (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0).reallocStackNeed = 4960 := rfl
@[simp] theorem mkDeserPoolIface_freeStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (gid0 : Nat) :
    (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0).freeStackNeed = 1680 := rfl
theorem mkDeserPoolIface_ctx_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (gid0 : Nat) :
    (mkDeserPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0).Ctx =
      (mkMallocngIfaceGib2 hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx := rfl

/-! ## 2. Amortized `1 ≤ req ≤ 64` `rust_alloc` & `handshake_do_reserve` (`2,212` B / `2` Slots) -/

@[expose] def rdlAllocSmall64Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := allocStackNeed
  pre := fun rb =>
    ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ 64 ∧ rb.x1 = 1#64 ∧
      DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let ptr := rb'.x0
    let req := rb.x0.toNat
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗
    heap (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS)

@[simp] theorem rdlAllocSmall64Spec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa sn : Nat) :
    (rdlAllocSmall64Spec heap block pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem rdlAllocSmall64Spec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa sn : Nat) :
    (rdlAllocSmall64Spec heap block pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem deserPoolHeap_lend_seed (γ : GName) (pl : LinkPlacement)
    {gid0 pa sa : Nat} (hp : DESER_SMALL_ALLOC_PHYS ≤ pa) (hs : DESER_SMALL_ALLOC_SLOTS ≤ sa) :
    DeserPoolHeap γ pl gid0 pa sa ⊢
      MallocngHeapPAt .gib2 (RatchetPoolPred gid0 0 0 1) γ pl
        (pa - DESER_SMALL_ALLOC_PHYS) (sa - DESER_SMALL_ALLOC_SLOTS) := by
  unfold DESER_SMALL_ALLOC_PHYS at hp ⊢; unfold DESER_SMALL_ALLOC_SLOTS at hs ⊢
  refine mallocngHeapP_rebudget fun st pe1 se1 _ ⟨hgid, hwf, hgib, c15, c19, c23, hc, hp0, hs0⟩ => ?_
  have hgib' : Gib2IfacePred st (pa - 2212) (pe1 + 2212) (sa - 2) (se1 + 2) := by
    unfold Gib2IfacePred at hgib ⊢
    rw [Nat.add_assoc, show (pa - 2212) + (pe1 + 2212) = pa + pe1 by omega, ← Nat.add_assoc]
    exact hgib
  exact ⟨pe1 + 2212, se1 + 2, by omega, by omega, hgid, hwf, hgib',
    c15, c19, c23, hc, by clear * - hp0; omega, by clear * - hs0; omega⟩

theorem rust_alloc_small64_deserPool_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSmall64Spec (DeserPoolHeap γ pl gid0) (MallocngBlock γ) pa sa 4880) := by
  by_cases hbud : DESER_SMALL_ALLOC_PHYS ≤ pa ∧ DESER_SMALL_ALLOC_SLOTS ≤ sa
  · let pa' := pa - DESER_SMALL_ALLOC_PHYS; let sa' := sa - DESER_SMALL_ALLOC_SLOTS
    have hm1 := malloc_ratchet_seed32_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hm
      gid0 0 0 0 pa' sa'
    have hcore := rust_alloc_of_malloc_open_ok hplR hrt (fun r => 1 ≤ r ∧ r ≤ 64)
      (fun r ⟨h1, h64⟩ => ⟨h1, Nat.le_trans h64 (by decide : (64 : Nat) ≤ maxMallocReqAt .gib2)⟩)
      (DeserPoolHeap γ pl gid0 pa sa) (fun _ => DeserPoolHeap γ pl gid0 pa' sa') (MallocngBlock γ) 4880
      fun _ _ => AbiCallOk.conseq
        (spec := mallocOpenPoolStepSpecAt .gib2 (fun req => 1 ≤ req ∧ req ≤ 64)
          (MallocngHeapPAt .gib2 (RatchetPoolPred gid0 0 0 1) γ pl pa' sa')
          (DeserPoolHeap γ pl gid0 pa' sa') (MallocngBlock γ) 4880)
        (Nat.le_refl 4880)
        (fun _ => by
          dsimp only [mallocOpenPoolStepSpecAt]
          exact pure_sepConj_elim_left fun ⟨h1, h2, _, hcond⟩ =>
            pure_sepConj_intro_left ⟨h1, h2, hcond⟩ (deserPoolHeap_lend_seed γ pl hbud.1 hbud.2))
        (fun _ _ => Entails.rfl) hm1
    refine AbiCallOk.conseq ?_ (fun rb => ?_) (fun _ _ => ?_) hcore
    · exact Nat.le_refl 4880
    · dsimp only [rdlAllocSmall64Spec]
      exact pure_sepConj_elim_left fun ⟨h1, h64, hx1, _, _⟩ =>
        pure_sepConj_intro_left ⟨by rw [hx1]; decide, by rw [hx1]; exact h1, h1, h64⟩ Entails.rfl
    · dsimp only [rdlAllocSmall64Spec]; exact Entails.rfl
  · apply AbiCallOk.of_exact_stack; intro rb _
    dsimp only [rdlAllocSmall64Spec]
    exact Reaches.mono_pre
      (P' := ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ 64 ∧ rb.x1 = 1#64 ∧
        DESER_SMALL_ALLOC_PHYS ≤ pa ∧ DESER_SMALL_ALLOC_SLOTS ≤ sa⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4880 ∗ DeserPoolHeap γ pl gid0 pa sa))
      (by sep_perm) (Reaches.pure_left fun ⟨_, _, _, hp, hs⟩ => absurd ⟨hp, hs⟩ hbud)

/-! ## 3. Generic Small-64 `finish_grow` & `do_reserve_and_handle` Contracts -/

attribute [local simp] rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSmall64Spec_frameX16 rdlAllocSmall64Spec_frameX30

@[expose] def finishGrowU8Small64Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = 0#64 ∧ 1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 64 ∧
      DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rb.x3.toNat
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
      heap (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS)

@[simp] theorem finishGrowU8Small64Spec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (pa sa sn : Nat) :
    (finishGrowU8Small64Spec heap block outPtr pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem finishGrowU8Small64Spec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (pa sa sn : Nat) :
    (finishGrowU8Small64Spec heap block outPtr pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def handshakeDoReserveSmall64Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ newCap ≤ 64 ∧
      DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
      heap (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS)

@[simp] theorem handshakeDoReserveSmall64Spec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (pa sa sn : Nat) :
    (handshakeDoReserveSmall64Spec heap block selfPtr oldPtr pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[simp] theorem handshakeDoReserveSmall64Spec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (pa sa sn : Nat) :
    (handshakeDoReserveSmall64Spec heap block selfPtr oldPtr pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rawVecGrowCap_zero_le_64 {req : Nat} (h : req ≤ 64) : rawVecGrowCap 0 req ≤ 64 := by
  unfold rawVecGrowCap VerifiedLibraries.RustStd.Pure.MIN_NON_ZERO_CAP_U8
  simp only [Nat.max_def]; split <;> split <;> omega

private theorem sp64_sret_props {sp : BitVec 64} (hsp_al : sp.toNat % 16 = 0)
    (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64) ≠ 0#64 ∧ ((sp - 64#64) + 8#64).toNat % 8 = 0 ∧
      ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ sp.toNat; exact h64)]; rfl
  have hadd : ((sp - 64#64) + 8#64).toNat = (sp.toNat - 64) + 8 := by
    rw [BitVec.toNat_add, hsub]; change (sp.toNat - 64 + 8) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun heq => ?_, by omega, by omega⟩
  have hz : ((sp - 64#64) + 8#64).toNat = 0 := by rw [heq]; rfl
  omega

private theorem bv_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : BitVec.ofNat 64 y < BitVec.ofNat 64 x ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hx]
  by_cases hlt : y < x
  · simp [hlt_iff.mpr hlt, Nat.max_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 y < BitVec.ofNat 64 x) from fun h => hlt (hlt_iff.mp h),
      Nat.max_eq_right (Nat.le_of_not_lt hlt)]

private theorem grow_cap_reg_small64 {x1 x2 : BitVec 64}
    (h64 : rawVecGrowCap 0 (x1.toNat + x2.toNat) ≤ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then (0#64 : BitVec 64)
       else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (8#64 < m1) = true then m1 else BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) =
      BitVec.ofNat 64 (rawVecGrowCap 0 (x1.toNat + x2.toNat)) := by
  have hreq_le := rawVecGrowCap_ge_req 0 (x1.toNat + x2.toNat)
  have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := by omega
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat, Nat.mod_eq_of_lt hsum_lt]
  dsimp only
  have hubfm : (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then (0#64 : BitVec 64)
      else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = 0#64 := rfl
  simp only [decide_eq_true_eq, hsum_eq, hubfm]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, bv_max_if hsum_lt (by omega)]
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) 0 < 2 ^ 64 := by simp only [Nat.max_def]; split <;> omega
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = BitVec.ofNat 64 8 from rfl,
    bv_max_if hm1_lt (by omega)]
  rfl

theorem handshake_finish_grow_small64_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSmall64Spec heap block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8Small64Spec heap block outPtr physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeFinishGrowAtom pl := hrm_ctx_finish_grow hctx
  have hven_shim := hpl.no_veneers handshakeFinishGrowAtom.id 0x54
  have hven_alloc := hpl.no_veneers handshakeFinishGrowAtom.id 0x60
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [finishGrowU8Small64Spec]
  refine reaches_pure_4th fun ⟨hx0, hout_nz, hout_al, hout_bnd, hx1, hnew1, hnew64, hphys, hslots⟩ => ?_
  subst hx0
  have hlt63 : rb.x3.toNat < 2 ^ 63 := by omega
  have hx3_ofNat : BitVec.ofNat 64 rb.x3.toNat = rb.x3 := by simp
  sym_stack_alloc 32; sym_steps; sym_branch hbr_bit63
  · exfalso; rw [getLsbD_63_false_of_toNat_lt hlt63] at hbr_bit63; exact Bool.false_ne_true hbr_bit63
  · sym_steps; sym_branch hbr_old0
    · sym_branch hbr_new0
      · exfalso; simp only [beq_iff_eq] at hbr_new0; have hz : rb.x3.toNat = 0 := by rw [hbr_new0]; rfl
        omega
      · sym_call hshim; sym_steps
        have hpure_alloc : 1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 64 ∧
            BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 ∧
            DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail :=
          ⟨hnew1, hnew64, rfl, hphys, hslots⟩
        sym_call halloc; sym_branch hbr_nz
        · sym_steps; sym_stack_free; rw [hx3_ofNat]; sym_ret; sym_pack_post [rb_ret.x0]
        · simp only [bne_eq_false_iff_eq] at hbr_nz
          simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
    · exfalso; simp only [beq_eq_false_iff_ne] at hbr_old0; exact hbr_old0 hx1

attribute [local simp] finishGrowU8Small64Spec_frameX16 finishGrowU8Small64Spec_frameX30 in
theorem handshake_do_reserve_small64_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSmall64Spec heap block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (handshakeDoReserveSmall64Spec heap block selfPtr oldPtr physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded handshakeDoReserveAtom pl := hrm_ctx_do_reserve hctx
  have hven_fg := hpl.no_veneers handshakeDoReserveAtom.id 0x40
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [handshakeDoReserveSmall64Spec]
  refine reaches_pure_4th fun ⟨hx0, hself16, hcap64, hphys, hslots⟩ => ?_
  subst hx0
  let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
  have hreq_le := rawVecGrowCap_ge_req 0 (rb.x1.toNat + rb.x2.toNat)
  have hsum_lt : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := by omega
  have hcap_lt64 : newCap < 2 ^ 64 := by dsimp [newCap]; omega
  have hcap_ge8 : 8 ≤ newCap := rawVecGrowCap_ge_eight 0 (rb.x1.toNat + rb.x2.toNat)
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps; sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps; rw [grow_cap_reg_small64 hcap64]
    obtain ⟨hout_nz, hout_al, hout_bnd⟩ := sp64_sret_props hsp hsp_bound
    have hpure_fg : ((rb.sp - 64#64) + 8#64) = ((rb.sp - 64#64) + 8#64) ∧
        ((rb.sp - 64#64) + 8#64) ≠ 0#64 ∧ ((rb.sp - 64#64) + 8#64).toNat % 8 = 0 ∧
        ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ 0#64 = 0#64 ∧
        1 ≤ (BitVec.ofNat 64 newCap).toNat ∧ (BitVec.ofNat 64 newCap).toNat ≤ 64 ∧
        DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail := by
      rw [hcap_toNat]; exact ⟨rfl, hout_nz, hout_al, hout_bnd, rfl, by omega, hcap64, hphys, hslots⟩
    dsimp only [newCap] at hcap_toNat hpure_fg
    have hfg := handshake_finish_grow_small64_ok heap block ((rb.sp - 64#64) + 8#64)
      physAvail slotsAvail allocStackNeed hpl hctx hrt_ctx hrt halloc
    sym_call hfg; rw [hcap_toNat]
    sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
    sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret; sym_pack_post [newPtr]

/-! ## 4. External `Wire` & `Spqr` Lifting to Arbitrary `MallocngIface` -/

theorem protocolExtWire_reheap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m m' : MallocngIface onExit pl}
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm' : ctx ⊢ m'.Ctx) (h64 : 64 ≤ m'.reallocStackNeed) :
    ProtocolExtWire onExit pl ctx m' :=
  LibsignalBinary.Proofs.Common.PoolPotentialCoreWire.protocolExtWire_reheap
    hwire hwireMod hwireCtx hplR hrt hm' h64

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
            m'.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))) :=
  LibsignalBinary.Proofs.Common.PoolPotentialCoreWire.decodeVarintSlow_reheap hwire' hcode hsym hven

end LibsignalBinary.Proofs.Cli.SmallDeserPool3
