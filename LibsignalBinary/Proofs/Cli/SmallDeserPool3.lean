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
import ProofLib.Arm64.Object.PlacementTransport

/-! # Spatial `DeserPoolHeap`, `mkDeserPoolIface`, & Small-64 Allocators (`Cli.SmallDeserPool3`)

Constructs the single-`MallocngIface` `.gib2` pool `DeserPoolHeap` / `mkDeserPoolIface` (`0` phys
and `0` slot loss on `free`, `2,212` B and `2` VMA slots on `1 ≤ req ≤ 64` `rust_alloc` and
`handshake_do_reserve`), plus `protocolExtWire_reheap` and `decodeVarintSlow_reheap` in
[LibsignalBinary](../../../README.md). -/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.SmallDeserPool3

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac GName AbiSpec AbiCallOk Reaches
  StackBelow ptsTo ptsToU64 ptsToUninit regsOwn
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (Gib2IfacePred MallocngPlacement MallocngDepsIfaceAt MallocngIface
  MallocngBlock MallocngHeapPAt MallocngHeapCorePAt maxHeapPhysInit maxMallocReqAt
  MallocngCodeRodataCtx mkMallocngIfaceGib2 mallocNonOomSpec freeBlockBudgetSpec
  mallocOpenPoolStepSpecAt reallocAtom libc_reallocAtom freeAtom libc_freeAtom nontrivial_freeAtom
  malloc_size_classesAtom debruijn32_5048Atom)
open VerifiedLibraries.Mallocng.Pure (GroupDesc mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym rustAllocPoolSpec
  allocFinishGrowFreshPoolSpec allocDoReserveFreshPoolSpec
  alloc_finish_grow_fresh_pool_atom_ok alloc_do_reserve_fresh_pool_atom_ok)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire decodeVarintSlowCallSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeFinishGrowAtom handshakeDoReserveAtom
  hrm_ctx_finish_grow hrm_ctx_do_reserve)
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

#derive_abi_frames rdlAllocSmall64Spec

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

#derive_abi_frames finishGrowU8Small64Spec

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

#derive_abi_frames handshakeDoReserveSmall64Spec

theorem rawVecGrowCap_zero_le_64 {req : Nat} (h : req ≤ 64) : rawVecGrowCap 0 req ≤ 64 := by
  unfold rawVecGrowCap VerifiedLibraries.RustStd.Pure.MIN_NON_ZERO_CAP_U8
  simp only [Nat.max_def]; split <;> split <;> omega

private abbrev allocFgAtom :=
  VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom
private abbrev allocDrAtom :=
  VerifiedLibraries.RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom

private def hrmTwinIdMap (id : AtomSep.ObjLink.AtomId) : AtomSep.ObjLink.AtomId :=
  if id == allocFgAtom.id then handshakeFinishGrowAtom.id
  else if id == allocDrAtom.id then handshakeDoReserveAtom.id
  else id

private abbrev hrmTwinPl (pl : LinkPlacement) : LinkPlacement :=
  AtomSep.ObjLink.pullPlacement0 pl hrmTwinIdMap id

private theorem hrmTwinPl_addr_fg (pl : LinkPlacement) :
    (hrmTwinPl pl).atomAddr allocFgAtom.id = pl.atomAddr handshakeFinishGrowAtom.id := by
  simp [hrmTwinPl, hrmTwinIdMap]

private theorem hrmTwinPl_addr_dr (pl : LinkPlacement) :
    (hrmTwinPl pl).atomAddr allocDrAtom.id = pl.atomAddr handshakeDoReserveAtom.id := by
  have hne : (allocDrAtom.id == allocFgAtom.id) = false := by decide +kernel
  simp [hrmTwinPl, hrmTwinIdMap, hne]

private theorem hrmTwinPl_ven_fg (pl : LinkPlacement) (off : Nat) :
    (hrmTwinPl pl).veneerAt allocFgAtom.id off = pl.veneerAt handshakeFinishGrowAtom.id off := by
  simp [hrmTwinPl, hrmTwinIdMap]

private theorem hrmTwinPl_ven_dr (pl : LinkPlacement) (off : Nat) :
    (hrmTwinPl pl).veneerAt allocDrAtom.id off = pl.veneerAt handshakeDoReserveAtom.id off := by
  have hne : (allocDrAtom.id == allocFgAtom.id) = false := by decide +kernel
  simp [hrmTwinPl, hrmTwinIdMap, hne]

private theorem hrm_fg_twin_loaded (pl : LinkPlacement) :
    CodeAtomLoaded handshakeFinishGrowAtom pl ⊢ CodeAtomLoaded allocFgAtom (hrmTwinPl pl) := by
  rw [AtomSep.ObjLink.CodeAtomLoaded.retag0_eq (canon := allocFgAtom) (idMap := hrmTwinIdMap) (symMap := id)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact Entails.rfl

private theorem hrm_dr_twin_loaded (pl : LinkPlacement) :
    CodeAtomLoaded handshakeDoReserveAtom pl ⊢ CodeAtomLoaded allocDrAtom (hrmTwinPl pl) := by
  rw [AtomSep.ObjLink.CodeAtomLoaded.retag0_eq (canon := allocDrAtom) (idMap := hrmTwinIdMap) (symMap := id)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact Entails.rfl

private theorem abiConseq {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {spec spec' : AbiSpec} (hok : AbiCallOk onExit entry ctx spec)
    (hpre : ∀ rb, spec'.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ spec'.post rb rb')
    (hneed : spec.stackNeed ≤ spec'.stackNeed := by exact Nat.le_refl _) :
    AbiCallOk onExit entry ctx spec' :=
  AbiCallOk.conseq hneed hpre hpost hok

private theorem rdlAllocSmall64_to_pool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail allocStackNeed : Nat}
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSmall64Spec heap block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit ((hrmTwinPl pl).symAddr rustAllocSym) ctx
      (rustAllocPoolSpec (heap physAvail slotsAvail)
        (fun _ => heap (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS))
        block (fun req align => req ≤ 64 ∧ align = 1 ∧
          DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail)
        allocStackNeed) :=
  abiConseq halloc
    (fun rb => by
      dsimp only [rustAllocPoolSpec, rdlAllocSmall64Spec]
      refine pure_sepConj_elim_left fun ⟨h1, _, _, _, h64, hal1, hp, hs⟩ => ?_
      have hx1 : rb.x1 = 1#64 := by apply BitVec.eq_of_toNat_eq; exact hal1
      exact pure_sepConj_intro_left ⟨h1, h64, hx1, hp, hs⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)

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
  rw [← hrmTwinPl_addr_fg pl]
  have hbase := alloc_finish_grow_fresh_pool_atom_ok
    (heap physAvail slotsAvail)
    (fun _ => heap (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS))
    block (fun req align => req ≤ 64 ∧ align = 1 ∧
      DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail)
    outPtr allocStackNeed
    (Entails.trans (hrm_ctx_finish_grow hctx) (hrm_fg_twin_loaded pl))
    (by rw [hrmTwinPl_ven_fg]; exact hpl.no_veneers handshakeFinishGrowAtom.id 0x54)
    (by rw [hrmTwinPl_ven_fg]; exact hpl.no_veneers handshakeFinishGrowAtom.id 0x60)
    (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
    (rdlAllocSmall64_to_pool halloc)
  exact abiConseq hbase
    (fun _ => by
      dsimp only [allocFinishGrowFreshPoolSpec, finishGrowU8Small64Spec]
      exact pure_sepConj_elim_left fun ⟨hx0, _, _, hbnd, hx1, h1, h64, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨hx0, hbnd, hx1, h1, by omega, h64, rfl, hp, hs⟩ Entails.rfl)
    (fun rb rb' => by
      dsimp only [allocFinishGrowFreshPoolSpec, finishGrowU8Small64Spec]
      exact sepExists_intro (fun newPtr : BitVec 64 =>
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + rb.x3.toNat ≤ USER_VA_LIMIT ∧ newPtr.toNat + rb.x3.toNat ≤ 2 ^ 64⌝ ∗
        ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
        ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 rb.x3.toNat) ∗
        ptsToUninit newPtr rb.x3.toNat ∗ block newPtr rb.x3.toNat ∗
        heap (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS)) rb'.x0)
    (by dsimp only [allocFinishGrowFreshPoolSpec, finishGrowU8Small64Spec]; omega)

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
  rw [← hrmTwinPl_addr_dr pl]
  have hbase := alloc_do_reserve_fresh_pool_atom_ok
    (heap physAvail slotsAvail)
    (fun _ => heap (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS))
    block (fun req align => req ≤ 64 ∧ align = 1 ∧
      DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail)
    selfPtr oldPtr allocStackNeed
    (Entails.trans (hrm_ctx_do_reserve hctx) (hrm_dr_twin_loaded pl))
    (Entails.trans (hrm_ctx_finish_grow hctx) (hrm_fg_twin_loaded pl))
    (by rw [hrmTwinPl_ven_dr]; exact hpl.no_veneers handshakeDoReserveAtom.id 0x40)
    (by rw [hrmTwinPl_ven_fg]; exact hpl.no_veneers handshakeFinishGrowAtom.id 0x54)
    (by rw [hrmTwinPl_ven_fg]; exact hpl.no_veneers handshakeFinishGrowAtom.id 0x60)
    (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
    (rdlAllocSmall64_to_pool halloc)
  exact abiConseq hbase
    (fun _ => by
      dsimp only [allocDoReserveFreshPoolSpec, handshakeDoReserveSmall64Spec]
      exact pure_sepConj_elim_left fun ⟨hx0, hbnd, h64, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨hx0, hbnd, by omega, h64, rfl, hp, hs⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (by dsimp only [allocDoReserveFreshPoolSpec, handshakeDoReserveSmall64Spec]; omega)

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
