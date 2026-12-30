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
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5SmallDeserPool31Decomp
import GeneratedLean.VDec.CliV5SmallDeserPool32Decomp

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
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5SmallDeserPool31Decomp (
  cliSmallDeserPool31_ccTable cliSmallDeserPool31_hints cliSmallDeserPool31_l2
  cliSmallDeserPool31_lowerSoundWith_liveVeneers)
open GeneratedLean.VDec.CliV5SmallDeserPool32Decomp (
  cliSmallDeserPool32_ccTable cliSmallDeserPool32_hints cliSmallDeserPool32_l2
  cliSmallDeserPool32_lowerSoundWith)
open AtomSep (SepProp SepPersistent Entails Dfrac GName AbiSpec AbiCallOk Reaches
  StackBelow ptsTo ptsToU64 ptsToUninit regsOwn
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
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

private theorem entails_ctx_pure {ctx R Q : SepProp} {φ : Prop}
    (h : φ → (ctx ∗ R) ⊢ Q) : (ctx ∗ ⌜φ⌝ ∗ R) ⊢ Q :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem abiCallOk_false {onExit : ProcessOutcome → Prop} (addr : BitVec 64) (ctx : SepProp) :
    AbiCallOk onExit addr ctx { stackNeed := 0, pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝ } := by
  apply AbiCallOk.of_exact_stack; intro rb _
  exact Reaches.mono_pre (by sep_perm) (Reaches.pure_left False.elim)

private theorem ab_plus8_props {a : BitVec 64} (hal : a.toNat % 16 = 0) (h32 : a.toNat + 32 ≤ 2 ^ 64) :
    (a + 8#64) ≠ 0#64 ∧ (a + 8#64).toNat % 8 = 0 ∧ (a + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hadd : (a + 8#64).toNat = a.toNat + 8 := by
    rw [BitVec.toNat_add]; change (a.toNat + 8) % 2 ^ 64 = a.toNat + 8
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun heq => ?_, by omega, by omega⟩
  have hz : (a + 8#64).toNat = 0 := by rw [heq]; rfl
  omega

private theorem frameChunksAbLayout_align16_64 {chunks : List FrameChunk}
    {ab : AllocaId → BitVec 64} (h : FrameChunksAbLayout 64 chunks ab)
    (hoff : frameChunkAllocaOff 64 chunks 0 = -64) : (ab 0).toNat % 16 = 0 := by
  rcases h with ⟨sp0, hsp_al, hrel⟩
  have heq : ab 0 = sp0 + (-64#64 : BitVec 64) := by
    have := congrFun hrel 0
    dsimp only [frameChunksAb] at this
    dsimp only [frameChunkAllocaOff] at hoff
    rw [hoff] at this
    exact this
  rw [heq]; bv_omega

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
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded handshakeFinishGrowAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ AtomSep.emp)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers handshakeFinishGrowAtom.id))
  have hshim := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  let preFalse : List (BitVec 64) → SepProp := fun _ => ⌜False⌝
  let postFalse : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => ⌜False⌝
  let preShim : List (BitVec 64) → SepProp := fun _ => AtomSep.emp
  let postShim : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => AtomSep.emp
  let preAlloc : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1] =>
      ⌜1 ≤ x0.toNat ∧ x0.toNat ≤ 64 ∧ x1 = 1#64 ∧
        DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postAlloc : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs rs =>
    match xs, rs with
    | [x0, _], [r0] =>
      ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧
        r0.toNat + x0.toNat ≤ USER_VA_LIMIT ∧ r0.toNat + x0.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit r0 x0.toNat ∗ block r0 x0.toNat ∗
      heap (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS)
    | _, _ => ⌜False⌝
  let callees : List (Arm64ExtCallee onExit ctx cliSmallDeserPool32_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 4 1 (pl.symAddr VerifiedLibraries.RustStd.rustReallocSym)
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false _ ctx),
      Arm64ExtCallee.ofAbiCallOk 1 2 0 0 (pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym)
        preShim postShim (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim,
      Arm64ExtCallee.ofAbiCallOk 2 3 2 1 (pl.symAddr rustAllocSym)
        preAlloc postAlloc
        (fun rb => by dsimp only [preAlloc, aapcs64GprVals, rdlAllocSmall64Spec]; exact Entails.rfl)
        (fun rb rb' => by dsimp only [postAlloc, aapcs64GprVals, rdlAllocSmall64Spec]; exact Entails.rfl)
        halloc ]
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, _, x3] =>
      ⌜x0 = outPtr ∧ outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧
        x1 = 0#64 ∧ 1 ≤ x3.toNat ∧ x3.toNat ≤ 64 ∧
        DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail⌝ ∗
      ptsToUninit outPtr 24 ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs _ =>
    match xs with
    | [_, _, _, x3] =>
      let newCap := x3.toNat
      ∃ₛ newPtr : BitVec 64,
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
        ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
        ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
        heap (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS)
    | _ => ⌜False⌝
  refine abiCallOk_of_midFn_ext 10 0 4 1 cliSmallDeserPool32_l2 callees (32 + allocStackNeed)
    preFn postFn
    (fun rb => by dsimp only [finishGrowU8Small64Spec, preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [finishGrowU8Small64Spec, postFn, aapcs64GprVals]; exact Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      cliSmallDeserPool32_lowerSoundWith onExit pl ctx envCtx allocStackNeed
        (fun d => Arm64ExtCallee.stackOf 10 (32 + allocStackNeed) callees d.sym)
        hcode hven
        (by
          intro d hd
          simp only [cliSmallDeserPool32_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
              VerifiedLibraries.RustStd.rustNoAllocShimSpec, rdlAllocSmall64Spec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [cliSmallDeserPool32_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.isUndefWeakTarget,
              VerifiedLibraries.RustStd.rustReallocSym,
              VerifiedLibraries.RustStd.rustNoAllocShimSym, rustAllocSym])))
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2, x3], _ =>
        dsimp only [preFn]
        refine entails_ctx_pure fun ⟨hx0, hout_nz, hout_al, hout_bnd, hx1, hnew1, hnew64, hphys, hslots⟩ => ?_
        subst hx0 hx1
        have hlt63 : x3.toNat < 2 ^ 63 := by omega
        have hx3_ofNat : BitVec.ofNat 64 x3.toNat = x3 := by simp
        prog_inline; intro ab _; prog_steps_block
        have htbz : (x3 &&& 0x8000000000000000#64 != 0#64) = false := by
          rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
          by_cases hi : i = 63
          · rw [hi, getLsbD_63_false_of_toNat_lt hlt63]; rfl
          · have hzero : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
              rw [BitVec.getLsbD_ofNat]; simp only [hi_lt, decide_true, Bool.true_and]
              change Nat.testBit (2 ^ 63) i = false
              rw [Nat.testBit_two_pow]; simp [Ne.symm hi]
            rw [hzero, Bool.and_false]
        have hx3_ne0 : (x3 == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; have : x3.toNat = 0 := by rw [heq]; rfl
          omega
        rw [htbz]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        prog_steps_block
        rw [hx3_ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        prog_ext_call! => _
        prog_steps_block
        prog_ext_call! => newPtr
        rw [AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_bnd⟩ => ?_
        prog_steps_block
        rw [show (newPtr != 0#64) = true from bne_iff_ne.mpr hnew_nz]
        simp only [↓reduceIte]
        have hsplit24 : ptsToUninit x0 24 =
            (ptsToUninit x0 8 ∗ ptsToUninit (x0 + 8#64) 8 ∗ ptsToUninit (x0 + 16#64) 8) := by
          have h1 : ptsToUninit x0 24 = (ptsToUninit x0 8 ∗ ptsToUninit (x0 + 8#64) 16) :=
            AtomSep.ptsToUninit_add (addr := x0) (m := 8) (n := 16) (by omega)
          have h2 : ptsToUninit (x0 + 8#64) 16 =
              (ptsToUninit (x0 + 8#64) 8 ∗ ptsToUninit ((x0 + 8#64) + 8#64) 8) :=
            AtomSep.ptsToUninit_add (addr := x0 + 8#64) (m := 8) (n := 8) (by bv_omega)
          rw [h1, h2, show (x0 + 8#64) + 8#64 = x0 + 16#64 by bv_omega]
        sep_rw [Entails.of_eq hsplit24]
        prog_steps
        dsimp only [matchGprList, postFn]
        rw [hx3_ofNat]
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        refine Entails.trans (pure_sepConj_intro_left
          (φ := newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + x3.toNat ≤ USER_VA_LIMIT ∧ newPtr.toNat + x3.toNat ≤ 2 ^ 64)
          ⟨hnew_nz, hnew_al, hnew_va, hnew_bnd⟩ Entails.rfl) ?_
        sep_cancel)
    (hStack := by dsimp only [finishGrowU8Small64Spec]; omega)
    (hNodup := by simp [callees, Arm64ExtCallee.ofAbiCallOk])
    (hSelfNotIn := by simp [callees, Arm64ExtCallee.ofAbiCallOk])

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
  have hven : ctx ⊢ AtomLiveVeneersLoaded handshakeDoReserveAtom cliSmallDeserPool31_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ AtomSep.emp)
      (atomLiveVeneersLoaded_of_noVeneers (hpl.no_veneers handshakeDoReserveAtom.id))
  let fgAllSpec : AbiSpec :=
    { stackNeed := 48 + allocStackNeed
      pre := fun rb =>
        ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧
          rb.x1 = 0#64 ∧ 1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 64 ∧
          DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail⌝ ∗
        ptsToUninit rb.x0 24 ∗ heap physAvail slotsAvail
      post := fun rb _ =>
        let newCap := rb.x3.toNat
        ∃ₛ newPtr : BitVec 64,
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 rb.x0 .full 0#64 ∗ ptsToU64 (rb.x0 + 8#64) .full newPtr ∗
          ptsToU64 (rb.x0 + 16#64) .full (BitVec.ofNat 64 newCap) ∗
          ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
          heap (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS) }
  have hfg_all : AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx fgAllSpec := by
    apply AbiCallOk.of_exact_stack; intro rb hsp
    have h1 := handshake_finish_grow_small64_ok heap block rb.x0 physAvail slotsAvail allocStackNeed
      hpl hctx hrt_ctx hrt halloc rb (48 + allocStackNeed) hsp (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => Entails.rfl) h1)
    dsimp only [fgAllSpec, finishGrowU8Small64Spec]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_elim_left fun hp => pure_sepConj_intro_left ⟨rfl, hp⟩ Entails.rfl
  let preFalse : List (BitVec 64) → SepProp := fun _ => ⌜False⌝
  let postFalse : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => ⌜False⌝
  let preFg : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, _, x3] =>
      ⌜x0 ≠ 0#64 ∧ x0.toNat % 8 = 0 ∧ x0.toNat + 24 ≤ 2 ^ 64 ∧
        x1 = 0#64 ∧ 1 ≤ x3.toNat ∧ x3.toNat ≤ 64 ∧
        DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail⌝ ∗
      ptsToUninit x0 24 ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFg : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs _ =>
    match xs with
    | [x0, _, _, x3] =>
      let newCap := x3.toNat
      ∃ₛ newPtr : BitVec 64,
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 x0 .full 0#64 ∗ ptsToU64 (x0 + 8#64) .full newPtr ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 newCap) ∗
        ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
        heap (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS)
    | _ => ⌜False⌝
  let callees : List (Arm64ExtCallee onExit ctx cliSmallDeserPool31_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 4 1 (pl.atomAddr handshakeFinishGrowAtom.id)
        preFg postFg
        (fun rb => by dsimp only [preFg, aapcs64GprVals, fgAllSpec]; exact Entails.rfl)
        (fun rb rb' => by dsimp only [postFg, aapcs64GprVals, fgAllSpec]; exact Entails.rfl)
        hfg_all,
      Arm64ExtCallee.ofAbiCallOk 1 2 2 1 (pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error")
        preFalse postFalse (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (abiCallOk_false _ ctx) ]
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1, x2] =>
      let newCap := rawVecGrowCap 0 (x1.toNat + x2.toNat)
      ⌜x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ newCap ≤ 64 ∧
        DESER_SMALL_ALLOC_PHYS ≤ physAvail ∧ DESER_SMALL_ALLOC_SLOTS ≤ slotsAvail⌝ ∗
      ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs _ =>
    match xs with
    | [_, x1, x2] =>
      let newCap := rawVecGrowCap 0 (x1.toNat + x2.toNat)
      ∃ₛ newPtr : BitVec 64,
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
        ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
        heap (physAvail - DESER_SMALL_ALLOC_PHYS) (slotsAvail - DESER_SMALL_ALLOC_SLOTS)
    | _ => ⌜False⌝
  refine abiCallOk_of_midFn_ext 10 0 3 1 cliSmallDeserPool31_l2 callees (64 + (48 + allocStackNeed))
    preFn postFn
    (fun rb => by dsimp only [handshakeDoReserveSmall64Spec, preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [handshakeDoReserveSmall64Spec, postFn, aapcs64GprVals]; exact Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      cliSmallDeserPool31_lowerSoundWith_liveVeneers onExit pl ctx envCtx (48 + allocStackNeed)
        (fun d => Arm64ExtCallee.stackOf 10 (64 + (48 + allocStackNeed)) callees d.sym)
        hcode hven
        (by
          intro d hd
          simp only [cliSmallDeserPool31_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk, fgAllSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [cliSmallDeserPool31_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.isUndefWeakTarget, handshakeFinishGrowAtom,
              LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsluRIhIFoUaA_23libsignal_cli_handshakeAtom])))
    (fun xs hLen => by
      match xs, hLen with
      | [x0, x1, x2], _ =>
        dsimp only [preFn]
        refine entails_ctx_pure fun ⟨hx0, hself16, hcap64, hphys, hslots⟩ => ?_
        subst hx0
        let newCap := rawVecGrowCap 0 (x1.toNat + x2.toNat)
        have hreq_le := rawVecGrowCap_ge_req 0 (x1.toNat + x2.toNat)
        have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := by omega
        have hcap_lt64 : newCap < 2 ^ 64 := by dsimp [newCap]; omega
        have hcap_ge8 : 8 ≤ newCap := rawVecGrowCap_ge_eight 0 (x1.toNat + x2.toNat)
        have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
        prog_inline; intro ab hLay
        have hab_al : (ab 0).toNat % 16 = 0 :=
          frameChunksAbLayout_align16_64 hLay (by decide +kernel)
        prog_alloca_split (ab 0) into [8, 24]
        prog_steps_block
        refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun (hab32 : (ab 0).toNat + 32 ≤ 2 ^ 64) => ?_)
        obtain ⟨hout_nz, hout_al, hout_bnd⟩ := ab_plus8_props hab_al hab32
        have hovf : evalOvfPred OvfPred.addU W.w64 x2 x1 = false := by
          dsimp only [evalOvfPred]
          rw [decide_eq_false_iff_not]; dsimp only [W.bits]; omega
        rw [hovf]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hcap_v5 : (if (8#64).ult (if (0#64 <<< 1).ult (x2 + x1) = true then x2 + x1 else 0#64 <<< 1) = true then
            if (0#64 <<< 1).ult (x2 + x1) = true then x2 + x1 else 0#64 <<< 1
          else 8#64) = BitVec.ofNat 64 newCap := by
          have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat, Nat.mod_eq_of_lt hsum_lt]
          rw [show (0#64 : BitVec 64) <<< 1 = 0#64 from rfl, hsum_eq]
          apply BitVec.eq_of_toNat_eq
          rw [hcap_toNat]
          dsimp only [newCap, rawVecGrowCap, VerifiedLibraries.RustStd.Pure.MIN_NON_ZERO_CAP_U8]
          have h0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 (x1.toNat + x2.toNat)) =
              decide (0 < x1.toNat + x2.toNat) := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt]
          rw [h0]
          by_cases hz : 0 < x1.toNat + x2.toNat
          · simp only [hz, decide_true, ↓reduceIte]
            have h8 : (8#64 : BitVec 64).ult (BitVec.ofNat 64 (x1.toNat + x2.toNat)) =
                decide (8 < x1.toNat + x2.toNat) := by
              simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt]
            rw [h8]
            by_cases hgt : 8 < x1.toNat + x2.toNat
            · simp only [hgt, decide_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt, Nat.max_def]
              split <;> split <;> omega
            · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.max_def]
              change 8 = _; split <;> split <;> omega
          · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.max_def]
            change (if (8#64 : BitVec 64).ult 0#64 = true then 0#64 else 8#64).toNat = _
            rw [show ((8#64 : BitVec 64).ult 0#64) = false from rfl]
            simp only [Bool.false_eq_true, ↓reduceIte]; change 8 = _; split <;> split <;> omega
        rw [hcap_v5]
        prog_ext_call! => rFg
        · rw [hcap_toNat]; exact ⟨hout_nz, hout_al, hout_bnd, rfl, by omega, hcap64, hphys, hslots⟩
        rw [hcap_toNat, AtomSep.sepExists_sepConj_left]
        refine sepExists_elim fun newPtr => ?_
        rw [AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_bnd⟩ => ?_
        sep_rw [Entails.of_eq (show ptsToU64 (ab 0 + 8#64 + 8#64) .full newPtr =
            ptsToU64 (ab 0 + 16#64) .full newPtr by rw [show ab 0 + 8#64 + 8#64 = ab 0 + 16#64 by bv_omega])]
        sep_rw [Entails.of_eq (show ptsToU64 (ab 0 + 8#64 + 16#64) .full (BitVec.ofNat 64 newCap) =
            ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 newCap) by rw [show ab 0 + 8#64 + 16#64 = ab 0 + 24#64 by bv_omega])]
        prog_steps
        prog_reclaim
        dsimp only [matchGprList, postFn, newCap]
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        refine Entails.trans (pure_sepConj_intro_left
          (φ := newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + rawVecGrowCap 0 (x1.toNat + x2.toNat) ≤ USER_VA_LIMIT ∧
            newPtr.toNat + rawVecGrowCap 0 (x1.toNat + x2.toNat) ≤ 2 ^ 64)
          ⟨hnew_nz, hnew_al, hnew_va, hnew_bnd⟩ Entails.rfl) ?_
        sep_cancel)
    (hStack := by dsimp only [handshakeDoReserveSmall64Spec]; omega)
    (hNodup := by simp [callees, Arm64ExtCallee.ofAbiCallOk])
    (hSelfNotIn := by simp [callees, Arm64ExtCallee.ofAbiCallOk])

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
