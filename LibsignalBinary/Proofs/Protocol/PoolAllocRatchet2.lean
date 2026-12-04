/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2e -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2g -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.PoolPotentialCore

/-!
# Spatial `RatchetPoolHeap`, `mkRatchetPoolIface`, & Prepend/Trim Bridge (`Protocol.PoolAllocRatchet2`)

Part of [LibsignalBinary](../../../README.md).
Constructs `RatchetPoolHeap`, `mkRatchetPoolIface`, `rust_alloc_seed32_ratchetPool_ok`, and
`mk_vec_prepend_and_trim_ratchet_3cc` (`+0x3cc .. +0x4a4` unified over `mkCap = 0` and `mkCap ≥ 1`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2

open Arm64 (USER_VA_LIMIT leBytes32 leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails Dfrac GName AbiSpec AbiCallOk Reaches ReachesAt
  MachineRegs CalleeSavedPreserved StackBelow emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add ptsToUninit_zero regsOwn sepExists_intro sepExists_elim sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left emp_sepConj sepConj_emp
  sepConj_mono_right step_atom_call26_frameX30)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt
  memmoveInBufSpec memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30)
open VerifiedLibraries.Mallocng (Gib2IfacePred MallocngPlacement MallocngDepsIfaceAt MallocngIface
  MallocngBlock MallocngHeapPAt MallocngHeapCorePAt MallocngHeapPAt_imp maxHeapPhysInit
  maxMallocReqAt MallocngCodeRodataCtx mkMallocngIfaceGib2
  mallocNonOomSpec reallocNullNonOomSpec reallocGrowSpec freeBudgetSpec freeBlockBudgetSpec
  mallocOpenPoolStepSpecAt reallocAtom libc_reallocAtom freeAtom libc_freeAtom nontrivial_freeAtom
  malloc_size_classesAtom debruijn32_5048Atom)
open VerifiedLibraries.Mallocng.Pure (GroupDesc MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym)
open CryptoGames.LibsignalSession (MessageKeyGenerator ReceiverChain maxMessageKeys)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProtoMessageKeyData
  ProtoMessageKeyOwn ProtoMessageKeySliceOwn)
open LibsignalBinary.Proofs.Protocol.AllocGrow (growOneChainSym
  rawVecGrowOneFreshSpec rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  grow_one_chain_fresh_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_mat_uninit
  ptsToU64_pair_eq SimdCsEq simdCsEq_step simdCsEq_v8_15)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (ratchetConsumeMessageKeyAtom)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (growCredits)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2e (PrependPost mk_vec_prepend_3cc)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2f (VecProtoMessageKeyCapOwn)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2g (TrimPost mk_vec_trim_2000_428)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (mallocngHeapP_rebudget
  gib2Pool_ctx_atoms gib2Pool_libc_malloc_ok gib2Pool_malloc_ok gib2Pool_libc_free_blk_ok
  mkGib2PoolIface rust_alloc_of_malloc_open_ok)
open LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet (RatchetPoolPred
  ratchetPoolPred_pe_se_floor ratchetPoolPred_init_gen ratchetPoolPred_laws
  malloc_ratchet_seed32_sym_ok)

/-! ## 1. `RatchetPoolHeap` Entry, Monotonicity, Exit, & `mkRatchetPoolIface` -/

@[expose] def RatchetPoolHeap (γ : GName) (pl : LinkPlacement) (gid0 paFloor saFloor remSeeds : Nat) :
    Nat → Nat → SepProp := MallocngHeapPAt .gib2 (RatchetPoolPred gid0 paFloor saFloor remSeeds) γ pl
@[expose] def RatchetPoolHeapCore (γ : GName) (pl : LinkPlacement) (gid0 paFloor saFloor remSeeds : Nat) :
    Nat → Nat → SepProp := MallocngHeapCorePAt .gib2 (RatchetPoolPred gid0 paFloor saFloor remSeeds) γ pl

theorem enter_ratchetPoolHeap (γ : GName) (pl : LinkPlacement)
    {physAvail slotsAvail paFloor saFloor growPhys growSlots : Nat}
    (hp : paFloor + growPhys + 55556000 ≤ physAvail)
    (hs : saFloor + growSlots + 28313 ≤ slotsAvail) :
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail ⊢
      ∃ₛ gid0 : Nat, RatchetPoolHeap γ pl gid0 paFloor saFloor 25000 growPhys growSlots := by
  unfold RatchetPoolHeap MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds =>
      pure_sepConj_elim_left fun ⟨hinv, hcap, hgib⟩ => ?_
  let pe2 := pe + (physAvail - growPhys); let se2 := se + (slotsAvail - growSlots)
  have hgib2 : Gib2IfacePred st growPhys pe2 growSlots se2 := by unfold Gib2IfacePred at hgib ⊢; omega
  have hP : RatchetPoolPred st.nextGroupId paFloor saFloor 25000 st growPhys pe2 growSlots se2 :=
    ratchetPoolPred_init_gen (remSeeds := 25000) hinv (by omega) (by omega) hgib2
  refine Entails.trans ?_ (sepExists_intro _ st.nextGroupId)
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe2)
  refine Entails.trans ?_ (sepExists_intro _ se2)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  have hcap' : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
      growPhys + pe2 ≤ maxHeapPhysInit .gib2 := by omega
  refine pure_sepConj_intro_left ⟨hinv, hcap', hP⟩ ?_
  rw [show growPhys + pe2 = physAvail + pe by omega, show growSlots + se2 = slotsAvail + se by omega]
  exact Entails.rfl

theorem ratchetPoolHeap_seed_mono (γ : GName) (pl : LinkPlacement)
    {gid0 paFloor saFloor remSeeds remSeeds' pa sa : Nat} (hrem : remSeeds' ≤ remSeeds) :
    RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds pa sa ⊢
      RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds' pa sa :=
  MallocngHeapPAt_imp fun _ _ _ _ ⟨hgid, hwf, hgib, c15, c19, c23, hc, hp, hs⟩ =>
    ⟨hgid, hwf, hgib, c15, c19, c23, hc,
      Nat.le_trans (by have := Nat.mul_le_mul_left 2212 hrem; omega) hp,
      Nat.le_trans (by have := Nat.mul_le_mul_left 36 hrem; omega) hs⟩

theorem exit_ratchetPoolHeap (γ : GName) (pl : LinkPlacement)
    (gid0 paFloor saFloor remSeeds pa sa : Nat) :
    RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds pa sa ⊢
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl (paFloor + pa) (saFloor + sa) := by
  refine mallocngHeapP_rebudget (Q := Gib2IfacePred) fun _ pe1 se1 _ hpred => ?_
  obtain ⟨hpe, hse⟩ := ratchetPoolPred_pe_se_floor hpred
  have hgib := hpred.2.2.1
  exact ⟨pe1 - paFloor, se1 - saFloor, by omega, by omega, by unfold Gib2IfacePred at hgib ⊢; omega⟩

abbrev ratchetPoolCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) : SepProp :=
  MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps).Ctx auxvPtr pairs randPtr rand16 secureByte

/-- Full `MallocngIface onExit pl` backed by `RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds`
(`Block = MallocngBlock γ` by `rfl`, stack needs `4880 / 4960 / 1680` by `rfl`). -/
@[expose] def mkRatchetPoolIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 paFloor saFloor remSeeds : Nat) : MallocngIface onExit pl :=
  mkGib2PoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    (RatchetPoolPred gid0 paFloor saFloor remSeeds) (ratchetPoolPred_laws gid0 paFloor saFloor remSeeds)

@[simp] theorem mkRatchetPoolIface_block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (gid0 paFloor saFloor remSeeds : Nat) :
    (mkRatchetPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 paFloor saFloor remSeeds).Block = MallocngBlock γ := rfl

@[simp] theorem mkRatchetPoolIface_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (gid0 paFloor saFloor remSeeds : Nat) :
    (mkRatchetPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 paFloor saFloor remSeeds).Heap =
      RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds := rfl

@[simp] theorem mkRatchetPoolIface_mallocStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (gid0 paFloor saFloor remSeeds : Nat) :
    (mkRatchetPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 paFloor saFloor remSeeds).mallocStackNeed = 4880 := rfl

@[simp] theorem mkRatchetPoolIface_reallocStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (gid0 paFloor saFloor remSeeds : Nat) :
    (mkRatchetPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 paFloor saFloor remSeeds).reallocStackNeed = 4960 := rfl

@[simp] theorem mkRatchetPoolIface_freeStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (gid0 paFloor saFloor remSeeds : Nat) :
    (mkRatchetPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 paFloor saFloor remSeeds).freeStackNeed = 1680 := rfl

theorem mkRatchetPoolIface_ctx_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (γ : GName) (gid0 paFloor saFloor remSeeds : Nat) :
    (mkRatchetPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 paFloor saFloor remSeeds).Ctx =
      (mkMallocngIfaceGib2 hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx := rfl

/-! ## 2. Amortized `32`-Byte Seed `rust_alloc` (`remSeeds + 1 → remSeeds`) -/

/-- Amortized `rust_alloc(32, 1)` specification stepping `remSeeds + 1 → remSeeds` while keeping
`pa` and `sa` unchanged in `RatchetPoolHeap`. -/
@[expose] def rdlAllocSeed32Spec (γ : GName) (pl : LinkPlacement)
    (gid0 paFloor saFloor remSeeds pa sa : Nat) : AbiSpec where
  stackNeed := 4880
  pre := fun rb =>
    ⌜rb.x0 = 32#64 ∧ rb.x1 = 1#64⌝ ∗
    RatchetPoolHeap γ pl gid0 paFloor saFloor (remSeeds + 1) pa sa
  post := fun _ rb' =>
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + 32 ≤ USER_VA_LIMIT ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr 32 ∗ MallocngBlock γ ptr 32 ∗
    RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds pa sa

@[simp] theorem rdlAllocSeed32Spec_frameX16 (γ : GName) (pl : LinkPlacement)
    (gid0 paFloor saFloor remSeeds pa sa : Nat) :
    (rdlAllocSeed32Spec γ pl gid0 paFloor saFloor remSeeds pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rdlAllocSeed32Spec_frameX30 (γ : GName) (pl : LinkPlacement)
    (gid0 paFloor saFloor remSeeds pa sa : Nat) :
    (rdlAllocSeed32Spec γ pl gid0 paFloor saFloor remSeeds pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rust_alloc_seed32_ratchetPool_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 paFloor saFloor remSeeds pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSeed32Spec γ pl gid0 paFloor saFloor remSeeds pa sa) := by
  have hm1 := malloc_ratchet_seed32_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hm
    gid0 paFloor saFloor remSeeds pa sa
  have hcore := rust_alloc_of_malloc_open_ok hplR hrt (· = 32)
    (fun r hr => hr ▸ ⟨by decide, (by decide : (32 : Nat) ≤ maxMallocReqAt .gib2)⟩)
    (RatchetPoolHeap γ pl gid0 paFloor saFloor (remSeeds + 1) pa sa)
    (fun _ => RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds pa sa)
    (MallocngBlock γ) 4880
    fun _ _ => AbiCallOk.conseq
      (spec := mallocOpenPoolStepSpecAt .gib2 (fun req => 1 ≤ req ∧ req ≤ 64)
        (RatchetPoolHeap γ pl gid0 paFloor saFloor (remSeeds + 1) pa sa)
        (RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds pa sa) (MallocngBlock γ) 4880)
      (Nat.le_refl 4880)
      (fun _ => by
        dsimp only [mallocOpenPoolStepSpecAt]
        exact pure_sepConj_elim_left fun ⟨h1, h2, _, h32⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h32 ▸ ⟨by decide, by decide⟩⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) hm1
  intro rb cap hsp hle
  dsimp only [rdlAllocSeed32Spec]
  refine Reaches.mono_pre (P' := ⌜rb.x0 = 32#64 ∧ rb.x1 = 1#64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        RatchetPoolHeap γ pl gid0 paFloor saFloor (remSeeds + 1) pa sa))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  refine Reaches.conseq ?_ (fun _ => ?_) (hcore rb cap hsp hle)
  · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left ⟨by rw [hx1]; decide, by rw [hx0, hx1]; decide, by rw [hx0]; rfl⟩ Entails.rfl
  · refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only; rw [hx0]; exact Entails.rfl

/-! ## 3. Tight `Vec<MessageKey>` Growth Budget & Unified `+0x3cc .. +0x4a4` Bridge -/

/-- Exact remaining `Vec<MessageKey>` growth physical budget (`≤ 10,813,440` B for all `cap`). -/
@[expose] def ratchetGrowPhys (cap : Nat) : Nat :=
  if cap = 0 then mallocPhysCost 416 + 9 * 1081344 else growCredits cap * 1081344

/-- Exact remaining `Vec<MessageKey>` growth slot budget (`≤ 360` slots for all `cap`). -/
@[expose] def ratchetGrowSlots (cap : Nat) : Nat :=
  if cap = 0 then mallocSlotsCost 416 + 9 * 36 else growCredits cap * 36

private theorem mallocPhysCost_416_le : mallocPhysCost 416 ≤ 262144 := by decide
private theorem mallocSlotsCost_416_le : mallocSlotsCost 416 ≤ 32 := by decide
private theorem req_416_le_max : 416 ≤ MAX_MALLOC_REQ := by decide

private theorem mod8_of_mod16 {n : Nat} (h : n % 16 = 0) : n % 8 = 0 := by omega

private theorem growCredits_le_10_of_ne_zero {cap : Nat} (h0 : cap ≠ 0) : growCredits cap ≤ 10 := by
  unfold growCredits; have h1 : 1 ≤ cap := by omega
  repeat (split <;> try omega)

theorem ratchetGrowPhys_le (cap : Nat) : ratchetGrowPhys cap ≤ 10813440 := by
  unfold ratchetGrowPhys
  by_cases h0 : cap = 0
  · simp only [h0, ↓reduceIte]
    exact Nat.le_trans (Nat.add_le_add_right mallocPhysCost_416_le _) (by decide)
  · simp only [h0, ↓reduceIte]
    exact Nat.mul_le_mul_right 1081344 (growCredits_le_10_of_ne_zero h0)

theorem ratchetGrowSlots_le (cap : Nat) : ratchetGrowSlots cap ≤ 360 := by
  unfold ratchetGrowSlots
  by_cases h0 : cap = 0
  · simp only [h0, ↓reduceIte]
    exact Nat.le_trans (Nat.add_le_add_right mallocSlotsCost_416_le _) (by decide)
  · simp only [h0, ↓reduceIte]
    exact Nat.mul_le_mul_right 36 (growCredits_le_10_of_ne_zero h0)

private theorem growCredits_4_eq : growCredits 4 = 9 := by decide

attribute [local irreducible] MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost growCredits

private theorem reaches_at_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepProp} (h : P ⊢ Q) : Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ Q) :=
  Reaches.mono_pre h (Reaches.refl onExit pc Q)

private theorem reaches_bind_framed {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P A Q Frame : SepProp} {post : BitVec 64 → SepProp} (hperm : P ⊢ A ∗ Frame)
    (hstep : ReachesAt onExit pc nextPc A Q) (hcont : Reaches onExit nextPc (Q ∗ Frame) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (ReachesAt.to_reaches (ReachesAt.frame Frame hstep) hcont)

private theorem vecProtoMessageKeyCapOwn_len_le (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (mks : List ProtoMessageKeyData) :
    VecProtoMessageKeyCapOwn block hdrPtr dq cap mks ⊢
      ⌜mks.length ≤ cap⌝ ∗ VecProtoMessageKeyCapOwn block hdrPtr dq cap mks := by
  dsimp only [VecProtoMessageKeyCapOwn]
  refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun h => ?_
  refine pure_sepConj_intro_left h.2.1 ?_
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left h Entails.rfl

private theorem mk_slot104_split (p : BitVec 64) :
    ptsToUninit p 104 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
        ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
        ptsToUninit (p + 96#64) 4 ∗ ptsToUninit (p + 100#64) 4) := by
  rw [ptsToUninit_add (addr := p) (m := 16) (n := 88) (by decide),
      ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 72) (by decide),
      ptsToUninit_add (addr := (p + 16#64) + 16#64) (m := 16) (n := 56) (by decide),
      ptsToUninit_add (addr := ((p + 16#64) + 16#64) + 16#64) (m := 16) (n := 40) (by decide),
      ptsToUninit_add (addr := (((p + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 24) (by decide),
      ptsToUninit_add (addr := ((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 8) (by decide),
      ptsToUninit_add (addr := (((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 4) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem pack_new_mk104 (block : BitVec 64 → Nat → SepProp) (mkBuf seedBuf : BitVec 64)
    (kNew : MessageKeyGenerator) (pad4 : List (BitVec 8)) (hbnd : mkBuf.toNat + 104 ≤ 2 ^ 64)
    (hsLen : kNew.seed.length = 32) (hsNe : seedBuf ≠ 0#64) (hsBnd : seedBuf.toNat + 32 ≤ 2 ^ 64)
    (hpad4 : pad4.length = 4) :
    (ptsTo mkBuf .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (mkBuf + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (mkBuf + 32#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
      ptsTo (mkBuf + 48#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (mkBuf + 64#64) .full (leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ leBytes64 32#64) 0)) ∗
      ptsTo (mkBuf + 80#64) .full (leBytes64 seedBuf ++ leBytes64 32#64) ∗
      ptsToU32 (mkBuf + 96#64) .full kNew.counter ∗ ptsTo (mkBuf + 100#64) .full pad4 ∗
      ptsTo seedBuf .full kNew.seed ∗ block seedBuf 32) ⊢
    ProtoMessageKeyOwn block mkBuf .full (.ofGenerator kNew) := by
  have hq64 : leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ leBytes64 32#64) 0) =
      leBytes64 0#64 ++ leBytes64 32#64 := by decide
  rw [hq64, ← ptsToU64_pair_eq mkBuf 0#64 1#64, ← ptsToU64_pair_eq (mkBuf + 16#64) 0#64 0#64,
      ← ptsToU64_pair_eq (mkBuf + 32#64) 1#64 0#64, ← ptsToU64_pair_eq (mkBuf + 48#64) 0#64 1#64,
      ← ptsToU64_pair_eq (mkBuf + 64#64) 0#64 32#64, ← ptsToU64_pair_eq (mkBuf + 80#64) seedBuf 32#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hempty : ∀ p : BitVec 64, p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      RustVecU8Own block p .full [] := fun p hp24 => by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
    simp only [List.length_nil, ↓reduceIte]
    rw [pure_eq_emp ⟨hp24, Nat.le_refl _, by decide, by decide, by decide⟩, emp_sepConj]; sep_frame
  have hv0 := hempty mkBuf (by omega)
  have hv24 := hempty (mkBuf + 24#64) (by bv_omega)
  have hv48 := hempty (mkBuf + 48#64) (by bv_omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv24 hv48
  have hv72 : (ptsToU64 (mkBuf + 72#64) .full 32#64 ∗ ptsToU64 (mkBuf + 80#64) .full seedBuf ∗
      ptsToU64 (mkBuf + 88#64) .full 32#64 ∗ ptsTo seedBuf .full kNew.seed ∗ block seedBuf 32) ⊢
      RustVecU8Own block (mkBuf + 72#64) .full kNew.seed := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 32); refine Entails.trans ?_ (sepExists_intro _ seedBuf)
    have hp24 : (mkBuf + 72#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
    have h32_ne0 : ¬ (32 : Nat) = 0 := by decide
    simp only [h32_ne0, hsLen, Nat.sub_self, ptsToUninit_zero, emp_sepConj, ↓reduceIte,
      BitVec.add_assoc, BitVec.reduceAdd]
    rw [pure_eq_emp ⟨by simpa [BitVec.add_assoc] using hp24, Nat.le_refl _, by decide, hsNe, hsBnd⟩, emp_sepConj]
    change (ptsToU64 (mkBuf + 72#64) .full 32#64 ∗ ptsToU64 (mkBuf + 80#64) .full seedBuf ∗
      ptsToU64 (mkBuf + 88#64) .full 32#64 ∗ ptsTo seedBuf .full kNew.seed ∗ block seedBuf 32) ⊢
      ptsToU64 (mkBuf + 72#64) .full 32#64 ∗ ptsToU64 (mkBuf + 80#64) .full seedBuf ∗
      ptsToU64 (mkBuf + 88#64) .full 32#64 ∗ (ptsTo seedBuf .full kNew.seed ∗ block seedBuf 32)
    sep_frame
  dsimp only [ProtoMessageKeyOwn, ProtoMessageKeyData.ofGenerator]
  refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨hbnd, hpad4⟩, emp_sepConj]; sep_rw [hv0, hv24, hv48, hv72]; sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem mk_vec_prepend_zero_3cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF elemPtr seedBuf mkBuf : BitVec 64) (ch : ReceiverChain) (kNew : MessageKeyGenerator)
    (pa sa stackRem : Nat) (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (_hf_bnd : spF.toNat + 0x180 ≤ 2 ^ 64)
    (hstack_f : 112 + m.mallocStackNeed ≤ stackRem) (helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64)
    (hlen0 : ch.messageKeys.length = 0)
    (hpa416 : mallocPhysCost 416 ≤ pa) (hsa416 : mallocSlotsCost 416 ≤ sa)
    (hsLen : kNew.seed.length = 32) (hsNe : seedBuf ≠ 0#64) (hsBnd : seedBuf.toNat + 32 ≤ 2 ^ 64)
    (hsp : rIn.sp = spF) (hfp : rIn.x29 = spF + 384#64)
    (hx19 : rIn.x19 = 1#64) (hx20 : rIn.x20 = seedBuf)
    (hx25 : rIn.x25 = elemPtr) (hw28 : rIn.x28.truncate 32 = kNew.counter) (hsimd : SimdCsEq rb0 rIn) :
    ReachesAt onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x3cc#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x428#64)
      (ctx ∗ regsOwn rIn ∗ StackBelow spF stackRem ∗
        ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
        ptsToU64 (elemPtr + 48#64) .full 0#64 ∗ ptsToU64 (elemPtr + 56#64) .full mkBuf ∗
        ptsToU64 (elemPtr + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        ptsTo seedBuf .full kNew.seed ∗ m.Block seedBuf 32 ∗ m.Heap pa sa)
      (PrependPost m rb0 rIn spF elemPtr ch kNew 4
        (pa - mallocPhysCost 416) (sa - mallocSlotsCost 416) stackRem) := by
  unfold ReachesAt
  generalize hpost_eq : PrependPost m rb0 rIn spF elemPtr ch kNew 4
    (pa - mallocPhysCost 416) (sa - mallocSlotsCost 416) stackRem = postGoal
  have hven4fc := hpl.no_veneers ratchetConsumeMessageKeyAtom.id 0x4fc
  have hnil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero hlen0
  have ho56 : (elemPtr + 48#64) + 8#64 = elemPtr + 56#64 := by bv_omega
  have hp_f1 : (elemPtr + 48#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have hpc500 : (pl.atomAddr ratchetConsumeMessageKeyAtom.id + BitVec.ofNat 64 0x4fc) + 4#64 =
      pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x500#64 := by bv_omega
  have h416_max : 416 ≤ MAX_MALLOC_REQ := req_416_le_max
  have hrIn : rIn = { rIn with sp := spF, x25 := elemPtr } := by
    cases rIn; dsimp only at *; rw [hsp, hx25]
  rw [hrIn, hlen0]; sym_steps to 0x3d8; sym_branch hcap_eq
  · sym_steps to 0x4fc; sym_bind_regs r4fc
    let fSpec := rawVecGrowOneFreshSpec m.Heap m.Block (elemPtr + 48#64) mkBuf 104 pa sa m.mallocStackNeed
    let fFrame := ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
      ptsToU64 (elemPtr + 64#64) .full 0#64 ∗ ptsTo seedBuf .full kNew.seed ∗ m.Block seedBuf 32
    have hok_f : AbiCallOk onExit
        (pl.callTarget ratchetConsumeMessageKeyAtom.id 0x4fc (.sym growOneChainSym false)) ctx fSpec := by
      unfold Carbon.ObjLink.LinkPlacement.callTarget; rw [hven4fc]
      exact grow_one_chain_fresh_sym_ok m (elemPtr + 48#64) mkBuf pa sa hpl halloc hrt hm
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn r4fc ∗ StackBelow r4fc.sp stackRem ∗ fSpec.pre r4fc ∗ fFrame by
        dsimp only [fSpec, fFrame, rawVecGrowOneFreshSpec, r4fc]
        rw [pure_eq_emp ⟨rfl, hp_f1, h416_max, hpa416, hsa416⟩, emp_sepConj, ho56]; sep_frame)
      (step_atom_call26_frameX30 (r := { offset := 0x4fc, kind := .call26, target := .sym growOneChainSym false, addend := 0 })
        (rawVecGrowOneFreshSpec_frameX30 _ _ _ _ _ _ _ _) hcode (by decide) rfl rfl rfl (by decide) (by decide)
        hsp_al hstack_f hok_f fun rb_ret hcs => ?_)
    have hs_gf := simdCsEq_step (simdCsEq_v8_15 hsimd) hcs
    have hrb_ret : rb_ret =
      { rb_ret with
        sp := spF, x19 := rIn.x19, x20 := rIn.x20, x21 := rIn.x21, x22 := rIn.x22, x23 := rIn.x23,
        x25 := elemPtr, x26 := 0#64, x27 := rIn.x27, x28 := rIn.x28, x29 := rIn.x29 } := by
      cases rb_ret
      have ⟨h19, h20, h21, h22, h23, _, h25, h26, h27, h28, h29, hsp_c, _, _, _, _, _, _, _, _⟩ := hcs
      dsimp only [r4fc] at h19 h20 h21 h22 h23 h25 h26 h27 h28 h29 hsp_c ⊢
      rw [hsp_c, h19, h20, h21, h22, h23, h25, h26, h27, h28, h29]
    rw [hpc500, hrb_ret]; dsimp only [r4fc, fSpec, fFrame, rawVecGrowOneFreshSpec]
    clear hcs r4fc fSpec fFrame hok_f hrb_ret; rw [ho56]
    sym_open_inv as ⟨newBuf, hnewNz, hnewAl16, _, hnewBnd⟩
    sym_steps to 0x3f8
    have hp104 : ptsToUninit newBuf (104 * 4) =
        (ptsToUninit newBuf 104 ∗ ptsToUninit (newBuf + 104#64) 312) := by
      simpa using ptsToUninit_add (addr := newBuf) (m := 104) (n := 312) (by decide)
    sep_rw [Entails.of_eq hp104]; rw [mk_slot104_split newBuf]
    refine reaches_mat_uninit (newBuf + 100#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
    sym_steps to 0x428; sym_bind_regs rEnd
    have hp_new := pack_new_mk104 m.Block newBuf seedBuf kNew pad4 (by omega) hsLen hsNe hsBnd hpad4
    rw [← hpost_eq]; refine reaches_at_here ?_
    dsimp only [PrependPost]
    refine Entails.trans ?_ (sepExists_intro _ rEnd)
    refine Entails.trans ?_ (sepExists_intro _ 4)
    refine Entails.trans ?_ (sepExists_intro _ newBuf)
    refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 416))
    refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 416))
    dsimp only [rEnd]
    rw [hx19, hx20, hw28,
        show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]
    rw [pure_eq_emp ⟨rfl, hfp, rfl, rfl, rfl, rfl, rfl, by simp [hlen0], rfl, by simp [hlen0],
      simdCsEq_v8_15 hs_gf, by decide, by rw [hlen0]; decide, by decide, by decide,
      hnewNz, mod8_of_mod16 hnewAl16, hnewBnd, Nat.le_refl _,
      Nat.sub_le _ _, Nat.sub_le _ _⟩, emp_sepConj]
    rw [hnil]; dsimp only [List.length, List.map, ProtoMessageKeySliceOwn]
    sep_rw [hp_new]; sep_frame

/-- Postcondition at `+0x4a4` with unified `ratchetGrowPhys` / `ratchetGrowSlots` budget preservation. -/
@[expose] def RatchetTrimPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF elemPtr : BitVec 64) (ch : ReceiverChain) (kNew : MessageKeyGenerator)
    (stackRem : Nat) : SepProp :=
  ∃ₛ rOut : MachineRegs, ∃ₛ mkCap' pa' sa' : Nat,
    ⌜rOut.sp = spF ∧ rOut.x29 = spF + 384#64 ∧ rOut.x19 = 1#64 ∧
      rOut.x21 = rIn.x21 ∧ rOut.x22 = rIn.x22 ∧ rOut.x23 = rIn.x23 ∧
      rOut.x27 = spF + 256#64 ∧ SimdCsEq rb0 rOut ∧
      ratchetGrowPhys mkCap' ≤ pa' ∧ ratchetGrowSlots mkCap' ≤ sa'⌝ ∗
    regsOwn rOut ∗ StackBelow spF stackRem ∗
    ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
    VecProtoMessageKeyCapOwn m.Block (elemPtr + 48#64) .full mkCap'
      (((kNew :: ch.messageKeys).take maxMessageKeys).map .ofGenerator) ∗
    m.Heap pa' sa'

private theorem mul_sub_bound {a b c pa pa' : Nat}
    (hab : a ≤ b) (hp : b * c ≤ pa) (hpa' : pa - (b - a) * c ≤ pa') : a * c ≤ pa' := by
  have hsum : (b - a) * c + a * c = b * c := by rw [← Nat.add_mul, Nat.sub_add_cancel hab]
  omega

private theorem trimPost_to_ratchetTrimPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF elemPtr : BitVec 64) (ch : ReceiverChain) (kNew : MessageKeyGenerator)
    (mkCap pa sa stackRem : Nat)
    (hp : growCredits mkCap * 1081344 ≤ pa) (hs : growCredits mkCap * 36 ≤ sa) :
    TrimPost m rb0 rIn spF elemPtr ch kNew mkCap pa sa stackRem ⊢
      RatchetTrimPost m rb0 rIn spF elemPtr ch kNew stackRem := by
  dsimp only [TrimPost, RatchetTrimPost]
  refine sepExists_mono fun rOut => sepExists_mono fun mkCap' =>
    sepExists_mono fun pa' => sepExists_mono fun sa' => ?_
  refine pure_sepConj_elim_left fun ⟨e1, e2, e3, e4, e5, e6, e7, e8, hcred, hpa', hsa'⟩ => ?_
  have hlen_pos : 1 ≤ (((kNew :: ch.messageKeys).take maxMessageKeys).map
      ProtoMessageKeyData.ofGenerator).length := by
    change 1 ≤ (((kNew :: ch.messageKeys).take 2000).map ProtoMessageKeyData.ofGenerator).length; simp
  sep_rw [vecProtoMessageKeyCapOwn_len_le]
  refine Entails.trans (Q :=
      ⌜(((kNew :: ch.messageKeys).take maxMessageKeys).map ProtoMessageKeyData.ofGenerator).length ≤ mkCap'⌝ ∗
      (regsOwn rOut ∗ StackBelow spF stackRem ∗
        ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
        VecProtoMessageKeyCapOwn m.Block (elemPtr + 48#64) .full mkCap'
          (((kNew :: ch.messageKeys).take maxMessageKeys).map .ofGenerator) ∗
        m.Heap pa' sa'))
    (by sep_perm) (pure_sepConj_elim_left fun hcap_ge => ?_)
  have hmk_ne0 : mkCap' ≠ 0 := by omega
  have hgp : ratchetGrowPhys mkCap' ≤ pa' := by
    simp only [ratchetGrowPhys, hmk_ne0, ↓reduceIte]; exact mul_sub_bound hcred hp hpa'
  have hgs : ratchetGrowSlots mkCap' ≤ sa' := by
    simp only [ratchetGrowSlots, hmk_ne0, ↓reduceIte]; exact mul_sub_bound hcred hs hsa'
  exact pure_sepConj_intro_left ⟨e1, e2, e3, e4, e5, e6, e7, e8, hgp, hgs⟩ Entails.rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
/-- Unified `+0x3cc .. +0x4a4` prepend + `MAX_MESSAGE_KEYS` trim under `ratchetGrowPhys` / `ratchetGrowSlots`. -/
theorem mk_vec_prepend_and_trim_ratchet_3cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF elemPtr seedBuf : BitVec 64) (ch : ReceiverChain) (kNew : MessageKeyGenerator)
    (mkCap pa sa stackRem : Nat) (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 0x180 ≤ 2 ^ 64)
    (hstack_grow : 112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) ≤ stackRem)
    (hstack_free : m.freeStackNeed ≤ stackRem)
    (helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64) (hlen2000 : ch.messageKeys.length ≤ maxMessageKeys)
    (hpa_grow : ratchetGrowPhys mkCap ≤ pa) (hsa_grow : ratchetGrowSlots mkCap ≤ sa)
    (hsLen : kNew.seed.length = 32) (hsNe : seedBuf ≠ 0#64) (hsBnd : seedBuf.toNat + 32 ≤ 2 ^ 64)
    (hsp : rIn.sp = spF) (hfp : rIn.x29 = spF + 384#64)
    (hx19 : rIn.x19 = 1#64) (hx20 : rIn.x20 = seedBuf)
    (hx25 : rIn.x25 = elemPtr) (hx27 : rIn.x27 = spF + 256#64)
    (hw28 : rIn.x28.truncate 32 = kNew.counter) (hsimd : SimdCsEq rb0 rIn) :
    ReachesAt onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x3cc#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x4a4#64)
      (ctx ∗ regsOwn rIn ∗ StackBelow spF stackRem ∗
        ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
        VecProtoMessageKeyCapOwn m.Block (elemPtr + 48#64) .full mkCap (ch.messageKeys.map .ofGenerator) ∗
        ptsTo seedBuf .full kNew.seed ∗ m.Block seedBuf 32 ∗ m.Heap pa sa)
      (RatchetTrimPost m rb0 rIn spF elemPtr ch kNew stackRem) := by
  unfold ReachesAt; dsimp only [VecProtoMessageKeyCapOwn]
  sym_open_inv as ⟨mkBuf, _, hmkLe, hmk63, hmk104_63, hmkNz, hmkAl, hmkBnd⟩
  rw [List.length_map] at hmkLe ⊢
  have ho56 : (elemPtr + 48#64) + 8#64 = elemPtr + 56#64 := by bv_omega
  have ho64 : (elemPtr + 48#64) + 16#64 = elemPtr + 64#64 := by bv_omega
  have hst_m : m.mallocStackNeed ≤ Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) :=
    Nat.le_max_left _ _
  rw [ho56, ho64]; simp only [↓reduceIte]
  by_cases hmk0 : mkCap = 0
  · subst hmk0; simp only [↓reduceIte, emp_sepConj]
    have hlen0 : ch.messageKeys.length = 0 := by clear hpa_grow hsa_grow; omega
    have hp0 : mallocPhysCost 416 + 9 * 1081344 ≤ pa := by simpa [ratchetGrowPhys] using hpa_grow
    have hs0 : mallocSlotsCost 416 + 9 * 36 ≤ sa := by simpa [ratchetGrowSlots] using hsa_grow
    have hpa416 : mallocPhysCost 416 ≤ pa := Nat.le_trans (Nat.le_add_right _ _) hp0
    have hsa416 : mallocSlotsCost 416 ≤ sa := Nat.le_trans (Nat.le_add_right _ _) hs0
    have hrem_p : growCredits 4 * 1081344 ≤ pa - mallocPhysCost 416 := by
      rw [growCredits_4_eq]; exact Nat.le_sub_of_add_le' hp0
    have hrem_s : growCredits 4 * 36 ≤ sa - mallocSlotsCost 416 := by
      rw [growCredits_4_eq]; exact Nat.le_sub_of_add_le' hs0
    have hst_f : 112 + m.mallocStackNeed ≤ stackRem :=
      Nat.le_trans (Nat.add_le_add_left hst_m 112) hstack_grow
    refine reaches_bind_framed (Frame := ctx) (by sep_frame)
      (mk_vec_prepend_zero_3cc m rb0 rIn spF elemPtr seedBuf mkBuf ch kNew pa sa stackRem
        hpl halloc hcode hrt hm hsp_al hf_bnd hst_f helem104 hlen0 hpa416 hsa416
        hsLen hsNe hsBnd hsp hfp hx19 hx20 hx25 hw28 hsimd) ?_
    exact Reaches.mono_pre (by sep_frame) (Reaches.mono_post
      (fun _ => sepConj_mono_right _ (trimPost_to_ratchetTrimPost m rb0 rIn spF elemPtr ch kNew
        4 (pa - mallocPhysCost 416) (sa - mallocSlotsCost 416) stackRem hrem_p hrem_s))
      (mk_vec_trim_2000_428 m rb0 rIn spF elemPtr ch kNew 4
        (pa - mallocPhysCost 416) (sa - mallocSlotsCost 416) stackRem
        hpl hcode hrt hm hsp_al hstack_free helem104 hlen2000 hx27))
  · have hp1 : growCredits mkCap * 1081344 ≤ pa := by simpa [ratchetGrowPhys, hmk0] using hpa_grow
    have hs1 : growCredits mkCap * 36 ≤ sa := by simpa [ratchetGrowSlots, hmk0] using hsa_grow
    refine reaches_bind_framed (Frame := ctx) (by sep_frame)
      (mk_vec_prepend_3cc m rb0 rIn spF elemPtr seedBuf ch kNew mkCap mkBuf pa sa stackRem
        hpl halloc hcode hrt hm hmemmove hsp_al hf_bnd hstack_grow helem104 hlen2000
        hmkLe hmk63 hmk104_63 hmkNz hmkAl hmkBnd hp1 hs1
        hsLen hsNe hsBnd hsp hfp hx19 hx20 hx25 hw28 hsimd) ?_
    exact Reaches.mono_pre (by sep_frame) (Reaches.mono_post
      (fun _ => sepConj_mono_right _ (trimPost_to_ratchetTrimPost m rb0 rIn spF elemPtr ch kNew
        mkCap pa sa stackRem hp1 hs1))
      (mk_vec_trim_2000_428 m rb0 rIn spF elemPtr ch kNew mkCap pa sa stackRem
        hpl hcode hrt hm hsp_al hstack_free helem104 hlen2000 hx27))

end LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2
