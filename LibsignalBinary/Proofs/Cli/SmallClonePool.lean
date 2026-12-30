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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool3 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.PoolPotentialCoreClone

/-! # Amortized `Chain::clone` Small-Allocation Pool Contracts (`Cli.SmallClonePool`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SmallClonePool

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (GName Dfrac SepProp SepPersistent Entails AbiSpec AbiCallOk
  ptsToUninit sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (ErrnoOwn MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (HeapStatePred MallocngPlacement Gib2IfacePred MallocngBlock
  MallocngHeapPAt MallocngHeapCorePAt MallocngHeapPAt_mono MallocngHeapCorePAt_mono
  MallocngHeapPAt_eq_errno_sep MallocngHeapPAt_imp MallocngHeapCorePAt_imp
  MallocngHeapPAt_rebudget MallocngHeapCorePAt_rebudget
  mallocOpenPoolStepSpecAt mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.RustStd (rustAllocSym rdlAllocSym rdlAllocSpec
  rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom rust_alloc_shim_tail_jump26_sym_ok)
open LibsignalBinary.Generated.Runtime (rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoChainOwn)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (gib2IfacePred_shiftMono)
open LibsignalBinary.Proofs.Common.PoolPotentialCoreClone (CloneZeroPred64 CLONE_WARMUP_SLOTS
  amortizedAllocSlots64_le_64_mul malloc_cloneZero64_req_sym_ok rdl_alloc_of_malloc_open64_ok)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx CliRatchetDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.RatchetDefs (chainCloneAtom
  amortizedVecMkClonePhys amortizedVecMkCloneSlots
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeChainCloneAtom)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (
  POOL_PHYS_POT_MAX POOL_PHYS_RESERVE SMALL_POOL_WARMUP_PHYS SMALL_POOL_ENTRY_PHYS
  POOL_SLOTS_WARMUP POOL_SLOTS_RESERVE SMALL_POOL_WARMUP_SLOTS SMALL_POOL_ENTRY_SLOTS
  amortizedReqPhys amortizedReqSlots rdlAllocAmortizedSpec rdl_alloc_std_of_amortized
  poolPhysPot poolSlots64Pot poolPhysPot_le_max poolSlots64Pot_le_max)
open LibsignalBinary.Proofs.Cli.SmallClonePool2 (amortizedChainCloneSpec amortized_chain_clone_gen_ok amortized_chain_clone_rd_ok)
open LibsignalBinary.Proofs.Cli.SmallClonePool3 (amortizedProtoChainCloneSpec
  amortized_handshake_chain_clone_gen_ok)

/-! ## 1. Spatial `SmallClonePoolHeap`, Monotonicity, & Entry/Exit Rebudgeting -/

@[expose] def SmallClonePoolPred (physAvail slotsAvail : Nat) : HeapStatePred :=
  fun st pa pe sa se =>
    pa = 0 ∧ sa = 0 ∧
    POOL_PHYS_POT_MAX + POOL_PHYS_RESERVE + physAvail ≤ pe + poolPhysPot st ∧
    64 * (POOL_SLOTS_WARMUP + POOL_SLOTS_RESERVE + slotsAvail) ≤ 64 * se + poolSlots64Pot st ∧
    Gib2IfacePred st pa pe sa se

@[expose] def SmallClonePoolHeap (γ : GName) (pl : LinkPlacement) (physAvail slotsAvail : Nat) : SepProp :=
  MallocngHeapPAt .gib2 (SmallClonePoolPred physAvail slotsAvail) γ pl 0 0

@[expose] def SmallClonePoolHeapCore (γ : GName) (pl : LinkPlacement) (physAvail slotsAvail : Nat) : SepProp :=
  MallocngHeapCorePAt .gib2 (SmallClonePoolPred physAvail slotsAvail) γ pl 0 0

theorem smallClonePoolHeap_eq_errno_sep (γ : GName) (pl : LinkPlacement) (pa sa : Nat) :
    SmallClonePoolHeap γ pl pa sa = (ErrnoOwn ∗ SmallClonePoolHeapCore γ pl pa sa) :=
  MallocngHeapPAt_eq_errno_sep .gib2 (SmallClonePoolPred pa sa) γ pl 0 0

theorem smallClonePoolHeap_mono {γ : GName} {pl : LinkPlacement} {pa' pa0 sa' sa0 : Nat}
    (hp : pa' ≤ pa0) (hs : sa' ≤ sa0) :
    SmallClonePoolHeap γ pl pa0 sa0 ⊢ SmallClonePoolHeap γ pl pa' sa' :=
  MallocngHeapPAt_imp fun _ _ _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, by omega, by omega, h5⟩

theorem smallClonePoolHeapCore_mono {γ : GName} {pl : LinkPlacement} {pa' pa0 sa' sa0 : Nat}
    (hp : pa' ≤ pa0) (hs : sa' ≤ sa0) :
    SmallClonePoolHeapCore γ pl pa0 sa0 ⊢ SmallClonePoolHeapCore γ pl pa' sa' :=
  MallocngHeapCorePAt_imp fun _ _ _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, by omega, by omega, h5⟩

private theorem enter_pred (pa sa : Nat) :
    ∀ st pe1 se1, VerifiedLibraries.Mallocng.Pure.MallocngStateInv st →
      Gib2IfacePred st (pa + SMALL_POOL_ENTRY_PHYS) pe1 (sa + SMALL_POOL_ENTRY_SLOTS) se1 →
      ∃ pe2 se2, 0 + pe2 = pa + SMALL_POOL_ENTRY_PHYS + pe1 ∧
        0 + se2 = sa + SMALL_POOL_ENTRY_SLOTS + se1 ∧ SmallClonePoolPred pa sa st 0 pe2 0 se2 :=
  fun _ pe1 se1 _ hG =>
    ⟨pa + SMALL_POOL_ENTRY_PHYS + pe1, sa + SMALL_POOL_ENTRY_SLOTS + se1, by omega, by omega,
      rfl, rfl, by unfold SMALL_POOL_ENTRY_PHYS; omega,
      by unfold SMALL_POOL_ENTRY_SLOTS; omega, by unfold Gib2IfacePred at hG ⊢; omega⟩

private theorem exit_pred (pa sa : Nat) :
    ∀ st pe1 se1, VerifiedLibraries.Mallocng.Pure.MallocngStateInv st →
      SmallClonePoolPred pa sa st 0 pe1 0 se1 →
      ∃ pe2 se2, (pa + POOL_PHYS_RESERVE) + pe2 = 0 + pe1 ∧
        (sa + POOL_SLOTS_RESERVE) + se2 = 0 + se1 ∧
        Gib2IfacePred st (pa + POOL_PHYS_RESERVE) pe2 (sa + POOL_SLOTS_RESERVE) se2 :=
  fun st pe1 se1 _ ⟨_, _, hp, hs, hG⟩ => by
    have hpm := poolPhysPot_le_max st; have hsm := poolSlots64Pot_le_max st
    exact ⟨pe1 - (pa + POOL_PHYS_RESERVE), se1 - (sa + POOL_SLOTS_RESERVE),
      by omega, by omega, by unfold Gib2IfacePred at hG ⊢; omega⟩

theorem enter_smallClonePool (γ : GName) (pl : LinkPlacement) (pa sa : Nat) :
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl (pa + SMALL_POOL_ENTRY_PHYS) (sa + SMALL_POOL_ENTRY_SLOTS) ⊢
      SmallClonePoolHeap γ pl pa sa :=
  MallocngHeapPAt_rebudget (enter_pred pa sa)

theorem enter_smallClonePoolCore (γ : GName) (pl : LinkPlacement) (pa sa : Nat) :
    MallocngHeapCorePAt .gib2 Gib2IfacePred γ pl (pa + SMALL_POOL_ENTRY_PHYS) (sa + SMALL_POOL_ENTRY_SLOTS) ⊢
      SmallClonePoolHeapCore γ pl pa sa :=
  MallocngHeapCorePAt_rebudget (enter_pred pa sa)

theorem exit_smallClonePool_reserve (γ : GName) (pl : LinkPlacement) (pa sa : Nat) :
    SmallClonePoolHeap γ pl pa sa ⊢
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl (pa + POOL_PHYS_RESERVE) (sa + POOL_SLOTS_RESERVE) :=
  MallocngHeapPAt_rebudget (exit_pred pa sa)

theorem exit_smallClonePoolCore_reserve (γ : GName) (pl : LinkPlacement) (pa sa : Nat) :
    SmallClonePoolHeapCore γ pl pa sa ⊢
      MallocngHeapCorePAt .gib2 Gib2IfacePred γ pl (pa + POOL_PHYS_RESERVE) (sa + POOL_SLOTS_RESERVE) :=
  MallocngHeapCorePAt_rebudget (exit_pred pa sa)

theorem exit_smallClonePool (γ : GName) (pl : LinkPlacement) (pa sa : Nat) :
    SmallClonePoolHeap γ pl pa sa ⊢ MallocngHeapPAt .gib2 Gib2IfacePred γ pl pa sa :=
  Entails.trans (exit_smallClonePool_reserve γ pl pa sa)
    (MallocngHeapPAt_mono gib2IfacePred_shiftMono (by omega) (by omega))

theorem exit_smallClonePoolCore (γ : GName) (pl : LinkPlacement) (pa sa : Nat) :
    SmallClonePoolHeapCore γ pl pa sa ⊢ MallocngHeapCorePAt .gib2 Gib2IfacePred γ pl pa sa :=
  Entails.trans (exit_smallClonePoolCore_reserve γ pl pa sa)
    (MallocngHeapCorePAt_mono gib2IfacePred_shiftMono (by omega) (by omega))

/-! ## 2. Pool-Backed `malloc` & `___rust_alloc` Contracts (`rdlAllocAmortizedSpec`) -/

@[expose] def mallocSmallPoolReqSpec (γ : GName) (pl : LinkPlacement) (req pa sa : Nat) : AbiSpec :=
  mallocOpenPoolStepSpecAt .gib64 (· = req) (SmallClonePoolHeap γ pl pa sa)
    (SmallClonePoolHeap γ pl (pa - amortizedReqPhys req) (sa - amortizedReqSlots req))
    (MallocngBlock γ) 4880

#derive_abi_frames mallocSmallPoolReqSpec

theorem malloc_small_pool_req_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (req pa sa : Nat) (h1 : 1 ≤ req) (hmax : req ≤ MAX_MALLOC_REQ)
    (hpa : amortizedReqPhys req ≤ pa) (hsa : amortizedReqSlots req ≤ sa) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx (mallocSmallPoolReqSpec γ pl req pa sa) := by
  have h64 : Common.PoolPotentialCoreClone.amortizedAllocSlots64 req ≤ 64 * amortizedReqSlots req :=
    amortizedAllocSlots64_le_64_mul req
  have hmul := Nat.mul_le_mul_left 64 hsa
  refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
    (malloc_cloneZero64_req_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hm
      SMALL_POOL_ENTRY_PHYS 0 0 req pa (64 * sa) (by decide) h1 hmax hpa (by omega))
  · exact Nat.le_refl 4880
  · dsimp only [mallocSmallPoolReqSpec, mallocOpenPoolStepSpecAt]
    refine sepConj_mono_right _ (MallocngHeapPAt_imp fun _ _ _ _ ⟨h0a, h0s, hp, hs, hG⟩ => ?_)
    unfold CloneZeroPred64 SMALL_POOL_ENTRY_PHYS CLONE_WARMUP_SLOTS POOL_PHYS_POT_MAX POOL_PHYS_RESERVE
    unfold POOL_PHYS_POT_MAX POOL_PHYS_RESERVE poolPhysPot at hp
    unfold POOL_SLOTS_WARMUP POOL_SLOTS_RESERVE poolSlots64Pot at hs
    exact ⟨h0a, h0s, by omega, by omega, hG⟩
  · dsimp only [mallocSmallPoolReqSpec, mallocOpenPoolStepSpecAt]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (MallocngHeapPAt_imp fun _ _ _ _ ⟨h0a, h0s, hp, hs, hG⟩ => ?_)))
    unfold SMALL_POOL_ENTRY_PHYS POOL_PHYS_POT_MAX POOL_PHYS_RESERVE at hp
    unfold CLONE_WARMUP_SLOTS at hs
    unfold SmallClonePoolPred POOL_PHYS_POT_MAX POOL_PHYS_RESERVE POOL_SLOTS_WARMUP POOL_SLOTS_RESERVE
      poolPhysPot poolSlots64Pot
    have ha_eq : Common.PoolPotentialCoreClone.amortizedAllocPhys req = amortizedReqPhys req := rfl
    rw [ha_eq] at hp
    have hmul_sub : 64 * (sa - amortizedReqSlots req) ≤ 64 * sa - Common.PoolPotentialCoreClone.amortizedAllocSlots64 req := by
      rw [Nat.mul_sub_left_distrib]; omega
    exact ⟨h0a, h0s, by omega, by omega, hG⟩

theorem rdl_alloc_amortized_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) ctx
      (rdlAllocAmortizedSpec (SmallClonePoolHeap γ pl) (MallocngBlock γ) pa sa 4880) := by
  refine AbiCallOk.conseq ?_ (fun _ => ?_) (fun _ _ => ?_)
    (rdl_alloc_of_malloc_open64_ok hrdl hven (SmallClonePoolHeap γ pl pa sa)
      (fun req => SmallClonePoolHeap γ pl (pa - amortizedReqPhys req) (sa - amortizedReqSlots req))
      (MallocngBlock γ) (fun req => amortizedReqPhys req ≤ pa ∧ amortizedReqSlots req ≤ sa)
      (fun req h1 hmax ⟨hpa, hsa⟩ =>
        malloc_small_pool_req_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hm
          req pa sa h1 hmax hpa hsa))
  · exact Nat.le_refl 4880
  · dsimp only [rdlAllocAmortizedSpec]
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ Entails.rfl
  · exact Entails.rfl

theorem rust_alloc_amortized_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocAmortizedSpec (SmallClonePoolHeap γ pl) (MallocngBlock γ) pa sa 4880) := by
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  refine rust_alloc_shim_tail_jump26_sym_ok (targetSym := rdlAllocSym)
    hplR.sym_rust_alloc hshim (by decide) (by decide) (by decide) hplR.ven_rust_alloc ?_
  rw [hplR.sym_rdl_alloc]
  exact rdl_alloc_amortized_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hrdl hplR.ven_rdl_alloc hm pa sa

theorem rust_alloc_std_small_pool_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec (SmallClonePoolHeap γ pl) (MallocngBlock γ) pa sa 4880) :=
  rdl_alloc_std_of_amortized smallClonePoolHeap_mono
    (rust_alloc_amortized_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hplR hrt hm pa sa)

/-! ## 3. Pool-Level `<session_structure::Chain as Clone>::clone` Contracts (`0` Per-Chain Warmup) -/

theorem chain_clone_small_pool_rd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.atomAddr chainCloneAtom.id) ctx
      (amortizedChainCloneSpec (SmallClonePoolHeap γ pl) m.Block srcBlock sretPtr srcPtr dq ch
        physAvail slotsAvail m.mallocStackNeed) :=
  amortized_chain_clone_rd_ok (SmallClonePoolHeap γ pl) (MallocngBlock γ) 4880
    srcBlock sretPtr srcPtr dq ch physAvail slotsAvail hpl hctx hrt smallClonePoolHeap_mono
    (fun pa sa => rust_alloc_amortized_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hpl.runtime hrt hm pa sa)

theorem chain_clone_small_pool_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.atomAddr chainCloneAtom.id) ctx
      (amortizedChainCloneSpec (SmallClonePoolHeap γ pl) m.Block srcBlock sretPtr srcPtr dq ch
        physAvail slotsAvail m.mallocStackNeed) :=
  amortized_chain_clone_gen_ok (SmallClonePoolHeap γ pl) (MallocngBlock γ) 4880
    srcBlock sretPtr srcPtr dq ch physAvail slotsAvail hpl hctx hrt smallClonePoolHeap_mono
    (fun pa sa => rust_alloc_amortized_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hpl.runtime hrt hm pa sa)

theorem handshake_chain_clone_small_pool_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
      (amortizedProtoChainCloneSpec (SmallClonePoolHeap γ pl) m.Block srcBlock sretPtr srcPtr dq ch
        physAvail slotsAvail m.mallocStackNeed) :=
  amortized_handshake_chain_clone_gen_ok (SmallClonePoolHeap γ pl) (MallocngBlock γ) 4880
    srcBlock sretPtr srcPtr dq ch physAvail slotsAvail hpl hctx hrt smallClonePoolHeap_mono
    (fun pa sa => rust_alloc_amortized_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hpl.runtime hrt hm pa sa)

/-! ## 4. Standalone Entry Cost Helpers -/

@[expose] def standaloneChainEntryPhys (ch : ProtoChainData) : Nat :=
  amortizedProtoChainClonePhys ch + if ch.messageKeys.length = 0 then 0 else SMALL_POOL_ENTRY_PHYS

@[expose] def standaloneChainEntrySlots (ch : ProtoChainData) : Nat :=
  amortizedProtoChainCloneSlots ch + if ch.messageKeys.length = 0 then 0 else SMALL_POOL_ENTRY_SLOTS

end LibsignalBinary.Proofs.Cli.SmallClonePool
