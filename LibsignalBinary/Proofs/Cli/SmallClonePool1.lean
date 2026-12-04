/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.PoolPotentialCoreClone -- proof-setup: allow-public-import

/-!
# Amortized Small-Allocation `mallocng` Potential & Spec (`Cli.SmallClonePool1`)

Thin facade delegating the potential-conservation proofs to `Common.PoolPotentialCoreClone`
while preserving exact `@[expose]` definitions for `POOL_PHYS_POT_MAX`, `SMALL_POOL_ENTRY_*`,
`amortizedReqPhys/Slots`, and `rdlAllocAmortizedSpec` in [LibsignalBinary](../../../README.md) —
Phase 2 (Subsystem Proofs).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SmallClonePool1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Entails VaGranularity AbiSpec AbiCallOk ptsToUninit
  sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left)
open VerifiedLibraries.Mallocng (SlottedOpenStepAt Mmap63OpenStepAt)
open VerifiedLibraries.Mallocng.Pure (SlotStatus GroupDesc MallocngState MallocngStateInv
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost AllocSlotStepTrace)
open VerifiedLibraries.RustStd (rdlAllocSpec)
open LibsignalBinary.Proofs.Cli.RatchetDefs (amortizedVecClonePhys amortizedVecCloneSlots)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (isFreeSlot groupFreeSlots
  ZeroMaskNoFree zeroMaskNoFree_of_inv slottedChoice_le_5_of_le_64)
open LibsignalBinary.Proofs.Common.PoolPotentialCoreClone (clonePoolCredit cloneSlotCredit64
  clonePoolCredit_le cloneSlotCredit64_le)

export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (isFreeSlot groupFreeSlots ZeroMaskNoFree zeroMaskNoFree_of_inv slottedChoice_le_5_of_le_64)

/-! ## 1. Capped Slab-Pool Potential Functions & `rdlAllocAmortizedSpec` -/

@[expose] def POOL_PHYS_POT_MAX : Nat := 160000
@[expose] def POOL_PHYS_RESERVE : Nat := 135168
@[expose] def SMALL_POOL_WARMUP_PHYS : Nat := POOL_PHYS_POT_MAX
@[expose] def SMALL_POOL_ENTRY_PHYS : Nat := POOL_PHYS_POT_MAX + POOL_PHYS_RESERVE
@[expose] def POOL_SLOTS_WARMUP : Nat := 80
@[expose] def POOL_SLOTS_RESERVE : Nat := 32
@[expose] def SMALL_POOL_WARMUP_SLOTS : Nat := POOL_SLOTS_WARMUP
@[expose] def SMALL_POOL_ENTRY_SLOTS : Nat := POOL_SLOTS_WARMUP + POOL_SLOTS_RESERVE
@[expose] def amortizedReqPhys (req : Nat) : Nat :=
  if req = 0 then 0 else if req ≤ 64 then 2048 else mallocPhysCost req
@[expose] def amortizedReqSlots (req : Nat) : Nat :=
  if req = 0 then 0 else if req ≤ 64 then 1 else mallocSlotsCost req

theorem amortizedVecClonePhys_eq_req (bs : List (BitVec 8)) :
    amortizedVecClonePhys bs = amortizedReqPhys bs.length := rfl
theorem amortizedVecCloneSlots_eq_req (bs : List (BitVec 8)) :
    amortizedVecCloneSlots bs = amortizedReqSlots bs.length := rfl

theorem amortized_alloc_u8_pure {n pa sa : Nat} (hpos : 1 ≤ n) (hmax : n ≤ MAX_MALLOC_REQ)
    (hpa : amortizedReqPhys n ≤ pa) (hsa : amortizedReqSlots n ≤ sa) :
    1 ≤ (BitVec.ofNat 64 n).toNat ∧ (BitVec.ofNat 64 n).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 n).toNat ∧
      amortizedReqPhys (BitVec.ofNat 64 n).toNat ≤ pa ∧ amortizedReqSlots (BitVec.ofNat 64 n).toNat ≤ sa := by
  have htn : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by unfold MAX_MALLOC_REQ at hmax; omega)
  rw [htn, show (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 from rfl]
  exact ⟨hpos, hmax, by decide, hpos, hpa, hsa⟩

@[expose] def rdlAllocAmortizedSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat; let align := rb.x1.toNat
    ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      amortizedReqPhys req ≤ physAvail ∧ amortizedReqSlots req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat; let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗
    heap (physAvail - amortizedReqPhys req) (slotsAvail - amortizedReqSlots req)

@[simp] theorem rdlAllocAmortizedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa sn : Nat) :
    (rdlAllocAmortizedSpec heap block pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem rdlAllocAmortizedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa sn : Nat) :
    (rdlAllocAmortizedSpec heap block pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rdl_alloc_std_of_amortized {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {pa sa sn : Nat}
    (hmono : ∀ {pa' pa0 sa' sa0 : Nat}, pa' ≤ pa0 → sa' ≤ sa0 → heap pa0 sa0 ⊢ heap pa' sa')
    (ham : AbiCallOk onExit entry ctx (rdlAllocAmortizedSpec heap block pa sa sn)) :
    AbiCallOk onExit entry ctx (rdlAllocSpec heap block pa sa sn) :=
  LibsignalBinary.Proofs.Common.PoolPotentialCoreClone.rdl_alloc_std_of_amortized hmono ham

@[expose] def poolPhysPot (st : MallocngState) : Nat := clonePoolCredit st
@[expose] def poolSlots64Pot (st : MallocngState) : Nat := cloneSlotCredit64 st

theorem poolPhysPot_le_max (st : MallocngState) : poolPhysPot st ≤ POOL_PHYS_POT_MAX :=
  Nat.le_trans (clonePoolCredit_le st) (by decide)
theorem poolSlots64Pot_le_max (st : MallocngState) : poolSlots64Pot st ≤ 64 * POOL_SLOTS_WARMUP :=
  Nat.le_trans (cloneSlotCredit64_le st) (by decide)

end LibsignalBinary.Proofs.Cli.SmallClonePool1
