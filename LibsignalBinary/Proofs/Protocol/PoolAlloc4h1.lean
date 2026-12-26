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
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6f -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4e -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4f -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProst9

/-!
# Pooled `P035` (`SignalMessage::try_from`) Budgets & Cost Bounds (`PoolAlloc4h1`)

Defines `SM_POOL_PHYS` (`32 MiB`), `SM_POOL_SLOTS` (`2,500`), and numeric stack/cost bounds
used by pooled `P035` (`SignalMessage::try_from`) and `P028` (`PreKeySignalMessage::try_from`)
instantiations over `AutoArm64W1S6DeserDefs.ProtoDeser4LoopIface` in
[LibsignalBinary](../../../README.md) —
Phase 2 (Subsystem Proofs).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4h1

open Arm64.Process (ProcessOutcome)
open AtomSep (GName)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (bytesMergeStepPhys)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (smPostPhys smSubStackNeed)

attribute [local irreducible] smSubStackNeed

/-! ## 1. Pooled `SignalMessage::try_from` Budgets & Stack/Cost Bounds -/

/-- Pooled physical memory budget for `P035` (`SignalMessage::try_from`, `32 MiB`). -/
@[expose] def SM_POOL_PHYS : Nat := 33554432

/-- Pooled `2 MiB` VMA slot budget for `P035` (`SignalMessage::try_from`, `2,500` slots). -/
@[expose] def SM_POOL_SLOTS : Nat := 2500

theorem smPostPhys_le_of_file_cap {n : Nat} (hn : n ≤ FILE_CAP) :
    smPostPhys n ≤ 6352896 := by
  have hfc : FILE_CAP = 2097152 := rfl
  have hpg : Arm64.Process.pageAlignUp (n + 20) = (n + 20 + 4095) / 4096 * 4096 := rfl
  unfold smPostPhys bytesMergeStepPhys
  rw [hpg]; rw [hfc] at hn
  have hlt : (n + 20 + 4095) / 4096 < 514 :=
    Nat.div_lt_of_lt_mul (by omega : n + 20 + 4095 < 4096 * 514)
  have hdiv : (n + 20 + 4095) / 4096 ≤ 513 := Nat.le_of_lt_succ hlt
  have hmul : (n + 20 + 4095) / 4096 * 4096 ≤ 2101248 :=
    Nat.le_trans (Nat.mul_le_mul_right 4096 hdiv) (by decide)
  exact Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.max_le.mpr ⟨by decide, Nat.add_le_add_right hmul 16384⟩))
    (by decide)

theorem mGib2_smSubStack_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    smSubStackNeed (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) =
      21760 := by
  unfold smSubStackNeed
  rw [VerifiedLibraries.Mallocng.mkMallocngIfaceGib2_mallocStackNeed,
      VerifiedLibraries.Mallocng.mkMallocngIfaceGib2_reallocStackNeed,
      VerifiedLibraries.Mallocng.mkMallocngIfaceGib2_freeStackNeed]

theorem m72_phys_le : mallocPhysCost 72 ≤ 1081344 := by
  unfold mallocPhysCost VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD; decide

theorem m128_phys_le : mallocPhysCost 128 ≤ 200000 := by
  unfold mallocPhysCost VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD; decide

theorem m72_slots_le : mallocSlotsCost 72 ≤ 32 := CodecsProst9.mallocSlotsCost_le_32 72

theorem m128_slots_le : mallocSlotsCost 128 ≤ 32 := CodecsProst9.mallocSlotsCost_le_32 128

end LibsignalBinary.Proofs.Protocol.PoolAlloc4h1
