/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Leaves.AllocDeps
public import VerifiedLibraries.Mallocng.Proofs.Deps
import VerifiedLibraries.MuslRust.Proofs.Leaves.AllocDepsAt

/-!
# Placement-Generic `MuslAllocVmaDepsIfaceAt` Builders (`VerifiedLibraries.Mallocng.Proofs.Gib2Bridge.MuslAllocDeps`)

Packages the 19 `MuslRust` leaf symbol/veneer placement obligations needed by `mallocng`
(`MuslAllocDepsPlacement`) and constructs `MuslAllocVmaDepsIfaceAt vg` and `MallocngDepsIfaceAt vg`
(at arbitrary `VaGranularity` or specialized to `.gib2`) without pulling in the full
`VerifiedLibraries.MuslRust` umbrella.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Gib2Bridge

open Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust VerifiedLibraries.Mallocng

public section

/-- Minimal 19-obligation `LinkPlacement` bundle for `MuslAllocVmaDepsIfaceAt` (independent of
    stdio/signal leaves needed only by Rust startup). Every field defaults to `by decide` so
    concrete linked ELF placements discharge `MuslAllocDepsPlacement pl` via `{}`. -/
structure MuslAllocDepsPlacement (pl : LinkPlacement) : Prop where
  sym_errno : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  sym_errno_alias : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  sym_lock : pl.symAddr "__lock" = pl.atomAddr lockAtom.id := by decide
  sym_unlock : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id := by decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id := by decide
  ndef_vw : pl.undefWeak "__vm_wait" = false := by decide
  sym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by decide
  sym_mmap : pl.symAddr "mmap" = pl.atomAddr mmapAtom.id := by decide
  sym_mprotect : pl.symAddr "mprotect" = pl.atomAddr mprotectAtom.id := by decide
  sym_munmap : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id := by decide
  sym_mremap : pl.symAddr "mremap" = pl.atomAddr mremapAtom.id := by decide
  ven_mmap_ret : pl.veneerAt mmapAtom.id 0x78 = none := by decide
  ven_mmap_vw : pl.veneerAt mmapAtom.id 0xac = none := by decide
  ven_mprotect_ret : pl.veneerAt mprotectAtom.id 0x3c = none := by decide
  ven_munmap_vw : pl.veneerAt munmapAtom.id 0x14 = none := by decide
  ven_munmap_ret : pl.veneerAt munmapAtom.id 0x28 = none := by decide
  ven_mremap_ret : pl.veneerAt mremapAtom.id 0x34 = none := by decide
  ven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by decide

/-- Construct `MuslAllocVmaDepsIfaceAt vg` from `MuslAllocDepsPlacement`. -/
def mkMuslAllocDepsAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslAllocDepsPlacement pl) :
    MuslAllocVmaDepsIfaceAt vg onExit pl :=
  muslAllocVmaDepsIfaceAt vg onExit pl
    hpl.sym_errno hpl.sym_errno_alias hpl.sym_lock hpl.sym_unlock hpl.sym_memcpy
    hpl.sym_vw hpl.ndef_vw hpl.sym_ret hpl.sym_mmap hpl.sym_mprotect hpl.sym_munmap hpl.sym_mremap
    hpl.ven_mmap_ret hpl.ven_mmap_vw hpl.ven_mprotect_ret hpl.ven_munmap_vw hpl.ven_munmap_ret
    hpl.ven_mremap_ret hpl.ven_syscall_ret_errno

@[simp] theorem mkMuslAllocDepsAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslAllocDepsPlacement pl) :
    (mkMuslAllocDepsAt vg onExit hpl).Ctx = MuslAllocDepsCtx pl :=
  muslAllocVmaDepsIfaceAt_ctx vg onExit pl

/-- Construct `MuslAllocVmaDepsIfaceAt .gib2` from `MuslAllocDepsPlacement`. -/
def mkMuslAllocDepsGib2 (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslAllocDepsPlacement pl) :
    MuslAllocVmaDepsIfaceAt .gib2 onExit pl :=
  mkMuslAllocDepsAt .gib2 onExit hpl

@[simp] theorem mkMuslAllocDepsGib2_ctx (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslAllocDepsPlacement pl) :
    (mkMuslAllocDepsGib2 onExit hpl).Ctx = MuslAllocDepsCtx pl :=
  mkMuslAllocDepsAt_ctx .gib2 onExit hpl

/-- Construct `MallocngDepsIfaceAt vg` from `MuslAllocDepsPlacement`. -/
def allocDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslAllocDepsPlacement pl) :
    MallocngDepsIfaceAt vg onExit pl :=
  MallocngDepsIfaceAt.ofMuslAllocVmaDeps (mkMuslAllocDepsAt vg onExit hpl)

@[simp] theorem allocDepsIfaceAt_ctx (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslAllocDepsPlacement pl) :
    (allocDepsIfaceAt vg onExit hpl).Ctx = MuslAllocDepsCtx pl := by
  unfold allocDepsIfaceAt
  rw [MallocngDepsIfaceAt.ofMuslAllocVmaDeps_ctx, mkMuslAllocDepsAt_ctx]

/-- Construct `MallocngDepsIfaceAt .gib2` from `MuslAllocDepsPlacement`. -/
def allocDepsIfaceGib2 (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslAllocDepsPlacement pl) :
    MallocngDepsIfaceAt .gib2 onExit pl :=
  allocDepsIfaceAt .gib2 onExit hpl

@[simp] theorem allocDepsIfaceGib2_ctx (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} (hpl : MuslAllocDepsPlacement pl) :
    (allocDepsIfaceGib2 onExit hpl).Ctx = MuslAllocDepsCtx pl :=
  allocDepsIfaceAt_ctx .gib2 onExit hpl

end

end VerifiedLibraries.Mallocng.Gib2Bridge
