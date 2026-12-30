/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.VmWaitDecomp
import VerifiedLibraries.MuslRust.Generated.MremapVmWaitDecomp
import VerifiedLibraries.MuslRust.Generated.MunmapVmWaitDecomp

/-!
# MuslRust `__vm_wait` Dummy Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.VmWaitDummy`)

Verifies musl's 1-instruction `ret` weak `__vm_wait` atoms (`vm_waitAtom`, `mremap_vm_waitAtom`,
and `munmap_vm_waitAtom`) against `dummyNoopSpec` via ProofLib V5 (`MidProg`, `NoTpidr`) and
registers `@[fn_spec "__vm_wait"]`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust.Generated.VmWaitDecomp
open VerifiedLibraries.MuslRust.Generated.MremapVmWaitDecomp
open VerifiedLibraries.MuslRust.Generated.MunmapVmWaitDecomp

private def dummyNoopV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun _ => emp
  post := fun _ _ => emp

private theorem dummyNoop_abiCallOk {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc} {fn : V4Fn}
    (hCc : ccTable.lookup 0 = some cc)
    (hSig : callConvToCallSig? cc 0 .sysv = some (CallSig.c 0 0 0 .sysv))
    (hLower : ∀ envCtx : Arm64EnvCtx,
      Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc 0 .sysv fn)
    (hWp : ∀ (ext : Arm64EnvCtx) (args : List Val),
      emp ⊢ wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty 0 { fn, cc := 0 }) ext
        { tlsBase := 0#64 } (fun out _ => onExit out) 0 0 args (fun _ => emp)) :
    AbiCallOk onExit entry ctx dummyNoopSpec := by
  let ext := Arm64EnvCtx.empty (fun _ => entry) ccTable
  have hOk := abiCallOk_of_singleMidFn_noTpidr (ext := ext) (stackOf := fun _ => 0)
    (sym := 0) (ccId := 0) (spec := dummyNoopV4Spec)
    (fun _ _ _ _ _ hCall => nomatch hCall)
    hCc hSig
    (fun envCtx _ _ _ _ => hLower envCtx)
    (hWp ext)
  exact AbiCallOk.conseq (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk

public section

/-- `vm_waitAtom` (`⟨"mmap", 3⟩`) satisfies `dummyNoopSpec`. -/
theorem vm_wait_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr vm_waitAtom.id) (CodeAtomLoaded vm_waitAtom pl) dummyNoopSpec :=
  dummyNoop_abiCallOk (ccTable := vmWait_ccTable) (by decide) rfl
    (fun envCtx => vmWait_lowerSound onExit pl _ envCtx (Entails.refl _)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by cases hr)))
    (fun _ _ => by prog_inline; intro ab _; prog_steps; exact Entails.refl _)

/-- `mremap_vm_waitAtom` (`⟨"mremap", 3⟩`) satisfies `dummyNoopSpec`. -/
theorem mremap_vm_wait_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr mremap_vm_waitAtom.id) (CodeAtomLoaded mremap_vm_waitAtom pl)
      dummyNoopSpec :=
  dummyNoop_abiCallOk (ccTable := mremapVmWait_ccTable) (by decide) rfl
    (fun envCtx => mremapVmWait_lowerSound onExit pl _ envCtx (Entails.refl _)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by cases hr)))
    (fun _ _ => by prog_inline; intro ab _; prog_steps; exact Entails.refl _)

/-- `munmap_vm_waitAtom` (`⟨"munmap", 3⟩`) satisfies `dummyNoopSpec`. -/
theorem munmap_vm_wait_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr munmap_vm_waitAtom.id) (CodeAtomLoaded munmap_vm_waitAtom pl)
      dummyNoopSpec :=
  dummyNoop_abiCallOk (ccTable := munmapVmWait_ccTable) (by decide) rfl
    (fun envCtx => munmapVmWait_lowerSound onExit pl _ envCtx (Entails.refl _)
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by cases hr)))
    (fun _ _ => by prog_inline; intro ab _; prog_steps; exact Entails.refl _)

@[fn_spec "__vm_wait"]
theorem vm_wait_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id) :
    AbiCallOk onExit (pl.symAddr "__vm_wait") (CodeAtomLoaded vm_waitAtom pl) dummyNoopSpec := by
  rw [hsym]
  exact vm_wait_atom_ok onExit pl

end -- public section

end VerifiedLibraries.MuslRust
