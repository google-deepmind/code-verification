/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.CxxAbi.Proofs.Vtable
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Arm64.ABI.DeriveFnSpecs
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.Solve
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import VerifiedLibraries.Libcxx.Generated.SharedCountDtorD2Decomp
import VerifiedLibraries.Libcxx.Generated.SharedCountDtorD0Decomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountDtorD0Decomp
import VerifiedLibraries.Libcxx.Generated.SharedCountAddSharedDecomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountAddSharedDecomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountAddWeakDecomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountGetDeleterDecomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountLockDecomp
import VerifiedLibraries.Libcxx.Generated.StdAlignDecomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountReleaseWeakDecomp
import VerifiedLibraries.Libcxx.Generated.SharedCountReleaseSharedDecomp
import VerifiedLibraries.Libcxx.Generated.SharedWeakCountReleaseSharedDecomp

set_option autoImplicit false

/-!
# LLVM `libc++` Control-Block & Alignment Runtime Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.SharedCount`)

Placement-generic ProofLib V5 Tier 0 (`MidProg`) proofs for all 12 `memory.cpp` runtime atoms in
`VerifiedLibraries.Libcxx.Generated.LibcxxAtoms` (compiled single-threaded with
`-D_LIBCPP_HAS_NO_THREADS -fno-exceptions -fno-rtti`):

1. `~__shared_count()` D2/D1 & `~__shared_weak_count()` D2/D1 (`std_1_shared_count_shared_countAtom`)
   and unreachable deleting destructors D0 (`memory_std_1_shared_count_shared_countAtom`,
   `std_1_shared_weak_count_shared_weak_countAtom`)
2. `__shared_count::__add_shared()` (`std_1_shared_count_add_sharedAtom`)
3. `__shared_weak_count::__add_shared()` (`std_1_shared_weak_count_add_sharedAtom`)
4. `__shared_weak_count::__add_weak()` (`std_1_shared_weak_count_add_weakAtom`)
5. `__shared_weak_count::__get_deleter()` (`std_1_shared_weak_count_get_deleterAtom`)
6. `__shared_weak_count::lock()` (`std_1_shared_weak_count_lockAtom`)
7. `__shared_weak_count::__release_weak()` (`std_1_shared_weak_count_release_weakAtom`)
8. `__shared_count::__release_shared()` (`std_1_shared_count_release_sharedAtom`) &
   `__shared_weak_count::__release_shared()` (`std_1_shared_weak_count_release_sharedAtom`)
9. `std::__1::align()` (`std_1_alignAtom`)
-/

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 VerifiedLibraries.CxxAbi
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Generated.SharedCountDtorD2Decomp
open VerifiedLibraries.Libcxx.Generated.SharedCountDtorD0Decomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountDtorD0Decomp
open VerifiedLibraries.Libcxx.Generated.SharedCountAddSharedDecomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountAddSharedDecomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountAddWeakDecomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountGetDeleterDecomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountLockDecomp
open VerifiedLibraries.Libcxx.Generated.StdAlignDecomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountReleaseWeakDecomp
open VerifiedLibraries.Libcxx.Generated.SharedCountReleaseSharedDecomp
open VerifiedLibraries.Libcxx.Generated.SharedWeakCountReleaseSharedDecomp

/-! ## Internal Helpers -/

private theorem codeAtomLoaded_veneers_noRelocs {atom : CodeAtom} {pl : LinkPlacement}
    (hNoRel : atom.relocs = []) :
    CodeAtomLoaded atom pl ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_perm : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded atom pl ∗ emp)
    (Entails.trans (sepConj_elim_right _ _) (atomVeneersLoaded_of_noRelocs hNoRel))

public section

/-! ## Shared Virtual-Callback Helper -/

/-- AAPCS64 contract for a `void` virtual member function taking `this` in `x0`
    (such as `__on_zero_shared` at vtable slot `2` or `__on_zero_shared_weak` at slot `4`). -/
@[expose] def cxxVoidThisMethodSpec (stackNeed : Nat)
    (pre post : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => pre rb.x0
  post := fun rb _ => post rb.x0

#derive_abi_frames cxxVoidThisMethodSpec

end

private abbrev cxxVoidThisMethodV4Spec (ccId : CallConvId) (pre post : BitVec 64 → SepProp) :
    V4CallSpec SepProp :=
  mkV4GprSpec ccId 1 0
    (fun xs => match xs with | [p] => pre p | _ => ⌜False⌝)
    (fun xs _ => match xs with | [p] => post p | _ => ⌜False⌝)

private theorem fnSpecAt_of_cxxVoidThisMethod {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId : CallConvId} {stackNeed : Nat}
    {pre post : BitVec 64 → SepProp}
    (hOk : AbiCallOk onExit entry ctx (cxxVoidThisMethodSpec stackNeed pre post)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 1 0 stackNeed .sysv)
        (cxxVoidThisMethodV4Spec ccId pre post)) :=
  FnSpecAt.ofAbiCallOk (ccId := ccId) (nArgs := 1) (nRets := 0) (Nat.le_refl stackNeed)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk

/-! ## 1. Base & Deleting Destructors (`~__shared_count`, `~__shared_weak_count`) -/

private theorem sharedCountDtorD2_cc_eq :
    sharedCountDtorD2_cc = aapcs64CallConv 0 0 0 0 false := by decide
private theorem sharedCountDtorD2_lk0 :
    sharedCountDtorD2_ccTable.lookup 0 = some (aapcs64CallConv 0 0 0 0 false) := by decide
private theorem sharedCountDtorD2_sn_eq :
    sharedCountDtorD2_hints.frameSize + sharedCountDtorD2_hints.maxCalleeStack = 0 := by decide

private theorem sharedCountDtorD0_cc_eq :
    sharedCountDtorD0_cc = aapcs64CallConv 0 0 0 0 false := by decide
private theorem sharedCountDtorD0_lk0 :
    sharedCountDtorD0_ccTable.lookup 0 = some (aapcs64CallConv 0 0 0 0 false) := by decide
private theorem sharedCountDtorD0_sn_eq :
    sharedCountDtorD0_hints.frameSize + sharedCountDtorD0_hints.maxCalleeStack = 0 := by decide

private theorem sharedWeakCountDtorD0_cc_eq :
    sharedWeakCountDtorD0_cc = aapcs64CallConv 0 0 0 0 false := by decide
private theorem sharedWeakCountDtorD0_lk0 :
    sharedWeakCountDtorD0_ccTable.lookup 0 = some (aapcs64CallConv 0 0 0 0 false) := by decide
private theorem sharedWeakCountDtorD0_sn_eq :
    sharedWeakCountDtorD0_hints.frameSize + sharedWeakCountDtorD0_hints.maxCalleeStack = 0 := by decide

public section

/-- AAPCS64 contract for base/complete destructors `~__shared_count()` / `~__shared_weak_count()`
    (`stackNeed := 0`): immediate `ret` no-op. -/
@[expose] def sharedCountDtorD2Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames sharedCountDtorD2Spec

/-- `std_1_shared_count_shared_countAtom` satisfies `sharedCountDtorD2Spec`. -/
theorem shared_count_dtor_d2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_count_shared_countAtom.id)
      (CodeAtomLoaded std_1_shared_count_shared_countAtom pl)
      sharedCountDtorD2Spec := by
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl.atomAddr std_1_shared_count_shared_countAtom.id)
      sharedCountDtorD2_ccTable
  have hLinked : Arm64ProgLinked onExit
      (CodeAtomLoaded std_1_shared_count_shared_countAtom pl)
      (MidProg.add MidProg.empty 0 { fn := sharedCountDtorD2_l2, cc := 0 })
      ext (fun _ => 0) .sysv :=
    arm64ProgLinked_single
      (arm64ExtSound_empty (onExit := onExit) (flavor := .sysv) _ _ _)
      sharedCountDtorD2_lk0
      fun envCtx _ _ _ _ => by
        simpa [sharedCountDtorD2_cc_eq, sharedCountDtorD2_sn_eq, ext, Arm64EnvCtx.empty] using
          sharedCountDtorD2_lowerSound onExit pl
            (CodeAtomLoaded std_1_shared_count_shared_countAtom pl) envCtx
            (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  change AbiCallOk onExit (ext.symAddr 0) _ _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 0) (nRets := 0)
    hLinked sharedCountDtorD2_lk0 (Nat.le_refl 0)
    (fun _ => emp) (fun _ _ => emp)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  rcases xs with _ | _ <;> try simp at hLen
  dsimp only [List.map]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  prog_inline; intro ab _; prog_steps
  dsimp only [matchGprList]
  exact Entails.refl _

#derive_fn_specs sym "_ZNSt3__114__shared_countD2Ev" from shared_count_dtor_d2_atom_ok as shared_count_dtor_d2_sym_ok
#derive_fn_specs sym "_ZNSt3__114__shared_countD1Ev" from shared_count_dtor_d2_atom_ok as shared_count_dtor_d1_sym_ok
#derive_fn_specs sym "_ZNSt3__119__shared_weak_countD2Ev" from shared_count_dtor_d2_atom_ok as shared_weak_count_dtor_d2_sym_ok
#derive_fn_specs sym "_ZNSt3__119__shared_weak_countD1Ev" from shared_count_dtor_d2_atom_ok as shared_weak_count_dtor_d1_sym_ok

/-- AAPCS64 contract for unreachable abstract-base deleting destructors (`brk #0x1`). -/
@[expose] def sharedCountDtorD0Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => ⌜False⌝
  post := fun _ _ => ⌜False⌝

#derive_abi_frames sharedCountDtorD0Spec

/-- `memory_std_1_shared_count_shared_countAtom` (`__shared_count::~__shared_count()` D0,
    `brk #0x1`) satisfies `sharedCountDtorD0Spec`. -/
theorem shared_count_dtor_d0_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr memory_std_1_shared_count_shared_countAtom.id)
      (CodeAtomLoaded memory_std_1_shared_count_shared_countAtom pl)
      sharedCountDtorD0Spec := by
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl.atomAddr memory_std_1_shared_count_shared_countAtom.id)
      sharedCountDtorD0_ccTable
  have hLinked : Arm64ProgLinked onExit
      (CodeAtomLoaded memory_std_1_shared_count_shared_countAtom pl)
      (MidProg.add MidProg.empty 0 { fn := sharedCountDtorD0_l2, cc := 0 })
      ext (fun _ => 0) .sysv :=
    arm64ProgLinked_single
      (arm64ExtSound_empty (onExit := onExit) (flavor := .sysv) _ _ _)
      sharedCountDtorD0_lk0
      fun envCtx _ _ _ _ => by
        simpa [sharedCountDtorD0_cc_eq, sharedCountDtorD0_sn_eq, ext, Arm64EnvCtx.empty] using
          sharedCountDtorD0_lowerSound onExit pl
            (CodeAtomLoaded memory_std_1_shared_count_shared_countAtom pl) envCtx
            (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  change AbiCallOk onExit (ext.symAddr 0) _ _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 0) (nRets := 0)
    hLinked sharedCountDtorD0_lk0 (Nat.le_refl 0)
    (fun _ => ⌜False⌝) (fun _ _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun _ _ => ?_
  exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)

#derive_fn_specs sym "_ZNSt3__114__shared_countD0Ev" from shared_count_dtor_d0_atom_ok as shared_count_dtor_d0_sym_ok

/-- `std_1_shared_weak_count_shared_weak_countAtom` (`__shared_weak_count::~__shared_weak_count()`
    D0, `brk #0x1`) satisfies `sharedCountDtorD0Spec`. -/
theorem shared_weak_count_dtor_d0_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_shared_weak_countAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_shared_weak_countAtom pl)
      sharedCountDtorD0Spec := by
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl.atomAddr std_1_shared_weak_count_shared_weak_countAtom.id)
      sharedWeakCountDtorD0_ccTable
  have hLinked : Arm64ProgLinked onExit
      (CodeAtomLoaded std_1_shared_weak_count_shared_weak_countAtom pl)
      (MidProg.add MidProg.empty 0 { fn := sharedWeakCountDtorD0_l2, cc := 0 })
      ext (fun _ => 0) .sysv :=
    arm64ProgLinked_single
      (arm64ExtSound_empty (onExit := onExit) (flavor := .sysv) _ _ _)
      sharedWeakCountDtorD0_lk0
      fun envCtx _ _ _ _ => by
        simpa [sharedWeakCountDtorD0_cc_eq, sharedWeakCountDtorD0_sn_eq, ext, Arm64EnvCtx.empty] using
          sharedWeakCountDtorD0_lowerSound onExit pl
            (CodeAtomLoaded std_1_shared_weak_count_shared_weak_countAtom pl) envCtx
            (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  change AbiCallOk onExit (ext.symAddr 0) _ _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 0) (nRets := 0)
    hLinked sharedWeakCountDtorD0_lk0 (Nat.le_refl 0)
    (fun _ => ⌜False⌝) (fun _ _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun _ _ => ?_
  exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)

#derive_fn_specs sym "_ZNSt3__119__shared_weak_countD0Ev" from shared_weak_count_dtor_d0_atom_ok as shared_weak_count_dtor_d0_sym_ok

end

/-! ## 2 & 3. `__shared_count::__add_shared()` & `__shared_weak_count::__add_shared()` -/

private theorem sharedCountAddShared_cc_eq :
    sharedCountAddShared_cc = aapcs64CallConv 1 0 0 0 false := by decide
private theorem sharedCountAddShared_lk0 :
    sharedCountAddShared_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide
private theorem sharedCountAddShared_sn_eq :
    sharedCountAddShared_hints.frameSize + sharedCountAddShared_hints.maxCalleeStack = 0 := by decide

private theorem sharedWeakCountAddShared_cc_eq :
    sharedWeakCountAddShared_cc = aapcs64CallConv 1 0 0 0 false := by decide
private theorem sharedWeakCountAddShared_lk0 :
    sharedWeakCountAddShared_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide
private theorem sharedWeakCountAddShared_sn_eq :
    sharedWeakCountAddShared_hints.frameSize + sharedWeakCountAddShared_hints.maxCalleeStack = 0 := by decide

private theorem sharedWeakCountAddWeak_cc_eq :
    sharedWeakCountAddWeak_cc = aapcs64CallConv 1 0 0 0 false := by decide
private theorem sharedWeakCountAddWeak_lk0 :
    sharedWeakCountAddWeak_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide
private theorem sharedWeakCountAddWeak_sn_eq :
    sharedWeakCountAddWeak_hints.frameSize + sharedWeakCountAddWeak_hints.maxCalleeStack = 0 := by decide

private theorem addField_v5_ok {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc} {fn : V4Fn}
    (off v : BitVec 64)
    (hLk0 : ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false))
    (hLower : ∀ envCtx : Arm64EnvCtx,
      Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx
        (aapcs64CallConv 1 0 0 0 false) 0 .sysv fn)
    (hWp : ∀ p : BitVec 64,
      ptsToU64 (p + off) .full v ⊢
        wpProgCall arm64V4Arch .erased
          (MidProg.add MidProg.empty 0 { fn := fn, cc := 0 })
          (Arm64EnvCtx.empty (fun _ => entry) ccTable)
          { tlsBase := 0#64 } (fun o _ => onExit o) 0 0 [.int .w64 p]
          (fun rets => matchGprList 0 rets fun _ => ptsToU64 (p + off) .full (v + 1#64))) :
    AbiCallOk onExit entry ctx
      { stackNeed := 0
        pre := fun rb => ptsToU64 (rb.x0 + off) .full v
        post := fun rb _ => ptsToU64 (rb.x0 + off) .full (v + 1#64) } := by
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => entry) ccTable
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 0 { fn := fn, cc := 0 }) ext (fun _ => 0) .sysv :=
    arm64ProgLinked_single
      (arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv) _ _ _)
      hLk0 fun envCtx _ _ _ _ => by simpa [ext, Arm64EnvCtx.empty] using hLower envCtx
  change AbiCallOk onExit (ext.symAddr 0) ctx _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 1) (nRets := 0)
    hLinked hLk0 (Nat.le_refl 0)
    (fun xs => match xs with | [p] => ptsToU64 (p + off) .full v | _ => ⌜False⌝)
    (fun xs _ => match xs with | [p] => ptsToU64 (p + off) .full (v + 1#64) | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  rcases xs with _ | ⟨p, _ | _⟩ <;> try simp at hLen
  dsimp only [List.map]
  exact Entails.trans (sepConj_elim_right ctx _) (hWp p)

public section

/-- AAPCS64 contract for single-threaded `__add_shared()` (`stackNeed := 0`):
    increments `__shared_owners_` at `[x0, #8]` by `1#64`. -/
@[expose] def sharedCountAddSharedSpec (sharedOwners : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 (rb.x0 + 8#64) .full sharedOwners
  post := fun rb _ => ptsToU64 (rb.x0 + 8#64) .full (sharedOwners + 1#64)

#derive_abi_frames sharedCountAddSharedSpec

/-- `std_1_shared_count_add_sharedAtom` satisfies `sharedCountAddSharedSpec`. -/
theorem shared_count_add_shared_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sharedOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_count_add_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_count_add_sharedAtom pl)
      (sharedCountAddSharedSpec sharedOwners) := by
  refine addField_v5_ok 8#64 sharedOwners sharedCountAddShared_lk0
    (fun envCtx => by
      simpa [sharedCountAddShared_cc_eq, sharedCountAddShared_sn_eq] using
        sharedCountAddShared_lowerSound onExit pl
          (CodeAtomLoaded std_1_shared_count_add_sharedAtom pl) envCtx
          (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl))
    fun p => ?_
  prog_inline; intro ab _; prog_steps
  dsimp only [matchGprList]
  change ptsToU64 _ .full _ ∗ emp ⊢ _
  sep_perm

#derive_fn_specs sym "_ZNSt3__114__shared_count12__add_sharedEv" from shared_count_add_shared_atom_ok as shared_count_add_shared_sym_ok

/-- `std_1_shared_weak_count_add_sharedAtom` satisfies `sharedCountAddSharedSpec`. -/
theorem shared_weak_count_add_shared_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sharedOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_add_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_add_sharedAtom pl)
      (sharedCountAddSharedSpec sharedOwners) := by
  refine addField_v5_ok 8#64 sharedOwners sharedWeakCountAddShared_lk0
    (fun envCtx => by
      simpa [sharedWeakCountAddShared_cc_eq, sharedWeakCountAddShared_sn_eq] using
        sharedWeakCountAddShared_lowerSound onExit pl
          (CodeAtomLoaded std_1_shared_weak_count_add_sharedAtom pl) envCtx
          (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl))
    fun p => ?_
  prog_inline; intro ab _; prog_steps
  dsimp only [matchGprList]
  change ptsToU64 _ .full _ ∗ emp ⊢ _
  sep_perm

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count12__add_sharedEv" from shared_weak_count_add_shared_atom_ok as shared_weak_count_add_shared_sym_ok

/-! ## 4. `__shared_weak_count::__add_weak()` -/

/-- AAPCS64 contract for single-threaded `__shared_weak_count::__add_weak()` (`stackNeed := 0`):
    increments `__shared_weak_owners_` at `[x0, #16]` by `1#64`. -/
@[expose] def sharedWeakCountAddWeakSpec (weakOwners : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 (rb.x0 + 16#64) .full weakOwners
  post := fun rb _ => ptsToU64 (rb.x0 + 16#64) .full (weakOwners + 1#64)

#derive_abi_frames sharedWeakCountAddWeakSpec

/-- `std_1_shared_weak_count_add_weakAtom` satisfies `sharedWeakCountAddWeakSpec`. -/
theorem shared_weak_count_add_weak_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (weakOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_add_weakAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_add_weakAtom pl)
      (sharedWeakCountAddWeakSpec weakOwners) := by
  refine addField_v5_ok 16#64 weakOwners sharedWeakCountAddWeak_lk0
    (fun envCtx => by
      simpa [sharedWeakCountAddWeak_cc_eq, sharedWeakCountAddWeak_sn_eq] using
        sharedWeakCountAddWeak_lowerSound onExit pl
          (CodeAtomLoaded std_1_shared_weak_count_add_weakAtom pl) envCtx
          (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl))
    fun p => ?_
  prog_inline; intro ab _; prog_steps
  dsimp only [matchGprList]
  change ptsToU64 _ .full _ ∗ emp ⊢ _
  sep_perm

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count10__add_weakEv" from shared_weak_count_add_weak_atom_ok as shared_weak_count_add_weak_sym_ok

end

/-! ## 5. `__shared_weak_count::__get_deleter()` -/

private theorem sharedWeakCountGetDeleter_cc_eq :
    sharedWeakCountGetDeleter_cc = aapcs64CallConv 1 1 0 0 false := by decide
private theorem sharedWeakCountGetDeleter_lk0 :
    sharedWeakCountGetDeleter_ccTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := by decide
private theorem sharedWeakCountGetDeleter_sn_eq :
    sharedWeakCountGetDeleter_hints.frameSize + sharedWeakCountGetDeleter_hints.maxCalleeStack = 0 := by decide

public section

/-- AAPCS64 contract for `__shared_weak_count::__get_deleter(const type_info&)` (`stackNeed := 0`):
    returns `nullptr` (`0#64`) without touching memory. -/
@[expose] def sharedWeakCountGetDeleterSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames sharedWeakCountGetDeleterSpec

/-- `std_1_shared_weak_count_get_deleterAtom` satisfies `sharedWeakCountGetDeleterSpec`. -/
theorem shared_weak_count_get_deleter_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_get_deleterAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_get_deleterAtom pl)
      sharedWeakCountGetDeleterSpec := by
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl.atomAddr std_1_shared_weak_count_get_deleterAtom.id)
      sharedWeakCountGetDeleter_ccTable
  have hLinked : Arm64ProgLinked onExit
      (CodeAtomLoaded std_1_shared_weak_count_get_deleterAtom pl)
      (MidProg.add MidProg.empty 0 { fn := sharedWeakCountGetDeleter_l2, cc := 0 })
      ext (fun _ => 0) .sysv :=
    arm64ProgLinked_single
      (arm64ExtSound_empty (onExit := onExit) (flavor := .sysv) _ _ _)
      sharedWeakCountGetDeleter_lk0
      fun envCtx _ _ _ _ => by
        simpa [sharedWeakCountGetDeleter_cc_eq, sharedWeakCountGetDeleter_sn_eq, ext,
          Arm64EnvCtx.empty] using
          sharedWeakCountGetDeleter_lowerSound onExit pl
            (CodeAtomLoaded std_1_shared_weak_count_get_deleterAtom pl) envCtx
            (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  change AbiCallOk onExit (ext.symAddr 0) _ _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 1) (nRets := 1)
    hLinked sharedWeakCountGetDeleter_lk0 (Nat.le_refl 0)
    (fun _ => emp)
    (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  rcases xs with _ | ⟨_, _ | _⟩ <;> try simp at hLen
  dsimp only [List.map]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  prog_inline; intro ab _; prog_steps
  dsimp only [matchGprList]
  exact pure_intro rfl

#derive_fn_specs sym "_ZNKSt3__119__shared_weak_count13__get_deleterERKSt9type_info" from shared_weak_count_get_deleter_atom_ok as shared_weak_count_get_deleter_sym_ok

end

/-! ## 6. `__shared_weak_count::lock()` -/

private theorem sharedWeakCountLock_cc_eq :
    sharedWeakCountLock_cc = aapcs64CallConv 1 1 0 0 false := by decide
private theorem sharedWeakCountLock_lk0 :
    sharedWeakCountLock_ccTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := by decide
private theorem sharedWeakCountLock_sn_eq :
    sharedWeakCountLock_hints.frameSize + sharedWeakCountLock_hints.maxCalleeStack = 0 := by decide

public section

/-- AAPCS64 contract for single-threaded `__shared_weak_count::lock()` (`stackNeed := 0`):
    if `__shared_owners_ = -1#64` (expired), leaves `__shared_owners_` unchanged and returns `0#64`;
    otherwise increments `__shared_owners_` by `1#64` and returns `this` (`rb.x0`). -/
@[expose] def sharedWeakCountLockSpec (sharedOwners : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 (rb.x0 + 8#64) .full sharedOwners
  post := fun rb rb' =>
    ⌜rb'.x0 = (if sharedOwners = (-1#64) then 0#64 else rb.x0)⌝ ∗
    ptsToU64 (rb.x0 + 8#64) .full
      (if sharedOwners = (-1#64) then sharedOwners else sharedOwners + 1#64)

#derive_abi_frames sharedWeakCountLockSpec

/-- `std_1_shared_weak_count_lockAtom` satisfies `sharedWeakCountLockSpec`. -/
theorem shared_weak_count_lock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sharedOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_lockAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_lockAtom pl)
      (sharedWeakCountLockSpec sharedOwners) := by
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl.atomAddr std_1_shared_weak_count_lockAtom.id)
      sharedWeakCountLock_ccTable
  have hLinked : Arm64ProgLinked onExit
      (CodeAtomLoaded std_1_shared_weak_count_lockAtom pl)
      (MidProg.add MidProg.empty 0 { fn := sharedWeakCountLock_l2, cc := 0 })
      ext (fun _ => 0) .sysv :=
    arm64ProgLinked_single
      (arm64ExtSound_empty (onExit := onExit) (flavor := .sysv) _ _ _)
      sharedWeakCountLock_lk0
      fun envCtx _ _ _ _ => by
        simpa [sharedWeakCountLock_cc_eq, sharedWeakCountLock_sn_eq, ext, Arm64EnvCtx.empty] using
          sharedWeakCountLock_lowerSound onExit pl
            (CodeAtomLoaded std_1_shared_weak_count_lockAtom pl) envCtx
            (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  change AbiCallOk onExit (ext.symAddr 0) _ _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 1) (nRets := 1)
    hLinked sharedWeakCountLock_lk0 (Nat.le_refl 0)
    (fun xs => match xs with | [p] => ptsToU64 (p + 8#64) .full sharedOwners | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [p], [r0] =>
          ⌜r0 = (if sharedOwners = (-1#64) then 0#64 else p)⌝ ∗
          ptsToU64 (p + 8#64) .full
            (if sharedOwners = (-1#64) then sharedOwners else sharedOwners + 1#64)
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  rcases xs with _ | ⟨p, _ | _⟩ <;> try simp at hLen
  dsimp only [List.map]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  prog_inline; intro ab _; prog_steps
  prog_branch
  · rename_i hBr
    prog_steps
    have hneg1 : sharedOwners = (-1#64) := by
      have h0 : sharedOwners + 1#64 = 0#64 := beq_iff_eq.mp hBr
      bv_omega
    subst hneg1
    dsimp only [matchGprList]
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  · rename_i hBr
    prog_steps
    have hne : sharedOwners ≠ (-1#64) := by
      intro h; subst h; simp at hBr
    dsimp only [matchGprList]
    simp only [hne, ↓reduceIte]
    change ptsToU64 _ .full _ ∗ emp ⊢ _
    exact pure_sepConj_intro_left trivial (by sep_perm)

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count4lockEv" from shared_weak_count_lock_atom_ok as shared_weak_count_lock_sym_ok

end

/-! ## 7. `__shared_weak_count::__release_weak()` -/

private theorem sharedWeakCountReleaseWeak_cc_eq :
    sharedWeakCountReleaseWeak_cc = aapcs64CallConv 1 0 0 0 false := by decide
private theorem sharedWeakCountReleaseWeak_lk0 :
    sharedWeakCountReleaseWeak_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem sharedWeakCountReleaseWeak_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_shared_weak_count_release_weakAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded std_1_shared_weak_count_release_weakAtom pl)
    (hIndCalls : ∀ (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd targetPc 0 spec →
      ∃ (indStack : Nat),
        indStack ≤ maxCalleeStack ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (V4CallSpec.toCallSpec (CallSig.c 1 0 indStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr std_1_shared_weak_count_release_weakAtom.id)
      ctx envCtx sharedWeakCountReleaseWeak_cc maxCalleeStack .sysv
      sharedWeakCountReleaseWeak_l2 := by
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
    std_1_shared_weak_count_release_weakAtom pl ctx sharedWeakCountReleaseWeak_ccTable
    sharedWeakCountReleaseWeak_cc sharedWeakCountReleaseWeak_hints sharedWeakCountReleaseWeak_l1
    envCtx maxCalleeStack (fun _ => 0) rfl (fun _ h => h) hCode hVen
    sharedWeakCountReleaseWeak_atom_ok sharedWeakCountReleaseWeak_no_tpidr
    (by intro _ h; cases h)
    (by intro _ _ _ _ h; cases h)
    (by intro _ h; cases h)
    (by
      intro desc calleeCc targetPc spec hMem hCc hCall
      simp only [sharedWeakCountReleaseWeak_hints, List.mem_singleton] at hMem
      subst hMem
      have hLu : sharedWeakCountReleaseWeak_ccTable.lookup 0 =
          some sharedWeakCountReleaseWeak_cc := rfl
      rw [hLu] at hCc
      injection hCc with hCc
      subst hCc
      obtain ⟨indStack, hLe, hFn⟩ := hIndCalls targetPc spec hCall
      exact ⟨indStack, CallSig.c 1 0 indStack .sysv,
        by simpa [sharedWeakCountReleaseWeak_hints] using hLe, rfl, hFn⟩)
  have hRef := ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
    (inferInstance : SepPersistent ctx) sharedWeakCountReleaseWeak_l1 L2Hints.default
    (by simp [RodataCtxOk, L2Hints.default])
    (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
  have hL2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (fnHi := sharedWeakCountReleaseWeak_l2) (fnLo := sharedWeakCountReleaseWeak_l1) rfl
    (Entails.refl _) hRef hLower1).forget
  simpa [sharedWeakCountReleaseWeak_hints] using hL2

public section

/-- AAPCS64 contract for single-threaded `__shared_weak_count::__release_weak()`:
    when `weakOwners ≠ 0#64`, decrements `__shared_weak_owners_` at `[x0, #16]` (`stackNeed := 0`);
    when `weakOwners = 0#64`, tail-calls virtual `__on_zero_shared_weak()` at vtable slot `4`
    (`[vtable, #32]`) transferring `[x0]` (`vptr`), `[x0, #16]` (`0#64`), and `extraPre x0`. -/
@[expose] def sharedWeakCountReleaseWeakSpec
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (weakOwners : BitVec 64)
    (onZeroWeakStack : Nat) (extraPre zeroWeakPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := if weakOwners = 0#64 then onZeroWeakStack else 0
  pre := fun rb =>
    ptsToU64 (rb.x0 + 16#64) .full weakOwners ∗
    (if weakOwners = 0#64 then ptsToU64 rb.x0 dqVptr vtablePtr ∗ extraPre rb.x0 else emp)
  post := fun rb _ =>
    if weakOwners = 0#64 then
      zeroWeakPost rb.x0
    else
      ptsToU64 (rb.x0 + 16#64) .full (weakOwners - 1#64)

#derive_abi_frames sharedWeakCountReleaseWeakSpec

/-- `std_1_shared_weak_count_release_weakAtom` satisfies `sharedWeakCountReleaseWeakSpec`,
    lifting any virtual-method contract for `__on_zero_shared_weak` at vtable slot `4`. -/
theorem shared_weak_count_release_weak_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (weakOwners : BitVec 64) (onZeroWeakStack : Nat)
    (extraPre zeroWeakPost : BitVec 64 → SepProp)
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (hslot4 : 4 < slots.length)
    (honZeroWeak : AbiCallOk onExit (slots[4]'hslot4) vctx
      (cxxVoidThisMethodSpec onZeroWeakStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗ extraPre p)
        zeroWeakPost)) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_release_weakAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_release_weakAtom pl ∗ vctx)
      (sharedWeakCountReleaseWeakSpec vtablePtr dqVptr weakOwners onZeroWeakStack
        extraPre zeroWeakPost) := by
  let entry := pl.atomAddr std_1_shared_weak_count_release_weakAtom.id
  let ctx := CodeAtomLoaded std_1_shared_weak_count_release_weakAtom pl ∗ vctx
  by_cases hzero : weakOwners = 0#64
  · subst hzero
    let slot4Pc : BitVec 64 := slots[4]'hslot4
    let onZeroWeakV4 : V4CallSpec SepProp :=
      cxxVoidThisMethodV4Spec 0
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗ extraPre p)
        zeroWeakPost
    let ext : Arm64EnvCtx :=
      (Arm64EnvCtx.empty (fun _ => entry) sharedWeakCountReleaseWeak_ccTable).withCallInd
        slot4Pc 0 onZeroWeakV4
    have hLinked : Arm64ProgLinked onExit ctx
        (MidProg.add MidProg.empty 0 { fn := sharedWeakCountReleaseWeak_l2, cc := 0 })
        ext (fun _ => onZeroWeakStack) .sysv :=
      arm64ProgLinked_single
        (fun _ _ _ _ _ h => False.elim h)
        sharedWeakCountReleaseWeak_lk0
        fun envCtx _ hInd _ _ => by
          simpa [sharedWeakCountReleaseWeak_cc_eq, ext, Arm64EnvCtx.empty] using
            sharedWeakCountReleaseWeak_lower_l2 (onExit := onExit) pl ctx envCtx onZeroWeakStack
              (sepConj_elim_left _ _)
              (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
              fun targetPc spec hCall => by
                rw [hInd] at hCall
                rcases hCall with ⟨rfl, _, rfl⟩ | hF
                · exact ⟨onZeroWeakStack, Nat.le_refl _,
                    Entails.trans (sepConj_elim_right _ _)
                      (fnSpecAt_of_cxxVoidThisMethod honZeroWeak)⟩
                · exact False.elim hF
    change AbiCallOk onExit (ext.symAddr 0) ctx _
    refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 1) (nRets := 0)
      hLinked sharedWeakCountReleaseWeak_lk0
      (by simp [sharedWeakCountReleaseWeakSpec])
      (fun xs => match xs with
        | [p] => ptsToU64 (p + 16#64) .full 0#64 ∗ (ptsToU64 p dqVptr vtablePtr ∗ extraPre p)
        | _ => ⌜False⌝)
      (fun xs _ => match xs with | [p] => zeroWeakPost p | _ => ⌜False⌝)
      (fun _ => by simp [sharedWeakCountReleaseWeakSpec]; exact Entails.refl _)
      (fun _ _ => by simp [sharedWeakCountReleaseWeakSpec]; exact Entails.refl _)
      fun xs hLen => ?_
    rcases xs with _ | ⟨p, _ | _⟩ <;> try simp at hLen
    dsimp only [List.map]
    have hSlot : ctx ⊢ ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc :=
      Entails.trans (sepConj_elim_right _ _) (Entails.trans hvtable (cxxVtableAt_slot_extract hslot4))
    refine Entails.trans (sepConj_mono_left _ hSlot) ?_
    prog_inline; intro ab _; prog_steps
    prog_ind_call! => _
    dsimp only [matchGprList]
    exact sepConj_elim_left _ _
  · let ext : Arm64EnvCtx :=
      Arm64EnvCtx.empty (fun _ => entry) sharedWeakCountReleaseWeak_ccTable
    have hLinked : Arm64ProgLinked onExit ctx
        (MidProg.add MidProg.empty 0 { fn := sharedWeakCountReleaseWeak_l2, cc := 0 })
        ext (fun _ => 0) .sysv :=
      arm64ProgLinked_single
        (arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv) _ _ _)
        sharedWeakCountReleaseWeak_lk0
        fun envCtx _ hInd _ _ => by
          simpa [sharedWeakCountReleaseWeak_cc_eq, ext, Arm64EnvCtx.empty] using
            sharedWeakCountReleaseWeak_lower_l2 (onExit := onExit) pl ctx envCtx 0
              (sepConj_elim_left _ _)
              (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
              fun _ _ hCall => by rw [hInd] at hCall; exact False.elim hCall
    change AbiCallOk onExit (ext.symAddr 0) ctx _
    refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 1) (nRets := 0)
      hLinked sharedWeakCountReleaseWeak_lk0
      (by simp [sharedWeakCountReleaseWeakSpec, hzero])
      (fun xs => match xs with | [p] => ptsToU64 (p + 16#64) .full weakOwners | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [p] => ptsToU64 (p + 16#64) .full (weakOwners - 1#64)
        | _ => ⌜False⌝)
      (fun _ => by simp [sharedWeakCountReleaseWeakSpec, hzero]; exact Entails.refl _)
      (fun _ _ => by simp [sharedWeakCountReleaseWeakSpec, hzero]; exact Entails.refl _)
      fun xs hLen => ?_
    rcases xs with _ | ⟨p, _ | _⟩ <;> try simp at hLen
    dsimp only [List.map]
    refine Entails.trans (sepConj_elim_right _ _) ?_
    prog_inline; intro ab _; prog_steps
    prog_branch
    prog_steps
    dsimp only [matchGprList]
    change ptsToU64 _ .full _ ∗ emp ⊢ _
    sep_perm

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count14__release_weakEv" from shared_weak_count_release_weak_atom_ok as shared_weak_count_release_weak_sym_ok

end

/-! ## 8a. `__shared_count::__release_shared()` -/

private theorem sharedCountReleaseShared_cc_eq :
    sharedCountReleaseShared_cc = aapcs64CallConv 1 1 0 0 false := by decide
private theorem sharedCountReleaseShared_lk0 :
    sharedCountReleaseShared_ccTable.lookup 0 = some (aapcs64CallConv 1 1 0 0 false) := by decide

private theorem sharedCountReleaseShared_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_shared_count_release_sharedAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded std_1_shared_count_release_sharedAtom pl)
    (hIndCalls : ∀ (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd targetPc 1 spec →
      ∃ (indStack : Nat),
        indStack ≤ maxCalleeStack ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (V4CallSpec.toCallSpec (CallSig.c 1 0 indStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr std_1_shared_count_release_sharedAtom.id)
      ctx envCtx sharedCountReleaseShared_cc (32 + maxCalleeStack) .sysv
      sharedCountReleaseShared_l2 := by
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
    std_1_shared_count_release_sharedAtom pl ctx sharedCountReleaseShared_ccTable
    sharedCountReleaseShared_cc sharedCountReleaseShared_hints sharedCountReleaseShared_l1
    envCtx maxCalleeStack (fun _ => 0) rfl (fun _ h => h) hCode hVen
    sharedCountReleaseShared_atom_ok sharedCountReleaseShared_no_tpidr
    (by intro _ h; cases h)
    (by intro _ _ _ _ h; cases h)
    (by intro _ h; cases h)
    (by
      intro desc calleeCc targetPc spec hMem hCc hCall
      simp only [sharedCountReleaseShared_hints, List.mem_singleton] at hMem
      subst hMem
      dsimp only [sharedCountReleaseShared_ccTable, sharedCountReleaseShared_ccEntries,
        CallConvTable.lookup, List.find?] at hCc
      injection hCc with hCc
      subst hCc
      obtain ⟨indStack, hLe, hFn⟩ := hIndCalls targetPc spec hCall
      exact ⟨indStack, CallSig.c 1 0 indStack .sysv, hLe, rfl, hFn⟩)
  have hRef := ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
    (inferInstance : SepPersistent ctx) sharedCountReleaseShared_l1 L2Hints.default
    (by simp [RodataCtxOk, L2Hints.default])
    (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
  have hL2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (fnHi := sharedCountReleaseShared_l2) (fnLo := sharedCountReleaseShared_l1) rfl
    (Entails.refl _) hRef hLower1).forget
  simpa [sharedCountReleaseShared_hints] using hL2

public section

/-- AAPCS64 contract for single-threaded `__shared_count::__release_shared()`:
    decrements `__shared_owners_` at `[x0, #8]`; if the prior value was `0#64`, invokes virtual
    `__on_zero_shared()` at vtable slot `2` (`[vtable, #16]`) and returns `1#64` (`true`), else
    returns `0#64` (`false`). -/
@[expose] def sharedCountReleaseSharedSpec
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (sharedOwners : BitVec 64)
    (onZeroSharedStack : Nat) (extraPre zeroSharedPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := if sharedOwners = 0#64 then onZeroSharedStack + 32 else 32
  pre := fun rb =>
    ptsToU64 (rb.x0 + 8#64) .full sharedOwners ∗
    (if sharedOwners = 0#64 then ptsToU64 rb.x0 dqVptr vtablePtr ∗ extraPre rb.x0 else emp)
  post := fun rb rb' =>
    ⌜rb'.x0 = (if sharedOwners = 0#64 then 1#64 else 0#64)⌝ ∗
    (if sharedOwners = 0#64 then
      zeroSharedPost rb.x0
    else
      ptsToU64 (rb.x0 + 8#64) .full (sharedOwners - 1#64))

#derive_abi_frames sharedCountReleaseSharedSpec

/-- `std_1_shared_count_release_sharedAtom` satisfies `sharedCountReleaseSharedSpec`,
    lifting any virtual-method contract for `__on_zero_shared` at vtable slot `2`. -/
theorem shared_count_release_shared_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (sharedOwners : BitVec 64) (onZeroSharedStack : Nat)
    (extraPre zeroSharedPost : BitVec 64 → SepProp)
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (hslot2 : 2 < slots.length)
    (honZeroShared : AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        zeroSharedPost)) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_count_release_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_count_release_sharedAtom pl ∗ vctx)
      (sharedCountReleaseSharedSpec vtablePtr dqVptr sharedOwners onZeroSharedStack
        extraPre zeroSharedPost) := by
  let entry := pl.atomAddr std_1_shared_count_release_sharedAtom.id
  let ctx := CodeAtomLoaded std_1_shared_count_release_sharedAtom pl ∗ vctx
  by_cases hzero : sharedOwners = 0#64
  · subst hzero
    let slot2Pc : BitVec 64 := slots[2]'hslot2
    let onZeroSharedV4 : V4CallSpec SepProp :=
      cxxVoidThisMethodV4Spec 1
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        zeroSharedPost
    let ext : Arm64EnvCtx :=
      (Arm64EnvCtx.empty (fun _ => entry) sharedCountReleaseShared_ccTable).withCallInd
        slot2Pc 1 onZeroSharedV4
    have hLinked : Arm64ProgLinked onExit ctx
        (MidProg.add MidProg.empty 0 { fn := sharedCountReleaseShared_l2, cc := 0 })
        ext (fun _ => 32 + onZeroSharedStack) .sysv :=
      arm64ProgLinked_single
        (fun _ _ _ _ _ h => False.elim h)
        sharedCountReleaseShared_lk0
        fun envCtx _ hInd _ _ => by
          simpa [sharedCountReleaseShared_cc_eq, ext, Arm64EnvCtx.empty] using
            sharedCountReleaseShared_lower_l2 (onExit := onExit) pl ctx envCtx onZeroSharedStack
              (sepConj_elim_left _ _)
              (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
              fun targetPc spec hCall => by
                rw [hInd] at hCall
                rcases hCall with ⟨rfl, _, rfl⟩ | hF
                · exact ⟨onZeroSharedStack, Nat.le_refl _,
                    Entails.trans (sepConj_elim_right _ _)
                      (fnSpecAt_of_cxxVoidThisMethod honZeroShared)⟩
                · exact False.elim hF
    change AbiCallOk onExit (ext.symAddr 0) ctx _
    refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 1) (nRets := 1)
      hLinked sharedCountReleaseShared_lk0
      (by simp only [sharedCountReleaseSharedSpec, ↓reduceIte]; omega)
      (fun xs => match xs with
        | [p] => ptsToU64 (p + 8#64) .full 0#64 ∗ (ptsToU64 p dqVptr vtablePtr ∗ extraPre p)
        | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [p], [r0] => ⌜r0 = 1#64⌝ ∗ zeroSharedPost p
        | _, _ => ⌜False⌝)
      (fun _ => by simp [sharedCountReleaseSharedSpec]; exact Entails.refl _)
      (fun _ _ => by simp [sharedCountReleaseSharedSpec]; exact Entails.refl _)
      fun xs hLen => ?_
    rcases xs with _ | ⟨p, _ | _⟩ <;> try simp at hLen
    dsimp only [List.map]
    have hSlot : ctx ⊢ ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc :=
      Entails.trans (sepConj_elim_right _ _) (Entails.trans hvtable (cxxVtableAt_slot_extract hslot2))
    refine Entails.trans (sepConj_mono_left _ hSlot) ?_
    prog_inline; intro ab _; prog_steps
    change (ptsToU64 (p + 8#64) .full (-1#64) ∗ _) ⊢ _
    prog_ind_call! => _
    prog_steps
    dsimp only [matchGprList]
    exact Entails.trans (sepConj_elim_left _ _) (pure_sepConj_intro_left rfl (Entails.refl _))
  · let ext : Arm64EnvCtx :=
      Arm64EnvCtx.empty (fun _ => entry) sharedCountReleaseShared_ccTable
    have hLinked : Arm64ProgLinked onExit ctx
        (MidProg.add MidProg.empty 0 { fn := sharedCountReleaseShared_l2, cc := 0 })
        ext (fun _ => 32) .sysv :=
      arm64ProgLinked_single
        (arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv) _ _ _)
        sharedCountReleaseShared_lk0
        fun envCtx _ hInd _ _ => by
          simpa [sharedCountReleaseShared_cc_eq, ext, Arm64EnvCtx.empty] using
            sharedCountReleaseShared_lower_l2 (onExit := onExit) pl ctx envCtx 0
              (sepConj_elim_left _ _)
              (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
              fun _ _ hCall => by rw [hInd] at hCall; exact False.elim hCall
    change AbiCallOk onExit (ext.symAddr 0) ctx _
    refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 1) (nRets := 1)
      hLinked sharedCountReleaseShared_lk0
      (by simp [sharedCountReleaseSharedSpec, hzero])
      (fun xs => match xs with | [p] => ptsToU64 (p + 8#64) .full sharedOwners | _ => ⌜False⌝)
      (fun xs rs => match xs, rs with
        | [p], [r0] => ⌜r0 = 0#64⌝ ∗ ptsToU64 (p + 8#64) .full (sharedOwners - 1#64)
        | _, _ => ⌜False⌝)
      (fun _ => by simp [sharedCountReleaseSharedSpec, hzero]; exact Entails.refl _)
      (fun _ _ => by simp [sharedCountReleaseSharedSpec, hzero]; exact Entails.refl _)
      fun xs hLen => ?_
    rcases xs with _ | ⟨p, _ | _⟩ <;> try simp at hLen
    dsimp only [List.map]
    refine Entails.trans (sepConj_elim_right _ _) ?_
    prog_inline; intro ab _; prog_steps
    prog_branch
    prog_steps
    dsimp only [matchGprList]
    change ptsToU64 _ .full _ ∗ emp ⊢ _
    exact Entails.trans (by sep_perm) (pure_sepConj_intro_left (by simp [hzero]) (Entails.refl _))

#derive_fn_specs sym "_ZNSt3__114__shared_count16__release_sharedEv" from shared_count_release_shared_atom_ok as shared_count_release_shared_sym_ok

end

/-! ## 8b. `__shared_weak_count::__release_shared()` -/

private theorem sharedWeakCountReleaseShared_cc_eq :
    sharedWeakCountReleaseShared_cc = aapcs64CallConv 1 0 0 0 false := by decide
private theorem sharedWeakCountReleaseShared_lk0 :
    sharedWeakCountReleaseShared_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide

private theorem sharedWeakCountReleaseShared_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded std_1_shared_weak_count_release_sharedAtom pl)
    (hBlrCalls : ∀ (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd targetPc 1 spec →
      ∃ (indStack : Nat),
        indStack ≤ maxCalleeStack ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (V4CallSpec.toCallSpec (CallSig.c 1 0 indStack .sysv) spec)))
    (hBrCalls : ∀ (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd targetPc 0 spec →
      ∃ (indStack : Nat),
        indStack ≤ 32 + maxCalleeStack ∧
        (ctx ⊢ FnSpecAt onExit targetPc
          (V4CallSpec.toCallSpec (CallSig.c 1 0 indStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id)
      ctx envCtx sharedWeakCountReleaseShared_cc (32 + maxCalleeStack) .sysv
      sharedWeakCountReleaseShared_l2 := by
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit
    std_1_shared_weak_count_release_sharedAtom pl ctx sharedWeakCountReleaseShared_ccTable
    sharedWeakCountReleaseShared_cc sharedWeakCountReleaseShared_hints
    sharedWeakCountReleaseShared_l1 envCtx maxCalleeStack (fun _ => 0) rfl (fun _ h => h) hCode hVen
    sharedWeakCountReleaseShared_atom_ok sharedWeakCountReleaseShared_no_tpidr
    (by intro _ h; cases h)
    (by intro _ _ _ _ h; cases h)
    (by intro _ h; cases h)
    (by
      intro desc calleeCc targetPc spec hMem hCc hCall
      simp only [sharedWeakCountReleaseShared_hints, List.mem_cons, List.not_mem_nil,
        or_false] at hMem
      rcases hMem with rfl | rfl
      · dsimp only [sharedWeakCountReleaseShared_ccTable, sharedWeakCountReleaseShared_ccEntries,
          CallConvTable.lookup, List.find?] at hCc
        injection hCc with hCc
        subst hCc
        obtain ⟨indStack, hLe, hFn⟩ := hBlrCalls targetPc spec hCall
        exact ⟨indStack, CallSig.c 1 0 indStack .sysv, hLe, rfl, hFn⟩
      · dsimp only [sharedWeakCountReleaseShared_ccTable, sharedWeakCountReleaseShared_ccEntries,
          CallConvTable.lookup, List.find?] at hCc
        injection hCc with hCc
        subst hCc
        obtain ⟨indStack, hLe, hFn⟩ := hBrCalls targetPc spec hCall
        exact ⟨indStack, CallSig.c 1 0 indStack .sysv,
          by simpa [sharedWeakCountReleaseShared_hints] using hLe, rfl, hFn⟩)
  have hRef := ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
    (inferInstance : SepPersistent ctx) sharedWeakCountReleaseShared_l1 L2Hints.default
    (by simp [RodataCtxOk, L2Hints.default])
    (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
  have hL2 := (Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (fnHi := sharedWeakCountReleaseShared_l2) (fnLo := sharedWeakCountReleaseShared_l1) rfl
    (Entails.refl _) hRef hLower1).forget
  simpa [sharedWeakCountReleaseShared_hints] using hL2

public section

/-- AAPCS64 contract for single-threaded `__shared_weak_count::__release_shared()`:
    1. Decrements `__shared_owners_` at `[x0, #8]`; if the prior value was non-zero, returns.
    2. If the prior value was `0#64`, calls virtual `__on_zero_shared()` at vtable slot `2`
       (`[vtable, #16]`), leaving `[x0]` (`vptr`), `[x0, #16]` (`weakAfter`), and `afterSharedRes x0`.
    3. Inspects `__shared_weak_owners_` (`weakAfter`): if non-zero, decrements it and returns;
       if `0#64`, frees the 32-byte frame and tail-calls virtual `__on_zero_shared_weak()` at
       vtable slot `4` (`[vtable, #32]`). -/
@[expose] def sharedWeakCountReleaseSharedSpec
    (vtablePtr : BitVec 64) (dqVptr : Dfrac)
    (sharedOwners weakAfter : BitVec 64)
    (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed :=
    if sharedOwners = 0#64 then
      if weakAfter = 0#64 then Nat.max (onZeroSharedStack + 32) onZeroWeakStack
      else onZeroSharedStack + 32
    else 32
  pre := fun rb =>
    ptsToU64 (rb.x0 + 8#64) .full sharedOwners ∗
    (if sharedOwners = 0#64 then ptsToU64 rb.x0 dqVptr vtablePtr ∗ extraPre rb.x0 else emp)
  post := fun rb _ =>
    if sharedOwners = 0#64 then
      if weakAfter = 0#64 then zeroWeakPost rb.x0
      else ptsToU64 rb.x0 dqVptr vtablePtr ∗
        ptsToU64 (rb.x0 + 16#64) .full (weakAfter - 1#64) ∗ afterSharedRes rb.x0
    else ptsToU64 (rb.x0 + 8#64) .full (sharedOwners - 1#64)

#derive_abi_frames sharedWeakCountReleaseSharedSpec

end

private theorem shared_weak_count_release_shared_zero_zero_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp)
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (hslot2 : 2 < slots.length)
    (hslot4 : 4 < slots.length)
    (honZeroShared : AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
          afterSharedRes p)))
    (honZeroWeak : AbiCallOk onExit (slots[4]'hslot4) vctx
      (cxxVoidThisMethodSpec onZeroWeakStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
          afterSharedRes p)
        zeroWeakPost)) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx)
      (sharedWeakCountReleaseSharedSpec vtablePtr dqVptr 0#64 0#64
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost) := by
  let entry := pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id
  let ctx := CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx
  let slot2Pc : BitVec 64 := slots[2]'hslot2
  let slot4Pc : BitVec 64 := slots[4]'hslot4
  let onZeroSharedV4 : V4CallSpec SepProp :=
    cxxVoidThisMethodV4Spec 1
      (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
      (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
        afterSharedRes p)
  let onZeroWeakV4 : V4CallSpec SepProp :=
    cxxVoidThisMethodV4Spec 0
      (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
        afterSharedRes p)
      zeroWeakPost
  let maxCallee : Nat := Nat.max onZeroSharedStack (onZeroWeakStack - 32)
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty (fun _ => entry) sharedWeakCountReleaseShared_ccTable).withCallInd
      slot2Pc 1 onZeroSharedV4).withCallInd slot4Pc 0 onZeroWeakV4
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 0 { fn := sharedWeakCountReleaseShared_l2, cc := 0 })
      ext (fun _ => 32 + maxCallee) .sysv :=
    arm64ProgLinked_single
      (fun _ _ _ _ _ h => False.elim h)
      sharedWeakCountReleaseShared_lk0
      fun envCtx _ hInd _ _ => by
        simpa [sharedWeakCountReleaseShared_cc_eq, ext, Arm64EnvCtx.empty] using
          sharedWeakCountReleaseShared_lower_l2 (onExit := onExit) pl ctx envCtx maxCallee
            (sepConj_elim_left _ _)
            (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
            (fun targetPc spec hCall => by
              rw [hInd] at hCall
              rcases hCall with ⟨_, hNe, _⟩ | ⟨rfl, _, rfl⟩ | hF
              · cases hNe
              · exact ⟨onZeroSharedStack, Nat.le_max_left _ _,
                  Entails.trans (sepConj_elim_right _ _)
                    (fnSpecAt_of_cxxVoidThisMethod honZeroShared)⟩
              · exact False.elim hF)
            (fun targetPc spec hCall => by
              rw [hInd] at hCall
              rcases hCall with ⟨rfl, _, rfl⟩ | ⟨_, hNe, _⟩ | hF
              · exact ⟨onZeroWeakStack,
                  by simp only [maxCallee, Nat.max_def]; split <;> omega,
                  Entails.trans (sepConj_elim_right _ _)
                    (fnSpecAt_of_cxxVoidThisMethod honZeroWeak)⟩
              · cases hNe
              · exact False.elim hF)
  change AbiCallOk onExit (ext.symAddr 0) ctx _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 1) (nRets := 0)
    hLinked sharedWeakCountReleaseShared_lk0
    (by
      simp only [sharedWeakCountReleaseSharedSpec, ↓reduceIte, maxCallee, Nat.max_def]
      split <;> split <;> omega)
    (fun xs => match xs with
      | [p] => ptsToU64 (p + 8#64) .full 0#64 ∗ (ptsToU64 p dqVptr vtablePtr ∗ extraPre p)
      | _ => ⌜False⌝)
    (fun xs _ => match xs with | [p] => zeroWeakPost p | _ => ⌜False⌝)
    (fun _ => by simp [sharedWeakCountReleaseSharedSpec]; exact Entails.refl _)
    (fun _ _ => by simp [sharedWeakCountReleaseSharedSpec]; exact Entails.refl _)
    fun xs hLen => ?_
  rcases xs with _ | ⟨p, _ | _⟩ <;> try simp at hLen
  dsimp only [List.map]
  have hSlots : ctx ⊢
      ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗
      ptsToU64 (vtablePtr + 32#64) .discarded slot4Pc :=
    Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (Entails.of_eq (pers_dup vctx))
        (sepConj_mono (Entails.trans hvtable (cxxVtableAt_slot_extract hslot2))
          (Entails.trans hvtable (cxxVtableAt_slot_extract hslot4))))
  refine Entails.trans (sepConj_mono_left _ hSlots) ?_
  prog_inline; intro ab _; prog_steps
  change (ptsToU64 (p + 8#64) .full (-1#64) ∗ _) ⊢ _
  prog_ind_call! => _
  prog_steps
  prog_ind_call! => _
  dsimp only [matchGprList]
  exact sepConj_elim_left _ _

private theorem shared_weak_count_release_shared_zero_nz_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (weakAfter : BitVec 64) (hweak : weakAfter ≠ 0#64)
    (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp)
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (hslot2 : 2 < slots.length)
    (honZeroShared : AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full weakAfter ∗
          afterSharedRes p))) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx)
      (sharedWeakCountReleaseSharedSpec vtablePtr dqVptr 0#64 weakAfter
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost) := by
  let entry := pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id
  let ctx := CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx
  let slot2Pc : BitVec 64 := slots[2]'hslot2
  let onZeroSharedV4 : V4CallSpec SepProp :=
    cxxVoidThisMethodV4Spec 1
      (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
      (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full weakAfter ∗
        afterSharedRes p)
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty (fun _ => entry) sharedWeakCountReleaseShared_ccTable).withCallInd
      slot2Pc 1 onZeroSharedV4
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 0 { fn := sharedWeakCountReleaseShared_l2, cc := 0 })
      ext (fun _ => 32 + onZeroSharedStack) .sysv :=
    arm64ProgLinked_single
      (fun _ _ _ _ _ h => False.elim h)
      sharedWeakCountReleaseShared_lk0
      fun envCtx _ hInd _ _ => by
        simpa [sharedWeakCountReleaseShared_cc_eq, ext, Arm64EnvCtx.empty] using
          sharedWeakCountReleaseShared_lower_l2 (onExit := onExit) pl ctx envCtx onZeroSharedStack
            (sepConj_elim_left _ _)
            (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
            (fun targetPc spec hCall => by
              rw [hInd] at hCall
              rcases hCall with ⟨rfl, _, rfl⟩ | hF
              · exact ⟨onZeroSharedStack, Nat.le_refl _,
                  Entails.trans (sepConj_elim_right _ _)
                    (fnSpecAt_of_cxxVoidThisMethod honZeroShared)⟩
              · exact False.elim hF)
            (fun _ _ hCall => by
              rw [hInd] at hCall
              rcases hCall with ⟨_, hNe, _⟩ | hF
              · cases hNe
              · exact False.elim hF)
  change AbiCallOk onExit (ext.symAddr 0) ctx _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 1) (nRets := 0)
    hLinked sharedWeakCountReleaseShared_lk0
    (by simp only [sharedWeakCountReleaseSharedSpec, hweak, ↓reduceIte]; omega)
    (fun xs => match xs with
      | [p] => ptsToU64 (p + 8#64) .full 0#64 ∗ (ptsToU64 p dqVptr vtablePtr ∗ extraPre p)
      | _ => ⌜False⌝)
    (fun xs _ => match xs with
      | [p] =>
          ptsToU64 p dqVptr vtablePtr ∗
          ptsToU64 (p + 16#64) .full (weakAfter - 1#64) ∗
          afterSharedRes p
      | _ => ⌜False⌝)
    (fun _ => by simp [sharedWeakCountReleaseSharedSpec]; exact Entails.refl _)
    (fun _ _ => by simp [sharedWeakCountReleaseSharedSpec, hweak]; exact Entails.refl _)
    fun xs hLen => ?_
  rcases xs with _ | ⟨p, _ | _⟩ <;> try simp at hLen
  dsimp only [List.map]
  have hSlot2 : ctx ⊢ ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans hvtable (cxxVtableAt_slot_extract hslot2))
  refine Entails.trans (sepConj_mono_left _ hSlot2) ?_
  prog_inline; intro ab _; prog_steps
  change (ptsToU64 (p + 8#64) .full (-1#64) ∗ _) ⊢ _
  prog_ind_call! => _
  prog_steps
  prog_branch
  prog_steps
  dsimp only [matchGprList]
  change (ptsToU64 (p + 16#64) .full (weakAfter - 1#64) ∗ _) ⊢ _
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 (vtablePtr + 16#64) .discarded slot2Pc ∗
      (ptsToU64 p dqVptr vtablePtr ∗
        ptsToU64 (p + 16#64) .full (weakAfter - 1#64) ∗ afterSharedRes p))
    (sepConj_elim_right _ _)

private theorem shared_weak_count_release_shared_nz_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac)
    (sharedOwners weakAfter : BitVec 64) (hzero : sharedOwners ≠ 0#64)
    (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx)
      (sharedWeakCountReleaseSharedSpec vtablePtr dqVptr sharedOwners weakAfter
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost) := by
  let entry := pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id
  let ctx := CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => entry) sharedWeakCountReleaseShared_ccTable
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 0 { fn := sharedWeakCountReleaseShared_l2, cc := 0 })
      ext (fun _ => 32) .sysv :=
    arm64ProgLinked_single
      (arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv) _ _ _)
      sharedWeakCountReleaseShared_lk0
      fun envCtx _ hInd _ _ => by
        simpa [sharedWeakCountReleaseShared_cc_eq, ext, Arm64EnvCtx.empty] using
          sharedWeakCountReleaseShared_lower_l2 (onExit := onExit) pl ctx envCtx 0
            (sepConj_elim_left _ _)
            (Entails.trans (sepConj_elim_left _ _) (codeAtomLoaded_veneers_noRelocs rfl))
            (fun _ _ hCall => by rw [hInd] at hCall; exact False.elim hCall)
            (fun _ _ hCall => by rw [hInd] at hCall; exact False.elim hCall)
  change AbiCallOk onExit (ext.symAddr 0) ctx _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 1) (nRets := 0)
    hLinked sharedWeakCountReleaseShared_lk0
    (by simp [sharedWeakCountReleaseSharedSpec, hzero])
    (fun xs => match xs with | [p] => ptsToU64 (p + 8#64) .full sharedOwners | _ => ⌜False⌝)
    (fun xs _ => match xs with
      | [p] => ptsToU64 (p + 8#64) .full (sharedOwners - 1#64)
      | _ => ⌜False⌝)
    (fun _ => by simp [sharedWeakCountReleaseSharedSpec, hzero]; exact Entails.refl _)
    (fun _ _ => by simp [sharedWeakCountReleaseSharedSpec, hzero]; exact Entails.refl _)
    fun xs hLen => ?_
  rcases xs with _ | ⟨p, _ | _⟩ <;> try simp at hLen
  dsimp only [List.map]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  prog_inline; intro ab _; prog_steps
  prog_branch
  prog_steps
  dsimp only [matchGprList]
  change ptsToU64 _ .full _ ∗ emp ⊢ _
  sep_perm

public section

/-- `std_1_shared_weak_count_release_sharedAtom` satisfies `sharedWeakCountReleaseSharedSpec`,
    lifting virtual-method contracts for `__on_zero_shared` (slot `2`) and
    `__on_zero_shared_weak` (slot `4`). -/
theorem shared_weak_count_release_shared_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (vctx : SepProp) [SepPersistent vctx]
    (vtablePtr : BitVec 64) (dqVptr : Dfrac) (slots : List (BitVec 64))
    (sharedOwners weakAfter : BitVec 64)
    (onZeroSharedStack onZeroWeakStack : Nat)
    (extraPre afterSharedRes zeroWeakPost : BitVec 64 → SepProp)
    (hvtable : vctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (hslot2 : 2 < slots.length)
    (hslot4 : 4 < slots.length)
    (honZeroShared : AbiCallOk onExit (slots[2]'hslot2) vctx
      (cxxVoidThisMethodSpec onZeroSharedStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 8#64) .full (-1#64) ∗ extraPre p)
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full weakAfter ∗
          afterSharedRes p)))
    (honZeroWeak : AbiCallOk onExit (slots[4]'hslot4) vctx
      (cxxVoidThisMethodSpec onZeroWeakStack
        (fun p => ptsToU64 p dqVptr vtablePtr ∗ ptsToU64 (p + 16#64) .full 0#64 ∗
          afterSharedRes p)
        zeroWeakPost)) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_release_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_release_sharedAtom pl ∗ vctx)
      (sharedWeakCountReleaseSharedSpec vtablePtr dqVptr sharedOwners weakAfter
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost) := by
  by_cases hzero : sharedOwners = 0#64
  · subst hzero
    by_cases hweak : weakAfter = 0#64
    · subst hweak
      exact shared_weak_count_release_shared_zero_zero_ok onExit pl vctx vtablePtr dqVptr slots
        onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost hvtable hslot2 hslot4
        honZeroShared honZeroWeak
    · exact shared_weak_count_release_shared_zero_nz_ok onExit pl vctx vtablePtr dqVptr slots
        weakAfter hweak onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost
        hvtable hslot2 honZeroShared
  · exact shared_weak_count_release_shared_nz_ok onExit pl vctx vtablePtr dqVptr sharedOwners
      weakAfter hzero onZeroSharedStack onZeroWeakStack extraPre afterSharedRes zeroWeakPost

#derive_fn_specs sym "_ZNSt3__119__shared_weak_count16__release_sharedEv" from shared_weak_count_release_shared_atom_ok as shared_weak_count_release_shared_sym_ok

end

/-! ## 9. `std::__1::align(size_t alignment, size_t size, void*& ptr, size_t& space)` -/

private theorem stdAlign_cc_eq :
    stdAlign_cc = aapcs64CallConv 4 1 0 0 false := by decide
private theorem stdAlign_lk0 :
    stdAlign_ccTable.lookup 0 = some (aapcs64CallConv 4 1 0 0 false) := by decide
private theorem stdAlign_sn_eq :
    stdAlign_hints.frameSize + stdAlign_hints.maxCalleeStack = 0 := by decide

private theorem bv64_ule_eq_not_ult (x y : BitVec 64) : x.ule y = !(y.ult x) := by
  by_cases h : x.toNat ≤ y.toNat
  · have h1 : x.ule y = true := BitVec.ule_iff_le.mpr (BitVec.le_def.mpr h)
    have h2 : y.ult x = false := Bool.eq_false_iff.mpr (fun hu => by
      have := BitVec.lt_def.mp (BitVec.ult_iff_lt.mp hu); omega)
    simp [h1, h2]
  · have h1 : x.ule y = false := Bool.eq_false_iff.mpr (fun hu => by
      have := BitVec.le_def.mp (BitVec.ule_iff_le.mp hu); omega)
    have h2 : y.ult x = true := BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr (by omega))
    simp [h1, h2]

public section

/-- Pure success predicate of LLVM `libc++`'s `std::__1::align(alignment, size, ptr, space)`:
    `true` iff `size ≤u space` and the alignment advance `aligned - ptr ≤u space - size`. -/
@[expose] def cxxAlignOk (alignment size ptr space : BitVec 64) : Bool :=
  let aligned := (ptr + alignment - 1#64) &&& (0#64 - alignment)
  !(space.ult size) && !((space - size).ult (aligned - ptr))

/-- AAPCS64 contract for `std::__1::align(alignment, size, void*& ptr, size_t& space)`
    (`stackNeed := 0`): returns `aligned` and updates `*(&ptr)` and `*(&space)` when
    `cxxAlignOk` holds, or returns `0#64` leaving `*(&ptr)` and `*(&space)` unchanged. -/
@[expose] def stdAlignSpec (ptr space : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ptsToU64 rb.x2 .full ptr ∗ ptsToU64 rb.x3 .full space
  post := fun rb rb' =>
    let aligned := (ptr + rb.x0 - 1#64) &&& (0#64 - rb.x0)
    let ok := cxxAlignOk rb.x0 rb.x1 ptr space
    ⌜rb'.x0 = (if ok then aligned else 0#64)⌝ ∗
    ptsToU64 rb.x2 .full (if ok then aligned else ptr) ∗
    ptsToU64 rb.x3 .full (if ok then space - (aligned - ptr) else space)

#derive_abi_frames stdAlignSpec

/-- `std_1_alignAtom` satisfies `stdAlignSpec`. -/
theorem std_align_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr space : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_alignAtom.id)
      (CodeAtomLoaded std_1_alignAtom pl)
      (stdAlignSpec ptr space) := by
  let ext : Arm64EnvCtx :=
    Arm64EnvCtx.empty (fun _ => pl.atomAddr std_1_alignAtom.id) stdAlign_ccTable
  have hLinked : Arm64ProgLinked onExit
      (CodeAtomLoaded std_1_alignAtom pl)
      (MidProg.add MidProg.empty 0 { fn := stdAlign_l2, cc := 0 })
      ext (fun _ => 0) .sysv :=
    arm64ProgLinked_single
      (arm64ExtSound_empty (onExit := onExit) (flavor := .sysv) _ _ _)
      stdAlign_lk0
      fun envCtx _ _ _ _ => by
        simpa [stdAlign_cc_eq, stdAlign_sn_eq, ext, Arm64EnvCtx.empty] using
          stdAlign_lowerSound onExit pl (CodeAtomLoaded std_1_alignAtom pl) envCtx
            (Entails.refl _) (codeAtomLoaded_veneers_noRelocs rfl)
  change AbiCallOk onExit (ext.symAddr 0) _ _
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (nArgs := 4) (nRets := 1)
    hLinked stdAlign_lk0 (Nat.le_refl 0)
    (fun xs => match xs with
      | [_, _, pPtr, sPtr] => ptsToU64 pPtr .full ptr ∗ ptsToU64 sPtr .full space
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [a, sz, pPtr, sPtr], [r0] =>
          let aligned := (ptr + a - 1#64) &&& (0#64 - a)
          let ok := cxxAlignOk a sz ptr space
          ⌜r0 = (if ok then aligned else 0#64)⌝ ∗
          ptsToU64 pPtr .full (if ok then aligned else ptr) ∗
          ptsToU64 sPtr .full (if ok then space - (aligned - ptr) else space)
      | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  rcases xs with _ | ⟨a, _ | ⟨sz, _ | ⟨pPtr, _ | ⟨sPtr, _ | _⟩⟩⟩⟩ <;> try simp at hLen
  dsimp only [List.map]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  let aligned : BitVec 64 := (ptr + a - 1#64) &&& (0#64 - a)
  prog_inline; intro ab _; prog_steps
  prog_branch
  · rename_i hGe
    have hGe' : space.ult sz = false := by
      have h : (!space.ult sz) = true := by
        simpa [L2.cmpPredInvert, bv64_ule_eq_not_ult] using hGe
      cases hb : space.ult sz <;> simp_all
    prog_steps
    prog_branch
    · rename_i hLe
      have hLe' : (space - sz).ult (aligned - ptr) = false := by
        have h : (!(space - sz).ult (aligned - ptr)) = true := by
          simpa [L2.cmpPredInvert, aligned, bv64_ule_eq_not_ult] using hLe
        cases hb : (space - sz).ult (aligned - ptr) <;> simp_all
      have hok : cxxAlignOk a sz ptr space = true := by
        dsimp only [cxxAlignOk]; rw [hGe', hLe']; rfl
      prog_steps
      dsimp only [matchGprList]
      simp only [hok, ↓reduceIte]
      exact pure_sepConj_intro_left trivial (by sep_perm)
    · rename_i hLe
      have hGt' : (space - sz).ult (aligned - ptr) = true := by
        have h : (!(space - sz).ult (aligned - ptr)) = false := by
          simpa [L2.cmpPredInvert, aligned, bv64_ule_eq_not_ult] using hLe
        cases hb : (space - sz).ult (aligned - ptr) <;> simp_all
      have hok : cxxAlignOk a sz ptr space = false := by
        dsimp only [cxxAlignOk]; rw [hGe', hGt']; rfl
      prog_steps
      dsimp only [matchGprList]
      simp only [hok, Bool.false_eq_true, ↓reduceIte]
      exact pure_sepConj_intro_left trivial (by sep_perm)
  · rename_i hGe
    have hLt' : space.ult sz = true := by
      have h : (!space.ult sz) = false := by
        simpa [L2.cmpPredInvert, bv64_ule_eq_not_ult] using hGe
      cases hb : space.ult sz <;> simp_all
    have hok : cxxAlignOk a sz ptr space = false := by
      dsimp only [cxxAlignOk]; rw [hLt']; rfl
    prog_steps
    dsimp only [matchGprList]
    simp only [hok, Bool.false_eq_true, ↓reduceIte]
    exact pure_sepConj_intro_left trivial (by sep_perm)

#derive_fn_specs sym "_ZNSt3__15alignEmmRPvRm" from std_align_atom_ok as std_align_sym_ok

/-! ## `CxxSharedWeakCountAt` Convenience Lifting Lemmas -/

/-- Lift `__shared_weak_count::__add_shared()` over a full `CxxSharedWeakCountAt` control block. -/
theorem shared_weak_count_add_shared_ctrl_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (vtablePtr : BitVec 64) (slots : List (BitVec 64))
    (sharedOwners weakOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_add_sharedAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_add_sharedAtom pl)
      { stackNeed := 0
        pre := fun rb => CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners weakOwners
        post := fun rb _ =>
          CxxSharedWeakCountAt rb.x0 vtablePtr slots (sharedOwners + 1#64) weakOwners } := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  let F : SepProp :=
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 rb.x0 .full vtablePtr ∗
    ptsToU64 (rb.x0 + 16#64) .full weakOwners ∗
    CxxVtableAt vtablePtr .discarded slots
  have h := Reaches.frame F
    ((AbiCallOk.def_iff.mp (shared_weak_count_add_shared_atom_ok onExit pl sharedOwners))
      rb cap hsp hcap)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ h)
  · dsimp only [CxxSharedWeakCountAt, sharedCountAddSharedSpec, F]; sep_perm
  · intro pc'
    refine Entails.trans (by sep_perm :
      (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ (sharedCountAddSharedSpec sharedOwners).post rb rb') ∗ F ⊢
      ⌜pc' = rb.x30⌝ ∗ (∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ (sharedCountAddSharedSpec sharedOwners).post rb rb') ∗ F) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb' => ?_)
    dsimp only [CxxSharedWeakCountAt, sharedCountAddSharedSpec, F]; sep_perm

/-- Lift `__shared_weak_count::__add_weak()` over a full `CxxSharedWeakCountAt` control block. -/
theorem shared_weak_count_add_weak_ctrl_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (vtablePtr : BitVec 64) (slots : List (BitVec 64))
    (sharedOwners weakOwners : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr std_1_shared_weak_count_add_weakAtom.id)
      (CodeAtomLoaded std_1_shared_weak_count_add_weakAtom pl)
      { stackNeed := 0
        pre := fun rb => CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners weakOwners
        post := fun rb _ =>
          CxxSharedWeakCountAt rb.x0 vtablePtr slots sharedOwners (weakOwners + 1#64) } := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  let F : SepProp :=
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 rb.x0 .full vtablePtr ∗
    ptsToU64 (rb.x0 + 8#64) .full sharedOwners ∗
    CxxVtableAt vtablePtr .discarded slots
  have h := Reaches.frame F
    ((AbiCallOk.def_iff.mp (shared_weak_count_add_weak_atom_ok onExit pl weakOwners))
      rb cap hsp hcap)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ h)
  · dsimp only [CxxSharedWeakCountAt, sharedWeakCountAddWeakSpec, F]; sep_perm
  · intro pc'
    refine Entails.trans (by sep_perm :
      (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ (sharedWeakCountAddWeakSpec weakOwners).post rb rb') ∗ F ⊢
      ⌜pc' = rb.x30⌝ ∗ (∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ (sharedWeakCountAddWeakSpec weakOwners).post rb rb') ∗ F) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb' => ?_)
    dsimp only [CxxSharedWeakCountAt, sharedWeakCountAddWeakSpec, F]; sep_perm

end

end VerifiedLibraries.Libcxx
