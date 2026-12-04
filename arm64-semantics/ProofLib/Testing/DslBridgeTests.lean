/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Specs.Dsl
import ProofLib.Logic.DslBridge

/-!
# Regression Tests for `Specs.Dsl` & `ProofLib.Logic.DslBridge` (`ProofLib.Testing.DslBridgeTests`)

Verifies:
1. `Specs.Dsl.Heap ↔ Carbon.GroundHeap` round-trip bijection and `Disjoint`/`Matches` transport;
2. `GroundPeel` instance synthesis across `ptsTo .full`, `ptsTo .discarded`, `ptsToUninit`,
   `ghostNatMapFrag .full`, `StackBelow`, `∗`, and `∃ₛ`;
3. `c_spec`, `c_type_spec`, `rust_spec`, and `rust_type_spec` elaboration over ground `Specs.Dsl`;
4. End-to-end `Carbon.DslBridge.abiCallOk_to_subroutine_ok` lifting an abstract `Carbon.AbiCallOk`
   into a ground `Specs.Dsl.subroutine_ok` contract.
-/

set_option autoImplicit false

namespace ProofLib.Testing.DslBridgeTests

open Arm64 Carbon Carbon.DslBridge Specs.Dsl Specs.Dsl.CType

/-! ## 1. Bijection & `GroundPeel` Instance Synthesis -/

example (h : Specs.Dsl.Heap) : ofGroundHeap (toGroundHeap h) = h :=
  ofGroundHeap_toGroundHeap h

example (g : GroundHeap) : toGroundHeap (ofGroundHeap g) = g :=
  toGroundHeap_ofGroundHeap g

example (a b c : BitVec 64) (bs ro : List (BitVec 8)) (γ : GName) (k : Nat) (v : List (BitVec 8))
    (sp : BitVec 64) (cap : Nat) :
    GroundPeel
      (ptsTo a .full bs ∗ ptsTo b .discarded ro ∗ ptsToUninit c 16 ∗
        ghostNatMapFrag γ k .full v ∗ StackBelow sp cap) :=
  inferInstance

example (a : BitVec 64) (bs : List (BitVec 8)) :
    GroundPeel (∃ₛ x : BitVec 64, ⌜x = a⌝ ∗ ptsTo x .full bs) :=
  inferInstance

/-! ## 2. `c_spec`, `c_type_spec`, `rust_spec`, `rust_type_spec` Elaboration -/

c_spec incU64CSpec (x : u64) : u64 where
  returns (x + 1#64)

c_type_spec incU64CTypeSpec (x : u64) : (ret : u64) where
  c_arg x : Val U64
  c_ret : Val U64 (x + 1#64)

rust_spec optU64RustSpec (x : u64) : RustAbi.optionU64 where
  returns (some (x + 1#64))

rust_type_spec incU64RustTypeSpec (x : u64) : (ret : u64) where
  rust_arg x : Val U64
  rust_ret : Val U64 (x + 1#64)

/-! ## 3. End-to-End `AbiCallOk` → `Specs.Dsl.subroutine_ok` Bridge -/

/-- Lifting a stateless `AbiCallOk` returning `x0 + 1` into `Specs.Dsl.subroutine_ok` for
    `incU64CTypeSpec`. -/
theorem incU64_abiCallOk_to_subroutine_ok
    {codeLoaded : Memory → Prop} {entry : BitVec 64}
    {frozenDom : BitVec 64 → Bool} {ctx : Carbon.SepProp} [SepPersistent ctx]
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (habi : ∀ x : BitVec 64,
      AbiCallOk (fun _ => False) entry ctx
        { stackNeed := 0
          pre := fun rb => ⌜rb.x0 = x⌝
          post := fun _ rb' => ⌜rb'.x0 = x + 1#64⌝ }) :
    Specs.Dsl.subroutine_ok codeLoaded entry incU64CTypeSpec := by
  refine abiCallOk_to_subroutine_ok hfrozen hctx ?_
  intro x s0 h_pre _haapcs hwf _hcode hpre_dsl hm_pre
  dsimp only [incU64CTypeSpec, Specs.Dsl.SepProp.holds, Specs.Dsl.SepProp.pure] at hpre_dsl
  rcases hpre_dsl with ⟨rfl, hx0, _⟩
  have hpre_at : GroundHoldsAt s0 (toGroundHeap Specs.Dsl.Heap.empty)
      (StackBelow s0.sp 0 ∗ ⌜(MachineRegs.ofState s0).x0 = x⌝) := by
    rw [toGroundHeap_empty]
    refine (GroundHoldsExact.to_holdsAt hwf.1 hwf.2
      ((toGroundHeap_matches_iff _ _).mpr hm_pre) GroundHoldsExact.emp).entails ?_
    rw [stackBelow_zero, emp_sepConj]
    exact pure_intro hx0
  refine ⟨0,
    { stackNeed := 0
      pre := fun rb => ⌜rb.x0 = x⌝
      post := fun _ rb' => ⌜rb'.x0 = x + 1#64⌝ },
    StackBelow s0.sp 0 ∗ ⌜(MachineRegs.ofState s0).x0 = x⌝,
    Nat.le_refl _, habi x, hpre_at, bupd_intro _,
    fun _ => inferInstance, ?_⟩
  intro sf h_post _hpc _hrun _hcs hpost_at
  have hpure : (MachineRegs.ofState sf).x0 = x + 1#64 :=
    GroundHoldsAt.pure_elim
      (hpost_at.entails (by rw [stackBelow_zero, emp_sepConj]; exact Entails.refl _))
  refine ⟨Specs.Dsl.Heap.empty,
    ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, ?_⟩
  simp only [incU64CTypeSpec, Specs.Dsl.SepProp.pure, Specs.Dsl.CType.SemType.valWf,
    Specs.Dsl.CType.U64, Specs.Dsl.CType.scalarTy]
  exact ⟨trivial, trivial, hpure⟩

/-! ## 4. OS- & ABI-Parametric `Specs.Dsl.Core` Bridge (`subroutine_ok_with`) -/

/-- Mock non-Linux OS kernel extension (modeling e.g. Zircon handle-table state on `Mem Unit`). -/
structure MockZirconOs where
  liveHandles : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Pure OS-independent specification over `CpuState MockZirconOs Unit` (`Mem Unit`, zero Linux
    `WellFormedEntry` / `SigStateInv`), asserting `x0 ↦ x0 + 1` and preserving `s.os.liveHandles`. -/
def zirconIncCoreSpec : Specs.Dsl.SpecFor MockZirconOs Unit (BitVec 64) where
  pre  := fun x s0 => Specs.Dsl.SepProp.pure (s0.readReg64 Reg.x0 = x)
  post := fun x s0 sf =>
    Specs.Dsl.SepProp.pure (sf.readReg64 Reg.x0 = x + 1#64 ∧ sf.os = s0.os)

/-- Turnkey lifting of an `AbiCallOk (flavor := .fixedX18)` contract into
    `Specs.Dsl.subroutine_ok_with .fixedX18PreserveTpidr` over a non-Linux `CpuProgram MockZirconOs Unit`
    that traps on raw `SVC #0`, preserving `X18`, `TPIDR_EL0`, and `MockZirconOs` with zero
    `tpidrOwn` boilerplate in the `AbiSpec`. -/
theorem zirconInc_abiCallOk_to_subroutine_ok_core
    {prog : CpuProgram MockZirconOs Unit} {codeLoaded : Mem Unit → Prop} {entry : BitVec 64}
    {frozenDom : BitVec 64 → Bool} {ctx : Carbon.SepProp}
    (hno_hooks : ∀ pc : BitVec 64, prog.externAt? pc = none)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.metaReadable a = true)
    (hctx : ∀ m, codeLoaded m → memPool (toLinuxMem m) frozenDom ⊢ |==> ctx)
    (habi : ∀ x : BitVec 64,
      AbiCallOk (fun _ => False) entry ctx
        { stackNeed := 0
          pre := fun rb => ⌜rb.x0 = x⌝
          post := fun _ rb' => ⌜rb'.x0 = x + 1#64⌝ }
        .fixedX18) :
    Specs.Dsl.subroutine_ok_with .fixedX18PreserveTpidr prog codeLoaded entry
      zirconIncCoreSpec CoreSubroutineEntry := by
  refine abiCallOk_fixedX18_to_subroutine_ok_core hno_hooks (fun _ h _ => h) hfrozen hctx ?_
  intro x s0 h_pre _haapcs _hinv _hcode hpre_dsl _hm_pre
  dsimp only [zirconIncCoreSpec, Specs.Dsl.SepProp.pure] at hpre_dsl
  rcases hpre_dsl with ⟨rfl, hx0⟩
  have hexact : GroundHoldsExactBupd (toGroundHeap Specs.Dsl.Heap.empty)
      (StackBelow s0.sp 0 ∗ ⌜(MachineRegs.ofState s0).x0 = x⌝) := by
    rw [toGroundHeap_empty]
    refine GroundHoldsExactBupd.emp.entails ?_
    rw [stackBelow_zero, emp_sepConj]
    exact pure_intro hx0
  refine ⟨0,
    { stackNeed := 0
      pre := fun rb => ⌜rb.x0 = x⌝
      post := fun _ rb' => ⌜rb'.x0 = x + 1#64⌝ },
    Nat.le_refl _, habi x, hexact, fun _ => inferInstance, ?_⟩
  intro sf h_post _hpc _hrun hos _hccp hpost_at
  have hpure : (MachineRegs.ofState sf).x0 = x + 1#64 :=
    GroundHoldsAt.pure_elim
      (hpost_at.entails (by rw [stackBelow_zero, emp_sepConj]; exact Entails.refl _))
  refine ⟨Specs.Dsl.Heap.empty,
    ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, ?_⟩
  exact ⟨rfl, hpure, hos⟩

-- Strict kernel axiom check: `zirconInc_abiCallOk_to_subroutine_ok_core` uses only standard
-- Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).
/--
info: '_private.ProofLib.Testing.DslBridgeTests.0.ProofLib.Testing.DslBridgeTests.zirconInc_abiCallOk_to_subroutine_ok_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zirconInc_abiCallOk_to_subroutine_ok_core

-- Negative check: `abiCallOk_fixedX18_to_subroutine_ok_core` rejects a `.sysv` `AbiCallOk`
-- contract that may clobber platform register `X18`.
/--
error: Application type mismatch: The argument
  habi_sysv
has type
  AbiCallOk (fun x => False) entry ctx spec
but is expected to have type
  AbiCallOk (fun x => False) entry ctx spec AbiFlavor.fixedX18
in the application
  And.intro habi_sysv

Note: The following definitions were not unfolded because their definition is not exposed:
  Carbon.pure ↦ 4
  Reaches ↦ 4
  Carbon.sepConj ↦ 8
  Carbon.sepExists ↦ 4
-/
#guard_msgs in
example {entry : BitVec 64} {ctx : Carbon.SepProp} {spec : AbiSpec} {cap : Nat}
    (hcap : spec.stackNeed ≤ cap)
    (habi_sysv : AbiCallOk (fun _ => False) entry ctx spec)
    (hrest : True) :
    spec.stackNeed ≤ cap ∧ AbiCallOk (fun _ => False) entry ctx spec .fixedX18 ∧ True :=
  ⟨hcap, habi_sysv, hrest⟩

end ProofLib.Testing.DslBridgeTests
