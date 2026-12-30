/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Specs.Dsl
import ProofLib.Arm64.Logic.DslBridge

/-!
# Regression Tests for `Specs.Dsl` & `ProofLib.Logic.DslBridge` (`ProofLib.Testing.DslBridgeTests`)

Verifies:
1. `Specs.Dsl.Heap ↔ AtomSep.GroundHeap` round-trip bijection and `Disjoint`/`Matches` transport;
2. `GroundPeel` instance synthesis across `ptsTo .full`, `ptsTo .discarded`, `ptsToUninit`,
   `ghostNatMapFrag .full`, `StackBelow`, `∗`, and `∃ₛ`;
3. Unified `c_spec` and `rust_spec` elaboration over ground `Specs.Dsl`:
   - outer Lean `def` binders + `fn% (...)` + optional `: ty` / `: (ret : ty)` + `∀ (...)` ghosts,
   - opt-in `SemType` clauses (`arg`, `ret`, `env`, `exists`, `caveat`) mixed with general Hoare
     clauses (`requires`, `preserves`, `ensures`, `returns`, `stack`),
   - non-reserved `arg` / `ret` / `env` identifiers inside `fn% (...)`,
   - `> 8` AAPCS64 stack-spilled arguments (`sp + (idx - 8) * 8`, including narrower scalars and
     fat-pointer slices crossing `x7`/stack),
   - negative `#guard_msgs` error checks for unknown `arg`, duplicate `arg`, and unnamed `ret`;
4. End-to-end `AtomSep.DslBridge.abiCallOk_to_subroutine_ok` lifting an abstract `AtomSep.AbiCallOk`
   into a ground `Specs.Dsl.subroutine_ok` contract;
5. OS- and ABI-parametric `Specs.Dsl.Core` bridge (`subroutine_ok_with`).
-/

set_option autoImplicit false

namespace ProofLib.Testing.DslBridgeTests

open Arm64 AtomSep AtomSep.DslBridge Specs.Dsl
open scoped Specs.Dsl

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

/-! ## 2. Unified `c_spec` & `rust_spec` Elaboration -/

c_spec incU64CSpec fn% (x : u64) : u64 where
  returns (x + 1#64)

rust_spec optU64RustSpec fn% (x : u64) : RustAbi.optionU64 where
  returns (some (x + 1#64))

/-- Outer Lean binders (`{α : Type}`, `(inv : ...)`) + `fn% (...)` + `: (ret : ptr)` + `∀` ghosts +
    `arg`/`ret`/`env`/`exists`/`caveat` clauses in one unified `c_spec`. -/
c_spec refinedBufSpec
    {α : Type}
    (ty : SemType α)
    (envInv : Nat → State → Specs.Dsl.SepProp)
    fn% (src : ptr, dst : ptr, n : usize) : (ret : ptr)
    ∀ (x : α) (st : Nat) where
  arg src : ShrRef ty x
  arg dst : Uninit n.toNat ⇝ Bytes (List.replicate n.toNat 0#8)
  ret : Own U64Cell 1#64
  env envInv st s0 ⇝ envInv (st + 1) sf
  caveat [demo_bound] "illustrative refinement bound" : n.toNat ≤ 4096
  stack 128

example {α : Type} (ty : SemType α) (envInv : Nat → State → Specs.Dsl.SepProp)
    (src dst n : BitVec 64) (x : α) (st : Nat) (s0 : State) :
    (refinedBufSpec ty envInv).pre (src, dst, n, x, st) s0 =
      (⌜s0.readReg64 .x0 = src ∧ s0.readReg64 .x1 = dst ∧ s0.readReg64 .x2 = n ∧
          ty.pureWf src x ∧ n.toNat ≤ 4096⌝ ∗
        (ty.interp src x ∗ (memRegion dst n.toNat ∗ (envInv st s0 ∗ stackFrame s0 128)))) := rfl

example {α : Type} (ty : SemType α) (envInv : Nat → State → Specs.Dsl.SepProp)
    (src dst n : BitVec 64) (x : α) (st : Nat) (s0 sf : State) :
    (refinedBufSpec ty envInv).post (src, dst, n, x, st) s0 sf =
      (let ret := sf.readReg64 .x0
       ⌜Bytes.pureWf dst (List.replicate n.toNat 0#8) ∧ U64Cell.pureWf ret 1#64⌝ ∗
         (ty.interp src x ∗
           (Bytes.interp dst (List.replicate n.toNat 0#8) ∗
             (U64Cell.interp ret 1#64 ∗ (envInv (st + 1) sf ∗ stackFrame sf 128))))) := rfl

/-- `arg`, `ret`, and `env` are non-reserved and remain valid C parameter names in `fn% (...)`. -/
c_spec nonReservedNamesSpec fn% (arg : ptr, ret : ptr, env : u64) : u64 where
  requires arg ↦₆₄ env
  ensures ret ↦₆₄ env
  returns env

example (a r e : BitVec 64) (s0 : State) :
    nonReservedNamesSpec.pre (a, r, e) s0 =
      (⌜s0.readReg64 .x0 = a ∧ s0.readReg64 .x1 = r ∧ s0.readReg64 .x2 = e⌝ ∗ (a ↦₆₄ e)) := rfl

/-- `exists` binds a postcondition-only existential witness (`∃∗`) inside unified `c_spec`. -/
c_spec existsOutLenSpec fn% (outLen : ptr) : (rc : i32) where
  arg outLen : Uninit 8 ⇝ U64Cell written
  exists (written : BitVec 64)
  ensures_pure rc = 1#32 → written ≤ 64#64

example (outLen : BitVec 64) (s0 sf : State) :
    existsOutLenSpec.post outLen s0 sf =
      (let rc := (sf.readReg64 .x0).truncate 32
       ∃∗ (written : BitVec 64),
         ⌜U64Cell.pureWf outLen written ∧ (rc = 1#32 → written ≤ 64#64)⌝ ∗
           U64Cell.interp outLen written) := rfl

/-! ## 2b. `> 8` AAPCS64 Stack-Spilled Arguments -/

/-- 10-argument C function (`x0..x7` plus 2 stack-spilled 64-bit args at `sp` and `sp + 8`). -/
c_spec tenArgSealSpec
    fn% (ctx : ptr, out : ptr, outLen : ptr, maxOutLen : usize,
         nonce : ptr, nonceLen : usize,
         inp : ptr, inpLen : usize,
         ad : ptr, adLen : usize) : i32
    ∀ (pt adBytes : List (BitVec 8)) where
  arg inp : ShrRef Bytes pt
  arg ad : ShrRef Bytes adBytes
  requires_cond inpLen.toNat = pt.length ∧ adLen.toNat = adBytes.length
  returns 1#32

example (ctx out outLen maxOutLen nonce nonceLen inp inpLen ad adLen : BitVec 64)
    (pt adBytes : List (BitVec 8)) (s0 : State) :
    tenArgSealSpec.pre (ctx, out, outLen, maxOutLen, nonce, nonceLen, inp, inpLen, ad, adLen, pt, adBytes) s0 =
      (⌜s0.readReg64 .x0 = ctx ∧ s0.readReg64 .x1 = out ∧ s0.readReg64 .x2 = outLen ∧
          s0.readReg64 .x3 = maxOutLen ∧ s0.readReg64 .x4 = nonce ∧ s0.readReg64 .x5 = nonceLen ∧
          s0.readReg64 .x6 = inp ∧ s0.readReg64 .x7 = inpLen ∧
          Bytes.pureWf inp pt ∧ Bytes.pureWf ad adBytes ∧
          inpLen.toNat = pt.length ∧ adLen.toNat = adBytes.length⌝ ∗
        ((s0.sp ↦₆₄ ad) ∗ (((s0.sp + 8#64) ↦₆₄ adLen) ∗
          (Bytes.interp inp pt ∗ Bytes.interp ad adBytes)))) := rfl

example (ctx out outLen maxOutLen nonce nonceLen inp inpLen ad adLen : BitVec 64)
    (pt adBytes : List (BitVec 8)) (s0 sf : State) :
    tenArgSealSpec.post (ctx, out, outLen, maxOutLen, nonce, nonceLen, inp, inpLen, ad, adLen, pt, adBytes) s0 sf =
      (⌜(sf.readReg64 .x0).truncate 32 = 1#32⌝ ∗
        (memRegion sf.sp 8 ∗ (memRegion (sf.sp + 8#64) 8 ∗
          (Bytes.interp inp pt ∗ Bytes.interp ad adBytes)))) := rfl

/-- Narrower scalar (`u32`, `u8`) spilled to stack slots 8 and 9 carry value bytes + slot padding. -/
c_spec narrowSpillSpec
    fn% (a0 : u64, a1 : u64, a2 : u64, a3 : u64,
         a4 : u64, a5 : u64, a6 : u64, a7 : u64,
         tag : u32, flag : u8) : u32 where
  returns tag

example (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) (tag : BitVec 32) (flag : BitVec 8) (s0 : State) :
    narrowSpillSpec.pre (a0, a1, a2, a3, a4, a5, a6, a7, tag, flag) s0 =
      (⌜s0.readReg64 .x0 = a0 ∧ s0.readReg64 .x1 = a1 ∧ s0.readReg64 .x2 = a2 ∧
          s0.readReg64 .x3 = a3 ∧ s0.readReg64 .x4 = a4 ∧ s0.readReg64 .x5 = a5 ∧
          s0.readReg64 .x6 = a6 ∧ s0.readReg64 .x7 = a7⌝ ∗
        ((s0.sp ↦₃₂ tag) ∗ memRegion (s0.sp + 4#64) 4 ∗
          ((s0.sp + 8#64) ↦₈ flag) ∗ memRegion (s0.sp + 9#64) 7)) := rfl

/-- Fat-pointer `slice8` crossing `x7` (pointer) and stack slot 8 (length at `s0.sp`). -/
rust_spec sliceCrossSpillSpec
    fn% (a0 : u64, a1 : u64, a2 : u64, a3 : u64,
         a4 : u64, a5 : u64, a6 : u64, s : slice8) : usize where
  returns s.2

example (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) (s : BitVec 64 × BitVec 64) (s0 : State) :
    sliceCrossSpillSpec.pre (a0, a1, a2, a3, a4, a5, a6, s) s0 =
      (⌜s0.readReg64 .x0 = a0 ∧ s0.readReg64 .x1 = a1 ∧ s0.readReg64 .x2 = a2 ∧
          s0.readReg64 .x3 = a3 ∧ s0.readReg64 .x4 = a4 ∧ s0.readReg64 .x5 = a5 ∧
          s0.readReg64 .x6 = a6 ∧ s0.readReg64 .x7 = s.1⌝ ∗
        (s0.sp ↦₆₄ s.2)) := rfl

/-! ## 2c. Negative `#guard_msgs` Regression Checks -/

/-- error: `arg bogus` does not name an ABI parameter of `fn% (...)` -/
#guard_msgs in
c_spec badUnknownArg fn% (p : ptr) where
  arg bogus : ShrRef U64Cell 0#64

/-- error: duplicate `arg` clause for 'p' -/
#guard_msgs in
c_spec badDupArg fn% (p : ptr) where
  arg p : ShrRef U64Cell 0#64
  arg p : ShrRef U64Cell 1#64

/-- error: `ret` clause requires a named return in the header, e.g. `: (ret : ptr)` -/
#guard_msgs in
c_spec badUnnamedRet fn% () : ptr where
  ret : Own U64Cell 0#64

/-! ## 3. End-to-End `AbiCallOk` → `Specs.Dsl.subroutine_ok` Bridge -/

/-- Lifting a stateless `AbiCallOk` returning `x0 + 1` into `Specs.Dsl.subroutine_ok` for
    `incU64CSpec`. -/
theorem incU64_abiCallOk_to_subroutine_ok
    {codeLoaded : Memory → Prop} {entry : BitVec 64}
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp} [SepPersistent ctx]
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (habi : ∀ x : BitVec 64,
      AbiCallOk (fun _ => False) entry ctx
        { stackNeed := 0
          pre := fun rb => ⌜rb.x0 = x⌝
          post := fun _ rb' => ⌜rb'.x0 = x + 1#64⌝ }) :
    Specs.Dsl.subroutine_ok codeLoaded entry incU64CSpec := by
  refine abiCallOk_to_subroutine_ok hfrozen hctx ?_
  intro x s0 h_pre haapcs hwf _hcode hpre_dsl hm_pre
  dsimp only [incU64CSpec, Specs.Dsl.SepProp.holds, Specs.Dsl.SepProp.pure] at hpre_dsl
  rcases hpre_dsl with ⟨rfl, hx0⟩
  have hpre_at : GroundHoldsAt s0 (toGroundHeap Specs.Dsl.Heap.empty)
      (StackBelow s0.sp 0 ∗ ⌜(MachineRegs.ofState s0).x0 = x⌝) := by
    rw [toGroundHeap_empty]
    have hsig_s0 : SigStateInvState s0 :=
      ⟨hwf.2.1.1, hwf.2.1.2, by
        have hr := hwf.2.2.1
        cases hrl : s0.os.rlimits with
        | mk a d f => rw [hrl] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl⟩
    refine (GroundHoldsExact.to_holdsAt hwf.1 hsig_s0
      ((toGroundHeap_matches_iff _ _).mpr hm_pre) GroundHoldsExact.emp hwf.2.2.2
      (aapcsEntry_pendingMovprfx haapcs)).entails ?_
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
  simp only [incU64CSpec, Specs.Dsl.SepProp.pure]
  exact ⟨trivial, hpure⟩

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
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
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
  refine abiCallOk_fixedX18_to_subroutine_ok_core (fun _ h _ => h) hfrozen hctx ?_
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
info: '_private.ProofLib.Arm64.Testing.DslBridgeTests.0.ProofLib.Testing.DslBridgeTests.zirconInc_abiCallOk_to_subroutine_ok_core' depends on axioms: [propext,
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
  AtomSep.pure ↦ 4
  Reaches ↦ 4
  AtomSep.sepExists ↦ 4
  AtomSep.sepConj ↦ 8
-/
#guard_msgs in
example {entry : BitVec 64} {ctx : AtomSep.SepProp} {spec : AbiSpec} {cap : Nat}
    (hcap : spec.stackNeed ≤ cap)
    (habi_sysv : AbiCallOk (fun _ => False) entry ctx spec)
    (hrest : True) :
    spec.stackNeed ≤ cap ∧ AbiCallOk (fun _ => False) entry ctx spec .fixedX18 ∧ True :=
  ⟨hcap, habi_sysv, hrest⟩

-- Smoke tests for pure-memory witness patching helpers (`patchRw*`).
example (m : Memory) :
    (patchRw m 0x1000#64 [0xaa#8, 0xbb#8]).cells 0x1001#64 = some (some (Perm.rw, {}), 0xbb#8) :=
  patchRw_in (by decide)

example (m : Memory) :
    (patchRw m 0x1000#64 [0xaa#8, 0xbb#8]).cells 0x1002#64 = m.cells 0x1002#64 :=
  patchRw_other (by decide)

example (m : Memory) :
    (patchRw m 0x1000#64 [0xaa#8, 0xbb#8]).perm 0x1001#64 = some Perm.rw ∧
    (patchRw m 0x1000#64 [0xaa#8, 0xbb#8]).isLazyFree 0x1001#64 = false ∧
    (patchRw m 0x1000#64 [0xaa#8, 0xbb#8]).read8 0x1001#64 = 0xbb#8 :=
  patchRw_self (by decide) 1 (by decide)

example {m : Memory} (hm : Specs.Dsl.UserVaMapped m) :
    Specs.Dsl.UserVaMapped (patchRw m 0x1000#64 [0xaa#8, 0xbb#8]) :=
  patchRw_userVaMapped hm (by decide)

example {img : Arm64.Process.ElfImage} {m : Memory} (hcode : Specs.Dsl.ElfCodeLoaded img m)
    (hdisj : ∀ reg ∈ img.segments, (reg.perm = Perm.rx ∨ reg.perm = Perm.ro) →
      ∀ i, i < reg.bytes.length → ¬ (((reg.start + BitVec.ofNat 64 i) - 0x400000#64).toNat < 2)) :
    Specs.Dsl.ElfCodeLoaded img (patchRw m 0x400000#64 [0xaa#8, 0xbb#8]) :=
  patchRw_elfCodeLoaded hcode hdisj

-- Positive regression: default `hstd` auto-discharges for states derived from `ElfImage.loadState`
-- without unfolding opaque `SepProp` hypotheses.
example (img : Arm64.Process.ElfImage) (inputs : Arm64.Process.ProcessInputs) (s_load : State)
    (hload : img.loadState inputs = .ok s_load)
    (pc' sp' : BitVec 64) (rb : MachineRegs) (P : AtomSep.SepProp) [SepNoStop P] :
    let s0 : State := { s_load with pc := pc', sp := sp', mem := patchRw s_load.mem 0x1000#64 [0#8] }
    Specs.Dsl.WellFormedEntry s0 →
    (stateBaseWorldAt .gib64 s0 ⊢ |==> (regsOwn rb ∗ P)) →
    rb = MachineRegs.ofState s0 ∧ Specs.Dsl.Satisfies (toDslAt s0 P) s0.mem := by
  intro s0 hwf hupd
  exact dsl_init_of_stateBaseWorldAt_bupd .gib64 hwf hupd

example (img : Arm64.Process.ElfImage) (inputs : Arm64.Process.ProcessInputs) (s_load : State)
    (hload : img.loadState inputs = .ok s_load)
    (pc' : BitVec 64) {onExit : Arm64.Process.ProcessOutcome → Prop} :
    let s1 : State := { s_load with regs := s_load.regs.write 8#5 93#64 }
    s1.status = .Running → s1.pc = pc' → UserVaMappedMem s1.mem →
    (stateBaseWorld s1 ⊢ ExecAt onExit pc') → SigStateInvState s1 →
    Arm64.Process.ProcessRunsTo Program.pureMem (Arm64.Process.MtState.ofSingle s1) onExit (fun _ => False) := by
  intro s1 hrun hpc hva hexec hsig
  exact stateBaseWorld_adequacy hrun hpc hva hexec hsig

-- Negative regression: a state with a closed standard stream must not pass `hstd`/`hfd1`/`hfd2`/`hcwd`/`humask`/`hofd` automatically.
/--
error: could not synthesize default value for parameter 'hstd' using tactics
---
error: Tactic `assumption` failed

case hfs
s_base : State
rb : MachineRegs
P : AtomSep.SepProp
inst✝ : SepNoStop P
hicache : ∀ (a : BitVec 64), s_base.icache a = ICacheState.synced
s0 : State := ⋯
hwf : WellFormedEntry s0
hupd : stateBaseWorldAt VaGranularity.gib64 s0 ⊢ |==> (regsOwn rb ∗ P)
⊢ CpuState.fs ?s_load = Process.initFsState ?inputs
---
error: could not synthesize default value for parameter 'hfd1' using tactics
---
error: Tactic `assumption` failed

case hfs
s_base : State
rb : MachineRegs
P : AtomSep.SepProp
inst✝ : SepNoStop P
hicache : ∀ (a : BitVec 64), s_base.icache a = ICacheState.synced
s0 : State := ⋯
hwf : WellFormedEntry s0
hupd : stateBaseWorldAt VaGranularity.gib64 s0 ⊢ |==> (regsOwn rb ∗ P)
⊢ CpuState.fs ?s_load = Process.initFsState ?inputs
---
error: could not synthesize default value for parameter 'hfd2' using tactics
---
error: Tactic `assumption` failed

case hfs
s_base : State
rb : MachineRegs
P : AtomSep.SepProp
inst✝ : SepNoStop P
hicache : ∀ (a : BitVec 64), s_base.icache a = ICacheState.synced
s0 : State := ⋯
hwf : WellFormedEntry s0
hupd : stateBaseWorldAt VaGranularity.gib64 s0 ⊢ |==> (regsOwn rb ∗ P)
⊢ CpuState.fs ?s_load = Process.initFsState ?inputs
---
error: could not synthesize default value for parameter 'hcwd' using tactics
---
error: Tactic `assumption` failed

case hfs
s_base : State
rb : MachineRegs
P : AtomSep.SepProp
inst✝ : SepNoStop P
hicache : ∀ (a : BitVec 64), s_base.icache a = ICacheState.synced
s0 : State := ⋯
hwf : WellFormedEntry s0
hupd : stateBaseWorldAt VaGranularity.gib64 s0 ⊢ |==> (regsOwn rb ∗ P)
⊢ CpuState.fs ?s_load = Process.initFsState ?inputs
---
error: could not synthesize default value for parameter 'humask' using tactics
---
error: Tactic `assumption` failed

case hfs
s_base : State
rb : MachineRegs
P : AtomSep.SepProp
inst✝ : SepNoStop P
hicache : ∀ (a : BitVec 64), s_base.icache a = ICacheState.synced
s0 : State := ⋯
hwf : WellFormedEntry s0
hupd : stateBaseWorldAt VaGranularity.gib64 s0 ⊢ |==> (regsOwn rb ∗ P)
⊢ CpuState.fs ?s_load = Process.initFsState ?inputs
---
error: could not synthesize default value for parameter 'hmov' using tactics
---
error: Tactic `assumption` failed

case h
s_base : State
rb : MachineRegs
P : AtomSep.SepProp
inst✝ : SepNoStop P
hicache : ∀ (a : BitVec 64), s_base.icache a = ICacheState.synced
s0 : State := ⋯
hwf : WellFormedEntry s0
hupd : stateBaseWorldAt VaGranularity.gib64 s0 ⊢ |==> (regsOwn rb ∗ P)
⊢ AapcsEntry s0 ?entry
---
error: could not synthesize default value for parameter 'hofd' using tactics
---
error: Tactic `assumption` failed

case hfs
s_base : State
rb : MachineRegs
P : AtomSep.SepProp
inst✝ : SepNoStop P
hicache : ∀ (a : BitVec 64), s_base.icache a = ICacheState.synced
s0 : State := ⋯
hwf : WellFormedEntry s0
hupd : stateBaseWorldAt VaGranularity.gib64 s0 ⊢ |==> (regsOwn rb ∗ P)
⊢ CpuState.fs ?s_load = Process.initFsState ?inputs
-/
#guard_msgs in
example (s_base : State) (rb : MachineRegs) (P : AtomSep.SepProp) [SepNoStop P]
    (hicache : ∀ a, s_base.icache a = .synced) :
    let s0 : State := { s_base with os := { s_base.os with fs := s_base.fs.setStdioClosed 0b010#3 } }
    Specs.Dsl.WellFormedEntry s0 →
    (stateBaseWorldAt .gib64 s0 ⊢ |==> (regsOwn rb ∗ P)) →
    rb = MachineRegs.ofState s0 ∧ Specs.Dsl.Satisfies (toDslAt s0 P) s0.mem := by
  intro s0 hwf hupd
  exact dsl_init_of_stateBaseWorldAt_bupd .gib64 hwf hupd

/-! ## 6. Constant-Time `FnEncoding` Support (`constant_time c_spec` & `constant_time rust_spec`) -/

/-- Rust CT encoding with `sret`, `pub`, dependent `secret`, `output`, and `valid_layout`. -/
constant_time rust_spec ctRustSretEnc
    fn% (uPtr : ptr, scalarPtr : ptr, outPtr : sret)
    pub (u : { bs : List (BitVec 8) // bs.length = 32 })
    secret (k : { bs : List (BitVec 8) // bs.length = u.val.length })
    output (out : List (BitVec 8)) where
  valid_layout sp => 4096 ≤ sp.toNat ∧ outPtr ≠ 0#64 ∧ scalarPtr ≠ 0#64 ∧ uPtr ≠ 0#64
  preserves uPtr ↦ₛ u.val
  requires  scalarPtr ↦ₛ k.val
  requires  memRegion outPtr 32
  ensures   outPtr ↦ₛ out
  ensures   scalarPtr ↦ₛ k.val
  stack     4096

example :
    ctRustSretEnc.validLayout 0x8000#64 (0x1000#64, 0x2000#64, 0x3000#64)
      ⟨List.replicate 32 0#8, by decide⟩ =
      (4096 ≤ (0x8000#64 : BitVec 64).toNat ∧
       (0x3000#64 : BitVec 64) ≠ 0#64 ∧
       (0x2000#64 : BitVec 64) ≠ 0#64 ∧
       (0x1000#64 : BitVec 64) ≠ 0#64) :=
  rfl

example (uPtr scalarPtr outPtr : BitVec 64)
    (u : { bs : List (BitVec 8) // bs.length = 32 })
    (k : { bs : List (BitVec 8) // bs.length = u.val.length }) (s0 : State) :
    ctRustSretEnc.pre (uPtr, scalarPtr, outPtr) u k s0 =
      (⌜s0.readReg64 .x0 = uPtr ∧ s0.readReg64 .x1 = scalarPtr ∧ s0.readReg64 .x8 = outPtr⌝ ∗
        (uPtr ↦ₛ u.val) ∗ (scalarPtr ↦ₛ k.val) ∗ memRegion outPtr 32 ∗ stackFrame s0 4096) :=
  rfl

/-- C CT encoding with pinned public ABI argument, `: ptr` return, `env`, and `∀` layout ghost. -/
constant_time c_spec ctCHashEnc (armcapEnv : BitVec 32 → Specs.Dsl.SepProp) (armcap : BitVec 32)
    fn% (dataPtr : ptr, _ : usize := BitVec.ofNat 64 n, outPtr : ptr) : ptr
    ∀ (rt : Nat)
    pub (n : Nat)
    secret (msg : { bs : List (BitVec 8) // bs.length = n })
    output (digest : List (BitVec 8)) where
  valid_layout dataPtr ≠ 0#64
  valid_layout sp => 512 ≤ sp.toNat ∧ outPtr ≠ 0#64 ∧ rt < 16
  env       armcapEnv armcap
  preserves dataPtr ↦ₛ msg.val
  requires  memRegion outPtr 32
  ensures   outPtr ↦ₛ digest
  returns   outPtr
  stack     512

/-- C CT encoding with omitted `pub` (`Unit`), omitted `output` (`Unit`), and omitted `valid_layout` (`True`). -/
constant_time c_spec ctNoPubNoOutEnc
    fn% (dstPtr : ptr, keyPtr : ptr)
    secret (key : List (BitVec 8)) where
  preserves keyPtr ↦ₛ key
  requires  memRegion dstPtr 16
  ensures   dstPtr ↦ₛ key
  stack     128

example (dstPtr keyPtr : BitVec 64) :
    ctNoPubNoOutEnc.validLayout 0x4000#64 (dstPtr, keyPtr) () = True :=
  rfl

/-- `abbrev constant_time c_spec` and `abbrev constant_time rust_spec` elaborate as `abbrev`s. -/
abbrev constant_time c_spec ctAbbrevCEnc
    fn% (p : ptr)
    secret (k : BitVec 64) where
  preserves p ↦₆₄ k
  stack     64

abbrev constant_time rust_spec ctAbbrevRustEnc
    fn% (p : ptr)
    secret (k : BitVec 64) where
  preserves p ↦₆₄ k
  stack     64

/-- Non-reserved `pub`, `secret`, and `output` remain valid parameter names in standard `c_spec`
    and in `constant_time c_spec`. -/
c_spec nonReservedCtNamesSpec fn% (pub : ptr, secret : ptr, output : ptr) : ptr where
  returns output

constant_time c_spec nonReservedCtNamesCtEnc
    fn% (pub : ptr, secret : ptr, output : ptr)
    secret (k : BitVec 64) where
  preserves secret ↦₆₄ k
  requires  memRegion output 8
  ensures   output ↦₆₄ k
  valid_layout pub ≠ 0#64
  stack     64

/-- Hygienic `valid_layout` binder is never shadowed by a `fn%` or `pub` binder named `sp`. -/
constant_time c_spec ctShadowedSpEnc
    fn% (sp : ptr)
    secret (k : BitVec 64) where
  valid_layout stk => 4096 ≤ stk.toNat ∧ sp ≠ 0#64
  requires sp ↦₆₄ k
  ensures  sp ↦₆₄ k
  stack    4096

example :
    ctShadowedSpEnc.validLayout 0x8000#64 0x1000#64 () =
      (4096 ≤ (0x8000#64 : BitVec 64).toNat ∧ (0x1000#64 : BitVec 64) ≠ 0#64) :=
  rfl

/-- error: 'secret' clause is only valid in constant-time specs; use 'constant_time c_spec' -/
#guard_msgs in
c_spec badSecretWithoutCtKw fn% (p : ptr) secret (k : BitVec 64) where
  preserves p ↦₆₄ k

/-- error: 'secret' clause is only valid in constant-time specs; use 'constant_time rust_spec' -/
#guard_msgs in
rust_spec badRustSecretWithoutCtKw fn% (p : ptr) secret (k : BitVec 64) where
  preserves p ↦₆₄ k

/-- error: 'pub' clause is only valid in constant-time specs; use 'constant_time c_spec' -/
#guard_msgs in
c_spec badPubWithoutCtKw fn% (p : ptr) pub (n : Nat) where
  stack 64

/-- error: 'output' clause is only valid in constant-time specs; use 'constant_time c_spec' -/
#guard_msgs in
c_spec badOutputWithoutCtKw fn% (p : ptr) output (out : BitVec 64) where
  stack 64

/-- error: 'valid_layout' clause is only valid in constant-time specs; use 'constant_time c_spec' -/
#guard_msgs in
c_spec badValidLayoutWithoutCt fn% (p : ptr) where
  valid_layout p ≠ 0#64

/-- error: 'valid_layout' clause is only valid in constant-time specs; use 'constant_time rust_spec' -/
#guard_msgs in
rust_spec badRustValidLayoutWithoutCt fn% (p : ptr) where
  valid_layout p ≠ 0#64

/-- error: constant-time spec requires a 'secret (...)' clause -/
#guard_msgs in
constant_time c_spec badCtMissingSecret fn% (p : ptr) pub (n : Nat) where
  stack 64

/-- error: constant-time spec requires a 'secret (...)' clause -/
#guard_msgs in
constant_time rust_spec badCtNoClauses fn% (p : ptr) where
  stack 64

/-- error: constant-time 'FnEncoding' specs require total normal return ('on_panic', 'on_exit', and 'on_oom' are not supported) -/
#guard_msgs in
constant_time c_spec badCtWithPanic fn% (p : ptr) secret (k : BitVec 64) where
  panics_when p = 0#64

/-- error: unknown constant-time header clause 'bogus'; expected 'pub', 'secret', or 'output' -/
#guard_msgs in
constant_time c_spec badCtHeaderKw fn% (p : ptr) bogus (k : BitVec 64) where
  stack 64

/-- Positive CT layout-pointer test: `ptr`, `sret`, `sp`, applied `slice8`/`slice64`/`slice_ptr`,
    pinned anonymous scalars (`_ : u64 := ...`), and ignored anonymous scalars (`_ : u32`) are
    all accepted in `constant_time rust_spec` / `constant_time c_spec`. -/
constant_time rust_spec ctAllowedLayoutPointersEnc
    fn% (buf : slice8 msg.val, words : slice64 ws.val, raw : slice_ptr msg.val,
         _ : u64 := k, _ : u32, outPtr : sret, stk : sp)
    pub (n : Nat)
    secret (k : BitVec 64) (msg : { bs : List (BitVec 8) // bs.length = n })
           (ws : { xs : List (BitVec 64) // xs.length = n }) where
  valid_layout sp => sp = stk ∧ buf ≠ 0#64 ∧ words ≠ 0#64 ∧ raw ≠ 0#64 ∧ outPtr ≠ 0#64
  preserves buf ↦ₛ msg.val
  preserves outPtr ↦₆₄ k
  stack 64

/-- error: named non-pointer 'fn%' parameter 'key' is not allowed in 'constant_time c_spec' (named 'fn%' parameters enter public 'Layout'); bind scalar inputs in 'pub (...)' or 'secret (...)' and pass '_ : <type> := <expr>' in 'fn% (...)' (only 'ptr', 'sret', 'sp', and applied 'slice8'/'slice64'/'slice_ptr' layout pointers may be named in 'fn%') -/
#guard_msgs in
constant_time c_spec badCtNamedU64 fn% (key : u64, out : ptr) secret (k : BitVec 64) where
  preserves out ↦₆₄ k

/-- error: named non-pointer 'fn%' parameter 'n' is not allowed in 'constant_time rust_spec' (named 'fn%' parameters enter public 'Layout'); bind scalar inputs in 'pub (...)' or 'secret (...)' and pass '_ : <type> := <expr>' in 'fn% (...)' (only 'ptr', 'sret', 'sp', and applied 'slice8'/'slice64'/'slice_ptr' layout pointers may be named in 'fn%') -/
#guard_msgs in
constant_time rust_spec badCtNamedUsize fn% (p : ptr, n : usize) secret (k : BitVec 64) where
  preserves p ↦₆₄ k

/-- error: named non-pointer 'fn%' parameter 'flag' is not allowed in 'constant_time c_spec' (named 'fn%' parameters enter public 'Layout'); bind scalar inputs in 'pub (...)' or 'secret (...)' and pass '_ : <type> := <expr>' in 'fn% (...)' (only 'ptr', 'sret', 'sp', and applied 'slice8'/'slice64'/'slice_ptr' layout pointers may be named in 'fn%') -/
#guard_msgs in
constant_time c_spec badCtNamedBoolReg fn% (p : ptr, flag : bool @ .x3) secret (k : BitVec 64) where
  preserves p ↦₆₄ k

/-- error: named non-pointer 'fn%' parameter 'sl' is not allowed in 'constant_time rust_spec' (named 'fn%' parameters enter public 'Layout'); bind scalar inputs in 'pub (...)' or 'secret (...)' and pass '_ : <type> := <expr>' in 'fn% (...)' (only 'ptr', 'sret', 'sp', and applied 'slice8'/'slice64'/'slice_ptr' layout pointers may be named in 'fn%') -/
#guard_msgs in
constant_time rust_spec badCtBareSlice8 fn% (sl : slice8) secret (k : BitVec 64) where
  preserves sl.1 ↦₆₄ k

/-- error: named non-pointer 'fn%' parameter 'tag' is not allowed in 'constant_time c_spec' (named 'fn%' parameters enter public 'Layout'); bind scalar inputs in 'pub (...)' or 'secret (...)' and pass '_ : <type> := <expr>' in 'fn% (...)' (only 'ptr', 'sret', 'sp', and applied 'slice8'/'slice64'/'slice_ptr' layout pointers may be named in 'fn%') -/
#guard_msgs in
constant_time c_spec badCtCustomType fn% (p : ptr, tag : BitVec 64) secret (k : BitVec 64) where
  preserves p ↦₆₄ k

/-- error: named non-pointer 'fn%' parameter 'x' is not allowed in 'constant_time c_spec' (named 'fn%' parameters enter public 'Layout'); bind scalar inputs in 'pub (...)' or 'secret (...)' and pass '_ : <type> := <expr>' in 'fn% (...)' (only 'ptr', 'sret', 'sp', and applied 'slice8'/'slice64'/'slice_ptr' layout pointers may be named in 'fn%') -/
#guard_msgs in
constant_time c_spec badCtParenScalar fn% (p : ptr, x : (u64)) secret (k : BitVec 64) where
  preserves p ↦₆₄ k

/-- error: named non-pointer 'fn%' parameter 'a' is not allowed in 'constant_time rust_spec' (named 'fn%' parameters enter public 'Layout'); bind scalar inputs in 'pub (...)' or 'secret (...)' and pass '_ : <type> := <expr>' in 'fn% (...)' (only 'ptr', 'sret', 'sp', and applied 'slice8'/'slice64'/'slice_ptr' layout pointers may be named in 'fn%') -/
#guard_msgs in
constant_time rust_spec badCtMultiScalar fn% (a b : u64, p : ptr) secret (k : BitVec 64) where
  preserves p ↦₆₄ k

/-! ## 7. `u128`/`i128`, `f32`/`f64`, `rust_bool`, `memRegionRO`, `oom_when`+`on_exit`, and `RustAbi` -/

example (a : BitVec 64) (v : BitVec 128) :
    (a ↦₁₂₈ᵣ v) =
      (pointsTo64RO a (v.extractLsb' 0 64) ∗ pointsTo64RO (a + 8#64) (v.extractLsb' 64 64)) := rfl

example (a : BitVec 64) (n : Nat) :
    memRegionRO a n = (∃∗ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ pointsToBytesRO a bs) := rfl

/-- `(u8, u128)` skips odd register `x1` to align `u128` into `(x2, x3)` and returns in `(x0, x1)`. -/
rust_spec u8U128AlignSpec fn% (tag : u8, x : u128) : u128 where
  returns (x + tag.zeroExtend 128)

example (tag : BitVec 8) (x : BitVec 128) (s0 : State) :
    u8U128AlignSpec.pre (tag, x) s0 =
      Specs.Dsl.SepProp.pure
        ((s0.readReg32 .x0).truncate 8 = tag ∧
         s0.readReg64 .x2 = x.extractLsb' 0 64 ∧
         s0.readReg64 .x3 = x.extractLsb' 64 64) := rfl

example (tag : BitVec 8) (x : BitVec 128) (s0 sf : State) :
    u8U128AlignSpec.post (tag, x) s0 sf =
      Specs.Dsl.SepProp.pure
        (sf.readReg64 .x0 = (x + tag.zeroExtend 128).extractLsb' 0 64 ∧
         sf.readReg64 .x1 = (x + tag.zeroExtend 128).extractLsb' 64 64) := rfl

/-- `u128` at GP slot 7 skips `x7`, spills to `[sp, sp + 16)`, and exhausts `NGRN := 8` so the
    subsequent `u64` spills to `[sp + 16, sp + 24)` rather than backfilling `x7`. -/
rust_spec u128SpillAt7Spec
    fn% (a0 : u64, a1 : u64, a2 : u64, a3 : u64, a4 : u64, a5 : u64, a6 : u64,
         x : u128, tail : u64) : (ret : i128) where
  ensures_pure ret = x + tail.zeroExtend 128

example (a0 a1 a2 a3 a4 a5 a6 tail : BitVec 64) (x : BitVec 128) (s0 : State) :
    u128SpillAt7Spec.pre (a0, a1, a2, a3, a4, a5, a6, x, tail) s0 =
      (⌜s0.readReg64 .x0 = a0 ∧ s0.readReg64 .x1 = a1 ∧ s0.readReg64 .x2 = a2 ∧
        s0.readReg64 .x3 = a3 ∧ s0.readReg64 .x4 = a4 ∧ s0.readReg64 .x5 = a5 ∧
        s0.readReg64 .x6 = a6⌝ ∗
       ((s0.sp ↦₁₂₈ x) ∗ ((s0.sp + 16#64) ↦₆₄ tail))) := rfl

example (a0 a1 a2 a3 a4 a5 a6 tail : BitVec 64) (x : BitVec 128) (s0 sf : State) :
    u128SpillAt7Spec.post (a0, a1, a2, a3, a4, a5, a6, x, tail) s0 sf =
      (⌜sf.readReg64 .x1 ++ sf.readReg64 .x0 = x + tail.zeroExtend 128⌝ ∗
       (memRegion sf.sp 16 ∗ memRegion (sf.sp + 16#64) 8)) := rfl

/-- Spilled `u128` after one 8-byte stack argument aligns `NSAA` from `+8` up to `+16`. -/
rust_spec u128SpillAfter9Spec
    fn% (a0 : u64, a1 : u64, a2 : u64, a3 : u64, a4 : u64, a5 : u64, a6 : u64, a7 : u64,
         a8 : u64, x : u128) : u128 where
  returns x

example (a0 a1 a2 a3 a4 a5 a6 a7 a8 : BitVec 64) (x : BitVec 128) (s0 : State) :
    u128SpillAfter9Spec.pre (a0, a1, a2, a3, a4, a5, a6, a7, a8, x) s0 =
      (⌜s0.readReg64 .x0 = a0 ∧ s0.readReg64 .x1 = a1 ∧ s0.readReg64 .x2 = a2 ∧
        s0.readReg64 .x3 = a3 ∧ s0.readReg64 .x4 = a4 ∧ s0.readReg64 .x5 = a5 ∧
        s0.readReg64 .x6 = a6 ∧ s0.readReg64 .x7 = a7⌝ ∗
       ((s0.sp ↦₆₄ a8) ∗ ((s0.sp + 16#64) ↦₁₂₈ x))) := rfl

/-- Mixed GP and SIMD/FP arguments allocate independent `NGRN` and `NSRN` counters (`x0, s0, w1, d1, x2:x3`). -/
rust_spec mixedGpFpSpec
    fn% (a : u64, x : f32, b : u32, y : f64, c : u128) : f64 where
  returns y

example (a : BitVec 64) (x b : BitVec 32) (y : BitVec 64) (c : BitVec 128) (s0 : State) :
    mixedGpFpSpec.pre (a, x, b, y, c) s0 =
      Specs.Dsl.SepProp.pure
        (s0.readReg64 .x0 = a ∧
         s0.readVReg32 0#5 = x ∧
         s0.readReg32 .x1 = b ∧
         s0.readVReg64 1#5 = y ∧
         s0.readReg64 .x2 = c.extractLsb' 0 64 ∧
         s0.readReg64 .x3 = c.extractLsb' 64 64) := rfl

example (a : BitVec 64) (x b : BitVec 32) (y : BitVec 64) (c : BitVec 128) (s0 sf : State) :
    mixedGpFpSpec.post (a, x, b, y, c) s0 sf =
      Specs.Dsl.SepProp.pure (sf.readVReg64 0#5 = y) := rfl

/-- SIMD/FP arguments past `v7` spill to 8-byte outgoing `NSAA` slots; named `: (ret : f32)` reads `S0`. -/
rust_spec fpNamedRetAndSpillSpec
    fn% (f0 : f32, f1 : f32, f2 : f32, f3 : f32, f4 : f32, f5 : f32, f6 : f32, f7 : f32,
         f8 : f64, f9 : f32) : (ret : f32) where
  ensures_pure ret = f9

example (f0 f1 f2 f3 f4 f5 f6 f7 f9 : BitVec 32) (f8 : BitVec 64) (s0 : State) :
    fpNamedRetAndSpillSpec.pre (f0, f1, f2, f3, f4, f5, f6, f7, f8, f9) s0 =
      (⌜s0.readVReg32 0#5 = f0 ∧ s0.readVReg32 1#5 = f1 ∧ s0.readVReg32 2#5 = f2 ∧
        s0.readVReg32 3#5 = f3 ∧ s0.readVReg32 4#5 = f4 ∧ s0.readVReg32 5#5 = f5 ∧
        s0.readVReg32 6#5 = f6 ∧ s0.readVReg32 7#5 = f7⌝ ∗
       ((s0.sp ↦₆₄ f8) ∗ ((s0.sp + 8#64) ↦₃₂ f9) ∗ memRegion (s0.sp + 12#64) 4)) := rfl

example (f0 f1 f2 f3 f4 f5 f6 f7 f9 : BitVec 32) (f8 : BitVec 64) (s0 sf : State) :
    fpNamedRetAndSpillSpec.post (f0, f1, f2, f3, f4, f5, f6, f7, f8, f9) s0 sf =
      (⌜sf.readVReg32 0#5 = f9⌝ ∗
       (memRegion sf.sp 8 ∗ memRegion (sf.sp + 8#64) 8)) := rfl

/-- `rust_bool` enforces full 32-bit `0#32`/`1#32` in GP registers and return `W0`, and 1-byte
    `strb`/`ldrb` in an 8-byte stack slot when spilled past `x7`. -/
rust_spec rustBoolSpec
    fn% (b : rust_bool, a1 : u64, a2 : u64, a3 : u64, a4 : u64, a5 : u64, a6 : u64, a7 : u64,
         spilled : rust_bool) : rust_bool where
  returns (b && spilled)

example (b spilled : Bool) (a1 a2 a3 a4 a5 a6 a7 : BitVec 64) (s0 : State) :
    rustBoolSpec.pre (b, a1, a2, a3, a4, a5, a6, a7, spilled) s0 =
      (⌜s0.readReg32 .x0 = (if b then 1#32 else 0#32) ∧
        s0.readReg64 .x1 = a1 ∧ s0.readReg64 .x2 = a2 ∧ s0.readReg64 .x3 = a3 ∧
        s0.readReg64 .x4 = a4 ∧ s0.readReg64 .x5 = a5 ∧ s0.readReg64 .x6 = a6 ∧
        s0.readReg64 .x7 = a7⌝ ∗
       ((s0.sp ↦₈ if spilled then 1#8 else 0#8) ∗ memRegion (s0.sp + 1#64) 7)) := rfl

example (b spilled : Bool) (a1 a2 a3 a4 a5 a6 a7 : BitVec 64) (s0 sf : State) :
    rustBoolSpec.post (b, a1, a2, a3, a4, a5, a6, a7, spilled) s0 sf =
      (⌜sf.readReg32 .x0 = if (b && spilled) then 1#32 else 0#32⌝ ∗ memRegion sf.sp 8) := rfl

/-- `#![no_std]` `brk #1` OOM trap (`Exited 101#64`) composes cleanly with `oom_when` via `on_exit`. -/
rust_spec nostdOomExitSpec fn% (n : usize) : ptr where
  oom_when n.toNat > 1024
  on_exit code => ⌜code = 101#64 ∧ n.toNat > 1024⌝
  returns 0x1000#64

example (n code : BitVec 64) (s0 sf : State) :
    nostdOomExitSpec.onOom n s0 sf = Specs.Dsl.SepProp.pure (n.toNat > 1024) ∧
    nostdOomExitSpec.onExit n code s0 sf = Specs.Dsl.SepProp.pure (code = 101#64 ∧ n.toNat > 1024) :=
  ⟨rfl, rfl⟩

/-- Smoke tests for all expanded `RustAbi` return encoders and in-memory layouts. -/
rust_spec rustAbiOptionU8Spec fn% (x : u8) : RustAbi.optionU8 where
  returns (if x = 0#8 then none else some x)

rust_spec rustAbiResultU8Spec fn% (x : u8) : RustAbi.resultU8 where
  returns (if x = 0#8 then .error 1#8 else .ok x)

rust_spec rustAbiOptionCharSpec fn% (c : u32) : RustAbi.optionChar where
  returns (if c.toNat ≤ 0x7f then some c else none)

rust_spec rustAbiOptionNzU8Spec fn% (x : u8) : RustAbi.optionNonZeroU8 where
  returns (if x = 0#8 then none else some x)

rust_spec rustAbiOptionNzU16Spec fn% (x : u16) : RustAbi.optionNonZeroU16 where
  returns (if x = 0#16 then none else some x)

rust_spec rustAbiOptionNzU128Spec fn% (x : u128) : RustAbi.optionNonZeroU128 where
  returns (if x = 0#128 then none else some x)

rust_spec rustAbiOptOptNz64Spec fn% (x : u64) : RustAbi.optionOptionNonZero64 where
  returns (if x = 0#64 then some none else some (some x))

rust_spec rustAbiResOptNz64Spec fn% (x : u64) : RustAbi.resultOptionNonZero64 where
  returns (if x = 0#64 then .ok none else .ok (some x))

rust_spec rustAbiResUnitNz64Spec fn% (x : u64) : RustAbi.resultUnitNonZero64 where
  returns (if x = 0#64 then .ok () else .error x)

rust_spec rustAbiRawSliceSpec fn% (p : ptr, n : usize) : RustAbi.rawSlicePtr where
  returns (p, n)

rust_spec rustAbiNonNullSliceSpec fn% (p : ptr, n : usize) : RustAbi.nonNullSlice where
  returns (p, n)

rust_spec rustAbiOptNonNullSliceSpec fn% (p : ptr, n : usize) : RustAbi.optionNonNullSlice where
  returns (if p = 0#64 then none else some (p, n))

rust_spec rustAbiOptionF32Spec fn% (b : rust_bool, x : f32) : RustAbi.optionF32 where
  returns (if b then some x else none)

rust_spec rustAbiOptionF64Spec fn% (b : rust_bool, x : f64) : RustAbi.optionF64 where
  returns (if b then some x else none)

rust_spec rustAbiPairF32Spec fn% (x : f32, y : f32) : RustAbi.pairF32 where
  returns (x, y)

rust_spec rustAbiPairF64Spec fn% (x : f64, y : f64) : RustAbi.pairF64 where
  returns (x, y)

rust_spec rustAbiPairU64BoolSpec fn% (a : u64, b : u64) : RustAbi.pairU64Bool where
  returns (a + b, a.toNat + b.toNat ≥ 2 ^ 64)

rust_spec rustAbiPairU32BoolSpec fn% (a : u32, b : u32) : RustAbi.pairU32Bool where
  returns (a + b, a.toNat + b.toNat ≥ 2 ^ 32)

rust_spec rustAbiPairU16BoolSpec fn% (a : u16, b : u16) : RustAbi.pairU16Bool where
  returns (a + b, a.toNat + b.toNat ≥ 2 ^ 16)

rust_spec rustAbiPairU8BoolSpec fn% (a : u8, b : u8) : RustAbi.pairU8Bool where
  returns (a + b, a.toNat + b.toNat ≥ 2 ^ 8)

rust_spec rustAbiPairValBoolSpec fn% (p : ptr, flag : rust_bool) : (RustAbi.pairValBool RustAbi.optionNonNull64) where
  returns (if p = 0#64 then none else some p, flag)

example (sf : State) (p : BitVec 64) (v : BitVec 128) :
    RustAbi.optionU8.holds sf none = (sf.readReg32 .x0 = 0#32) ∧
    RustAbi.resultU8.holds sf (.error 7#8) = (sf.readReg32 .x0 = 1#32 ∧ (sf.readReg32 .x1).truncate 8 = 7#8) ∧
    RustAbi.optionChar.holds sf none = (sf.readReg32 .x0 = 0xffff_ffff#32) ∧
    RustAbi.optionF32.holds sf (some 0x3f80_0000#32) = (sf.readReg32 .x0 = 1#32 ∧ sf.readVReg32 0#5 = 0x3f80_0000#32) ∧
    RustAbi.optionF64.holds sf (some 0x3ff0_0000_0000_0000#64) = (sf.readReg64 .x0 = 1#64 ∧ sf.readVReg64 0#5 = 0x3ff0_0000_0000_0000#64) ∧
    RustAbi.tupleValBoolRet (fun s x => s.readReg64 .x0 = x) sf (p, true) = (sf.readReg64 .x0 = p ∧ sf.readReg32 .x1 = 1#32) ∧
    RustAbi.optionU128At p none = ((p ↦₁₂₈ 0#128) ∗ memRegion (p + 16#64) 16) ∧
    RustAbi.optionU128At p (some v) = ((p ↦₁₂₈ 1#128) ∗ ((p + 16#64) ↦₁₂₈ v)) ∧
    RustAbi.optionU128ShrAt p none = ((p ↦₁₂₈ᵣ 0#128) ∗ memRegionRO (p + 16#64) 16) ∧
    RustAbi.optionU128ShrAt p (some v) = ((p ↦₁₂₈ᵣ 1#128) ∗ ((p + 16#64) ↦₁₂₈ᵣ v)) ∧
    RustAbi.optionTagged64ShrAt 8 pointsTo64RO p none = ((p ↦₆₄ᵣ 0#64) ∗ memRegionRO (p + 8#64) 8) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- error: Explicit register override is not supported for 128-bit parameter type 'u128' -/
#guard_msgs in
rust_spec badU128RegOverride fn% (x : u128 @ .x0) where
  ensures_pure True

/-- error: Explicit register override is not supported for 128-bit return type 'u128' -/
#guard_msgs in
rust_spec badU128RetOverride fn% (x : u128) : u128 @ .x0 where
  returns x

end ProofLib.Testing.DslBridgeTests
