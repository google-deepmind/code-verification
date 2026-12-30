/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Builtins.Common
public import VerifiedLibraries.RustStd.Proofs.Builtins.CpuFeaturesCtor
import VerifiedLibraries.RustStd.Proofs.Builtins.InitCpuFeaturesV4
import VerifiedLibraries.RustStd.Proofs.Builtins.InitHaveLseV4
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.V5Helpers

/-!
# AArch64 CPU Feature Constructors (`VerifiedLibraries.RustStd.Proofs.Builtins.CpuFeatures`)

Verifies the `compiler_builtins` startup CPU-feature detection `.init_array` routines:
1. `init_have_lse_atomicsAtom` (`@[fn_spec "init_have_lse_atomics"]`, `.init_array[0]`):
   queries `getauxval(AT_HWCAP = 16)` and stores bit 8 (`HWCAP_ATOMICS`) into
   `__aarch64_have_lse_atomics` (`aarch64_have_lse_atomicsAtom`).
2. `init_cpu_featuresAtom` (`@[fn_spec "__init_cpu_features"]`, `.init_array[2]`):
   fast-returns if `__aarch64_cpu_features ≠ 0`, otherwise queries `AT_HWCAP` (`16`) and
   `AT_HWCAP2` (`26`) via `getauxval` and invokes `__init_cpu_features_constructor.isra.0`
   (verified in `VerifiedLibraries.RustStd.Proofs.Builtins.CpuFeaturesCtor`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. `init_have_lse_atomics` -/

/-- Compute the 1-byte LSE flag stored into `__aarch64_have_lse_atomics` from `AT_HWCAP`
    (`ubfx w0, w0, #8, #1`). -/
@[expose] def lseFlagOfHwcap (hwcap : BitVec 64) : BitVec 8 :=
  (((hwcap.truncate 32) >>> 8) &&& 1#32).truncate 8

/-- If `cpu.hwcapMatches hwcap hwcap2` and `cpu.lse = false`, then `lseFlagOfHwcap hwcap = 0#8`. -/
theorem lseFlagOfHwcap_eq_zero_of_lse_false {cpu : CpuProfile} {hwcap hwcap2 : BitVec 64}
    (hm : cpu.hwcapMatches hwcap hwcap2) (hlse : cpu.lse = false) :
    lseFlagOfHwcap hwcap = 0#8 := by
  have hbit : ∀ (b : Bool) (n : Nat), ((1#64 <<< n) &&& 256#64 = 0#64) →
      CpuProfile.bit64 b n &&& 256#64 = 0#64 := by
    intro b n hn
    cases b <;> simp [CpuProfile.bit64, hn]
  have hor : ∀ (a b : BitVec 64), a &&& 256#64 = 0#64 → b &&& 256#64 = 0#64 →
      (a ||| b) &&& 256#64 = 0#64 := by
    intro a b ha hb
    bv_solve
  have hcpu0 : cpu.hwcap &&& 256#64 = 0#64 := by
    unfold CpuProfile.hwcap
    rw [hlse]
    repeat (first | apply hor | exact hbit _ _ (by decide) | decide)
  have hmask : CpuProfile.hwcapMask &&& 256#64 = 256#64 := by decide
  have h256 : hwcap &&& 256#64 = 0#64 := by
    have h1 := congrArg (fun x : BitVec 64 => x &&& 256#64) hm.1
    rw [BitVec.and_assoc, hmask, hcpu0] at h1
    exact h1
  unfold lseFlagOfHwcap
  bv_solve

/-- Persistent `lseFlagGuard` bridge from `cpuProfileOwn cpu` and `cpu.hwcapMatches hwcap hwcap2`:
    when `cpu.lse = true`, `cpuProfileOwn cpu ⊢ cpuLse ⊢ lseFlagGuard _`; when `cpu.lse = false`,
    `lseFlagOfHwcap hwcap = 0#8` so `lseFlagGuard 0#8 = emp`. -/
theorem lseFlagGuard_of_hwcap (cpu : CpuProfile) {hwcap hwcap2 : BitVec 64}
    (hm : cpu.hwcapMatches hwcap hwcap2) :
    cpuProfileOwn cpu ⊢ lseFlagGuard (lseFlagOfHwcap hwcap) := by
  cases hlse : cpu.lse with
  | true =>
    exact Entails.trans (cpuLse_of_profile hlse) (lseFlagGuard_of_cpuLse _)
  | false =>
    rw [lseFlagOfHwcap_eq_zero_of_lse_false hm hlse, lseFlagGuard_zero]
    exact affine_elim _

/-- Persistent `lseFlagGuard` bridge from `cpuProfileOwn cpu` and `cpu.AuxvConsistent a`. -/
theorem lseFlagGuard_of_auxv (cpu : CpuProfile) (a : AuxvConfig)
    (haux : cpu.AuxvConsistent a) :
    cpuProfileOwn cpu ⊢ lseFlagGuard (lseFlagOfHwcap a.hwcap) :=
  lseFlagGuard_of_hwcap cpu haux

/-- Persistent `lseFlagGuard` bridge for an auxv pair list whose `AT_HWCAP` (`16#64`) entry
    equals `a.hwcap` under `cpu.AuxvConsistent a`. -/
theorem lseFlagGuard_of_auxv_pairs (cpu : CpuProfile) (a : AuxvConfig)
    (pairs : List (BitVec 64 × BitVec 64))
    (haux : cpu.AuxvConsistent a) (h16 : lookupAuxvFirst pairs 16#64 = a.hwcap) :
    cpuProfileOwn cpu ⊢ lseFlagGuard (lseFlagOfHwcap (lookupAuxvFirst pairs 16#64)) := by
  rw [h16]
  exact lseFlagGuard_of_auxv cpu a haux

/-- Contract for `init_have_lse_atomics()`: queries `getauxval(16)` and writes `lseFlagOfHwcap`
    into `lseAddr` (`__aarch64_have_lse_atomics`). -/
@[expose] def initHaveLseAtomicsSpec (lseAddr libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) (prevLse : BitVec 8) : AbiSpec where
  stackNeed := 48
  pre := fun _ =>
    ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn ∗
    ptsToU8 lseAddr .full prevLse
  post := fun _ _ =>
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn ∗
    ptsToU8 lseAddr .full (lseFlagOfHwcap (lookupAuxvFirst pairs 16#64))

#derive_abi_frames initHaveLseAtomicsSpec

/-- `init_have_lse_atomicsAtom` satisfies `initHaveLseAtomicsSpec`. -/
theorem init_have_lse_atomics_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) (prevLse : BitVec 8)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs))
    (hven : pl.veneerAt init_have_lse_atomicsAtom.id 0x8 = none) :
    AbiCallOk onExit (pl.atomAddr init_have_lse_atomicsAtom.id)
      (CodeAtomLoaded init_have_lse_atomicsAtom pl ∗ calleeCtx)
      (initHaveLseAtomicsSpec (pl.atomAddr aarch64_have_lse_atomicsAtom.id)
        libcAddr auxvPtr dqLibc dqAuxv pairs prevLse) := by
  open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5 AtomSep.ABI.V2 in
  let lseAddr := pl.atomAddr aarch64_have_lse_atomicsAtom.id
  let getauxvalV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 1 1
    pre := fun args =>
      match args with
      | [Val.int .w64 key] =>
          ⌜key ≠ 23#64 ∧ key ≠ 0#64 ∧
            (∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
          ErrnoOwn
      | _ => ⌜False⌝
    post := fun args rets =>
      match args, rets with
      | [Val.int .w64 key], [Val.int .w64 ret] =>
          ⌜ret = lookupAuxvFirst pairs key⌝ ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
          ErrnoOwn
      | _, _ => ⌜False⌝
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s => if s == 1 then lseAddr else 0#64
    calls := fun sym ccId spec => sym = 0 ∧ ccId = ccId_gpr 1 1 ∧ spec = getauxvalV4
    callsInd := fun _ _ _ => False
  }
  have hVen : (CodeAtomLoaded init_have_lse_atomicsAtom pl ∗ calleeCtx) ⊢
      AtomVeneersLoaded init_have_lse_atomicsAtom pl :=
    Entails.trans (affine_elim _)
      (atomVeneersLoaded_of_relocs (by
        intro r hr hkind
        have hrel : init_have_lse_atomicsAtom.relocs =
            [{ offset := 0x8, kind := .call26, target := .sym "getauxval" false, addend := 0 },
             { offset := 0x10, kind := .adrpHi21, target := .atom aarch64_have_lse_atomicsAtom.id 0, addend := 0 },
             { offset := 0x18, kind := .ldst8Lo12, target := .atom aarch64_have_lse_atomicsAtom.id 0, addend := 0 }] := by
          decide
        rw [hrel] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hven
        · cases hkind <;> cases ‹_›
        · cases hkind <;> cases ‹_›))
  have hLower := initHaveLse_lower_l2 (onExit := onExit) pl
    (CodeAtomLoaded init_have_lse_atomicsAtom pl ∗ calleeCtx) envCtx
    (sepConj_elim_left _ _) hVen rfl
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, rfl⟩
      refine ⟨rfl, ?_⟩
      refine Entails.trans (sepConj_elim_right _ _) ?_
      refine fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 32) (flavor := .sysv)
        (sig := CallSig.c 1 1 32 .sysv) (abiSpec := getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs)
        (v4Spec := getauxvalV4) rfl (by dsimp only [getauxvalSpec]; omega)
        (fun rb => by
          simp only [getauxvalV4, getauxvalSpec, readCallConvArgs, cc1_1]
          exact Entails.refl _)
        (fun rb rb' => by
          simp only [getauxvalV4, getauxvalSpec, readCallConvArgs, readCallConvRets, cc1_1]
          exact Entails.refl _)
        hgetauxval)
  let selfV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 0 0
    pre := fun _ =>
      ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
      ErrnoOwn ∗
      ptsToU8 lseAddr .full prevLse
    post := fun _ _ =>
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
      ErrnoOwn ∗
      ptsToU8 lseAddr .full (lseFlagOfHwcap (lookupAuxvFirst pairs 16#64))
  }
  refine abiCallOk_of_v4_noTpidr_noAllocas rfl
    (envCtx := envCtx) (cc := cc0_0) (stackNeed := 48) (flavor := .sysv)
    (fn := initHaveLse_l2) (v4Spec := selfV4)
    (Nat.le_refl 48)
    (fun _ => Entails.refl _)
    (fun _ _ => Entails.refl _)
    hLower ?_
  intro args ab
  dsimp only [wpFnTerm, selfV4, ptsToU8]
  have hentry : initHaveLse_l2.entry = 0 := rfl
  rw [hentry]
  refine pure_sepConj_elim_left fun ⟨hnz, hbnd⟩ => ?_
  let user0 : SepProp :=
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn
  refine Entails.trans (by dsimp only [user0]; sep_perm : _ ⊢ ptsTo lseAddr .full [prevLse] ∗ user0) ?_
  prog_enter
  prog_pure_n 128
  refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
    (spec := getauxvalV4) (F := ptsTo lseAddr .full [prevLse])
    ⟨rfl, rfl, rfl⟩ ?_ ?_
  · dsimp only [getauxvalV4, user0, envGetList, envGet, List.getD, List.getElem?_cons_zero,
      Option.getD_some, List.map, arm64V4Arch_logic_sepConj]
    change _ ⊢ _
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
           ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
           ErrnoOwn) ∗
          ptsTo lseAddr .full [prevLse]) ?_
    exact sepConj_mono
      (pure_sepConj_intro_left ⟨by decide, by decide, hnz, hbnd⟩ (Entails.refl _))
      (Entails.refl _)
  · intro rets1
    rw [arm64V4Arch_logic_sepConj]
    dsimp only [getauxvalV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
      Option.getD_some, List.map]
    split
    · rename_i hwcap hkey
      cases hkey
      refine Entails.trans (Q := ⌜hwcap = lookupAuxvFirst pairs 16#64⌝ ∗
          (ptsTo lseAddr .full [prevLse] ∗ user0)) ?_ ?_
      · dsimp only [user0]; exact by sep_perm
      refine pure_sepConj_elim_left fun hhw => ?_
      subst hhw
      prog_pure_n 128
      refine wpOps_store_full_erased (A := arm64V4Arch) (a := lseAddr)
        (oldBs := [prevLse]) (F := user0)
        (by simp [envGet, envCtx, arm64V4Arch]) rfl ?_
      change (ptsTo lseAddr .full _ ∗ user0) ⊢ _
      prog_steps
      dsimp only [Val.encodeLE, user0]
      change (ptsTo lseAddr .full [lseFlagOfHwcap (lookupAuxvFirst pairs 16#64)] ∗
        (ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
         ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗ ErrnoOwn)) ⊢ _
      exact by sep_perm
    · refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) ?_
      exact pure_sepConj_elim_left fun h => False.elim h

@[fn_spec "init_have_lse_atomics"]
theorem init_have_lse_atomics_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) (prevLse : BitVec 8)
    (hsym : pl.symAddr "init_have_lse_atomics" = pl.atomAddr init_have_lse_atomicsAtom.id)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs))
    (hven : pl.veneerAt init_have_lse_atomicsAtom.id 0x8 = none) :
    AbiCallOk onExit (pl.symAddr "init_have_lse_atomics")
      (CodeAtomLoaded init_have_lse_atomicsAtom pl ∗ calleeCtx)
      (initHaveLseAtomicsSpec (pl.atomAddr aarch64_have_lse_atomicsAtom.id)
        libcAddr auxvPtr dqLibc dqAuxv pairs prevLse) := by
  rw [hsym]
  exact init_have_lse_atomics_atom_ok onExit pl calleeCtx libcAddr auxvPtr dqLibc dqAuxv pairs
    prevLse hgetauxval hven

/-! ## 2. `__init_cpu_features` -/

/-- Contract for `__init_cpu_features()` (`.init_array[2]`): ensures `__aarch64_cpu_features` holds
    a non-zero bitmask (`featVal ≠ 0#64`), leaving `libc.auxv`, `pairs`, and `ErrnoOwn` intact. -/
@[expose] def initCpuFeaturesSpec (featAddr libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) (prevFeat : BitVec 64) : AbiSpec where
  stackNeed := 112
  pre := fun _ =>
    ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn ∗
    ptsToU64 featAddr .full prevFeat
  post := fun _ _ =>
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn ∗
    ∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗ ptsToU64 featAddr .full featVal

#derive_abi_frames initCpuFeaturesSpec

/-- `init_cpu_featuresAtom` satisfies `initCpuFeaturesSpec`. -/
theorem init_cpu_features_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) (prevFeat : BitVec 64)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs))
    (hven_aux1 : pl.veneerAt init_cpu_featuresAtom.id 0x1c = none)
    (hven_aux2 : pl.veneerAt init_cpu_featuresAtom.id 0x28 = none)
    (hven_ctor : pl.veneerAt init_cpu_featuresAtom.id 0x44 = none) :
    AbiCallOk onExit (pl.atomAddr init_cpu_featuresAtom.id)
      (CodeAtomLoaded init_cpu_featuresAtom pl ∗
        CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
        calleeCtx)
      (initCpuFeaturesSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
        libcAddr auxvPtr dqLibc dqAuxv pairs prevFeat) := by
  open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5 AtomSep.ABI.V2 in
  let featAddr := pl.atomAddr aarch64_cpu_featuresAtom.id
  let getauxvalV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 1 1
    pre := fun args =>
      match args with
      | [Val.int .w64 key] =>
          ⌜key ≠ 23#64 ∧ key ≠ 0#64 ∧
            (∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
          ErrnoOwn
      | _ => ⌜False⌝
    post := fun args rets =>
      match args, rets with
      | [Val.int .w64 key], [Val.int .w64 ret] =>
          ⌜ret = lookupAuxvFirst pairs key⌝ ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
          ErrnoOwn
      | _, _ => ⌜False⌝
  }
  let ctorV4 : BitVec 64 → V4CallSpec SepProp := fun hwcap2 => {
    cc := ccId_gpr 2 0
    pre := fun args =>
      match args with
      | [Val.int .w64 _, Val.int .w64 ptr] =>
          ptsTo ptr .full (leBytes64 hwcap2) ∗
          ptsTo featAddr .full (leBytes64 prevFeat)
      | _ => ⌜False⌝
    post := fun args _ =>
      match args with
      | [Val.int .w64 _, Val.int .w64 ptr] =>
          ptsTo ptr .full (leBytes64 hwcap2) ∗
          ∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗ ptsToU64 featAddr .full featVal
      | _ => ⌜False⌝
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s => if s == 2 then featAddr else 0#64
    calls := fun sym ccId spec =>
      (sym = 0 ∧ ccId = ccId_gpr 1 1 ∧ spec = getauxvalV4) ∨
      (sym = 1 ∧ ccId = ccId_gpr 2 0 ∧ ∃ hwcap2, spec = ctorV4 hwcap2)
    callsInd := fun _ _ _ => False
  }
  have hVen : (CodeAtomLoaded init_cpu_featuresAtom pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
      calleeCtx) ⊢ AtomVeneersLoaded init_cpu_featuresAtom pl :=
    Entails.trans (affine_elim _)
      (atomVeneersLoaded_of_relocs (by
        intro r hr hkind
        have hrel : init_cpu_featuresAtom.relocs =
            [{ offset := 0x0, kind := .adrpHi21, target := .atom aarch64_cpu_featuresAtom.id 0, addend := 0 },
             { offset := 0x4, kind := .addLo12, target := .atom aarch64_cpu_featuresAtom.id 0, addend := 0 },
             { offset := 0x1c, kind := .call26, target := .sym "getauxval" false, addend := 0 },
             { offset := 0x28, kind := .call26, target := .sym "getauxval" false, addend := 0 },
             { offset := 0x44, kind := .call26, target := .atom init_cpu_features_constructor_isra_0Atom.id 0, addend := 0 }] := by
          decide
        rw [hrel] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · cases hkind <;> cases ‹_›
        · cases hkind <;> cases ‹_›
        · exact hven_aux1
        · exact hven_aux2
        · exact hven_ctor))
  have hLower := initCpuFeatures_lower_l2 (onExit := onExit) pl
    (CodeAtomLoaded init_cpu_featuresAtom pl ∗
      CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
      calleeCtx) envCtx
    (sepConj_elim_left _ _) hVen rfl
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩
      · refine ⟨rfl, ?_⟩
        refine Entails.trans (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)) ?_
        refine fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 32) (flavor := .sysv)
          (sig := CallSig.c 1 1 32 .sysv) (abiSpec := getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs)
          (v4Spec := getauxvalV4) rfl (by dsimp only [getauxvalSpec]; omega)
          (fun rb => by
            simp only [getauxvalV4, getauxvalSpec, readCallConvArgs, cc1_1]
            exact Entails.refl _)
          (fun rb rb' => by
            simp only [getauxvalV4, getauxvalSpec, readCallConvArgs, readCallConvRets, cc1_1]
            exact Entails.refl _)
          hgetauxval
      · cases h01)
    (by
      intro spec hcall
      rcases hcall with ⟨h10, _, _⟩ | ⟨_, _, hwcap2, rfl⟩
      · cases h10
      · refine ⟨rfl, ?_⟩
        refine Entails.trans (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)) ?_
        refine fnSpecAt_of_abiCallOk_v4 (cc := cc2_0) (stackNeed := 64) (flavor := .sysv)
          (sig := CallSig.c 2 0 64 .sysv)
          (abiSpec := {
            stackNeed := 64
            pre := fun rb_c =>
              ptsTo rb_c.x1 .full (leBytes64 hwcap2) ∗
              ptsTo featAddr .full (leBytes64 prevFeat)
            post := fun rb_c _ =>
              ptsTo rb_c.x1 .full (leBytes64 hwcap2) ∗
              ∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗ ptsToU64 featAddr .full featVal })
          (v4Spec := ctorV4 hwcap2) rfl (Nat.le_refl 64)
          (fun rb => by
            simp only [ctorV4, readCallConvArgs, cc2_0]
            exact Entails.refl _)
          (fun rb rb' => by
            simp only [ctorV4, readCallConvArgs, cc2_0]
            exact Entails.refl _)
          (init_cpu_features_constructor_atom_ok onExit pl .full hwcap2 prevFeat))
  have hErrnoDup : ErrnoOwn ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ ErrnoOwn := by
    unfold ErrnoOwn
    refine sepExists_elim fun tp => sepExists_elim fun ev => ?_
    refine Entails.trans (tpidrOwn_dup_left tp _) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _)
      (Entails.trans
        (sepExists_intro (fun e => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 164#64) .full e) ev)
        (sepExists_intro (fun t => ∃ₛ e, tpidrOwn .discarded t ∗ ptsToU32 (t - 164#64) .full e) tp))) ?_
    exact sepExists_intro
      (fun tp => tpidrOwn .discarded tp ∗ ∃ₛ t, ∃ₛ e, tpidrOwn .discarded t ∗ ptsToU32 (t - 164#64) .full e) tp
  refine abiCallOk_of_v4_tpidrSplit
    (envCtx := envCtx) (cc := cc0_0) (stackNeed := 112) (flavor := .sysv)
    (fn := initCpuFeatures_l2)
    (post := fun _ _ =>
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
      ErrnoOwn ∗
      ∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗ ptsToU64 featAddr .full featVal)
    (Nat.le_refl 112)
    (fun _ => by
      dsimp only [initCpuFeaturesSpec]
      refine Entails.trans (by sep_perm :
        _ ⊢ ErrnoOwn ∗
          (⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
            ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
            ptsToU64 featAddr .full prevFeat)) ?_
      refine Entails.trans (exists_tpidrOwn_dup_frame hErrnoDup) ?_
      refine sepExists_elim fun tp => Entails.trans (by sep_perm) (sepExists_intro _ tp))
    (fun _ _ _ => Entails.refl _)
    hLower
    ?_
  intro tp rb ab
  dsimp only [wpFnTerm, initCpuFeaturesSpec, ptsToU64, readCallConvArgs, cc0_0]
  have halloc : allocaRes initCpuFeatures_l2.allocas ab =
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) := by
    simp only [initCpuFeatures_l2, allocaRes_singleton]
  have hentry : initCpuFeatures_l2.entry = 0 := rfl
  rw [halloc, hentry]
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
      (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
       ptsTo featAddr .full (leBytes64 prevFeat) ∗
       ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
       ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
       ErrnoOwn ∗
       ptsToUninit (ab 0) 32)) ?_
  refine pure_sepConj_elim_left fun ⟨hnz, hbnd⟩ => ?_
  refine pure_sepConj_elim_left fun hab_bnd => ?_
  let auxUser : SepProp :=
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
    ErrnoOwn
  refine Entails.trans (by dsimp only [auxUser]; sep_perm :
    _ ⊢ ptsTo featAddr .full (leBytes64 prevFeat) ∗ (auxUser ∗ ptsToUninit (ab 0) 32)) ?_
  prog_enter
  prog_pure_n 128
  refine wpOps_load_slice_erased (A := arm64V4Arch) (base := featAddr) (dq := .full)
    (bs := leBytes64 prevFeat) (idx := 0) (F := auxUser ∗ ptsToUninit (ab 0) 32)
    (by simp [envGet, envCtx, arm64V4Arch]) (by simp [MemW.bytes]) ?_
  change (ptsTo featAddr .full (leBytes64 prevFeat) ∗ (auxUser ∗ ptsToUninit (ab 0) 32)) ⊢ _
  have hLoadFeat : Val.decodeLE .w64 ((leBytes64 prevFeat).drop 0 |>.take MemW.w64.bytes) =
      .int .w64 prevFeat := by
    simp only [List.drop_zero, MemW.bytes, List.take_of_length_le (by simp : (leBytes64 prevFeat).length ≤ 8)]
    exact val_decodeLE_w64 prevFeat
  rw [hLoadFeat]
  prog_steps_block
  by_cases hprev0 : prevFeat = 0#64
  · -- `prevFeat = 0`: block 2 — call `getauxval(16)`, `getauxval(26)`, and constructor
    have hbeq : (prevFeat == 0#64) = true := by rw [hprev0]; rfl
    simp only [
      hbeq, ↓reduceIte]
    prog_enter
    prog_pure_n 128
    refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := tp } ab (fun out _ => onExit out)
      (spec := getauxvalV4)
      (F := ptsTo featAddr .full (leBytes64 prevFeat) ∗ ptsToUninit (ab 0) 32)
      (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
    · dsimp only [getauxvalV4, auxUser, envGetList, envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, List.map, arm64V4Arch_logic_sepConj]
      change _ ⊢ _
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
             ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
             ErrnoOwn) ∗
            (ptsTo featAddr .full (leBytes64 prevFeat) ∗ ptsToUninit (ab 0) 32)) ?_
      exact sepConj_mono
        (pure_sepConj_intro_left ⟨by decide, by decide, hnz, hbnd⟩ (Entails.refl _))
        (Entails.refl _)
    · intro rets1
      rw [arm64V4Arch_logic_sepConj]
      dsimp only [getauxvalV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, List.map]
      split
      · rename_i hwcap hkey1
        cases hkey1
        refine Entails.trans (Q := ⌜hwcap = lookupAuxvFirst pairs 16#64⌝ ∗
            (ptsTo featAddr .full (leBytes64 prevFeat) ∗ auxUser ∗ ptsToUninit (ab 0) 32)) ?_ ?_
        · dsimp only [auxUser]; exact by sep_perm
        refine pure_sepConj_elim_left fun _ => ?_
        prog_pure_n 128
        refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := tp } ab (fun out _ => onExit out)
          (spec := getauxvalV4)
          (F := ptsTo featAddr .full (leBytes64 prevFeat) ∗ ptsToUninit (ab 0) 32)
          (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
        · dsimp only [getauxvalV4, auxUser, envGetList, envGet, List.getD, List.getElem?_cons_zero,
            Option.getD_some, List.map, arm64V4Arch_logic_sepConj]
          change _ ⊢ _
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
                 ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
                 ErrnoOwn) ∗
                (ptsTo featAddr .full (leBytes64 prevFeat) ∗ ptsToUninit (ab 0) 32)) ?_
          exact sepConj_mono
            (pure_sepConj_intro_left ⟨by decide, by decide, hnz, hbnd⟩ (Entails.refl _))
            (Entails.refl _)
        · intro rets2
          rw [arm64V4Arch_logic_sepConj]
          dsimp only [getauxvalV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
            Option.getD_some, List.map]
          split
          · rename_i hwcap2 hkey2
            cases hkey2
            refine Entails.trans (Q := ⌜hwcap2 = lookupAuxvFirst pairs 26#64⌝ ∗
                (ptsToUninit (ab 0) 32 ∗
                 auxUser ∗
                 ptsTo featAddr .full (leBytes64 prevFeat))) ?_ ?_
            · dsimp only [auxUser]; exact by sep_perm
            refine pure_sepConj_elim_left fun _ => ?_
            have hsplit32 : ptsToUninit (ab 0) 32 ⊢
                ptsToUninit (ab 0 + 8#64) 8 ∗
                ptsToUninit (ab 0 + 16#64) 8 ∗
                ptsToUninit (ab 0 + 24#64) 8 ∗
                ptsToUninit (ab 0) 8 := by
              have h1 : ptsToUninit (ab 0) 32 = ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 :=
                ptsToUninit_split (ab 0) 8 24 (by omega)
              have h2 : ptsToUninit (ab 0 + 8#64) 24 =
                  ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 16 := by
                simpa [BitVec.add_assoc] using ptsToUninit_split (ab 0 + 8#64) 8 16 (by omega)
              have h3 : ptsToUninit (ab 0 + 16#64) 16 =
                  ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 := by
                simpa [BitVec.add_assoc] using ptsToUninit_split (ab 0 + 16#64) 8 8 (by omega)
              rw [h1, h2, h3]; exact by sep_perm
            refine Entails.trans (sepConj_mono hsplit32 (Entails.refl _)) ?_
            refine Entails.trans (by sep_perm :
              _ ⊢ ptsToUninit (ab 0 + 8#64) 8 ∗
                (ptsToUninit (ab 0 + 16#64) 8 ∗
                 ptsToUninit (ab 0 + 24#64) 8 ∗
                 ptsToUninit (ab 0) 8 ∗
                 auxUser ∗
                 ptsTo featAddr .full (leBytes64 prevFeat))) ?_
            prog_pure_n 128
            prog_store
            prog_pure_n 128
            prog_store
            prog_pure_n 128
            prog_store
            refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := tp } ab (fun out _ => onExit out)
              (spec := ctorV4 hwcap2) (F := ptsTo (ab 0 + 16#64) .full (leBytes64 hwcap) ∗
                ptsTo (ab 0 + 8#64) .full (leBytes64 24#64) ∗
                ptsToUninit (ab 0) 8 ∗ auxUser)
              (Or.inr ⟨rfl, rfl, hwcap2, rfl⟩) ?_ ?_
            · simp only [ctorV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, List.map,
                arm64V4Arch_logic_sepConj]
              change _ ⊢ _
              exact by sep_perm
            · intro rets3
              rw [arm64V4Arch_logic_sepConj]
              dsimp only [ctorV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, List.map]
              prog_steps_block
              have hmerge32 :
                  (ptsToUninit (ab 0) 8 ∗
                   ptsTo (ab 0 + 8#64) .full (leBytes64 24#64) ∗
                   ptsTo (ab 0 + 16#64) .full (leBytes64 hwcap) ∗
                   ptsTo (ab 0 + 24#64) .full (leBytes64 hwcap2)) ⊢
                  |==> ptsToUninit (ab 0) 32 := by
                have hu1 : ptsTo (ab 0 + 8#64) .full (leBytes64 24#64) ⊢
                    |==> ptsToUninit (ab 0 + 8#64) 8 := by
                  simpa [length_leBytes64] using ptsTo_uninit_of_full (ab 0 + 8#64) (leBytes64 24#64)
                have hu2 : ptsTo (ab 0 + 16#64) .full (leBytes64 hwcap) ⊢
                    |==> ptsToUninit (ab 0 + 16#64) 8 := by
                  simpa [length_leBytes64] using ptsTo_uninit_of_full (ab 0 + 16#64) (leBytes64 hwcap)
                have hu3 : ptsTo (ab 0 + 24#64) .full (leBytes64 hwcap2) ⊢
                    |==> ptsToUninit (ab 0 + 24#64) 8 := by
                  simpa [length_leBytes64] using ptsTo_uninit_of_full (ab 0 + 24#64) (leBytes64 hwcap2)
                refine Entails.trans (sepConj_mono (bupd_intro _) (sepConj_mono hu1 (sepConj_mono hu2 hu3))) ?_
                refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (bupd_sepConj _ _))) ?_
                refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_sepConj _ _)) ?_
                refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
                have hc01 : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) ⊢
                    ptsToUninit (ab 0) 16 := ptsToUninit_coalesce_entails rfl
                have hc012 : (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8) ⊢
                    ptsToUninit (ab 0) 24 := ptsToUninit_coalesce_entails rfl
                have hc0123 : (ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8) ⊢
                    ptsToUninit (ab 0) 32 := ptsToUninit_coalesce_entails rfl
                refine Entails.trans (by sep_perm : _ ⊢
                  ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) ∗
                    ptsToUninit (ab 0 + 16#64) 8) ∗
                  ptsToUninit (ab 0 + 24#64) 8) ?_
                refine Entails.trans (sepConj_mono (sepConj_mono hc01 (Entails.refl _)) (Entails.refl _)) ?_
                exact Entails.trans (sepConj_mono hc012 (Entails.refl _)) hc0123
              refine Entails.trans (by sep_perm :
                _ ⊢ (ptsToUninit (ab 0) 8 ∗
                     ptsTo (ab 0 + 8#64) .full (leBytes64 24#64) ∗
                     ptsTo (ab 0 + 16#64) .full (leBytes64 hwcap) ∗
                     ptsTo (ab 0 + 24#64) .full (leBytes64 hwcap2)) ∗
                    (auxUser ∗
                     ∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗ ptsToU64 featAddr .full featVal)) ?_
              refine Entails.trans (sepConj_mono hmerge32 (bupd_intro _)) ?_
              refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
              refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hab_bnd (Entails.refl _)) (Entails.refl _)) ?_
              dsimp only [auxUser]; exact by sep_perm
          · refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) ?_
            exact pure_sepConj_elim_left fun h => False.elim h
      · refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) ?_
        exact pure_sepConj_elim_left fun h => False.elim h
  · -- `prevFeat ≠ 0`: block 1 — immediate `ret`
    have hbeq : (prevFeat == 0#64) = false := beq_false_of_ne hprev0
    simp only [
      hbeq, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    refine Entails.trans ?_ (bupd_intro _)
    have hfeat : ptsTo featAddr .full (leBytes64 prevFeat) ⊢
        ∃ₛ featVal : BitVec 64, ⌜featVal ≠ 0#64⌝ ∗ ptsToU64 featAddr .full featVal :=
      ctor_feat_intro featAddr prevFeat hprev0
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo featAddr .full (leBytes64 prevFeat) ∗
        (ptsToUninit (ab 0) 32 ∗ auxUser)) ?_
    refine Entails.trans (sepConj_mono hfeat
      (sepConj_mono (pure_sepConj_intro_left hab_bnd (Entails.refl _)) (Entails.refl _))) ?_
    dsimp only [auxUser]; exact by sep_perm

@[fn_spec "__init_cpu_features"]
theorem init_cpu_features_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) (prevFeat : BitVec 64)
    (hsym : pl.symAddr "__init_cpu_features" = pl.atomAddr init_cpu_featuresAtom.id)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs))
    (hven_aux1 : pl.veneerAt init_cpu_featuresAtom.id 0x1c = none)
    (hven_aux2 : pl.veneerAt init_cpu_featuresAtom.id 0x28 = none)
    (hven_ctor : pl.veneerAt init_cpu_featuresAtom.id 0x44 = none) :
    AbiCallOk onExit (pl.symAddr "__init_cpu_features")
      (CodeAtomLoaded init_cpu_featuresAtom pl ∗
        CodeAtomLoaded init_cpu_features_constructor_isra_0Atom pl ∗
        calleeCtx)
      (initCpuFeaturesSpec (pl.atomAddr aarch64_cpu_featuresAtom.id)
        libcAddr auxvPtr dqLibc dqAuxv pairs prevFeat) := by
  rw [hsym]
  exact init_cpu_features_atom_ok onExit pl calleeCtx libcAddr auxvPtr dqLibc dqAuxv pairs
    prevFeat hgetauxval hven_aux1 hven_aux2 hven_ctor

end VerifiedLibraries.RustStd
end
