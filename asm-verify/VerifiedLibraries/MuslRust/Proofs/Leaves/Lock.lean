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
import VerifiedLibraries.MuslRust.Generated.LockDecomp
import VerifiedLibraries.MuslRust.Generated.UnlockDecomp

/-!
# MuslRust Single-Threaded `__lock` & `__unlock` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.Lock`)

Verifies `lockAtom` against `lockNoopSpec (pl.symAddr "__libc") dqLibc` (`need_locks == 0`) and
`unlockAtom` against `unlockNoopSpec dqLock` (`*l == 0`) via ProofLib V5 (`MidProg`, `NoTpidr`).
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
open VerifiedLibraries.MuslRust.Generated.LockDecomp
open VerifiedLibraries.MuslRust.Generated.UnlockDecomp

/-! ## 1. `__lock` (`lockAtom`) -/

private def lockNoopV4Spec (pl : LinkPlacement) (dqLibc : Dfrac) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ∃ₛ l : BitVec 64, ⌜args = [.int .w64 l]⌝ ∗ ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8]
  post := fun _ rets =>
    ⌜rets = []⌝ ∗ ptsTo (pl.symAddr "__libc" + 3#64) dqLibc [0#8]

private def lockEnvCtx (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty
    (fun s => if s = 0 then pl.symAddr "__libc" else if s = 1 then pl.atomAddr lockAtom.id else 0#64)
    lock_ccTable

private def lockProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := lock_l2, cc := 0 }

private theorem wp_lock (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (dqLibc : Dfrac)
    (args : List Val) :
    (lockNoopV4Spec pl dqLibc).pre args ⊢
      wpProgCall arm64V4Arch .erased lockProg (lockEnvCtx pl) { tlsBase := 0#64 }
        (fun out _ => onExit out) 1 0 args ((lockNoopV4Spec pl dqLibc).post args) := by
  dsimp only [lockNoopV4Spec]
  refine sepExists_elim fun l => pure_sepConj_elim_left fun hargs => ?_
  subst hargs
  prog_inline
  intro ab _
  prog_steps
  simp only [show ((0#32).sshiftRight 24 == 0#32) = true from rfl, ↓reduceIte]
  prog_steps
  exact pure_sepConj_intro_left rfl (Entails.refl _)

/-! ## 2. `__unlock` (`unlockAtom`) -/

private def unlockNoopV4Spec (dqLock : Dfrac) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ∃ₛ l : BitVec 64, ⌜args = [.int .w64 l]⌝ ∗ ptsToU32 l dqLock 0#32
  post := fun args rets =>
    ∃ₛ l : BitVec 64, ⌜args = [.int .w64 l] ∧ rets = []⌝ ∗ ptsToU32 l dqLock 0#32

private def unlockEnvCtx (pl : LinkPlacement) : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun _ => pl.atomAddr unlockAtom.id) unlock_ccTable

private def unlockProg : MidProg :=
  MidProg.add MidProg.empty 0 { fn := unlock_l2, cc := 0 }

private theorem wp_unlock (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (dqLock : Dfrac)
    (args : List Val) :
    (unlockNoopV4Spec dqLock).pre args ⊢
      wpProgCall arm64V4Arch .erased unlockProg (unlockEnvCtx pl) { tlsBase := 0#64 }
        (fun out _ => onExit out) 0 0 args ((unlockNoopV4Spec dqLock).post args) := by
  dsimp only [unlockNoopV4Spec]
  refine sepExists_elim fun l => pure_sepConj_elim_left fun hargs => ?_
  subst hargs
  prog_inline
  intro ab _
  prog_steps
  refine Entails.trans ?_ (sepExists_intro _ l)
  exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)

/-! ## 3. Public Atom & Symbol Theorems -/

public section

/-- `lockAtom` satisfies `lockNoopSpec (pl.symAddr "__libc") dqLibc`. -/
theorem lock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLibc : Dfrac) :
    AbiCallOk onExit (pl.atomAddr lockAtom.id)
      (CodeAtomLoaded lockAtom pl) (lockNoopSpec (pl.symAddr "__libc") dqLibc) := by
  have hVen : CodeAtomLoaded lockAtom pl ⊢ AtomVeneersLoaded lockAtom pl := by
    refine Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr hk => ?_)
    have hnone : ∀ r ∈ lockAtom.relocs, ¬(r.kind = .call26 ∨ r.kind = .jump26) := by decide
    exact False.elim (hnone r hr hk)
  have hOk := abiCallOk_of_singleMidFn_noTpidr
    (ext := lockEnvCtx pl) (stackOf := fun _ => 0) (sym := 1) (ccId := 0)
    (spec := lockNoopV4Spec pl dqLibc)
    (fun _ _ _ _ _ hCall => nomatch hCall)
    rfl rfl
    (fun envCtx hSym _ _ _ =>
      lock_lowerSound onExit pl (CodeAtomLoaded lockAtom pl) envCtx (Entails.refl _) hVen
        (fun d hd => by
          simp only [lock_hints, List.mem_singleton] at hd
          subst hd
          rw [hSym]
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lockEnvCtx, Arm64EnvCtx.empty]))
    (wp_lock onExit pl dqLibc)
  refine AbiCallOk.conseq (Nat.le_refl 0) ?_ ?_ hOk
  · intro rb
    dsimp only [lockNoopSpec, lockNoopV4Spec, readCallConvArgs, lock_cc, Arm64Loc.readMachineRegs]
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  · intro _ _
    dsimp only [lockNoopSpec, lockNoopV4Spec]
    exact sepConj_elim_right _ _

@[fn_spec "__lock"]
theorem lock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLibc : Dfrac)
    (hsym : pl.symAddr "__lock" = pl.atomAddr lockAtom.id) :
    AbiCallOk onExit (pl.symAddr "__lock")
      (CodeAtomLoaded lockAtom pl) (lockNoopSpec (pl.symAddr "__libc") dqLibc) := by
  rw [hsym]
  exact lock_atom_ok onExit pl dqLibc

/-- `unlockAtom` satisfies `unlockNoopSpec dqLock`. -/
theorem unlock_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqLock : Dfrac) :
    AbiCallOk onExit (pl.atomAddr unlockAtom.id)
      (CodeAtomLoaded unlockAtom pl) (unlockNoopSpec dqLock) := by
  have hVen : CodeAtomLoaded unlockAtom pl ⊢ AtomVeneersLoaded unlockAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)
  have hOk := abiCallOk_of_singleMidFn_noTpidr
    (ext := unlockEnvCtx pl) (stackOf := fun _ => 0) (sym := 0) (ccId := 0)
    (spec := unlockNoopV4Spec dqLock)
    (fun _ _ _ _ _ hCall => nomatch hCall)
    rfl rfl
    (fun envCtx _ _ _ _ =>
      unlock_lowerSound onExit pl (CodeAtomLoaded unlockAtom pl) envCtx (Entails.refl _) hVen)
    (wp_unlock onExit pl dqLock)
  refine AbiCallOk.conseq (Nat.le_refl 0) ?_ ?_ hOk
  · intro rb
    dsimp only [unlockNoopSpec, unlockNoopV4Spec, readCallConvArgs, unlock_cc, Arm64Loc.readMachineRegs]
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  · intro rb _
    dsimp only [unlockNoopSpec, unlockNoopV4Spec, readCallConvArgs, unlock_cc, Arm64Loc.readMachineRegs]
    refine sepExists_elim fun l => pure_sepConj_elim_left fun ⟨heq, _⟩ => ?_
    have hl : l = rb.x0 := by
      have h := List.cons.inj heq
      exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
    subst hl
    exact Entails.refl _

@[fn_spec "__unlock"]
theorem unlock_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqLock : Dfrac)
    (hsym : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id) :
    AbiCallOk onExit (pl.symAddr "__unlock")
      (CodeAtomLoaded unlockAtom pl) (unlockNoopSpec dqLock) := by
  rw [hsym]
  exact unlock_atom_ok onExit pl dqLock

end -- public section

end VerifiedLibraries.MuslRust
