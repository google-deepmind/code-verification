/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Logic.Core
public import ProofLib.Core.Sep.TacticsCore
public meta import Lean
public meta import ProofLib.Core.Sep.TacticsCore

/-!
# Multi-Logic `SepAlgebra` Registration for `X86.SepProp` (`ProofLib.X86.Sep.Tactics`)

- **Layer / Role**: Untrusted separation-logic tactic registration (`ProofLib.X86:Proof`, zero
  `Iris` imports).
- **Purpose**: Instantiates `AtomSep.SepAlgebra` and `AtomSep.SpatialAlgebra` for `X86.SepProp`
  and registers `x86SepOps` via `AtomSep.registerSepOps` so `sep_perm`, `sep_cancel`, `sep_frame`,
  `sep_frame!`, `sep_rw`, and `sep_apply` dispatch automatically on `X86.SepProp`, `X86.Entails`,
  `X86.ExecAt`, and `X86.Reaches` goals.
-/

set_option autoImplicit false

public section

namespace X86

open scoped X86.SepNotation

/-- `AtomSep.SepAlgebra` instance for sealed `X86.SepProp`. -/
@[expose] def x86SepAlgebra : AtomSep.SepAlgebra where
  Prop_ := X86.SepProp
  Entails := X86.Entails
  emp := X86.emp
  pure := X86.pure
  sepConj := X86.sepConj
  bupd := X86.bupd
  Persistent := X86.SepPersistent
  entails_refl := X86.Entails.refl
  entails_trans := X86.Entails.trans
  entails_antisymm := X86.Entails.antisymm
  sepConj_assoc := X86.sepConj_assoc
  sepConj_comm := X86.sepConj_comm
  emp_sepConj := X86.emp_sepConj
  sepConj_mono := X86.sepConj_mono
  sepConj_elim_left := X86.sepConj_elim_left
  pure_true := X86.pure_true
  pure_false_elim := X86.pure_false_elim
  pure_sepConj_elim_left := X86.pure_sepConj_elim_left
  pure_sepConj_intro_left := X86.pure_sepConj_intro_left
  pers_dup_left := fun C P h => @X86.pers_dup_left C P h
  bupd_intro := X86.bupd_intro
  bupd_mono := X86.bupd_mono
  bupd_idemp := X86.bupd_idemp
  bupd_frame_r := X86.bupd_frame_r

/-- Persist any `Dfrac` ownership share (`.own q` or already `.discarded`) of `X86.ptsTo`. -/
theorem ptsTo_persist_dfrac (addr : BitVec 64) (dq : AtomSep.Dfrac) (bs : List (BitVec 8)) :
    X86.ptsTo addr dq bs ⊢ |==> X86.ptsTo addr .discarded bs := by
  cases dq with
  | own q => exact X86.ptsTo_persist addr q bs
  | discarded => exact X86.bupd_intro _

/-- `AtomSep.SpatialAlgebra` instance for `X86.ptsTo` and `X86.ptsToUninit`. -/
@[expose] def x86SpatialAlgebra : AtomSep.SpatialAlgebra where
  sep := X86.x86SepAlgebra
  ptsTo := X86.ptsTo
  ptsToUninit := X86.ptsToUninit
  vaLimit := X86.X86_USER_VA_LIMIT.toNat
  vaLimit_le := by decide
  ptsTo_append := fun hlen => X86.ptsTo_append hlen
  ptsTo_length_le := X86.ptsTo_length_le
  ptsTo_va_bound := fun hne => X86.ptsTo_va_bound hne
  ptsToUninit_add := fun hlen => X86.ptsToUninit_add hlen
  ptsToUninit_length_le := X86.ptsToUninit_length_le
  ptsToUninit_va_bound := fun hpos => X86.ptsToUninit_va_bound hpos
  ptsTo_uninit_of_full := X86.ptsTo_to_uninit
  ptsTo_persist := X86.ptsTo_persist_dfrac

/-- Expose `x86SpatialAlgebra` to `ProofLib.Sep.SpatialPlanner` via typeclass synthesis. -/
instance instHasSpatialAlgebra : AtomSep.HasSpatialAlgebra X86.SepProp :=
  ⟨X86.x86SpatialAlgebra⟩

end X86

public meta section

namespace X86

/-- `AtomSep.SepOpsNames` descriptor for `X86.SepProp` backed by `x86SepAlgebra`. -/
def x86SepOps : AtomSep.SepOpsNames :=
  { AtomSep.SepOpsNames.ofAlgebra
      ``X86.x86SepAlgebra
      ``X86.SepProp
      ``X86.emp
      ``X86.sepConj
      ``X86.Entails
      ``X86.pure
      ``X86.bupd
      ``X86.SepPersistent
      (reaches? := some ``X86.Reaches)
      (reachesMonoPre? := some ``X86.Reaches.mono_pre)
      (reachesBupdLeft? := some ``X86.Reaches.bupd_left)
      (execAt? := some ``X86.ExecAt)
      (execAtBupdLeft? := some ``X86.ExecAt.bupd_left)
      (sepExists? := some ``X86.sepExists)
      (sepForall? := some ``X86.sepForall)
      (compoundConns := #[``X86.sepImp, ``X86.sepAnd, ``X86.sepOr, ``X86.pers])
      (spatialAddrPreds := #[``X86.ptsTo, ``X86.ptsToUninit, ``X86.codeAt]) with
    ptsTo? := some ``X86.ptsTo
    ptsToU8? := some `X86.ptsToU8
    ptsToU16? := some `X86.ptsToU16
    ptsToU32? := some `X86.ptsToU32
    ptsToU64? := some `X86.ptsToU64
    ptsToU128? := some `X86.ptsToU128
    ptsToUninit? := some ``X86.ptsToUninit
    useSpatialPlanner := true }

/-- `AtomSep.SpatialPlanner.SpatialOpsNames` descriptor for `X86.SepProp`. -/
def x86SpatialOps : AtomSep.SpatialPlanner.SpatialOpsNames :=
  AtomSep.SpatialPlanner.SpatialOpsNames.ofAlgebra
    ``X86.x86SepAlgebra
    ``X86.x86SpatialAlgebra
    ``X86.SepProp
    ``X86.sepConj
    ``X86.ptsTo
    ``X86.ptsToUninit

end X86

end

open Lean Meta in
run_meta AtomSep.registerSepOps X86.x86SepOps

/-! ## Smoke Tests for `sep_perm`, `sep_cancel`, `sep_frame`, & `sep_rw` on `X86.SepProp` -/

section SmokeTests

open X86
open scoped X86.SepNotation

private example (A B C : X86.SepProp) :
    (A ∗ B ∗ C) = (C ∗ A ∗ B) := by
  sep_perm

private example (A B C : X86.SepProp) :
    (A ∗ B ∗ C) ⊢ (C ∗ A) := by
  sep_perm

private example (A B : X86.SepProp) :
    (⌜True⌝ ∗ A ∗ B) ⊢ (B ∗ ⌜True⌝) := by
  sep_cancel

private example (A B : X86.SepProp) :
    (A ∗ B) ⊢ |==> (B ∗ A) := by
  sep_frame

private example (A B C : X86.SepProp) (hAB : A ⊢ B) (hBC : B ⊢ |==> C) :
    (C ∗ A) ⊢ |==> (C ∗ C) := by
  sep_rw [hAB, hBC]
  sep_frame

private example (cfg : X86.RunCfg) (pc : BitVec 64) (A B C : X86.SepProp)
    (post : BitVec 64 → X86.SepProp) (hAB : A ⊢ |==> B)
    (hcont : X86.Reaches cfg pc (B ∗ C) post) :
    X86.Reaches cfg pc (C ∗ A) post := by
  sep_rw [hAB]
  exact X86.Reaches.mono_pre (by sep_perm) hcont

end SmokeTests
