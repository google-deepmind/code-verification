/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.Ghost
import Iris.BI.DerivedLaws

/-!
# Self-Naming Propositions (`named`, `"h" ∷ P`) Concurrent `MT-IPM` Tests

Covers zero-TCB self-naming propositions in `ProofLib.Arm64.Concurrent.Lib.Ipm`:
1. `iprop("h" ∷ P)` macro propagation and zero-paren precedence with `∗`, `⌜·⌝`, `□`, `▷`, `∃`, `-∗`.
2. `Persistent` and `Timeless` forwarding instances under semireducible `named`.
3. Automatic pickup in bare `mt_start`, bare `mt_cases h` (in `Δs` and `Δp`, auto-unfolding 1-step
   invariant `def`s), and `mt_cases h with "p_"`.
4. Wildcard `*` in `mt_start as ⟨hA, *⟩`, `mt_intro *`, and `mt_inv hInv using hLc as *, hClose`.
5. Backwards-compatible positional overrides (`mt_start as ⟨myA, myG⟩`) and goal-side framing
   (`mt_frame`, `mt_exact`, `mt_split`, `mt_exists`, `mt_pure`).
6. Negative `#guard_msgs` tests for `%` on non-pure and `#` on non-persistent.
-/

set_option autoImplicit false
local stepindex Nat

open Arm64 Arm64.Process AsmCore
open AtomSep.MtIris
open AtomSep.IPM (named)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI Iris.BIFUpdate

namespace ProofLib.Arm64.Testing.Concurrency.MtNamedPropsTests

private abbrev TestExtra : Nat → Iris.GFunctor
  | 0 => ⟨Iris.constOF ExclTokUR⟩
  | _ => ⟨Iris.constOF Unit⟩

local instance : InConstG TestExtra ExclTokUR := ⟨0, rfl⟩

/-- Multi-field concurrent worker invariant inside `iprop(...)` with `∃`, `□`, `⌜·⌝`, and `"_"`. -/
private def WorkerStateInv (addr : BitVec 64) (γ : GName) (P : MtIPropFor TestExtra) :
    MtIPropFor TestExtra :=
  iprop(∃ v : BitVec 32,
    "hCell" ∷ ptsTo32 (Extra := TestExtra) addr (.own 1) v ∗
    "hTok" ∷ exclTok (Extra := TestExtra) γ ∗
    "hNonZero" ∷ ⌜v ≠ 0#32⌝ ∗
    "hTrace" ∷ erasedTrace ∗
    "hPayload" ∷ □ P ∗
    "_" ∷ ⌜addr = addr⌝)

/-- `Persistent` and `Timeless` forwarding instances synthesize under semireducible `named`. -/
example (addr : BitVec 64) (v : BitVec 32) :
    Iris.BI.Timeless ("hCell" ∷ ptsTo32 (Extra := TestExtra) addr (.own 1) v) :=
  inferInstance

example : Iris.BI.Persistent ("hTrace" ∷ (erasedTrace : MtIPropFor TestExtra)) :=
  inferInstance

/-- 1. Bare `mt_start` auto-unpacks named preconditions, and `mt_exists`/`mt_frame`/`mt_pure`
    re-establish named goals seamlessly without manual `unfold named`. -/
theorem mt_start_auto_and_reestablish (addr : BitVec 64) (γ : GName) (P : MtIPropFor TestExtra) :
    iprop(∃ v : BitVec 32,
      "hCell" ∷ ptsTo32 (Extra := TestExtra) addr (.own 1) v ∗
      "hTok" ∷ exclTok (Extra := TestExtra) γ ∗
      "hNonZero" ∷ ⌜v ≠ 0#32⌝ ∗
      "hTrace" ∷ erasedTrace ∗
      "hPayload" ∷ □ P ∗
      "_" ∷ ⌜True⌝) ⊢
      WorkerStateInv addr γ P := by
  mt_start
  dsimp only [WorkerStateInv]
  mt_exists v
  mt_frame
  mt_split
  · mt_pure; exact hNonZero
  · mt_split
    · mt_modintro; mt_exact hPayload
    · mt_pure; rfl

/-- 2. Bare `mt_cases h` auto-unfolds a multi-field invariant `def` 1 step and binds all names. -/
theorem mt_cases_bare_unfold (addr : BitVec 64) (γ : GName) (P : MtIPropFor TestExtra) :
    WorkerStateInv addr γ P ⊢
      iprop(∃ v : BitVec 32, ⌜v ≠ 0#32⌝ ∗ ptsTo32 addr (.own 1) v ∗ exclTok γ ∗ erasedTrace ∗ P) := by
  mt_start as hW
  mt_cases hW
  mt_exists v
  mt_split
  · mt_pure; exact hNonZero
  · mt_frame

/-- 3. Dual instances with `mt_cases h with "pfx_"` (collision-free prefixing). -/
theorem mt_cases_with_prefix (a1 a2 : BitVec 64) (γ1 γ2 : GName) (P : MtIPropFor TestExtra) :
    iprop(WorkerStateInv a1 γ1 P ∗ WorkerStateInv a2 γ2 P) ⊢
      iprop(exclTok γ1 ∗ exclTok γ2) := by
  mt_start as ⟨h1, h2⟩
  mt_cases h1 with "w1_"
  mt_cases h2 with "w2_"
  mt_frame [w1_hTok, w2_hTok]

/-- 4. Wildcard `*` in `mt_start as ⟨hA, *⟩`, `mt_intro *`, and explicit `%`/`#`/`!` sigils. -/
theorem mt_wildcard_and_intro (a b : BitVec 64) (γ : GName) :
    iprop(ptsTo32 (Extra := TestExtra) a (.own 1) 1#32 ∗
      ("%hEq" ∷ ⌜a = a⌝ ∗ "#hEr" ∷ erasedTrace ∗ "!hKeep" ∷ ⌜b = b⌝)) ⊢
      iprop(("hArg" ∷ exclTok (Extra := TestExtra) γ) -∗
        (ptsTo32 a (.own 1) 1#32 ∗ exclTok γ ∗ erasedTrace ∗ ⌜b = b⌝)) := by
  mt_start as ⟨hA, *⟩
  let _ := hEq
  mt_intro *
  mt_frame [hA, hArg, hEr, hKeep]

/-- 5. `mt_inv hInv using hLc as *, hClose` opens a non-timeless invariant directly into its
    embedded hypothesis names, updates/frames, and closes cleanly. -/
theorem mt_inv_star_open_close (N : AtomSep.MtIris.Namespace) (E : CoPset) (hsub : N.mask ⊆ E)
    (addr : BitVec 64) (γ : GName) (P : MtIPropFor TestExtra) :
    iprop(inv N.mask (WorkerStateInv addr γ P) ∗ (£ 1 : MtIPropFor TestExtra)) ⊢
      |={E}=> iprop(erasedTrace ∗ P) := by
  mt_start as ⟨#hInv, hLc⟩
  mt_inv hInv using hLc as *, hClose
  mt_apply (Iris.fupd_trans (E1 := E \ N.mask) (E2 := E) (E3 := E)
    (P := iprop(erasedTrace ∗ P)))
  mt_apply (Iris.fupd_mono (E1 := E \ N.mask) (E2 := E)
    (P := iprop((erasedTrace ∗ P) ∗ emp)) (Q := iprop(|={E}=> (erasedTrace ∗ P)))
    (by mt_start as ⟨⟨#hEr, hP⟩, _⟩; mt_modintro; mt_frame))
  mt_apply (Iris.fupd_frame_left (E1 := E \ N.mask) (E2 := E)
    (P := iprop(erasedTrace ∗ P)) (Q := iprop(emp)))
  mt_splitl []
  · mt_frame
  · mt_apply hClose
    dsimp only [WorkerStateInv]
    mt_exists v
    mt_frame
    mt_split
    · mt_pure; exact hNonZero
    · mt_split
      · mt_modintro; mt_exact hPayload
      · mt_pure; rfl

/-- 6. Positional override on a named MT-IPM proposition remains 100% backwards-compatible. -/
theorem mt_positional_override (a : BitVec 64) (γ : GName) :
    iprop("hA" ∷ ptsTo32 (Extra := TestExtra) a (.own 1) 1#32 ∗
          "hG" ∷ exclTok (Extra := TestExtra) γ) ⊢
      iprop("hA" ∷ ptsTo32 a (.own 1) 1#32 ∗ "hG" ∷ exclTok γ) := by
  mt_start as ⟨myA, myG⟩
  mt_splitl [myA]
  · mt_exact myA
  · mt_exact myG

/-! ### Negative `#guard_msgs` Tests (MT-IPM) -/

/-- error: mt_cases: `%hBad` expects `⌜φ⌝`, got `exclTok γ` -/
#guard_msgs in
example (γ : GName) : iprop("%hBad" ∷ exclTok (Extra := TestExtra) γ) ⊢ iprop(emp) := by
  mt_start

/-- error: mt_cases #hBad: `exclTok γ` is not `Persistent` -/
#guard_msgs in
example (γ : GName) : iprop("#hBad" ∷ exclTok (Extra := TestExtra) γ) ⊢ iprop(emp) := by
  mt_start

end ProofLib.Arm64.Testing.Concurrency.MtNamedPropsTests
