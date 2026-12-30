/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.IPM
import ProofLib.Arm64.Auto

/-!
# Self-Naming Propositions (`named`, `"h" ∷ P`) Sequential IPM & Diaframe Tests

Covers zero-TCB self-naming propositions across `ProofLib.Core.IPM` and `ProofLib.Core.Auto`:
1. Zero-paren precedence of `"h" ∷ P` with `∗`, `⌜·⌝`, `□`, `|==>`, `∃ₛ`, `-∗` and `rfl` erasure.
2. Automatic pickup in bare `ipm enter` (auto-routing `⌜φ⌝` → `LCtx`, `□`/`SepPersistent` → `Δp`,
   `∃ₛ` → binder name, `"_"` → drop).
3. Single-hyp `ipm unpack h` (auto-unfolding 1-step invariant `def`s) and prefix-scoped
   `ipm unpack h with "p_"` for duplicate invariant instances.
4. Granularity control: stopping recursion at named compound leaves (`"hSub" ∷ SubPairInv`).
5. Wildcard `*` in `ipm enter as [...]`, `ipm have * from hyp`, `ipm intro *`, explicit `%`/`#`/`!`
   sigils, and 100% backwards-compatible positional overrides.
6. `sl_unpack`, `sl_auto!`, and `sl_pack` integration on multi-field named invariants.
7. Negative `#guard_msgs` tests for `%` on non-pure and `#` on non-persistent.
-/

set_option autoImplicit false

open Arm64 Arm64.Process AtomSep AtomSep.IPM

namespace ProofLib.Arm64.Testing.NamedPropsTests

/-- Definitional `rfl` erasure: `"h" ∷ P = P` with zero kernel proof terms. -/
example (P : SepProp) : ("h" ∷ P) = P := rfl

/-- Zero-paren compound sub-invariant. -/
private def SubPairInv (a b : BitVec 64) : SepProp :=
  "hLeft" ∷ ptsToU64 a .full 1#64 ∗
  "hRight" ∷ ptsToU64 b .full 2#64

/-- Realistic 8-field ring-buffer struct invariant using self-naming `"h" ∷ P`.
    Adding or reordering fields requires zero downstream bracket edits. -/
private def RingStateInv (hdr buf : BitVec 64) (C : SepProp) : SepProp :=
  ∃ₛ (head tail cap : BitVec 64) (bs : List (BitVec 8)),
    "hHead" ∷ ptsToU64 hdr .full head ∗
    "hTail" ∷ ptsToU64 (hdr + 8#64) .full tail ∗
    "hCap" ∷ ptsToU64 (hdr + 16#64) .full cap ∗
    "hBuf" ∷ ptsTo buf .full bs ∗
    "hLen" ∷ ⌜bs.length = cap.toNat⌝ ∗
    "hBounds" ∷ ⌜head.toNat ≤ tail.toNat ∧ tail.toNat ≤ cap.toNat⌝ ∗
    "hMeta" ∷ □ C ∗
    "_" ∷ ⌜hdr ≠ 0#64 ∨ hdr = 0#64⌝

/-- 1. `ipm enter` automatically picks up embedded names, intros `∃ₛ` binders, routes `⌜·⌝` to
    `LCtx`, routes `□`/`SepPersistent` to `Δp`, drops `"_"`, and `ipm frame!` re-establishes the
    named goal transparently. -/
theorem seq_ipm_enter_auto_and_reestablish (hdr buf : BitVec 64) (C : SepProp) :
    (∃ₛ (n : Nat),
      "hBuf" ∷ ptsToU64 buf .full (BitVec.ofNat 64 n) ∗
      "hBound" ∷ ⌜n < 100⌝ ∗
      "hMeta" ∷ □ C ∗
      "hDisc" ∷ ptsToU64 hdr .discarded 7#64 ∗
      "_" ∷ ⌜True⌝) ⊢
      (∃ₛ (m : Nat),
        "hOut" ∷ ptsToU64 buf .full (BitVec.ofNat 64 m) ∗
        "hOutBound" ∷ ⌜m < 200⌝ ∗
        "hOutMeta" ∷ □ C ∗
        "hOutDisc" ∷ ptsToU64 hdr .discarded 7#64) := by
  ipm enter
  have hBound2 : n < 200 := by omega
  let _ := hBound2
  ipm goal exists n
  ipm frame!

/-- 2. Multi-field 8-conjunct `RingStateInv`: `ipm unpack` auto-unfolds the `def` 1 step, binds
    all 8 fields by name with zero bracket counting, and re-establishes `RingStateInv` cleanly. -/
theorem seq_ring_invariant_unpack_and_repack (hdr buf : BitVec 64) (C : SepProp) :
    RingStateInv hdr buf C ⊢ RingStateInv hdr buf C := by
  ipm enter as hRing
  ipm unpack hRing
  have hle : head.toNat ≤ bs.length := by omega
  let _ := hle
  dsimp only [RingStateInv]
  ipm goal exists head, tail, cap, bs
  ipm frame!
  by_cases h : hdr = 0#64 <;> simp [h]

/-- 3. Dual instances of the same invariant with `ipm unpack ... with "pfx_"` (zero collisions). -/
theorem seq_dual_instance_prefix (a1 b1 a2 b2 : BitVec 64) :
    (SubPairInv a1 b1 ∗ SubPairInv a2 b2) ⊢
      (ptsToU64 a1 .full 1#64 ∗ ptsToU64 b1 .full 2#64 ∗
       ptsToU64 a2 .full 1#64 ∗ ptsToU64 b2 .full 2#64) := by
  ipm enter as [h1, h2]
  ipm unpack h1 with "s1_"
  ipm unpack h2 with "s2_"
  ipm frame [s1_hLeft, s1_hRight, s2_hLeft, s2_hRight]

/-- 4. Granularity control: `"hSub" ∷ SubPairInv a b` stops at `hSub : SubPairInv a b` without
    unfolding inside `SubPairInv`; unpacking `hSub` on demand exposes `hLeft`, `hRight`. -/
theorem seq_stop_at_named_leaf (a b c : BitVec 64) :
    ("hSub" ∷ SubPairInv a b ∗ "hExtra" ∷ ptsToU64 c .full 3#64) ⊢
      (ptsToU64 a .full 1#64 ∗ ptsToU64 b .full 2#64 ∗ ptsToU64 c .full 3#64) := by
  ipm enter
  ipm unpack hSub
  ipm frame [hLeft, hRight, hExtra]

/-- 5. Wildcard `*` pattern in `ipm enter as [...]`, `ipm have * from hyp`, and `ipm intro *`,
    plus explicit `%`/`#`/`!` sigils. -/
theorem seq_wildcard_and_sigils (a b : BitVec 64) (C : SepProp) :
    (ptsToU64 a .full 1#64 ∗
      ("%hEq" ∷ ⌜a = a⌝ ∗ "#hC" ∷ □ C ∗ "!hKeepPure" ∷ ⌜b = b⌝)) ⊢
      (("hArg" ∷ ptsToU64 b .full 2#64) -∗
        (ptsToU64 a .full 1#64 ∗ ptsToU64 b .full 2#64 ∗ C ∗ ⌜b = b⌝)) := by
  ipm enter as [hA, *]
  let _ := hEq
  ipm intro *
  ipm frame [hA, hArg, hC, hKeepPure]

/-- 6. Positional override on a named invariant remains 100% backwards-compatible. -/
theorem seq_positional_override (a b : BitVec 64) :
    ("hA" ∷ ptsToU64 a .full 1#64 ∗ "hB" ∷ ptsToU64 b .full 2#64) ⊢
      ("hA" ∷ ptsToU64 a .full 1#64 ∗ "hB" ∷ ptsToU64 b .full 2#64) := by
  ipm enter as [myA, myB]
  ipm goal split left [myA]
  · ipm goal exact myA
  · ipm goal exact myB

/-- 7. `sl_unpack` honors embedded names on residuals, and `sl_auto!` closes named goals cleanly. -/
theorem seq_sl_unpack_and_sl_auto (hdr buf : BitVec 64) (C : SepProp) :
    RingStateInv hdr buf C ⊢ RingStateInv hdr buf C := by
  dsimp only [RingStateInv]
  sl_unpack
  have _ : head.toNat ≤ cap.toNat := by omega
  sl_auto!

/-- 8. `sl_pack` packs a named predicate back into a single leaf. -/
theorem seq_sl_pack_named (a b : BitVec 64) :
    (ptsToU64 a .full 1#64 ∗ ptsToU64 b .full 2#64) ⊢ SubPairInv a b := by
  sl_unpack
  sl_pack hP := SubPairInv a b
  ipm goal exact hP

/-! ### Negative `#guard_msgs` Tests (Sequential IPM) -/

/-- error: IPM unpack: `%hBad` expects `⌜φ⌝`, got `ptsToU64 a Dfrac.full 1#64` -/
#guard_msgs in
example (a : BitVec 64) : ("%hBad" ∷ ptsToU64 a .full 1#64) ⊢ emp := by
  ipm enter

/-- error: IPM unpack: `#hBad` expects `□ _` or `SepPersistent`, got `ptsToU64 a Dfrac.full 1#64` -/
#guard_msgs in
example (a : BitVec 64) : ("#hBad" ∷ ptsToU64 a .full 1#64) ⊢ emp := by
  ipm enter

/-- error: sl_unpack: `%hBad` expects `⌜φ⌝`, got `ptsToU64 a Dfrac.full 1#64` -/
#guard_msgs in
example (a : BitVec 64) : ("%hBad" ∷ ptsToU64 a .full 1#64) ⊢ emp := by
  sl_unpack

/-- error: sl_unpack: `#hBad` expects `□ _` or `SepPersistent`, got `ptsToU64 a Dfrac.full 1#64` -/
#guard_msgs in
example (a : BitVec 64) : ("#hBad" ∷ ptsToU64 a .full 1#64) ⊢ emp := by
  sl_unpack

end ProofLib.Arm64.Testing.NamedPropsTests
