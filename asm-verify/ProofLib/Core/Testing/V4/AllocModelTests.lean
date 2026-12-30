/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.V4.Shallow.AllocModel

/-!
# ProofLib V4 `AllocModel` Regression Tests

- **Layer / Role**: ISA-agnostic regression tests (`prooflib-core`, `Role::Testing`, zero
  target-ISA imports).
- **Coverage**:
  1. `AllocModel` strength lattice (`.monotonic B` → `.reclaiming B` → `.oomAllowed`) and
     `AllocState` / `AllocDelta` conservation laws.
  2. Single `AllocCallSummary` + `AllocParametricWpFnTerm` instantiated to `.oomAllowed`,
     `.monotonic B`, and `.reclaiming B` with zero leaf re-proving.
  3. Sequential `AllocDelta.seq` composition (`malloc` → `free` → `malloc`).
-/

set_option autoImplicit false

namespace ProofLib.Core.Testing.V4.AllocModelTests

open ProofLib.V4 ProofLib.V4.Shallow

/-! ## 1. `AllocModel` Ordering & One-Summary-Three-Instantiations -/

private def sampleAllocSummary : AllocCallSummary Unit Unit where
  summary :=
    { params := []
      pre := fun _ _ _ _ => True
      post := fun _ _ _ _ _ _ _ _ => True }
  delta := fun _ _ _ _ => AllocDelta.ofAlloc 64
  maxLiveAllocs := none

example (s : AllocState) :
    (sampleAllocSummary.toWorldCallSummary .oomAllowed).pre [] [] [] ((), s) := by
  simp [sampleAllocSummary, AllocCallSummary.toWorldCallSummary]

example (s : AllocState) (h : s.totalAllocBytes + 64 ≤ 1024) :
    (sampleAllocSummary.toWorldCallSummary (.monotonic 1024)).pre [] [] [] ((), s) := by
  refine ⟨trivial, ?_, trivial⟩
  simp only [sampleAllocSummary, AllocDelta.Allows, AllocDelta.ofAlloc]
  exact h

example (s : AllocState) (hpk : s.peakLiveBytes ≤ 1024) (hlb : s.liveBytes + 64 ≤ 1024) :
    (sampleAllocSummary.toWorldCallSummary (.reclaiming 1024)).pre [] [] [] ((), s) := by
  refine ⟨trivial, ?_, trivial⟩
  simp only [sampleAllocSummary, AllocDelta.Allows, AllocDelta.ofAlloc]
  omega

example (s : AllocState) (hwf : s.WellFormed)
    (hmono : (sampleAllocSummary.toWorldCallSummary (.monotonic 1024)).pre [] [] [] ((), s)) :
    (sampleAllocSummary.toWorldCallSummary (.reclaiming 1024)).pre [] [] [] ((), s) :=
  sampleAllocSummary.pre_weaken (am₁ := .monotonic 1024) hwf
    (AllocDelta.wellFormed_ofAlloc 64) (Nat.le_refl 1024) hmono

example (s : AllocState) (hwf : s.WellFormed)
    (hrec : (sampleAllocSummary.toWorldCallSummary (.reclaiming 1024)).pre [] [] [] ((), s)) :
    (sampleAllocSummary.toWorldCallSummary .oomAllowed).pre [] [] [] ((), s) :=
  sampleAllocSummary.pre_weaken (am₁ := .reclaiming 1024) hwf
    (AllocDelta.wellFormed_ofAlloc 64) trivial hrec

/-! ## 2. Sequential `AllocDelta.seq` Composition (`malloc` → `free` → `malloc`) -/

example (s : AllocState) (hpk : s.peakLiveBytes ≤ 256) (hlb : s.liveBytes + 128 ≤ 256) :
    let d := ((AllocDelta.ofAlloc 128).seq (AllocDelta.ofFree 128)).seq (AllocDelta.ofAlloc 128)
    d.Allows (.reclaiming 256) s := by
  simp only [AllocDelta.Allows, AllocDelta.seq, AllocDelta.ofAlloc, AllocDelta.ofFree]
  omega

example (s : AllocState) (h : s.totalAllocBytes + 256 ≤ 512) :
    let d := ((AllocDelta.ofAlloc 128).seq (AllocDelta.ofFree 128)).seq (AllocDelta.ofAlloc 128)
    d.Allows (.monotonic 512) s := by
  simp only [AllocDelta.Allows, AllocDelta.seq, AllocDelta.ofAlloc, AllocDelta.ofFree]
  omega

end ProofLib.Core.Testing.V4.AllocModelTests
