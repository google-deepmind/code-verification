/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import ProofLib.Arm64.Testing.V4.Pilots.CtCert1

/-!
# V5 SSA-Level Certified Read-Only & Base-Origin Lifting Tests (`ProofLib.Arm64.Testing.Origin.V5OriginLiftTests`)

Positive and negative soundness tests for `ProofLib.Arm64.V5.OriginLift`:
1. `checkPromotedFnReadOnly` positive and negative checks on `PromotedFn`.
2. `bufReaches_readonly_preserves_mem`, `bufReaches_readonly_map_dfrac` (`.full` → `.discarded`
   and `.frac`), and `bufReaches_preserves_ro_suffix` on both store-free and store-bearing
   `PromotedFn`s.
3. `checkV4FnReadOnly` and `checkV4FnWriteOrigins` positive and negative checks on synthetic
   `V4Fn`s and on the real compiled AArch64 crypto atoms `fieldFromBytesCt_l1` (6 insns,
   fixed writable `[0, 32)` output + read-only input) and `fieldSqrDitLoop_l1` (71 insns,
   3 blocks, 14 `UMULH` `.isaRaw` ops, pure read-only) from `CtCert1`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.Origin.V5OriginLiftTests

open _root_.Arm64 AtomSep ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V5.OriginLift
open ProofLib.Arm64.Testing.V4.Pilots.Ct

/-! ## 1. `checkPromotedFnReadOnly` & `BufReaches` Read-Only / `Dfrac` Lifting Tests -/

/-- Store-free `PromotedFn` reading a 64-bit word from `x0` and returning `val + 1`. -/
@[expose] public def roReadAdd1Fn : PromotedFn := {
  cc := 0
  entry := 0
  allocas := []
  plan := {}
  blocks := [
    { params := [.int .w64]
      ops := [
        .orig (.load .w64 0),
        .orig (.pure (.const .w64 1#64) []),
        .orig (.pure (.bin .add .w64) [1, 0])
      ]
      term := .ret [0] }
  ]
}

/-- Store-bearing `PromotedFn` reading from `x1` (read-only input) and writing `val ^ 0xff` to `x0`. -/
@[expose] public def copyXorFn : PromotedFn := {
  cc := 0
  entry := 0
  allocas := []
  plan := {}
  blocks := [
    { params := [.int .w64, .int .w64]
      ops := [
        .orig (.load .w8 1),
        .orig (.pure (.const .w8 0xff#8) []),
        .orig (.pure (.bin .xor .w8) [1, 0]),
        .orig (.store .w8 3 0)
      ]
      term := .ret [] }
  ]
}

example : checkPromotedFnReadOnly roReadAdd1Fn = true := by decide +kernel
example : checkPromotedFnReadOnly copyXorFn = false := by decide +kernel

/-- End-to-end `bufReaches_readonly_map_dfrac` test: lifting a `.full` `BufReaches` derivation
    for `roReadAdd1Fn` to `.discarded` read-only permission with zero body re-proof! -/
public theorem roReadAdd1_lifted_to_discarded
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (raw : BufRawSem) (p : BitVec 64) (bs : List (BitVec 8))
    (Stop : StepOutcome → BufMem → Prop)
    (hfull : BufReaches roReadAdd1Fn symAddr ab tls Stop 0 [.int .w64 p] []
      [.init p .full bs] raw) :
    BufReaches roReadAdd1Fn symAddr ab tls
      (fun out m' => Stop out [.init p .full bs] ∧ m' = [.init p .discarded bs])
      0 [.int .w64 p] [] [.init p .discarded bs] raw := by
  have hlift := bufReaches_readonly_map_dfrac (fun _ _ => .discarded)
    (by decide +kernel : checkPromotedFnReadOnly roReadAdd1Fn = true)
    (by intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact ⟨p, .full, bs, rfl⟩)
    hfull
  simpa [bufCellWithDfrac] using hlift

/-- End-to-end `bufReaches_preserves_ro_suffix` test: even for a store-bearing `PromotedFn`
    (`copyXorFn`), any read-only input/RODATA suffix `[.init p_in .discarded bs_in]` is
    preserved verbatim at the tail of `BufMem`! -/
public theorem copyXor_preserves_ro_input
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (raw : BufRawSem) (pOut pIn : BitVec 64) (bsOut bsIn : List (BitVec 8))
    (Stop : StepOutcome → BufMem → Prop)
    (hreach : BufReaches copyXorFn symAddr ab tls Stop 0 [.int .w64 pOut, .int .w64 pIn] []
      ([.init pOut .full bsOut] ++ [.init pIn .discarded bsIn]) raw) :
    BufReaches copyXorFn symAddr ab tls
      (fun out m' => Stop out m' ∧ ∃ mw', m' = mw' ++ [.init pIn .discarded bsIn])
      0 [.int .w64 pOut, .int .w64 pIn] []
      ([.init pOut .full bsOut] ++ [.init pIn .discarded bsIn]) raw :=
  bufReaches_preserves_ro_suffix
    (by intro c hc; simp only [List.mem_singleton] at hc; subst hc; simp [bufCellIsReadOnly])
    hreach

/-! ## 2. `checkV4FnWriteOrigins` & `checkV4FnReadOnly` Positive & Negative Witnesses -/

/-- Read-only `V4Fn` spilling to a local alloca slot and loading from param 0 + `.rodata` sym. -/
private def v4AllocaReadOnlyFn : V4Fn := {
  cc := 0
  entry := 0
  allocas := [{ size := 16, align := 8 }]
  blocks := [
    { params := [.int .w64]
      ops := [
        .pure (.allocaAddr 0 0) [],
        .store .w64 0 1,
        .load .w64 1,
        .pure (.symAddr 0 0) [],
        .load .w64 0,
        .pure (.bin .add .w64) [2, 0]
      ]
      term := .ret [0] }
  ]
}

/-- Positive: alloca-only writes pass `checkV4FnReadOnly`. -/
example : checkV4FnReadOnly v4AllocaReadOnlyFn = true := by decide +kernel

/-- Negative: disabling `allowAllocas` rejects the stack spill. -/
example : checkV4FnWriteOrigins v4AllocaReadOnlyFn { allowAllocas := false } = false := by
  decide +kernel

/-- Negative: writing to a `.symAddr` (`.rodata`) pointer is always rejected. -/
private def v4BadRodataStoreFn : V4Fn := {
  cc := 0
  entry := 0
  allocas := []
  blocks := [
    { params := [.int .w64]
      ops := [
        .pure (.symAddr 0 0) [],
        .store .w64 0 1
      ]
      term := .ret [] }
  ]
}

example :
    checkV4FnWriteOrigins v4BadRodataStoreFn
      { allowAllocas := true, writableDynParams := [0] } = false := by
  decide +kernel

/-- Negative: writing through a `.top` (memory-loaded) pointer is rejected. -/
private def v4BadTopStoreFn : V4Fn := {
  cc := 0
  entry := 0
  allocas := []
  blocks := [
    { params := [.int .w64]
      ops := [
        .load .w64 0,
        .store .w64 0 1
      ]
      term := .ret [] }
  ]
}

example :
    checkV4FnWriteOrigins v4BadTopStoreFn
      { allowAllocas := true, writableDynParams := [0] } = false := by
  decide +kernel

/-! ## 3. Real Compiled AArch64 `V4Fn` Certificates (`CtCert1`) -/

/-- Real compiled `fieldFromBytesCt_l1` (6 AArch64 insns, 16 V4 SSA ops) writes ONLY to
    `[x0, x0 + 32)` and leaves `x1` (32-byte secret input) completely read-only! -/
public theorem fieldFromBytesCt_l1_write_origins_ok :
    checkV4FnWriteOrigins fieldFromBytesCt_l1
      { allowAllocas := false, writableFixedParams := [(0, 0, 32)] } = true := by
  decide +kernel

/-- Negative soundness witness: shrinking `x0`'s writable range to `[0, 24)` is rejected
    because `fieldFromBytesCt_l1` writes bytes `[24, 32)` (the masked top limb). -/
public theorem fieldFromBytesCt_l1_oob_24_rejected :
    checkV4FnWriteOrigins fieldFromBytesCt_l1
      { allowAllocas := false, writableFixedParams := [(0, 0, 24)] } = false := by
  decide +kernel

/-- Negative soundness witness: marking `x1` writable instead of `x0` is rejected. -/
public theorem fieldFromBytesCt_l1_wrong_param_rejected :
    checkV4FnWriteOrigins fieldFromBytesCt_l1
      { allowAllocas := false, writableFixedParams := [(1, 0, 32)] } = false := by
  decide +kernel

/-- Real compiled `fieldSqrDitLoop_l1` (71 AArch64 insns, 3 blocks, 14 `UMULH` `.isaRaw` ops)
    is completely memory-read-only (`allowAllocas := false`, zero writable params)! -/
public theorem fieldSqrDitLoop_l1_readonly_ok :
    checkV4FnWriteOrigins fieldSqrDitLoop_l1
      { allowAllocas := false } = true := by
  decide +kernel

end ProofLib.Arm64.Testing.Origin.V5OriginLiftTests
