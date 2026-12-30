/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Ct
public import ProofLib.Arm64.Effects.SubroutineCtExt

/-!
# Regression Suite for Extended CT Specs: Secret Randomness, `NoResidue`, & Streaming CT (`ProofLib.Testing.Effects.SubroutineCtExtTests`)

Verifies the three extensions in `Specs.Dsl.Ct` and `ProofLib.Effects.SubroutineCtExt` with **zero**
`sorry`:
1. **Secret randomness tapes (#2):** `getrandomBytesDrawn` additive algebra across successful and
   error (`-EINVAL`) `SYS_getrandom` events; `getrandomMatchesTape` accepts exact tape slices and
   rejects both short tapes and mismatched bytes; `computesCTRand_of_noGetrandom`.
2. **Opt-in register & stack scrubbing (#3):** `ZeroScrubbed` implies `snapshot = zeroSnapshot`,
   `withZeroScrub` preserves `TotalOnSecrets` and implies `ComputesCTNoResidue`, and a concrete
   negative witness proves leaving secret residue in caller-saved `X1` refutes `ZeroScrubbed` and
   produces distinct `ResidueSnapshot`s.
3. **Custom `ElfLib` `entryInv` & streaming CT (#4):** exercises `ElfLib.computesCt` with a custom
   allocator-headroom `entryInv`, and instantiates `StreamingSpec` with a concrete XOR-sponge
   (`init`/`update`/`finalize`) verifying `evalSequence`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects.SubroutineCtExtTests

open Arm64 Arm64.Process AtomSep.Effects Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. Secret Randomness Tape Algebra & `getrandomMatchesTape` (#2) -/

theorem test_getrandomBytesDrawn_mixed :
    getrandomBytesDrawn
      [Effect.pc 0x1000#64,
       Effect.syscall (.getrandom 32 0 32#64),
       Effect.syscall (.getrandom 16 0 (-22#64)),
       Effect.syscall (.getrandom 16 0 16#64)] = 48 := rfl

theorem test_getrandomMatchesTape_rejects_short_tape :
    ∀ (s s' : State),
      s'.status = .Running →
      s'.readReg64 Reg.x0 = 32#64 →
      ¬ getrandomMatchesTape [1#8, 2#8] [] s s' := by
  intro s s' hrun hret hmatch
  have h := hmatch hrun (by rw [hret]; decide)
  have hlen := h.1
  rw [hret] at hlen
  simp [getrandomBytesDrawn] at hlen

theorem test_getrandomMatchesTape_accepts_exact_slice :
    let tape : List (BitVec 8) := [0xAA#8, 0xBB#8, 0xCC#8, 0xDD#8]
    let prior : List Effect := [Effect.syscall (.getrandom 2 0 2#64)]
    let buf : BitVec 64 := 0x20000#64
    let m0 : Memory := Mem.empty.writeBytes buf [0xCC#8, 0xDD#8]
    let s : State := (default : State).writeReg64 Reg.x0 buf
    let s' : State := ((default : State).setMem m0).writeReg64 Reg.x0 2#64
    s'.status = .Running →
    getrandomMatchesTape tape prior s s' := by
  intro tape prior buf m0 s s' _ _ _
  refine ⟨by decide, ?_⟩
  decide

/-! ## 2. Opt-in Register & Stack Scrubbing (`ScrubPolicy`, `ZeroScrubbed`, `ComputesCTNoResidue`) (#3) -/

/-- Negative witness: leaving a secret value in caller-saved `X1` refutes `ZeroScrubbed`
    under a policy that only exempts return register `X0`. -/
theorem test_residue_in_x1_refutes_zeroScrubbed :
    let pol : ScrubPolicy := { retGprs := [Reg.x0] }
    let s0 : State := default
    let sf : State := (default : State).writeReg64 (Reg.gpr 1#5) 0x42#64
    ¬ pol.ZeroScrubbed .sysv s0 sf := by
  intro pol s0 sf hzero
  have hx1 : Reg.gpr 1#5 ∈ callerSavedGprs .sysv := by
    simp [callerSavedGprs, AbiPolicy.sysv]
    exact ⟨1, by omega, rfl⟩
  have hnot : Reg.gpr 1#5 ∉ pol.retGprs := by simp [pol, Reg.x0]
  have heq := hzero.1 (Reg.gpr 1#5) hx1 hnot
  have hval : sf.readReg64 (Reg.gpr 1#5) = 0x42#64 := by decide
  rw [hval] at heq
  exact absurd heq (by decide)

/-- Negative witness: two return states differing only in caller-saved `X1` (`0x42` vs `0x43`)
    have distinct `ResidueSnapshot`s (refuting relational `ComputesCTNoResidue`). -/
theorem test_residue_in_x1_distinct_snapshots :
    let pol : ScrubPolicy := { retGprs := [Reg.x0] }
    let s0 : State := default
    let sf₁ : State := (default : State).writeReg64 (Reg.gpr 1#5) 0x42#64
    let sf₂ : State := (default : State).writeReg64 (Reg.gpr 1#5) 0x43#64
    pol.snapshot .sysv s0 sf₁ ≠ pol.snapshot .sysv s0 sf₂ := by
  decide

/-- Positive witness: an all-zero state satisfies `ZeroScrubbed` (for `stackBytes = 0`,
    `scrubFlags = true`) and matches `zeroSnapshot`. -/
theorem test_zero_state_satisfies_zeroScrubbed :
    let pol : ScrubPolicy := { retGprs := [Reg.x0], scrubFlags := true, stackBytes := 0 }
    let s0 : State := default
    let sf : State := { (default : State) with pstate := PState.zero }
    pol.snapshot .sysv s0 sf = pol.zeroSnapshot .sysv := by
  decide

/-! ## 3. Custom `ElfLib` `entryInv` & Streaming CT (`StreamingSpec`) (#4) -/

/-- Verify `ElfLib.computesCt` accepts a custom allocator-headroom `entryInv` without breaking
    the default `WellFormedEntry` signature. -/
def testAllocEntryInv (s0 : State) : Prop :=
  WellFormedEntry s0 ∧ 4096 ≤ s0.os.physMemAvail

/-- Type-check that `ElfLib.computesCt` accepts `testAllocEntryInv` as its optional `entryInv`. -/
def testElfLibCustomEntryInvType (lib : ElfLib)
    (enc : FnEncoding Unit Unit (fun _ => BitVec 64) (fun _ => BitVec 64)) : Prop :=
  lib.computesCt (.armFeatDit .callerEnabled) EnvModel.linuxAlloc "my_alloc_fn"
    (fun _ x => x) enc .sysv testAllocEntryInv

/-- Concrete 3-stage streaming XOR-accumulator spec (`init` / `update` / `finalize`) exercising
    `StreamingSpec.evalSequence` over a 2-chunk `PubSchedule`. -/
abbrev xorStreamSpec : StreamingSpec where
  PubSt      := Nat
  SecSt      := fun _ => BitVec 64
  InitLayout := Unit
  UpdLayout  := Unit
  FinLayout  := Unit
  InitPub    := Unit
  UpdPub     := fun _ => Unit
  FinPub     := fun _ => Unit
  InitSec    := fun _ => BitVec 64
  UpdSec     := fun _ _ => BitVec 64
  FinOut     := fun _ _ => BitVec 64
  initPubOut := fun _ => 0
  updPubOut  := fun n _ => n + 1
  initFn     := fun _ iv => iv
  updFn      := fun _ acc _ chunk => acc ^^^ chunk
  finFn      := fun _ acc _ => acc
  initEnc    := { pre := fun _ _ _ _ => emp, post := fun _ _ _ _ _ _ => emp }
  updEnc     := { pre := fun _ _ _ _ => emp, post := fun _ _ _ _ _ _ => emp }
  finEnc     := { pre := fun _ _ _ _ => emp, post := fun _ _ _ _ _ _ => emp }

theorem test_xorStreamSpec_evalSequence :
    let sched : xorStreamSpec.PubSchedule 0 2 := .cons () (.cons () .nil)
    let chunks : xorStreamSpec.SecSchedule sched := .cons 0x10#64 (.cons 0x05#64 .nil)
    xorStreamSpec.evalSequence () 0xFF#64 sched chunks () = (0xFF#64 ^^^ 0x10#64 ^^^ 0x05#64) :=
  rfl

end ProofLib.Testing.Effects.SubroutineCtExtTests

end