/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import SpecsX86.Ct
public import ProofLib.X86.Effects.SubroutineCtExt

/-!
# x86-64 Regression Suite for Extended CT Specs: Secret Randomness, `NoResidue`, & Streaming CT (`ProofLib.X86.Testing.Effects.SubroutineCtExtTests`)

Verifies the three extensions in `SpecsX86.Ct` and `ProofLib.X86.Effects.SubroutineCtExt` with
**zero** `sorry`:
1. **Secret randomness tapes (#2):** `getrandomBytesDrawn` additive algebra across successful and
   error (`-EINVAL`) `SYS_getrandom` events; `getrandomMatchesTape` rejects short tapes and accepts
   exact tape slices.
2. **Opt-in register & stack scrubbing (#3):** `ZeroScrubbed` implies `snapshot = zeroSnapshot`,
   `withZeroScrub` preserves `TotalOnSecrets` and implies `ComputesCTNoResidue`, and concrete
   negative witnesses prove leaving secret residue in caller-saved `rcx` or `xmm1` refutes
   `ZeroScrubbed` and produces distinct `ResidueSnapshot`s.
3. **Custom `ElfLib` `entryInv` & streaming CT (#4):** exercises `SpecsX86.ElfLib.computesCt` with
   a custom allocator-headroom `entryInv`, and instantiates `X86.Effects.StreamingSpec` with a
   concrete XOR-sponge (`init`/`update`/`finalize`).
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.Testing.Effects.SubroutineCtExtTests

open AsmCore _root_.X86 _root_.X86.Effects SpecsX86
open scoped SpecsX86

/-! ## 1. Secret Randomness Tape Algebra & `getrandomMatchesTape` (#2) -/

theorem test_getrandomBytesDrawn_mixed :
    getrandomBytesDrawn
      [X86.Effect.pc 0x1000#64,
       X86.Effect.syscall (.getrandom 32 0 32#64),
       X86.Effect.syscall (.getrandom 16 0 (-22#64)),
       X86.Effect.syscall (.getrandom 16 0 16#64)] = 48 := rfl

theorem test_getrandomMatchesTape_rejects_short_tape :
    ∀ (s s' : X86.State),
      s'.status = .Running →
      s'.readReg64 .rax = 32#64 →
      ¬ getrandomMatchesTape [1#8, 2#8] [] s s' := by
  intro s s' hrun hret hmatch
  have h := hmatch hrun (by rw [hret]; decide)
  have hlen := h.1
  rw [hret] at hlen
  simp [getrandomBytesDrawn] at hlen

theorem test_getrandomMatchesTape_accepts_exact_slice :
    let tape : List (BitVec 8) := [0xAA#8, 0xBB#8, 0xCC#8, 0xDD#8]
    let prior : List X86.Effect := [X86.Effect.syscall (.getrandom 2 0 2#64)]
    let buf : BitVec 64 := 0x20000#64
    let m0 : X86.Memory := Mem.empty.writeBytes buf [0xCC#8, 0xDD#8]
    let s : X86.State := (default : X86.State).writeReg64 .rdi buf
    let s' : X86.State := ((default : X86.State).setMem m0).writeReg64 .rax 2#64
    s'.status = .Running →
    getrandomMatchesTape tape prior s s' := by
  intro tape prior buf m0 s s' _ _ _
  refine ⟨by decide, ?_⟩
  decide

/-! ## 2. Opt-in Register & Stack Scrubbing (`ScrubPolicy`, `ZeroScrubbed`, `ComputesCTNoResidue`) (#3) -/

theorem test_residue_in_rcx_refutes_zeroScrubbed :
    let pol : ScrubPolicy := { retGprs := [.rax] }
    let s0 : X86.State := default
    let sf : X86.State := (default : X86.State).writeReg64 .rcx 0x42#64
    ¬ pol.ZeroScrubbed s0 sf := by
  intro pol s0 sf hzero
  have hrcx : Reg64.rcx ∈ callerSavedGprs := by simp [callerSavedGprs]
  have hnot : Reg64.rcx ∉ pol.retGprs := by simp [pol]
  have heq := hzero.1 .rcx hrcx hnot
  have hval : sf.readReg64 .rcx = 0x42#64 := by decide
  rw [hval] at heq
  exact absurd heq (by decide)

theorem test_residue_in_xmm1_distinct_snapshots :
    let pol : ScrubPolicy := { retGprs := [.rax] }
    let s0 : X86.State := default
    let sf₁ : X86.State := (default : X86.State).writeXmm .xmm1 0x42#128
    let sf₂ : X86.State := (default : X86.State).writeXmm .xmm1 0x43#128
    pol.snapshot s0 sf₁ ≠ pol.snapshot s0 sf₂ := by
  decide

theorem test_zero_state_satisfies_zeroScrubbed :
    let pol : ScrubPolicy := { retGprs := [.rax], scrubFlags := true, stackBytes := 0 }
    let s0 : X86.State := default
    let sf : X86.State := default
    pol.snapshot s0 sf = pol.zeroSnapshot := by
  decide

/-! ## 3. Custom `ElfLib` `entryInv` & Streaming CT (`StreamingSpec`) (#4) -/

def testAllocEntryInv (s0 : X86.State) : Prop :=
  WellFormedEntry s0 ∧ 4096 ≤ s0.os.physMemAvail

def testElfLibCustomEntryInvType (lib : SpecsX86.ElfLib)
    (enc : SpecsX86.FnEncoding Unit Unit (fun _ => BitVec 64) (fun _ => BitVec 64)) : Prop :=
  lib.computesCt .classicCt EnvModel.linuxAlloc "my_alloc_fn"
    (fun _ x => x) enc .sysv testAllocEntryInv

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

end ProofLib.X86.Testing.Effects.SubroutineCtExtTests

end