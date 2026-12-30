/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Testing.Conformance.FactoringCheck10
public import X86.Testing.Conformance.CtEffectsCheck
public import X86.Testing.Conformance.SpecsX86Tests
public import X86.Testing.Effects.WriteFootprintSoundness
public import X86.Testing.Effects.FootprintSoundness
public import X86.Testing.Effects.ClassicCtLeakSoundness
public import X86.Testing.Effects.SyscallEffectsSoundness
public import X86.Testing.Harness.Encode
public import X86.Testing.Harness.SyscallExec
public import X86.Testing.Harness.Serve
public import X86.Testing.Harness.DifferentialEval
public import X86.Testing.Proofs.EncoderDecoder
public import X86.Testing.Regression.MtSemantics
public import X86.Testing.Regression.SyscallParityAndMm

/-!
# `X86.Testing`: Conformance, CT Effect Checks, & Differential Harness (`Role::Test`)

Umbrella module re-exporting:
- `X86.Testing.Conformance.FactoringCheck10`: 10-instruction lifting factoring check directly
  against `X86.Trusted`.
- `X86.Testing.Conformance.CtEffectsCheck`: constant-time and execution-effect parity check
  against `X86.Trusted.Linux.Effects` and `AsmCore.Linux.Effects`.
- `X86.Testing.Conformance.SpecsX86Tests`: non-vacuity (`linuxAlloc_valid_nonempty`,
  `TotalOnSecrets`, end-to-end leaf `ret` `subroutine_ok_with`), x86-64 `AllocQuery` ABI masking,
  and `ByteLoc` return-slot splice-safety checks for `SpecsX86`.
- `X86.Testing.Effects.{WriteFootprintSoundness,FootprintSoundness,ClassicCtLeakSoundness,SyscallEffectsSoundness}`:
  zero-`sorry` soundness proofs linking `X86.Trusted.Linux.Effects` to `X86.execInstPure`,
  `X86.classicCtLeakVals`, and `X86.Syscall.standard`.
- `X86.Testing.Harness.{Encode,SyscallExec,Serve,DifferentialEval}`: canonical x86-64 encoder,
  deterministic Linux syscall runner, JSON oracle server, and `x86_diff_eval` CLI.
- `X86.Testing.Proofs.EncoderDecoder`: kernel-checked encoder-decoder round-trip proofs.
- `X86.Testing.Regression.MtSemantics`: regression tests for unified x86-64 SC multi-threaded
  operational semantics (`MtState`, `MtStep`, `clone`/`exit`/`exit_group`/`futex`/`gettid`/
  `set_tid_address`/`sched_yield`, and atomic `LOCK XADD`/`LOCK CMPXCHG` interleavings).
-/
