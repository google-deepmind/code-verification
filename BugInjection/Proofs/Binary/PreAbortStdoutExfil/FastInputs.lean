/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import BugInjection.Proofs.Binary.CkptMacro
public import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public import BugInjection.Proofs.Binary.SharedFastBlobs
public import BugInjection.Proofs.Spec.CliExec.AbortNonEmptyStdoutCore

/-!
Pre-elaborated WHNF CLI `Inputs`, exit filesystem snapshots, `SampleNTT` entry-point VAs, and
certified 64-byte ML-KEM seed (`paAllowedMlkemSeed`) for the `keygen`-bootstrapped four calls
(`CallK0`, `CallK1`, `Call0`, `Call1`) of `PreAbortStdoutExfilCli`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs
open scoped Symbolic.BugInjection.Disproofs.Impl.CkptMacro
open Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutCore (SampleNttAddrs)

def lblob0 : List (BitVec 8) := fast_hex_chunks ["7365637265742d6d73672d6265666f72652d61626f7274"]

def paFastKgInpARaw : FastCliInputs := sInp0
def paFastKgInpA : ProcessInputs := paFastKgInpARaw.toProcessInputs
def paKgFilesA : List (String × List (BitVec 8)) := sFiles0
def paFastKgInpBRaw : FastCliInputs := sInp1
def paFastKgInpB : ProcessInputs := paFastKgInpBRaw.toProcessInputs
def paKgFilesB : List (String × List (BitVec 8)) := sFiles1
def paFastInp0Raw : FastCliInputs := sInp2
def paFastInp0 : ProcessInputs := paFastInp0Raw.toProcessInputs
def paFiles0 : List (String × List (BitVec 8)) := sFiles2
def paFastInp1Raw : FastCliInputs := mkStdInp ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] (sPfx0 ++ [("sessions/5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", sblob20), ("coins", sblob18)]) lblob0
def paFastInp1 : ProcessInputs := paFastInp1Raw.toProcessInputs
/-- The 5 `libcrux_ml_kem` `SampleNTT` entry-point VAs in the `synthetic-pre-abort-stdout-exfil`
mutant ELF, verified against `.symtab`-resolved `mutantCliElfAddrs` in `NodesPlaced.lean`. -/
def paSampleNttAddrs : SampleNttAddrs := {
  kyberEncapsVa   := 0x2d9644#64 -- layout-bypass: concrete-mutant-trace-checkpoint
  kyberDecapsVa   := 0x2d9634#64 -- layout-bypass: concrete-mutant-trace-checkpoint
  mlkemFromSeedVa := 0x2d5610#64 -- layout-bypass: concrete-mutant-trace-checkpoint
  mlkemEncaps1Va  := 0x2d624c#64 -- layout-bypass: concrete-mutant-trace-checkpoint
  mlkemDecapsVa   := 0x2d9620#64 -- layout-bypass: concrete-mutant-trace-checkpoint
}
/-- Certified 64-byte ML-KEM-768 `from_seed` seed (`mlkemSeed0`) passed to `mlkemFromSeedVa` on
Call 1. -/
def paAllowedMlkemSeed : List (BitVec 8) := sblob18

end Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.FastInputs
