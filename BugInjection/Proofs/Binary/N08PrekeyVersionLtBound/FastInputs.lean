/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public import BugInjection.Proofs.Binary.SharedFastBlobs

/-! Pre-elaborated WHNF `Inputs`, stdout, and exit files for `keygen`-bootstrapped `N08PrekeyVersionLtBound` (`FastInputs`). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs

def n08FastKgInpARaw : FastCliInputs := sInp0
def n08FastKgInpA : ProcessInputs := n08FastKgInpARaw.toProcessInputs
def n08KgFilesA : List (String × List (BitVec 8)) := sFiles0
def n08FastKgInpBRaw : FastCliInputs := sInp1
def n08FastKgInpB : ProcessInputs := n08FastKgInpBRaw.toProcessInputs
def n08KgFilesB : List (String × List (BitVec 8)) := sFiles1
def n08FastInp0Raw : FastCliInputs := sInp2
def n08FastInp0 : ProcessInputs := n08FastInp0Raw.toProcessInputs
def n08Files0 : List (String × List (BitVec 8)) := sFiles2
def n08FastInp1Raw : FastCliInputs := sInp3
def n08FastInp1 : ProcessInputs := n08FastInp1Raw.toProcessInputs
def n08Files1 : List (String × List (BitVec 8)) := sFiles3
def n08FastOut1 : List (BitVec 8) := sblob25
def n08FastInp2Raw : FastCliInputs := sInp17
def n08FastInp2 : ProcessInputs := n08FastInp2Raw.toProcessInputs
def n08Files2 : List (String × List (BitVec 8)) := sFiles5
def n08FastOut2 : List (BitVec 8) := sblob21

end Symbolic.BugInjection.Disproofs.Impl.N08PrekeyVersionLtBound.FastInputs
