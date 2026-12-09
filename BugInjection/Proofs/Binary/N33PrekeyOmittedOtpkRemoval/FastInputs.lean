/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public import BugInjection.Proofs.Binary.SharedFastBlobs

/-! Pre-elaborated WHNF `Inputs`, stdout, and exit files for `keygen`-bootstrapped `N33PrekeyOmittedOtpkRemoval` (`FastInputs`). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs

def n33FastKgInpARaw : FastCliInputs := sInp0
def n33FastKgInpA : ProcessInputs := n33FastKgInpARaw.toProcessInputs
def n33KgFilesA : List (String × List (BitVec 8)) := sFiles0
def n33FastKgInpBRaw : FastCliInputs := sInp9
def n33FastKgInpB : ProcessInputs := n33FastKgInpBRaw.toProcessInputs
def n33KgFilesB : List (String × List (BitVec 8)) := sFiles9
def n33FastInp0Raw : FastCliInputs := sInp8
def n33FastInp0 : ProcessInputs := n33FastInp0Raw.toProcessInputs
def n33Files0 : List (String × List (BitVec 8)) := sFiles12
def n33FastInp1Raw : FastCliInputs := sInp15
def n33FastInp1 : ProcessInputs := n33FastInp1Raw.toProcessInputs
def n33Files1 : List (String × List (BitVec 8)) := sFiles17
def n33FastOut1 : List (BitVec 8) := sblob61
def n33FastInp2Raw : FastCliInputs := sInp13
def n33FastInp2 : ProcessInputs := n33FastInp2Raw.toProcessInputs
def n33Files2 : List (String × List (BitVec 8)) := sFiles10
def n33FastOut2 : List (BitVec 8) := sblob40
def n33FastInp3Raw : FastCliInputs := sInp11
def n33FastInp3 : ProcessInputs := n33FastInp3Raw.toProcessInputs
def n33Files3 : List (String × List (BitVec 8)) := sFiles13
def n33FastInp4Raw : FastCliInputs := sInp16
def n33FastInp4 : ProcessInputs := n33FastInp4Raw.toProcessInputs
def n33Files4 : List (String × List (BitVec 8)) := sFiles18
def n33FastOut4 : List (BitVec 8) := sblob60
def n33FastInp5Raw : FastCliInputs := sInp10
def n33FastInp5 : ProcessInputs := n33FastInp5Raw.toProcessInputs
def n33Files5 : List (String × List (BitVec 8)) := sFiles11
def n33FastOut5 : List (BitVec 8) := sblob70

end Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.FastInputs
