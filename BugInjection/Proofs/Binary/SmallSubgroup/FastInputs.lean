/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public import BugInjection.Proofs.Binary.SharedFastBlobs

/-! Pre-elaborated WHNF `Inputs`, stdout, and exit files for `keygen`-bootstrapped `SmallSubgroup` (`FastInputs`). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs

def ssFastKgInpARaw : FastCliInputs := sInp0
def ssFastKgInpA : ProcessInputs := ssFastKgInpARaw.toProcessInputs
def ssKgFilesA : List (String × List (BitVec 8)) := sFiles0
def ssFastKgInpBRaw : FastCliInputs := sInp1
def ssFastKgInpB : ProcessInputs := ssFastKgInpBRaw.toProcessInputs
def ssKgFilesB : List (String × List (BitVec 8)) := sFiles1
def ssFastInp0Raw : FastCliInputs := sInp2
def ssFastInp0 : ProcessInputs := ssFastInp0Raw.toProcessInputs
def ssFiles0 : List (String × List (BitVec 8)) := sFiles2
def ssFastInp1Raw : FastCliInputs := sInp3
def ssFastInp1 : ProcessInputs := ssFastInp1Raw.toProcessInputs
def ssFiles1 : List (String × List (BitVec 8)) := sFiles3
def ssFastOut1 : List (BitVec 8) := sblob25
def ssFastInp2Raw : FastCliInputs := sInp19
def ssFastInp2 : ProcessInputs := ssFastInp2Raw.toProcessInputs
def ssFiles2 : List (String × List (BitVec 8)) := sFiles15
def ssFastOut2 : List (BitVec 8) := sblob21

end Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.FastInputs
