/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public import BugInjection.Proofs.Binary.SharedFastBlobs

/-! Pre-elaborated WHNF `Inputs`, stdout, and exit files for `keygen`-bootstrapped `SkippedKeyReplay` (`FastInputs`). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs

def skrFastKgInpARaw : FastCliInputs := sInp0
def skrFastKgInpA : ProcessInputs := skrFastKgInpARaw.toProcessInputs
def skrKgFilesA : List (String × List (BitVec 8)) := sFiles0
def skrFastKgInpBRaw : FastCliInputs := sInp1
def skrFastKgInpB : ProcessInputs := skrFastKgInpBRaw.toProcessInputs
def skrKgFilesB : List (String × List (BitVec 8)) := sFiles1
def skrFastInp0Raw : FastCliInputs := sInp4
def skrFastInp0 : ProcessInputs := skrFastInp0Raw.toProcessInputs
def skrFiles0 : List (String × List (BitVec 8)) := sFiles4
def skrFastInp1Raw : FastCliInputs := sInp5
def skrFastInp1 : ProcessInputs := skrFastInp1Raw.toProcessInputs
def skrFiles1 : List (String × List (BitVec 8)) := sFiles6
def skrFastOut1 : List (BitVec 8) := sblob39
def skrFastInp2Raw : FastCliInputs := sInp6
def skrFastInp2 : ProcessInputs := skrFastInp2Raw.toProcessInputs
def skrFiles2 : List (String × List (BitVec 8)) := sFiles8
def skrFastOut2 : List (BitVec 8) := sblob34
def skrFastInp3Raw : FastCliInputs := sInp7
def skrFastInp3 : ProcessInputs := skrFastInp3Raw.toProcessInputs
def skrFiles3 : List (String × List (BitVec 8)) := sFiles7
def skrFastOut3 : List (BitVec 8) := sblob37
def skrFastInp4Raw : FastCliInputs := sInp14
def skrFastInp4 : ProcessInputs := skrFastInp4Raw.toProcessInputs
def skrFiles4 : List (String × List (BitVec 8)) := sPfx1 ++ [
    ("last-resort-kyber-pre-keys/1.base-keys", sblob26),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", sblob32),
    ("coins", sblob35)
  ]
def skrFastOut4 : List (BitVec 8) := sblob33
def skrFastInp5Raw : FastCliInputs := {
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := stdDirs
  files := sPfx1 ++ [
    ("last-resort-kyber-pre-keys/1.base-keys", sblob26),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", sblob32),
    ("coins", sblob73)
  ]
  stdin := sblob39
}
def skrFastInp5 : ProcessInputs := skrFastInp5Raw.toProcessInputs
def skrFiles5 : List (String × List (BitVec 8)) := sPfx1 ++ [
    ("last-resort-kyber-pre-keys/1.base-keys", sblob26),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", sblob32),
    ("coins", sblob73)
  ]
def skrFastOut5 : List (BitVec 8) := sblob33

end Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.FastInputs
