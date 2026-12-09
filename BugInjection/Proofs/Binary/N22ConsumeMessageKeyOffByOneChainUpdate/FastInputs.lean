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

/-! Pre-elaborated WHNF `Inputs`, stdout, and exit files for `keygen`-bootstrapped `N22ConsumeMessageKeyOffByOneChainUpdate` (`FastInputs`). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs
open scoped Symbolic.BugInjection.Disproofs.Impl.CkptMacro

def lblob0 : List (BitVec 8) := fast_hex_chunks [
  "0af4040804122105f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f621a21055af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c22205e9590021ee499ad8dad40d18f",
  "c249677828dc7ea38c4ced48356fdabb2f5ea832690a21052a06700acef3b864aeadbdeff8bcfa01d3003bec4a86abcfee1b6fdbcfb9f10d1220207e2a7f356d98732990e6c96848114813f782d86b9349fbf714af9e97857f5c",
  "1a2212207a945503945368ee0d194e280148045e1e8f456d476f13fe33e21c90da8854233a470a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f1a2212209520ca1ed0f4bb300d42c4c4a0",
  "bf81322191cb060985aa1e598d52a73b06b7dc50d70858ae116a2105abbb904f2c8f86f71332b8059313b1a1cbad7b332d85927b485e5b0e1049c34d7aaa02127208011a4a0a221220b78527c1180b9ca6ae75fcc4a4bb099b2c",
  "4799e09e0b9b94b17d3379357fe107122408011220e3db7307d29cadf1c517254c3d9cb129472f10dcff243349ee2a1f8b37dee3812220f27226f044d167035527d62e2d5b9bcc8aea54fef7a9a7773673f4746db08b3c32001a",
  "b30132b0010a48080112440a20ce261044f91f70242787edc740de8ce5c1ae5bdbb0525b177ed5a6616db7dba51220cdb14852e841dc65bc8e4ff79ad2c6102f9814a7b9233bfe3458ff052e15cb5e1264083010101a040000a5",
  "181a040000128c1a040000bc631a040000e0381a040000164b1a04000014441a040000fc001a040000f0201a04000030c11a040000ecf91a0400008b521a04000080e71a0400004c171a04000097e91a0400000fdd1a0400008c",
  "0b"
]

def n22FastKgInpARaw : FastCliInputs := sInp0
def n22FastKgInpA : ProcessInputs := n22FastKgInpARaw.toProcessInputs
def n22KgFilesA : List (String × List (BitVec 8)) := sFiles0
def n22FastKgInpBRaw : FastCliInputs := sInp1
def n22FastKgInpB : ProcessInputs := n22FastKgInpBRaw.toProcessInputs
def n22KgFilesB : List (String × List (BitVec 8)) := sFiles1
def n22FastInp0Raw : FastCliInputs := sInp2
def n22FastInp0 : ProcessInputs := n22FastInp0Raw.toProcessInputs
def n22Files0 : List (String × List (BitVec 8)) := sFiles2
def n22FastInp1Raw : FastCliInputs := sInp3
def n22FastInp1 : ProcessInputs := n22FastInp1Raw.toProcessInputs
def n22Files1 : List (String × List (BitVec 8)) := sFiles3
def n22FastOut1 : List (BitVec 8) := sblob25
def n22FastInp2Raw : FastCliInputs := sInp18
def n22FastInp2 : ProcessInputs := n22FastInp2Raw.toProcessInputs
def n22Files2 : List (String × List (BitVec 8)) := sPfx1 ++ [
    ("coins", sblob23),
    ("last-resort-kyber-pre-keys/1.base-keys", sblob24),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", lblob0)
  ]
def n22FastOut2 : List (BitVec 8) := sblob21
def n22FastInp3Raw : FastCliInputs := {
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := stdDirs
  files := sPfx1 ++ [
    ("last-resort-kyber-pre-keys/1.base-keys", sblob24),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", lblob0),
    ("coins", sblob75)
  ]
  stdin := []
}
def n22FastInp3 : ProcessInputs := n22FastInp3Raw.toProcessInputs
def n22Files3 : List (String × List (BitVec 8)) := sPfx1 ++ [
    ("last-resort-kyber-pre-keys/1.base-keys", sblob24),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", lblob0),
    ("coins", sblob75)
  ]

end Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.FastInputs
