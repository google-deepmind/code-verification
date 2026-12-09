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

/-! Pre-elaborated WHNF `Inputs`, stdout, and exit files for `keygen`-bootstrapped `N39SignalMessageVersionLowNibbleMask` (`FastInputs`). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs
open scoped Symbolic.BugInjection.Disproofs.Impl.CkptMacro

def lblob0 : List (BitVec 8) := fast_hex_chunks [
  "02040a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f100118002210355a9936fcffb59d6e1d1205c70fa81c2a25010102010100c6ba080bbb7c7ddcbd6f1ebda308d7dfd35fc17cd9232b",
  "c2715b6dcef4c25ac42524bf6417f94a"
]
def lblob1 : List (BitVec 8) := fast_hex_chunks [
  "0ab7050804122105f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f621a21055af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c22205e9590021ee499ad8dad40d18f",
  "c249677828dc7ea38c4ced48356fdabb2f5ea832690a21052a06700acef3b864aeadbdeff8bcfa01d3003bec4a86abcfee1b6fdbcfb9f10d1220207e2a7f356d98732990e6c96848114813f782d86b9349fbf714af9e97857f5c",
  "1a2212207a945503945368ee0d194e280148045e1e8f456d476f13fe33e21c90da8854233a490a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f1a24080212201d80052398546cdd4d4473",
  "186542d0d62b98e345fce47f3e89d0b54ae6e254a450d70858ae116a2105abbb904f2c8f86f71332b8059313b1a1cbad7b332d85927b485e5b0e1049c34d7aeb02127208011a4a0a221220b78527c1180b9ca6ae75fcc4a4bb09",
  "9b2c4799e09e0b9b94b17d3379357fe10712240802122070cde5f31e85e12ffb23a56ce9182e32bb92efb7b452e683b0e9479b4e7b33382220f27226f044d167035527d62e2d5b9bcc8aea54fef7a9a7773673f4746db08b3c32",
  "001af40132f1010a48080112440a20ce261044f91f70242787edc740de8ce5c1ae5bdbb0525b177ed5a6616db7dba51220cdb14852e841dc65bc8e4ff79ad2c6102f9814a7b9233bfe3458ff052e15cb5e12a401083010101a08",
  "0000a518000100c61a080000128c0001ba081a080000bc6300010bbb1a080000e03800017c7d1a080000164b0001dcbd1a080000144400016f1e1a080000fc000001bda31a080000f020000108d71a08000030c10001dfd31a08",
  "0000ecf900015fc11a0800008b5200017cd91a08000080e70001232b1a0800004c170001c2711a08000097e900015b6d1a0800000fdd0001cef41a0800008c0b0001c25a"
]
def lblob2 : List (BitVec 8) := fast_hex_chunks ["6c6f772d6e6962626c652d7634"]

def n39FastKgInpARaw : FastCliInputs := sInp0
def n39FastKgInpA : ProcessInputs := n39FastKgInpARaw.toProcessInputs
def n39KgFilesA : List (String × List (BitVec 8)) := sFiles0
def n39FastKgInpBRaw : FastCliInputs := sInp1
def n39FastKgInpB : ProcessInputs := n39FastKgInpBRaw.toProcessInputs
def n39KgFilesB : List (String × List (BitVec 8)) := sFiles1
def n39FastInp0Raw : FastCliInputs := sInp2
def n39FastInp0 : ProcessInputs := n39FastInp0Raw.toProcessInputs
def n39Files0 : List (String × List (BitVec 8)) := sFiles2
def n39FastInp1Raw : FastCliInputs := sInp3
def n39FastInp1 : ProcessInputs := n39FastInp1Raw.toProcessInputs
def n39Files1 : List (String × List (BitVec 8)) := sFiles3
def n39FastOut1 : List (BitVec 8) := sblob25
def n39FastInp2Raw : FastCliInputs := sInp18
def n39FastInp2 : ProcessInputs := n39FastInp2Raw.toProcessInputs
def n39Files2 : List (String × List (BitVec 8)) := sFiles5
def n39FastOut2 : List (BitVec 8) := sblob21
def n39FastInp3Raw : FastCliInputs := {
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := stdDirs
  files := sPfx1 ++ [
    ("last-resort-kyber-pre-keys/1.base-keys", sblob24),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", sblob31),
    ("coins", sblob75)
  ]
  stdin := lblob0
}
def n39FastInp3 : ProcessInputs := n39FastInp3Raw.toProcessInputs
def n39Files3 : List (String × List (BitVec 8)) := sPfx1 ++ [
    ("last-resort-kyber-pre-keys/1.base-keys", sblob24),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", lblob1),
    ("coins", sblob75)
  ]
def n39FastOut3 : List (BitVec 8) := lblob2

end Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.FastInputs
