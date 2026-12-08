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

/-! Pre-elaborated WHNF `Inputs`, stdout, and exit files for `keygen`-bootstrapped `N20SkippedMessageKeyFindWithoutRemove` (`FastInputs`). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs
open scoped Symbolic.BugInjection.Disproofs.Impl.CkptMacro

def lblob0 : List (BitVec 8) := fast_hex_chunks [
  "0adb050804122105f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f621a21055af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c2220b0a675dd6dafde09970f2e955c",
  "4b16b7a54d3680751aa0cd28cc24996a6e90c732690a210545687ff72448518d00d60910373f21ab4715b06eef7d988efe7c359ceb6e28721220b0f80405e30cfed204cfdd56f42792c6764f6f4861d9d4017bcc573e1f606462",
  "1a2212209dc1327437d475468b78d5843710125730a4e600b3ab6eba31e15a9346555b793a6d0a210527165deb729563ad8d9111749def188cef2c168ff56fbe8a4acd3e13f020e04a1a24080212203d0f21844c15d6f539f72d",
  "2cd1858ed38d5808a82a646f762d3f8a0b05bbfd1922222a2004cbfe3649d99fc19291fc939c355b4f11c6194e926e3ade585f32d73846661b50d70858ae116a21058f077b99cf18821ee2ae965c81e489c17be92f1ee6982468",
  "852daa25f2d076387aeb02127208011a4a0a2212206f583be3bb5ced751ac44a45e1d0b63a7156a9e08812527c64973a8a19d0c69b122408021220462cdee466be55f60b8d2a01fe0e0b35c6b892c66e5154ecb8900b2c84fd44",
  "b622201392ab06b598c5700a5fe3becfc5658595dbae70ec9f8e48ceadb659c97b57be32001af40132f1010a48080112440a208df9a6c612dbe14941bb0dd2016a938fce596241c7d603781e50ccc6665dcab41220fb3bb31127",
  "313a5f3b234b4ea127370d0c953439d747222fbcd878ccf93195da12a401083010101a08000071d6000186021a080000b8720001e5c41a08000073540001b4081a08000013d10001554b1a080000bcb9000107c71a080000aa63",
  "0001d3581a08000069380001fb0d1a080000b24b000106221a08000048120001578d1a080000a7e80001fb951a08000000620001d6af1a08000087260001c2a91a08000044bb0001df5a1a080000494a0001ac081a0800009146",
  "000137a51a08000038b00001dfc5"
]

def n20FastKgInpARaw : FastCliInputs := sInp0
def n20FastKgInpA : ProcessInputs := n20FastKgInpARaw.toProcessInputs
def n20KgFilesA : List (String × List (BitVec 8)) := sFiles0
def n20FastKgInpBRaw : FastCliInputs := sInp1
def n20FastKgInpB : ProcessInputs := n20FastKgInpBRaw.toProcessInputs
def n20KgFilesB : List (String × List (BitVec 8)) := sFiles1
def n20FastInp0Raw : FastCliInputs := sInp4
def n20FastInp0 : ProcessInputs := n20FastInp0Raw.toProcessInputs
def n20Files0 : List (String × List (BitVec 8)) := sFiles4
def n20FastInp1Raw : FastCliInputs := sInp5
def n20FastInp1 : ProcessInputs := n20FastInp1Raw.toProcessInputs
def n20Files1 : List (String × List (BitVec 8)) := sFiles6
def n20FastOut1 : List (BitVec 8) := sblob39
def n20FastInp2Raw : FastCliInputs := sInp6
def n20FastInp2 : ProcessInputs := n20FastInp2Raw.toProcessInputs
def n20Files2 : List (String × List (BitVec 8)) := sFiles8
def n20FastOut2 : List (BitVec 8) := sblob34
def n20FastInp3Raw : FastCliInputs := sInp7
def n20FastInp3 : ProcessInputs := n20FastInp3Raw.toProcessInputs
def n20Files3 : List (String × List (BitVec 8)) := sFiles7
def n20FastOut3 : List (BitVec 8) := sblob37
def n20FastInp4Raw : FastCliInputs := sInp14
def n20FastInp4 : ProcessInputs := n20FastInp4Raw.toProcessInputs
def n20Files4 : List (String × List (BitVec 8)) := sPfx1 ++ [
    ("last-resort-kyber-pre-keys/1.base-keys", sblob26),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", lblob0),
    ("coins", sblob35)
  ]
def n20FastOut4 : List (BitVec 8) := sblob33
def n20FastInp5Raw : FastCliInputs := {
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := stdDirs
  files := sPfx1 ++ [
    ("last-resort-kyber-pre-keys/1.base-keys", sblob26),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", lblob0),
    ("coins", sblob73)
  ]
  stdin := []
}
def n20FastInp5 : ProcessInputs := n20FastInp5Raw.toProcessInputs
def n20Files5 : List (String × List (BitVec 8)) := sPfx1 ++ [
    ("last-resort-kyber-pre-keys/1.base-keys", sblob26),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", lblob0),
    ("coins", sblob73)
  ]

end Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.FastInputs
