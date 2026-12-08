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

/-! Pre-elaborated WHNF `Inputs`, stdout, and exit files for `keygen`-bootstrapped `Exit1EagerSessionCommit` (`FastInputs`). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs
open scoped Symbolic.BugInjection.Disproofs.Impl.CkptMacro

def lblob0 : List (BitVec 8) := fast_hex_chunks [
  "0a95040804122105f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f621a21055af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c2220c9867e503508b4317faa250aa3",
  "7c459e313e499c98c85d1d2318627c4c11ee61326b0a2105b6b88896bce6c272053abf1c7717aca151d472728303ff4cea12496c9fe3141812208020d54b6ba0f02f93c53291f9f42a7a4fd35d9cd1fc39901d09df7925628563",
  "1a2408011220098f6bf7172fbf9a829cfa141cf4c6028585bac2dc55d114ef753c5fafddbb7250d70858ae116a2105abbb904f2c8f86f71332b8059313b1a1cbad7b332d85927b485e5b0e1049c34d7a92020a280a2011fbe377",
  "121d346ca0aa42921730668ad439dab3714f4cddf20e3fcbd7c7b14d100118012200127208011a4a0a2408011220886a57b41185c39e9f04f6bb1be87ec720f4fc2513893a0e6362b96537b6b96c1222122007a98ee290b35573",
  "af56b3f249fc410b7df232b299e05d4719204ca98de967f32220f27226f044d167035527d62e2d5b9bcc8aea54fef7a9a7773673f4746db08b3c32001a7232700a48080112440a20ce261044f91f70242787edc740de8ce5c1ae",
  "5bdbb0525b177ed5a6616db7dba51220cdb14852e841dc65bc8e4ff79ad2c6102f9814a7b9233bfe3458ff052e15cb5e1224083010101a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a00"
]
def lblob1 : List (BitVec 8) := fast_hex_chunks ["02440a2105b6b88896bce6c272053abf1c7717aca151d472728303ff4cea12496c9fe314181000180022105484ba99e4013f041235abff40ff700b2a0401010100bad10bfb8032d13b"]

def eescFastKgInpARaw : FastCliInputs := sInp0
def eescFastKgInpA : ProcessInputs := eescFastKgInpARaw.toProcessInputs
def eescKgFilesA : List (String × List (BitVec 8)) := [
    ("coins", sblob16),
    ("address", sblob2),
    ("identity-key-pair", sblob10),
    ("registration-id", sblob0),
    ("public/identity-key", sblob5),
    ("public/registration-id", sblob0),
    ("signed-pre-keys/1", sblob8),
    ("public/signed-pre-keys/1", sblob6),
    ("last-resort-kyber-pre-keys/1", sblob9),
    ("public/last-resort-kyber-pre-keys/1", sblob7)
  ]
def eescFastKgInpBRaw : FastCliInputs := sInp1
def eescFastKgInpB : ProcessInputs := eescFastKgInpBRaw.toProcessInputs
def eescKgFilesB : List (String × List (BitVec 8)) := [
    ("coins", sblob17),
    ("address", sblob3),
    ("identity-key-pair", sblob15),
    ("registration-id", sblob1),
    ("public/identity-key", sblob4),
    ("public/registration-id", sblob1),
    ("signed-pre-keys/1", sblob13),
    ("public/signed-pre-keys/1", sblob11),
    ("last-resort-kyber-pre-keys/1", sblob14),
    ("public/last-resort-kyber-pre-keys/1", sblob12)
  ]
def eescFastInp0Raw : FastCliInputs := {
  argv := ["init", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", "bundle"]
  dirs := bundleDirs
  files := sPfx6 ++ [
    ("bundle/identity-key", sblob4),
    ("bundle/registration-id", sblob1),
    ("bundle/signed-pre-key", sblob11),
    ("bundle/kyber-pre-key", sblob12),
    ("coins", sblob19)
  ]
  stdin := []
}
def eescFastInp0 : ProcessInputs := eescFastInp0Raw.toProcessInputs
def eescFiles0 : List (String × List (BitVec 8)) := sPfx6 ++ [
    ("bundle/identity-key", sblob4),
    ("bundle/registration-id", sblob1),
    ("bundle/signed-pre-key", sblob11),
    ("bundle/kyber-pre-key", sblob12),
    ("coins", sblob19),
    ("sessions/5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", sblob20)
  ]
def eescFastInp1Raw : FastCliInputs := mkStdInp ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] (sPfx6 ++ [("sessions/5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", sblob20), ("coins", sblob18)]) sblob21
def eescFastInp1 : ProcessInputs := eescFastInp1Raw.toProcessInputs
def eescFiles1 : List (String × List (BitVec 8)) := sPfx6 ++ [("sessions/5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", sblob22), ("coins", sblob18)]
def eescFastOut1 : List (BitVec 8) := sblob25
def eescFastInp2Raw : FastCliInputs := mkStdInp ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] (sPfx7 ++ [("coins", sblob23)]) sblob83
def eescFastInp2 : ProcessInputs := eescFastInp2Raw.toProcessInputs
def eescFiles2 : List (String × List (BitVec 8)) := sPfx7 ++ [("coins", sblob23), ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", sblob78)]
def eescFastInp3Raw : FastCliInputs := mkStdInp ["send", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] (sPfx7 ++ [("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", sblob78), ("coins", sblob76)]) sblob21
def eescFastInp3 : ProcessInputs := eescFastInp3Raw.toProcessInputs
def eescFiles3 : List (String × List (BitVec 8)) := sPfx7 ++ [("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", lblob0), ("coins", sblob76)]
def eescFastOut3 : List (BitVec 8) := lblob1

end Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.FastInputs
