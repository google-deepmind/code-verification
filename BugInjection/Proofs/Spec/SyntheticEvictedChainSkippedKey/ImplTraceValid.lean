/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.EvChainUnreach -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuardCore -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace -- proof-setup: allow-public-import

/-!
# Decidable Post-Call File Snapshot Checks for `EvictedChainSkippedKeyCli`

Defines `ValidSameFiles`, `ValidSixChainFiles`, and the per-call snapshot validators
`ValidCall0Files..ValidCall21Files` and `ValidCall23Files`. Calls 0..20 check extensional agreement
against the checkpointed honest `RealGuardCore` snapshots (`evAlice1..11Files`, `evBob1..10Files`).
Calls 21 (Alice) and 23 (Bob) check that the mutant session record retains 6 receiver chains
(`sessionRecvChainCount rec_ = some 6`), discharging Calls 22 and 24 vacuously via `EvChainUnreach`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceValid

open Arm64 (normalizePath)
open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace (
  sameCliEval scrubList
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvChainUnreach (
  aliceSessPath bobSessPath sessionRecvChainCount
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuardCore (
  evAlice1Files evAlice2Files evAlice3Files evAlice4Files evAlice5Files evAlice6Files
  evAlice7Files evAlice8Files evAlice9Files evAlice10Files evAlice11Files
  evBob1Files evBob2Files evBob3Files evBob4Files evBob5Files evBob6Files
  evBob7Files evBob8Files evBob9Files evBob10Files
)
open Symbolic.Proofs.Tests.Refinement.Cli (CliFilePath cliEvalAt)

public section
set_option autoImplicit false

/-- Generic validator for honest post-call snapshots (`Calls 0..20`): valid CLI file paths,
bounded after scrubbing, non-empty session record at `sessPath`, and extensional agreement with
`refFiles`. -/
@[expose] def ValidSameFiles (sessPath : String) (refFiles files : List (String × HwBytes)) :
    Bool :=
  files.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  ((match cliEvalAt (normalizePath sessPath) none (scrubList files) with
    | some rec_ => !rec_.isEmpty
    | none => false) &&
   sameCliEval (scrubList files) refFiles)

/-- Generic validator for mutant 6-chain post-call snapshots (`Call 21` on Alice and `Call 23` on
Bob): valid paths, bounded after scrubbing, non-empty session record at `sessPath` shorter than
`2^64`, and `sessionRecvChainCount rec_ = some 6`. -/
@[expose] def ValidSixChainFiles (sessPath : String) (files : List (String × HwBytes)) : Bool :=
  files.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  (match cliEvalAt (normalizePath sessPath) none (scrubList files) with
   | some rec_ =>
     !rec_.isEmpty && decide (rec_.length < 2 ^ 64) &&
     (sessionRecvChainCount rec_ == some 6)
   | none => false)

@[expose] def ValidCall0Files (files0 : List (String × HwBytes)) : Bool :=
  ValidSameFiles aliceSessPath evAlice1Files files0

@[expose] def ValidCall1Files (files1 : List (String × HwBytes)) : Bool :=
  ValidSameFiles aliceSessPath evAlice2Files files1

@[expose] def ValidCall2Files (files2 : List (String × HwBytes)) : Bool :=
  ValidSameFiles aliceSessPath evAlice3Files files2

@[expose] def ValidCall3Files (files3 : List (String × HwBytes)) : Bool :=
  ValidSameFiles bobSessPath evBob1Files files3

@[expose] def ValidCall4Files (files4 : List (String × HwBytes)) : Bool :=
  ValidSameFiles bobSessPath evBob2Files files4

@[expose] def ValidCall5Files (files5 : List (String × HwBytes)) : Bool :=
  ValidSameFiles aliceSessPath evAlice4Files files5

@[expose] def ValidCall6Files (files6 : List (String × HwBytes)) : Bool :=
  ValidSameFiles aliceSessPath evAlice5Files files6

@[expose] def ValidCall7Files (files7 : List (String × HwBytes)) : Bool :=
  ValidSameFiles bobSessPath evBob3Files files7

@[expose] def ValidCall8Files (files8 : List (String × HwBytes)) : Bool :=
  ValidSameFiles bobSessPath evBob4Files files8

@[expose] def ValidCall9Files (files9 : List (String × HwBytes)) : Bool :=
  ValidSameFiles aliceSessPath evAlice6Files files9

@[expose] def ValidCall10Files (files10 : List (String × HwBytes)) : Bool :=
  ValidSameFiles aliceSessPath evAlice7Files files10

@[expose] def ValidCall11Files (files11 : List (String × HwBytes)) : Bool :=
  ValidSameFiles bobSessPath evBob5Files files11

@[expose] def ValidCall12Files (files12 : List (String × HwBytes)) : Bool :=
  ValidSameFiles bobSessPath evBob6Files files12

@[expose] def ValidCall13Files (files13 : List (String × HwBytes)) : Bool :=
  ValidSameFiles aliceSessPath evAlice8Files files13

@[expose] def ValidCall14Files (files14 : List (String × HwBytes)) : Bool :=
  ValidSameFiles aliceSessPath evAlice9Files files14

@[expose] def ValidCall15Files (files15 : List (String × HwBytes)) : Bool :=
  ValidSameFiles bobSessPath evBob7Files files15

@[expose] def ValidCall16Files (files16 : List (String × HwBytes)) : Bool :=
  ValidSameFiles bobSessPath evBob8Files files16

@[expose] def ValidCall17Files (files17 : List (String × HwBytes)) : Bool :=
  ValidSameFiles aliceSessPath evAlice10Files files17

@[expose] def ValidCall18Files (files18 : List (String × HwBytes)) : Bool :=
  ValidSameFiles aliceSessPath evAlice11Files files18

@[expose] def ValidCall19Files (files19 : List (String × HwBytes)) : Bool :=
  ValidSameFiles bobSessPath evBob9Files files19

@[expose] def ValidCall20Files (files20 : List (String × HwBytes)) : Bool :=
  ValidSameFiles bobSessPath evBob10Files files20

/-- Call 21 (`alice recv "b4"`): mutant retains 6 receiver chains; discharges Call 22 vacuously. -/
@[expose] def ValidCall21Files (files21 : List (String × HwBytes)) : Bool :=
  ValidSixChainFiles aliceSessPath files21

/-- Call 23 (`bob recv "a5"`): mutant retains 6 receiver chains; discharges Call 24 vacuously. -/
@[expose] def ValidCall23Files (files23 : List (String × HwBytes)) : Bool :=
  ValidSixChainFiles bobSessPath files23

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceValid
