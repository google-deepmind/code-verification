/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Framework.DirectElfCompat
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSound
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import BugInjection.Proofs.Spec.CliExec.InitPlacedSound
public import BugInjection.Proofs.Spec.CliExec.ElfRunPlacedSound

/-!
# Direct-ELF Checkpoint-to-`cliRunElf` Soundness Bridges (`Program.pureMem`)

Delegates `cliRunElf_of_elfFinalChunk`, `cliRunElf_of_elfFinalChunk_exited`, and
`cliRunElf_of_elfFinalChunk_aborted` directly to `ElfRunPlacedSound` under hook-free
`Program.pureMem` execution.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.ElfRunDirectSound

open Arm64 (Memory State)
open Arm64.Process (ElfImage ProcessInputs)
open CryptoVerification.SignalSession (
  CliElfAddrs Inputs cliProcessInputs cliRunElf filesOf
)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (FastProgPlaced)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (initFastStateFromBasePlaced)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSound (FastProgSoundPlaced)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfCkptReachablePlaced ElfFullSpecPlaced MkCkpt
  checkElfFinalChunkPlacedAborted checkElfFinalChunkPlacedExited checkElfFinalChunkPlacedExited0
  prebuiltOfFullPlaced
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullValidElf)
open Symbolic.BugInjection.Proofs.CliExec.InitPlacedSound (initFastStateFromBasePlaced_sound_of_valid)
open Symbolic.BugInjection.Proofs.CliExec.ElfRunPlacedSound (
  cliRun_of_elfFinalChunk cliRun_of_elfFinalChunk_aborted cliRun_of_elfFinalChunk_exited
)

abbrev FastProgSoundElf (_addrs : CliElfAddrs) (fp : FastProgPlaced) (m0 : Memory) : Prop :=
  FastProgSoundPlaced fp m0

theorem initFastStateFromBaseElf_sound_of_valid
    {addrs : CliElfAddrs} {elf : ElfImage} {fs : ElfFullSpecPlaced}
    {inp : Inputs} {fs0 : FastState}
    (hv : ElfFullValidElf addrs elf fs)
    (hinit : initFastStateFromBasePlaced elf (prebuiltOfFullPlaced fs) inp = some fs0) :
    ∃ s0 : State,
      elf.loadState (cliProcessInputs inp) = .ok s0 ∧
      fs0.Agrees s0 ∧
      FastProgSoundElf addrs (prebuiltOfFullPlaced fs).prog s0.mem :=
  initFastStateFromBasePlaced_sound_of_valid hv hinit

theorem cliRunElf_of_elfFinalChunk_exited
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs} {k : Nat} {src : MkCkpt}
    {code : BitVec 64} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfCkptReachablePlaced fs fastInp src)
    (hok : checkElfFinalChunkPlacedExited fs fastInp k src code fastStdout outFiles = true) :
    cliRunElf elf addrs realInp =
      some (.exited (code.toNat % 256) realStdout (filesOf outFiles)) :=
  cliRun_of_elfFinalChunk_exited hv hinp hstd hreach hok

theorem cliRunElf_of_elfFinalChunk
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs} {k : Nat} {src : MkCkpt}
    {realStdout fastStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfCkptReachablePlaced fs fastInp src)
    (hok : checkElfFinalChunkPlacedExited0 fs fastInp k src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp =
      some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRun_of_elfFinalChunk hv hinp hstd hreach hok

theorem cliRunElf_of_elfFinalChunk_aborted
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs} {k : Nat} {src : MkCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfCkptReachablePlaced fs fastInp src)
    (hok : checkElfFinalChunkPlacedAborted fs fastInp k src = true) :
    cliRunElf elf addrs realInp = some .aborted :=
  cliRun_of_elfFinalChunk_aborted hv hinp hreach hok

end Symbolic.BugInjection.Proofs.CliExec.ElfRunDirectSound
