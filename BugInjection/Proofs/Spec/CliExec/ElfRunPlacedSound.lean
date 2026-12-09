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
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Spec.CliExec.PrebuildPlaced
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlaced
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSound
public import BugInjection.Proofs.Spec.CliExec.InitPlacedSound

/-!
# Hook-Free `Program.pureMem` ELF Checkpoint-to-`cliRun` Soundness Bridge (`ElfRunPlacedSound`)

Transfers an image-free `ElfCkptReachablePlaced` checkpoint chain and `ElfFullValidPlaced elf fs`
directly onto `CryptoVerification.SignalSession.cliRun elf`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.ElfRunPlacedSound

open Arm64 (Memory)
open Arm64.Process (ElfImage ProcessInputs)
open CryptoVerification.SignalSession (Inputs cliProcessInputs cliRun filesOf)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (FastReachablePlaced
  fastRunChunkCachedPlaced fastRunChunkCachedPlaced_eq initFastStateFromBasePlacedProcess)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (initFastStateFromBasePlaced)
open Symbolic.BugInjection.Proofs.CliExec.PrebuildPlaced (prebuildElfPlaced)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (ElfCkptReachablePlaced
  ElfFullSpecPlaced MkCkpt addrsOfFullPlaced checkElfFinalChunkPlacedAborted
  checkElfFinalChunkPlacedExited checkElfFinalChunkPlacedExited0 headerElfOfFullPlaced
  initFastStateFromBasePlacedProcess_congr prebuiltOfFullPlaced)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlaced (ElfFullValidPlaced)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSound (
  cliRun_of_fastReachablePlaced
  cliRun_of_fastReachablePlaced_aborted
  cliRun_of_fastReachablePlaced_exited
  keepsFrozen_refl)
open Symbolic.BugInjection.Proofs.CliExec.InitPlacedSound (
  initFastStateFromBasePlaced_sound_of_valid)

private theorem reach_of_elfFinalChunkPlaced_aux
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs}
    {k : Nat} {src : MkCkpt} {checkF : FastState → Bool}
    (hv : ElfFullValidPlaced elf fs)
    (hreach : ElfCkptReachablePlaced fs pinputs src)
    (hok : (let pb := prebuiltOfFullPlaced fs
            match initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs) pb pinputs with
            | none => false
            | some fs0 =>
              match fastRunChunkCachedPlaced pb.prog k (src pb fs0) with
              | none => false
              | some fsf => checkF fsf) = true) :
    ∃ (fs0 fsf : FastState),
      prebuildElfPlaced elf (addrsOfFullPlaced fs) fs.hooks = some (prebuiltOfFullPlaced fs) ∧
      initFastStateFromBasePlacedProcess elf (prebuiltOfFullPlaced fs) pinputs = some fs0 ∧
      FastReachablePlaced (prebuiltOfFullPlaced fs).prog fs0 fsf ∧
      checkF fsf = true := by
  dsimp only at hok
  cases hinit_h : initFastStateFromBasePlacedProcess (headerElfOfFullPlaced fs)
      (prebuiltOfFullPlaced fs) pinputs with
  | none => rw [hinit_h] at hok; nomatch hok
  | some fs0 =>
    rw [hinit_h] at hok
    dsimp only at hok
    have hinit_e :
        initFastStateFromBasePlacedProcess elf (prebuiltOfFullPlaced fs) pinputs = some fs0 := by
      rw [initFastStateFromBasePlacedProcess_congr (e1 := elf) (e2 := headerElfOfFullPlaced fs)
        (prebuiltOfFullPlaced fs) pinputs
        hv.entry_eq hv.phdrVaddr_eq hv.phent_eq hv.phnum_eq hv.brkStart_eq,
        hinit_h]
    cases hrun : fastRunChunkCachedPlaced (prebuiltOfFullPlaced fs).prog k
        (src (prebuiltOfFullPlaced fs) fs0) with
    | none => rw [hrun] at hok; nomatch hok
    | some fsf =>
      rw [hrun] at hok
      exact ⟨fs0, fsf, hv.prebuild_eq, hinit_e,
        .trans (hreach fs0 hinit_h) (.pow2 k (fastRunChunkCachedPlaced_eq hrun)), hok⟩

/-- Transfers an `ElfCkptReachablePlaced` chain and final `.exited 0` chunk check onto
`cliRun elf realInp` via `ElfFullValidPlaced elf fs`. -/
theorem cliRun_of_elfFinalChunk
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {k : Nat} {src : MkCkpt} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidPlaced elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfCkptReachablePlaced fs fastInp src)
    (hok : checkElfFinalChunkPlacedExited0 fs fastInp k src fastStdout outFiles = true) :
    cliRun elf realInp = some (.exited 0 realStdout (filesOf outFiles)) := by
  subst hinp hstd
  obtain ⟨fs0, fsf, _, hinit, htot, hchk⟩ := reach_of_elfFinalChunkPlaced_aux hv hreach hok
  obtain ⟨s0, hload, hag0, hfp⟩ := initFastStateFromBasePlaced_sound_of_valid hv hinit
  exact cliRun_of_fastReachablePlaced hload hfp hag0 (keepsFrozen_refl _) htot hchk

theorem cliRun_of_elfFinalChunk_exited
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {k : Nat} {src : MkCkpt} {code : BitVec 64}
    {realStdout fastStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidPlaced elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfCkptReachablePlaced fs fastInp src)
    (hok : checkElfFinalChunkPlacedExited fs fastInp k src code fastStdout outFiles = true) :
    cliRun elf realInp =
      some (.exited (code.toNat % 256) realStdout (filesOf outFiles)) := by
  subst hinp hstd
  obtain ⟨fs0, fsf, _, hinit, htot, hchk⟩ := reach_of_elfFinalChunkPlaced_aux hv hreach hok
  obtain ⟨s0, hload, hag0, hfp⟩ := initFastStateFromBasePlaced_sound_of_valid hv hinit
  exact cliRun_of_fastReachablePlaced_exited hload hfp hag0 (keepsFrozen_refl _) htot hchk

theorem cliRun_of_elfFinalChunk_aborted
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {k : Nat} {src : MkCkpt}
    (hv : ElfFullValidPlaced elf fs)
    (hinp : cliProcessInputs realInp = fastInp)
    (hreach : ElfCkptReachablePlaced fs fastInp src)
    (hok : checkElfFinalChunkPlacedAborted fs fastInp k src = true) :
    cliRun elf realInp = some .aborted := by
  subst hinp
  obtain ⟨fs0, fsf, _, hinit, htot, hchk⟩ := reach_of_elfFinalChunkPlaced_aux hv hreach hok
  obtain ⟨s0, hload, hag0, hfp⟩ := initFastStateFromBasePlaced_sound_of_valid hv hinit
  exact cliRun_of_fastReachablePlaced_aborted hload hfp hag0 (keepsFrozen_refl _) htot hchk

end Symbolic.BugInjection.Proofs.CliExec.ElfRunPlacedSound
