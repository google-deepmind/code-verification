/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Linux.State
public import X86.Trusted.ISA.State

/-!
# Linux x86-64 User-Space Machine State (`X86.Trusted.Linux.State`)

Specializes `X86.CpuState` to `AsmCore.LinuxOsState` and `AsmCore.LinuxVmMeta` (`X86.State`),
providing ergonomic field accessors and mutators matching the Linux process model.
-/

@[expose] public section

namespace X86

export AsmCore (
  LinuxVmMeta ResourceLimits LinuxOsState
)

namespace LinuxOsState
export AsmCore.LinuxOsState (
  setBrk setPhysMemAvail setVmAccounting clearStackRange remapStackRange
  rlimitAsExceeded rlimitDataExceeded checkBrkDataRlimit
  setFs getSigAction setSigAction setSigAltStack
  setSigMask setSigPending appendTrace stdoutBytes stderrBytes
)
end LinuxOsState

/-- Linux x86-64 user-space virtual memory (`AsmCore.Memory`). -/
abbrev Memory := AsmCore.Memory

/-- Complete Linux x86-64 user-space process state (`CpuState LinuxOsState LinuxVmMeta`). -/
abbrev State := CpuState AsmCore.LinuxOsState AsmCore.LinuxVmMeta

namespace CpuState

/-- Initial program break (`mm->start_brk`). -/
@[inline] def brkStart (s : State) : BitVec 64 := s.os.brkStart

/-- Current program break (`mm->brk`). -/
@[inline] def brk (s : State) : BitVec 64 := s.os.brk

/-- Working-directory file system and open file-descriptor table. -/
@[inline] def fs (s : State) : AsmCore.FsState := s.os.fs

/-- Observable byte-level execution trace. -/
@[inline] def trace (s : State) : List AsmCore.TraceEvent := s.os.trace

/-- Per-signal recorded kernel disposition table. -/
@[inline] def sigActions (s : State) : BitVec 32 → AsmCore.SigAction := s.os.sigActions

/-- Per-thread alternate signal stack configuration. -/
@[inline] def sigAltStack (s : State) : AsmCore.SigAltStack := s.os.sigAltStack

/-- Per-thread blocked signal mask. -/
@[inline] def sigMask (s : State) : BitVec 64 := s.os.sigMask

/-- Per-thread pending signal bitset. -/
@[inline] def sigPending (s : State) : BitVec 64 := s.os.sigPending

/-- Remaining dynamic physical `Perm.rw` byte budget. -/
@[inline] def physMemAvail (s : State) : Nat := s.os.physMemAvail

/-- Update the program break (`brk`). -/
def setBrk (s : State) (newBrk : BitVec 64) : State :=
  { s with os := { s.os with brk := newBrk } }

/-- Update the remaining dynamic physical `Perm.rw` byte budget (`physMemAvail`). -/
def setPhysMemAvail (s : State) (n : Nat) : State :=
  { s with os := { s.os with physMemAvail := n } }

/-- Update the file system and file-descriptor state (`fs`). -/
def setFs (s : State) (newFs : AsmCore.FsState) : State :=
  { s with os := { s.os with fs := newFs } }

/-- Read the recorded kernel signal disposition for signal `sig`. -/
def getSigAction (s : State) (sig : BitVec 32) : AsmCore.SigAction :=
  s.os.sigActions sig

/-- Update the recorded kernel signal disposition for signal `sig`. -/
def setSigAction (s : State) (sig : BitVec 32) (act : AsmCore.SigAction) : State :=
  { s with os := { s.os with sigActions := fun k => if k == sig then act else s.os.sigActions k } }

/-- Update the recorded alternate signal stack (`sigAltStack`). -/
def setSigAltStack (s : State) (sas : AsmCore.SigAltStack) : State :=
  { s with os := { s.os with sigAltStack := sas } }

/-- Update the blocked signal mask (`sigMask`). -/
def setSigMask (s : State) (mask : BitVec 64) : State :=
  { s with os := { s.os with sigMask := mask } }

/-- Update the pending signal bitset (`sigPending`). -/
def setSigPending (s : State) (pending : BitVec 64) : State :=
  { s with os := { s.os with sigPending := pending } }

/-- Append byte-level events to the observable execution trace. -/
def appendTrace (s : State) (evs : List AsmCore.TraceEvent) : State :=
  { s with os := { s.os with trace := s.os.trace ++ evs } }

/-- Extract all bytes written to `stdout` (`fd = 1`) from `s.trace`, in order. -/
def stdoutBytes (s : State) : List (BitVec 8) :=
  s.os.trace.filterMap fun
    | .writeByte .stdout b => some b
    | _ => none

/-- Extract all bytes written to `stderr` (`fd = 2`) from `s.trace`, in order. -/
def stderrBytes (s : State) : List (BitVec 8) :=
  s.os.trace.filterMap fun
    | .writeByte .stderr b => some b
    | _ => none

end CpuState

end X86
