/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
import LibsignalBinary.Proofs.Cli.ParseConcat2

/-!
# `libsignal-cli` `main` `ValidCliArgv` & Shared Parse Cost Helpers (`Cli.MainExecParse7`)

Defines `ValidCliArgv` (`init`/`send`/`recv`), pair-list cardinality lemmas, `cliAddressAllocLen_le`,
`optAlloc{Phys,Slots}Cost_le_io_step`, and `split_frame_parse` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse7

open Arm64 ProofLib
open Arm64.Process (bytesOfString)
open AtomSep (ptsToUninit)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse serviceIdParse)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress parseDeviceIdBytes CliCallVal
)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS
  mallocPhysCost_le_io_step mallocSlotsCost_le_io_step
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.MainExecDefs (cliAddressAllocLen)

/-- Well-shaped `init`, `send`, or `recv` CLI argument list (`args = inputs.argv.tail`). -/
inductive ValidCliArgv where
  | init (addrStr bundleStr : String)
  | send (addrStr : String)
  | recv (addrStr : String)

@[expose] def ValidCliArgv.rawArgs : ValidCliArgv → List String
  | .init a b => ["init", a, b]
  | .send a => ["send", a]
  | .recv a => ["recv", a]

@[expose] def ValidCliArgv.addrStr : ValidCliArgv → String
  | .init a _ => a
  | .send a => a
  | .recv a => a

@[expose] def ValidCliArgv.addrBytes (v : ValidCliArgv) : List (BitVec 8) :=
  bytesOfString v.addrStr

@[expose] def ValidCliArgv.toCallVal (v : ValidCliArgv)
    (peerName : List (BitVec 8)) (peerDev : BitVec 8) : CliCallVal :=
  match v with
  | .init _ b => .init peerName peerDev (bytesOfString b)
  | .send _ => .send peerName peerDev
  | .recv _ => .recv peerName peerDev

theorem pairs_eq_of_len2 {α : Type} {l : List α} (h : l.length = 2) :
    ∃ x0 x1, l = [x0, x1] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp_all

theorem pairs_eq_of_len3 {α : Type} {l : List α} (h : l.length = 3) :
    ∃ x0 x1 x2, l = [x0, x1, x2] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp_all

theorem cliAddressAllocLen_le (bs : List (BitVec 8)) :
    cliAddressAllocLen bs ≤ bs.length := by
  dsimp only [cliAddressAllocLen, parseCliAddress]
  rcases VerifiedLibraries.RustStd.Pure.findLastByte bs 0x2e#8 with _ | idx <;> dsimp only
  · exact Nat.zero_le _
  · rcases serviceIdParse uuidTryParse (bs.take idx) with _ | _ <;> dsimp only
    · exact Nat.zero_le _
    · rcases parseDeviceIdBytes (bs.drop (idx + 1)) with _ | _ <;> dsimp only
      · exact Nat.zero_le _
      · simp only [List.length_take]; omega

theorem optAllocPhysCost_le_io_step {req : Nat} (h : req ≤ FILE_CAP) :
    optAllocPhysCost req ≤ IO_STEP_PHYS := by
  by_cases h0 : req = 0
  · simp [optAllocPhysCost, h0]
  · simp [optAllocPhysCost, h0, mallocPhysCost_le_io_step h]

theorem optAllocSlotsCost_le_io_step (req : Nat) :
    optAllocSlotsCost req ≤ IO_STEP_SLOTS := by
  by_cases h0 : req = 0
  · simp [optAllocSlotsCost, h0]
  · simp [optAllocSlotsCost, h0, mallocSlotsCost_le_io_step]

theorem split_frame_parse (spF : BitVec 64) :
    ptsToUninit spF 1152 =
      (ptsToUninit spF 64 ∗
        ptsToUninit (spF + 0x40#64) 16 ∗
        ptsToUninit (spF + 0x50#64) 8 ∗
        ptsToUninit (spF + 0x58#64) 8 ∗
        ptsToUninit (spF + 0x60#64) 344 ∗
        ptsToUninit (spF + 0x1b8#64) 32 ∗
        ptsToUninit (spF + 0x1d8#64) 680) := by
  have u1 := AtomSep.ptsToUninit_add (addr := spF) (m := 64) (n := 1088) (by decide)
  have u2 := AtomSep.ptsToUninit_add (addr := spF + 0x40#64) (m := 16) (n := 1072) (by decide)
  have u3 := AtomSep.ptsToUninit_add (addr := spF + 0x50#64) (m := 8) (n := 1064) (by decide)
  have u4 := AtomSep.ptsToUninit_add (addr := spF + 0x58#64) (m := 8) (n := 1056) (by decide)
  have u5 := AtomSep.ptsToUninit_add (addr := spF + 0x60#64) (m := 344) (n := 712) (by decide)
  have u6 := AtomSep.ptsToUninit_add (addr := spF + 0x1b8#64) (m := 32) (n := 680) (by decide)
  have a2 : (spF + 0x40#64) + BitVec.ofNat 64 16 = spF + 0x50#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : (spF + 0x50#64) + BitVec.ofNat 64 8 = spF + 0x58#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : (spF + 0x58#64) + BitVec.ofNat 64 8 = spF + 0x60#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : (spF + 0x60#64) + BitVec.ofNat 64 344 = spF + 0x1b8#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : (spF + 0x1b8#64) + BitVec.ofNat 64 32 = spF + 0x1d8#64 := by rw [BitVec.add_assoc]; rfl
  rw [u1, show spF + BitVec.ofNat 64 64 = spF + 0x40#64 from rfl,
      u2, a2, u3, a3, u4, a4, u5, a5, u6, a6]

end LibsignalBinary.Proofs.Cli.MainExecParse7
