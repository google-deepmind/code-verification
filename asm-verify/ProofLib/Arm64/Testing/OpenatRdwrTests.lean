/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.Logic.SyscallsFs

/-!
# `SYS_openat` `O_RDWR | O_CREAT | O_TRUNC` Regression Tests (`ProofLib.Testing.OpenatRdwrTests`)

- **Layer / Role**: Regression test suite (`ProofLib:Testing`).
- **Purpose**: Exercises `Reaches.step_sys_openat_rdwr_creat_trunc_in_ctx` for `O_RDWR | O_CREAT |
  O_TRUNC` (`0x242`) on both:
  1. Creating a brand-new regular file in the root directory (with `O_CLOEXEC` auxiliary flag),
     obtaining a readable-and-writable `.rdwr` descriptor.
  2. Truncating an existing regular file with `0o644` owner permissions to `[]` and obtaining a
     `.rdwr` descriptor on the existing inode.
-/

set_option autoImplicit false

namespace ProofLib.Testing.OpenatRdwrTests

open Arm64 Arm64.Process AtomSep

private def samplePathBytes : List (BitVec 8) :=
  [0x6f#8, 0x75#8, 0x74#8, 0x2e#8, 0x6f#8] -- "out.o"

private def sampleFlags : BitVec 32 :=
  OPEN_RDWR_CREAT_TRUNC_BASE ||| O_CLOEXEC_W32

private theorem open_rdwr_creat_trunc_new_file
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {rem outBs errBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 = sampleFlags)
    (hmode : rb.x3.truncate 16 = 0o666#16)
    (hcont : ∀ fd : Nat, 3 ≤ fd → fd < FsState.maxOpenFds →
      let tree0 : FsTree := {}
      let tree' := (tree0.allocInode { mode := 0o644#16, content := .file [] }).1.setName
        ["out.o"] (some tree0.nextIno)
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
         fdOwn (BitVec.ofNat 64 fd) .full
           { ino := tree0.nextIno, accMode := .rdwr, append := false,
             cloexec := true, nonblock := false, offset := 0 } ∗
         fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
         fsTreeOwn .full tree' ∗
         ptsTo rb.x1 .full (samplePathBytes ++ [0#8]) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ stdinStream rem ∗ fdCredit (FsState.maxOpenFds - 3) ∗
       stdoutStream outBs ∗ stderrStream errBs ∗ fsTreeOwn .full ({} : FsTree) ∗
       ptsTo rb.x1 .full (samplePathBytes ++ [0#8]) ∗ R) post := by
  have hflagsBase : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = OPEN_RDWR_CREAT_TRUNC_BASE := by
    rw [hflags]; decide
  have hres : fsResolveParentTarget? (resolveAtPath (({} : FsState).setTree ({} : FsTree)) AT_FDCWD_W32
      (cStringOfBytes samplePathBytes)
      (followLast := !((rb.x2.truncate 32 &&& Arm64.arm64Abi.oNofollow.truncate 32) != 0#32))) =
      some (some (parentDir (normalizePath (cStringOfBytes samplePathBytes))),
            some (normalizePath (cStringOfBytes samplePathBytes)),
            ({} : FsTree).lookupName (normalizePath (cStringOfBytes samplePathBytes))) := by
    rw [hflags]; rfl
  refine Reaches.step_sys_openat_rdwr_creat_trunc_in_ctx
    hcode halign hnr hdfd hflagsBase
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
    (by intro e he; cases he)
    hres (by decide) ?_
  intro fd h3 hlt
  have hclo : ((rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32) = true := by rw [hflags]; decide
  have hnb : ((rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32) = false := by rw [hflags]; decide
  have hnewMode : (rb.x3.truncate 16 &&& S_IALLUGO) &&& ~~~0o022#16 = 0o644#16 := by
    rw [hmode]; decide
  have hnorm : normalizePath (cStringOfBytes samplePathBytes) = ["out.o"] := rfl
  have hlu : ({} : FsTree).lookupName ["out.o"] = none := rfl
  simpa only [hnorm, hlu, hclo, hnb, hnewMode] using hcont fd h3 hlt

private def existingTree : FsTree :=
  let t0 : FsTree := {}
  (t0.allocInode { mode := 0o644#16, content := .file [0x7f#8, 0x45#8, 0x4c#8, 0x46#8] }).1.setName
    ["out.o"] (some t0.nextIno)

private theorem open_rdwr_creat_trunc_existing_file
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {rem outBs errBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 = OPEN_RDWR_CREAT_TRUNC_BASE)
    (hcont : ∀ fd : Nat, 3 ≤ fd → fd < FsState.maxOpenFds →
      let tree' := existingTree.updateInode 2 (fun inode => { inode with content := .file [] })
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗ stdinStream rem ∗
         fdOwn (BitVec.ofNat 64 fd) .full
           { ino := 2, accMode := .rdwr, append := false,
             cloexec := false, nonblock := false, offset := 0 } ∗
         fdCredit (FsState.maxOpenFds - 4) ∗ stdoutStream outBs ∗ stderrStream errBs ∗
         fsTreeOwn .full tree' ∗
         ptsTo rb.x1 .full (samplePathBytes ++ [0#8]) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ stdinStream rem ∗ fdCredit (FsState.maxOpenFds - 3) ∗
       stdoutStream outBs ∗ stderrStream errBs ∗ fsTreeOwn .full existingTree ∗
       ptsTo rb.x1 .full (samplePathBytes ++ [0#8]) ∗ R) post := by
  have hflagsBase : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = OPEN_RDWR_CREAT_TRUNC_BASE := by
    rw [hflags]; decide
  have hres : fsResolveParentTarget? (resolveAtPath (({} : FsState).setTree existingTree) AT_FDCWD_W32
      (cStringOfBytes samplePathBytes)
      (followLast := !((rb.x2.truncate 32 &&& Arm64.arm64Abi.oNofollow.truncate 32) != 0#32))) =
      some (some (parentDir (normalizePath (cStringOfBytes samplePathBytes))),
            some (normalizePath (cStringOfBytes samplePathBytes)),
            existingTree.lookupName (normalizePath (cStringOfBytes samplePathBytes))) := by
    rw [hflags]; rfl
  refine Reaches.step_sys_openat_rdwr_creat_trunc_in_ctx
    hcode halign hnr hdfd hflagsBase
    (by decide) (by decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
    (by
      intro e he
      have he' : existingTree.entries ["out.o"] = some e := he
      simp [existingTree, FsTree.entries, FsTree.lookupName, FsTree.setName,
        FsTree.allocInode] at he'
      subst he'; rfl)
    hres (by decide) ?_
  intro fd h3 hlt
  have hclo : ((rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32) = false := by rw [hflags]; decide
  have hnb : ((rb.x2.truncate 32 &&& O_NONBLOCK_W32) != 0#32) = false := by rw [hflags]; decide
  have hnorm : normalizePath (cStringOfBytes samplePathBytes) = ["out.o"] := rfl
  have hlu : existingTree.lookupName ["out.o"] = some 2 := rfl
  simpa only [hnorm, hlu, hclo, hnb] using hcont fd h3 hlt

end ProofLib.Testing.OpenatRdwrTests
