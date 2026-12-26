/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.TrustedClosure
public import Arm64.Trusted.Process
import ProofLib.Arm64.Testing.TrustedClosure.Fixtures

/-!
# Regression Tests for `ProofLib.TrustedClosure`

Verifies:
1. Clean `Program.stdioCli`, `Program.fileIo`, `Syscall.net`, and `Program.pureMem` theorems pass
   `#trusted_closure_module!`, `#trusted_closure_modules!`, and `#trusted_closure_modules_batch!`
   with zero non-alloc leaks.
2. `Arm64.Trusted.Syscalls.{FileIo,Net}` pass `#trusted_closure_module!` without reaching
   `Arm64.Trusted.Syscalls.Alloc`, and `stdioCli` / `fileIo` do not reach `Net` or `Alloc`.
3. `#trusted_closure_module! ProofLib.Testing.TrustedClosure.Fixtures` fails closed when a
   declaration combines a non-allocator bundle (`Program.stdioCli`) with `Arm64.Trusted.Syscalls.Alloc`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.TrustedClosure.Tests

/-- Clean theorem using `Program.stdioCli` without touching allocator or net syscalls. -/
theorem cleanStdioCliSvc : Arm64.Program.stdioCli.svc = Arm64.Syscall.stdioCli :=
  rfl

/-- Clean theorem using `Program.fileIo` without touching allocator or net syscalls. -/
theorem cleanFileIoSvc : Arm64.Program.fileIo.svc = Arm64.Syscall.fileIo :=
  rfl

/-- Clean theorem using `Syscall.net` without touching allocator syscalls. -/
theorem cleanNetSvc : Arm64.Syscall.net = Arm64.Syscall.dispatch Arm64.Syscall.netTable :=
  rfl

/-- Clean whole-process theorem using `Program.pureMem` (`Syscall.standard`). -/
theorem cleanPureMemSvc : Arm64.Program.pureMem.svc = Arm64.Syscall.standard :=
  rfl

/--
info: trusted-closure: 4 declaration(s) across 1 module(s) verified (66 `Arm64.Trusted.*` module(s) reached; zero non-alloc leaks).
-/
#guard_msgs in
#trusted_closure_module! ProofLib.Arm64.Testing.TrustedClosure
#guard_msgs (drop info) in
#trusted_closure_modules! ProofLib.Arm64.Testing.TrustedClosure
#guard_msgs (drop info) in
#trusted_closure_modules_batch! ProofLib.Arm64.Testing.TrustedClosure

-- Verify individual non-allocator syscall family modules do not reach `Alloc`.
#guard_msgs (drop info) in
#trusted_closure_module! Arm64.Trusted.Syscalls.FileIo
#guard_msgs (drop info) in
#trusted_closure_module! Arm64.Trusted.Syscalls.Net

-- Verify `stdioCli` and `fileIo` closures never reach `Net` or `Alloc` syscall modules.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let privateEnv := env.setExporting false
  let forbiddenPrefixes : Array Name := #[
    `Arm64.Trusted.Syscalls.Net,
    `AsmCore.Syscalls.Net,
    `Arm64.Trusted.Syscalls.Alloc,
    `Arm64.Trusted.Syscalls.Mm,
    `AsmCore.Syscalls.Mm
  ]
  let isForbidden (m : Name) : Bool :=
    forbiddenPrefixes.any fun p => m == p || p.isPrefixOf m
  let checkRoot (root : Name) : CommandElabM Unit := do
    if (privateEnv.find? root).isNone then
      throwError "trusted-closure: expected constant `{root}` not found in environment"
    let mut visited : Std.HashSet Name := {}
    let mut worklist : Array Name := #[root]
    let mut leaks : Array (Name × Name) := #[]
    while !worklist.isEmpty do
      let c := worklist.back!
      worklist := worklist.pop
      if visited.contains c then continue
      visited := visited.insert c
      let modName := ProofLib.TrustedClosure.declModuleName env c
      if isForbidden modName then
        leaks := leaks.push (c, modName)
      if let some ci := privateEnv.find? c then
        if !ci.isUnsafe then
          let pushDeps (deps : Array Name) (wl : Array Name) : Array Name :=
            deps.foldl (init := wl) fun acc d => if visited.contains d then acc else acc.push d
          match ci with
          | .axiomInfo v  => worklist := pushDeps v.type.getUsedConstants worklist
          | .thmInfo v    => worklist := pushDeps v.type.getUsedConstants worklist
          | .defnInfo v   =>
              worklist := pushDeps v.type.getUsedConstants worklist
              worklist := pushDeps v.value.getUsedConstants worklist
          | .opaqueInfo v =>
              worklist := pushDeps v.type.getUsedConstants worklist
              worklist := pushDeps v.value.getUsedConstants worklist
          | .ctorInfo v   => worklist := pushDeps v.type.getUsedConstants worklist
          | .recInfo v    => worklist := pushDeps v.type.getUsedConstants worklist
          | .inductInfo v =>
              worklist := pushDeps v.type.getUsedConstants worklist
              worklist := pushDeps v.ctors.toArray worklist
          | .quotInfo _   => pure ()
    if !leaks.isEmpty then
      let leakStr := String.intercalate ", " (leaks.toList.map fun (c, m) => s!"{c} ({m})")
      throwError "trusted-closure: `{root}` unexpectedly reaches Net/Alloc modules: [{leakStr}]"
  checkRoot `Arm64.Program.stdioCli
  checkRoot `Arm64.Syscall.stdioCli
  checkRoot `Arm64.Program.fileIo
  checkRoot `Arm64.Syscall.fileIo

/--
error: trusted-closure: 2 non-alloc leak(s) into `Arm64.Trusted.Syscalls.Alloc`:
  - ProofLib.Arm64.Testing.TrustedClosure.Fixtures: `ProofLib.Testing.TrustedClosure.Fixtures.leakyStdioAllocProg` uses non-alloc bundle(s) [Arm64.Program.stdioCli, Arm64.Syscall.stdioCli] yet reaches `Arm64.Trusted.Syscalls.Alloc` / allocator handlers [Arm64.execBrk, Arm64.execMadvise, Arm64.execMmapRel, Arm64.execMprotect, Arm64.execMremapRel, Arm64.execMunmap, AsmCore.execBrk, AsmCore.execMadvise, AsmCore.execMmapRel, AsmCore.execMprotect, AsmCore.execMremapRel, AsmCore.execMunmap, Arm64.Syscall.alloc, Arm64.Syscall.allocTable]
  - ProofLib.Arm64.Testing.TrustedClosure.Fixtures: `ProofLib.Testing.TrustedClosure.Fixtures.leakyStdioAllocThm` uses non-alloc bundle(s) [Arm64.Program.stdioCli, Arm64.Syscall.stdioCli] yet reaches `Arm64.Trusted.Syscalls.Alloc` / allocator handlers [Arm64.execBrk, Arm64.execMadvise, Arm64.execMmapRel, Arm64.execMprotect, Arm64.execMremapRel, Arm64.execMunmap, AsmCore.execBrk, AsmCore.execMadvise, AsmCore.execMmapRel, AsmCore.execMprotect, AsmCore.execMremapRel, AsmCore.execMunmap, Arm64.Syscall.alloc, Arm64.Syscall.allocTable]
-/
#guard_msgs in
#trusted_closure_module! ProofLib.Arm64.Testing.TrustedClosure.Fixtures

-- Verbose mode decodes per-theorem `Arm64.Trusted.*` module sets in sorted order.
#guard_msgs (drop info) in
#trusted_closure_modules ProofLib.Arm64.Testing.TrustedClosure

-- Unmatched module target fails closed under `!`.
/--
error: trusted-closure: target `ProofLib.Testing.NonExistentAlphaTarget` matched zero loaded modules
-/
#guard_msgs in
#trusted_closure_module! ProofLib.Testing.NonExistentAlphaTarget

-- Verify `isTheoremsMod` and `isSpecMod` classification used by the non-empty
-- `Arm64.Trusted`/`Spec` reachability guard on `Role::Theorems`.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let checkPred (label : String) (got expected : Bool) : CommandElabM Unit := do
    if got != expected then
      throwError "trusted-closure: predicate `{label}` got {got}, expected {expected}"
  checkPred "isTheoremsMod CaseStudies.Alpha.Theorems.Top"
    (ProofLib.TrustedClosure.isTheoremsMod `CaseStudies.Alpha.Theorems.Top) true
  checkPred "isTheoremsMod VerifiedLibraries.Theorems"
    (ProofLib.TrustedClosure.isTheoremsMod `VerifiedLibraries.Theorems) true
  checkPred "isTheoremsMod CaseStudies.Alpha.Proofs.Link"
    (ProofLib.TrustedClosure.isTheoremsMod `CaseStudies.Alpha.Proofs.Link) false
  checkPred "isSpecMod CaseStudies.Alpha.Spec.Top"
    (ProofLib.TrustedClosure.isSpecMod `CaseStudies.Alpha.Spec.Top) true
  checkPred "isSpecMod Specs.Codec.Json"
    (ProofLib.TrustedClosure.isSpecMod `Specs.Codec.Json) true
  checkPred "isSpecMod X86.Trusted.Process"
    (ProofLib.TrustedClosure.isSpecMod `X86.Trusted.Process) true
  checkPred "isSpecMod Init.Prelude"
    (ProofLib.TrustedClosure.isSpecMod `Init.Prelude) false

end ProofLib.Testing.TrustedClosure.Tests
