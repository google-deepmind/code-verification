/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseData
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines0
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines1
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines2
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines3
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines4
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines5
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines6
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines7
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines8
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines9
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines10
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines11
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines12
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines13
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines14
public import BugInjection.Proofs.Binary.AddrKeyLeak.BaseLines15

/-! Complete pre-elaborated `ElfFullSpecPlaced` (`akSpec`) for `Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak` (Rule 2: image-free). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseFull

open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (ElfFullSpecPlaced mkDepth3)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseData (baseHooks)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines0 (sub0)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines1 (sub1)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines2 (sub2)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines3 (sub3)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines4 (sub4)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines5 (sub5)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines6 (sub6)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines7 (sub7)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines8 (sub8)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines9 (sub9)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines10 (sub10)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines11 (sub11)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines12 (sub12)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines13 (sub13)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines14 (sub14)
open Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseLines15 (sub15)

def akSpec : ElfFullSpecPlaced :=
  { entry := 0x241a70#64 -- layout-bypass: concrete-mutant-trace-checkpoint
    phdrVaddr := 0x200040#64 -- layout-bypass: concrete-mutant-trace-checkpoint
    phnum := 9
    brkStart := 0x356000#64 -- layout-bypass: concrete-mutant-trace-checkpoint
    tokStorageAddr := 0x0#64
    tokOnceAddr := 0x0#64
    callocAddr := 0x0#64
    callocSentinel := 0x0#64
    mallocAddr := 0x0#64
    mallocSentinel := 0x0#64
    freeAddr := 0x0#64
    freeSentinel := 0x0#64
    hooks := baseHooks
    baseLines := mkDepth3
      (.branch sub0 sub8) (.branch sub1 sub9) (.branch sub2 sub10) (.branch sub3 sub11)
      (.branch sub4 sub12) (.branch sub5 sub13) (.branch sub6 sub14) (.branch sub7 sub15) }

end Symbolic.BugInjection.Disproofs.Impl.AddrKeyLeak.BaseFull
