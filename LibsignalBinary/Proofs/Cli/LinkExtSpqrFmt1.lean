/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import

/-!
# `alloc_cli` `format_inner` & `<String as fmt::Write>` Atom Aliases (`Cli.LinkExtSpqrFmt1`)

Exports atom aliases and stack-budget definitions for `alloc::fmt::format::format_inner` and
`<String as fmt::Write>` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1

open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Generated.Runtime (
  lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom
  rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom
  rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom
)

/-- `alloc_cli` `<String as fmt::Write>::write_str` code atom (`0x32b234`). -/
abbrev allocCliStringWriteStrAtom :=
  rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom

/-- `alloc_cli` `<String as fmt::Write>` `.data.rel.ro` vtable atom (`0x342dc8`). -/
abbrev allocCliStringVtableAtom :=
  lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34Atom

/-- `alloc::fmt::format::format_inner` code atom (`0x32ae0c`). -/
abbrev formatInnerAtom :=
  rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom

/-- Stack requirement (`144 + max 64 m.reallocStackNeed`) of `<String as fmt::Write>::write_str`. -/
@[expose] def allocCliWriteStrStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  144 + Nat.max 64 m.reallocStackNeed

end LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt1
