/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.StaticTypes
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# `libsignal-cli` CLI Placement, Loaded Context, and Writable Globals (`LibsignalBinary.Proofs.Cli.Base`)

Base placement and separation-logic bundles for `GeneratedLean.CliAtoms` (`main`,
`libsignal_cli_io`, `coins::{NEXT,LEFT}`, and `log::{LOGGER,MAX_LOG_LEVEL_FILTER,STATE}`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.Base

open AtomSep (SepProp SepPersistent Entails)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RWDataAtomInit BssDataAtomInit)
open LibsignalBinary.Generated.Cli (
  mainAtom
  rNvCs4gLz47EVBAN_16libsignal_cli_io9read_fileAtom
  rNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdinAtom
  rNvCs4gLz47EVBAN_16libsignal_cli_io10write_fileAtom
  rNvCs4gLz47EVBAN_16libsignal_cli_io12write_stdoutAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom
  rNvCsgkHwHkA7nyL_3log6LOGGER_0Atom
  rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom
  rNvCsgkHwHkA7nyL_3log5STATEAtom
)

/-- Static symbol-to-atom placement invariants for the `CliAtoms` subsystem (`main` and the four
`libsignal_cli_io` entry points). -/
structure CliPlacement (pl : LinkPlacement) : Prop where
  sym_main : pl.symAddr "main" = pl.atomAddr mainAtom.id := by decide
  sym_read_file :
    pl.symAddr "_RNvCs4gLz47EVBAN_16libsignal_cli_io9read_file" =
      pl.atomAddr rNvCs4gLz47EVBAN_16libsignal_cli_io9read_fileAtom.id := by decide
  sym_read_stdin :
    pl.symAddr "_RNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdin" =
      pl.atomAddr rNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdinAtom.id := by decide
  sym_write_file :
    pl.symAddr "_RNvCs4gLz47EVBAN_16libsignal_cli_io10write_file" =
      pl.atomAddr rNvCs4gLz47EVBAN_16libsignal_cli_io10write_fileAtom.id := by decide
  sym_write_stdout :
    pl.symAddr "_RNvCs4gLz47EVBAN_16libsignal_cli_io12write_stdout" =
      pl.atomAddr rNvCs4gLz47EVBAN_16libsignal_cli_io12write_stdoutAtom.id := by decide

/-- Persistent code atoms for the four `libsignal_cli_io` entry points (excluding `mainAtom`). -/
@[expose] def CliIoCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvCs4gLz47EVBAN_16libsignal_cli_io9read_fileAtom pl ∗
  CodeAtomLoaded rNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdinAtom pl ∗
  CodeAtomLoaded rNvCs4gLz47EVBAN_16libsignal_cli_io10write_fileAtom pl ∗
  CodeAtomLoaded rNvCs4gLz47EVBAN_16libsignal_cli_io12write_stdoutAtom pl

instance instSepPersistentCliIoCodeCtx (pl : LinkPlacement) :
    SepPersistent (CliIoCodeCtx pl) := by
  unfold CliIoCodeCtx
  infer_instance

/-- Key persistent code atoms loaded by the `CliAtoms` subsystem (`main` and `libsignal_cli_io`). -/
@[expose] def CliLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded mainAtom pl ∗
  CodeAtomLoaded rNvCs4gLz47EVBAN_16libsignal_cli_io9read_fileAtom pl ∗
  CodeAtomLoaded rNvCs4gLz47EVBAN_16libsignal_cli_io10read_stdinAtom pl ∗
  CodeAtomLoaded rNvCs4gLz47EVBAN_16libsignal_cli_io10write_fileAtom pl ∗
  CodeAtomLoaded rNvCs4gLz47EVBAN_16libsignal_cli_io12write_stdoutAtom pl

instance instSepPersistentCliLoadedCtx (pl : LinkPlacement) :
    SepPersistent (CliLoadedCtx pl) := by
  unfold CliLoadedCtx
  infer_instance

theorem cliLoadedCtx_to_main {pl : LinkPlacement} :
    CliLoadedCtx pl ⊢ CodeAtomLoaded mainAtom pl := by
  unfold CliLoadedCtx; exact AtomSep.sepConj_elim_left _ _

theorem cliLoadedCtx_to_ioCode {pl : LinkPlacement} :
    CliLoadedCtx pl ⊢ CliIoCodeCtx pl := by
  unfold CliLoadedCtx CliIoCodeCtx; exact AtomSep.sepConj_elim_right _ _

/-- Writable `.data` and `.bss` globals owned by `CliAtoms` (`coins::NEXT`, `coins::LEFT`, and
`log::{LOGGER,MAX_LOG_LEVEL_FILTER,STATE}`). -/
@[expose] def CliWritableInit (pl : LinkPlacement) : SepProp :=
  RWDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom pl ∗
  BssDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom pl ∗
  RWDataAtomInit rNvCsgkHwHkA7nyL_3log6LOGGER_0Atom pl ∗
  BssDataAtomInit rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom pl ∗
  BssDataAtomInit rNvCsgkHwHkA7nyL_3log5STATEAtom pl

end LibsignalBinary.Proofs.Cli.Base
