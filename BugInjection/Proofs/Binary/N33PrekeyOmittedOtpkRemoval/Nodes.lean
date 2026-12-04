/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Natural.Bug33.Witness
public import BugInjection.Proofs.Binary.N33PrekeyOmittedOtpkRemoval.Files
import BugInjection.Proofs.Binary.KeepOpk.Nodes

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`N33PrekeyOmittedOtpkRemovalCli` witness `traceKg` under `natural-33-prekey-omitted-otpk-removal`.
Transports directly from `KeepOpk.Nodes`, whose `keygenSetup`, `traceKg`, and pre-elaborated
`keygen` directory files are byte-for-byte identical. The companion direct-ELF implementation half
lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.Composed.Refinement.Keygen (CoinsFreshKeygen)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli
  (keygenSetup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Files
  (n33KgFilesA n33KgFilesB)

private theorem n33_ks_eq :
    keygenSetup = Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.keygenSetup := by
  rfl_kernel

private theorem n33_tr_eq :
    traceKg = Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.traceKg := by
  rfl_kernel

private theorem n33_filesA_eq :
    n33KgFilesA = Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Files.koKgFilesA := by
  rfl_kernel

private theorem n33_filesB_eq :
    n33KgFilesB = Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Files.koKgFilesB := by
  rfl_kernel

attribute [local irreducible]
  n33KgFilesA n33KgFilesB
  Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Files.koKgFilesA
  Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Files.koKgFilesB

/-- Dual-list coin freshness for `N33PrekeyOmittedOtpkRemovalCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  rw [n33_ks_eq, n33_tr_eq]
  exact Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Nodes.coinsFresh_keygen

/-- `N33PrekeyOmittedOtpkRemovalCli.traceKg` admits no valid symbolic explanation or collision
excuse under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state
permitted by `KeygenFitsPinned keygenSetup (filesOf n33KgFilesA) (filesOf n33KgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf n33KgFilesA) (filesOf n33KgFilesB) elf)
      traceKg := by
  rw [n33_ks_eq, n33_tr_eq, n33_filesA_eq, n33_filesB_eq]
  exact Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Nodes.spec_half_keygen elf

end Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Nodes
