/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug02.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.NaturalRealCommon.InitSend23209Real
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge

/-!
# Real-Primitive Direct-ELF 2-Call CLI Implementation Trace Builder for `N02PqxdhMissingDiscontinuityPrefixCli`

Provides fast kernel-reducible witness constants (`n02C1Out`, `n02Inp0`, `n02Inp1`, `n02Out0`,
`n02Out1`) and reduces `(cliCompShapeReal addrs).ImplHalf` at `CliSetupMatchesRealPinned setup`
on any `H : Arm64.Process.ElfImage` to two `cliRunElf H addrs` call outcomes validated by
`ValidRealCall0Files` (or `ValidCall0Files`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural02PqxdhMissingDiscontinuityPrefix.ImplTraceReal

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome cliRunElf filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Composed.Refinement.Cli (CliCall runEventOf runInput)
open Symbolic.BugInjection (cliCompShapeReal hexBytes)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N02PqxdhMissingDiscontinuityPrefixCli
  (setup trace)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned ValidRealCall0Files validRealCall0Files_of_validCall0Files)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq_hex)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit nil_eq_hexBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files ssCall0 ssCall1 ssInp0 ssInp1 ssOut0)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.InitSend23209Real
  (c1PtFast c1PtFast_eq_hex hbSetup impl_half_real_pinned_init_send_23209)

@[expose] def dummyRunEvent : RunEvent :=
  { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

@[expose] def n02Ev0 : RunEvent :=
  match trace with
  | .run e0 :: _ => e0
  | _ => dummyRunEvent

@[expose] def n02Ev1 : RunEvent :=
  match trace with
  | _ :: .run e1 :: _ => e1
  | _ => dummyRunEvent

@[expose] def n02Ev1Out : HwBytes :=
  match n02Ev1.exit with
  | some (_, out) => out
  | none => []

section FastN02Wire

attribute [local irreducible] Symbolic.BugInjection.hexBytes

local elab "chars_of_hex_n02" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => Lean.throwError "not strVal: {sLit}"

local elab "str_of_hex_n02" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  return sLit

@[expose] def n02C1OutChars : List Char := chars_of_hex_n02 n02Ev1Out

private theorem n02Ev1Out_head_eq : n02Ev1Out = hexBytes (str_of_hex_n02 n02Ev1Out) := rfl

private theorem n02Ev1Out_str_eq : (str_of_hex_n02 n02Ev1Out) = String.ofList n02C1OutChars := rfl

@[expose] def n02C1Out : HwBytes :=
  hexBytes.go Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.hexDigit n02C1OutChars

end FastN02Wire

theorem n02Ev1Out_eq_n02C1Out : n02Ev1Out = n02C1Out := by
  change n02Ev1Out =
    hexBytes.go Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.hexDigit n02C1OutChars
  rw [n02Ev1Out_head_eq, n02Ev1Out_str_eq,
      Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.hexBytes_ofList]

@[expose] def n02Call0 : CliCall := ssCall0 setup
@[expose] def n02Call1 : CliCall := ssCall1
@[expose] def n02Inp0 : Inputs := ssInp0 setup
@[expose] def n02Inp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
@[expose] def n02Out0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
@[expose] def n02Out1 (files1 : List (String × HwBytes)) : Outcome :=
  .exited 0 n02C1Out (filesOf files1)

attribute [local irreducible] Symbolic.BugInjection.natBytes in
theorem fits_eq_hb : CliSetupMatchesRealPinned setup = CliSetupMatchesRealPinned hbSetup := rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
private theorem n02Inp0_eq_hb : n02Inp0 = ssInp0 hbSetup := rfl

theorem trace_eq_two : trace = [.run n02Ev0, .run n02Ev1] := rfl

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
theorem n02Ev0_eq_evInit : n02Ev0 = evInit := by
  unfold n02Ev0 trace evInit cliCoins0
  dsimp only
  rw [bunBytes_eq_hex, nil_eq_hexBytes]

theorem n02Ev1_party : n02Ev1.party = "alice" := rfl

theorem n02Ev1_cmd : n02Ev1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl

theorem n02Ev1_input : n02Ev1.input = c1PtFast := c1PtFast_eq_hex.symm

theorem n02Ev1_exit : n02Ev1.exit = some (0, n02C1Out) := by
  change some (0, n02Ev1Out) = some (0, n02C1Out)
  rw [n02Ev1Out_eq_n02C1Out]

private theorem n02_ev1_eq : runEventOf n02Call1 (some (0, n02C1Out)) = n02Ev1 := by
  unfold runEventOf runInput n02Call1 ssCall1
  dsimp only
  rw [← n02Ev1Out_eq_n02C1Out]
  rfl

/-- Real-primitive direct-ELF `ImplHalf` for `N02PqxdhMissingDiscontinuityPrefixCli` from
`ValidRealCall0Files` and two concrete CLI runs. -/
theorem impl_half_real_of_two_calls_validReal
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 : List (String × HwBytes))
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs n02Inp0 = some (n02Out0 files0))
    (hRun1 : cliRunElf H addrs (n02Inp1 files0) = some (n02Out1 files1)) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) H trace := by
  rw [fits_eq_hb]
  rw [n02Inp0_eq_hb] at hRun0
  exact impl_half_real_pinned_init_send_23209 rfl trace_eq_two n02Ev0_eq_evInit n02_ev1_eq
    H addrs files0 files1 hValid0 hRun0 hRun1

/-- Drop-in real-primitive direct-ELF `ImplHalf` accepting `ValidCall0Files` and `ValidCall1Files`. -/
theorem impl_half_real_of_two_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs n02Inp0 = some (n02Out0 files0))
    (hRun1 : cliRunElf H addrs (n02Inp1 files0) = some (n02Out1 files1)) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) H trace :=
  impl_half_real_of_two_calls_validReal H addrs files0 files1
    (validRealCall0Files_of_validCall0Files hValid0) hRun0 hRun1

end Symbolic.BugInjection.Proofs.Natural02PqxdhMissingDiscontinuityPrefix.ImplTraceReal
