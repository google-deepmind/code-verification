/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Framework.KeygenShape
public import BugInjection.Historical.WrongSenderUks.Witness
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.InvalidAddrLift
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.SyntheticAddrKeyLeak.NoFullExplains

/-!
# Real-Primitive Spec-Half Disproof for `cv2fstar26-wrong-sender-uks`

Proves `cliCompShapeRealSpec.SpecHalf (CliSetupMatchesReal setup) trace` for the 2-call
`Cv2fstar26WrongSenderUksCli` witness (`[alice init, alice send ("hello bob")]`,
`setup_seed = 23209`, `rng_seed = 41`):
1. `¬ (∃ g ss vis, Explains iw.1 r S g ss vis trace)` via
   `SyntheticAddrKeyLeak.NoFullExplains.not_explains_init_send_invalidAddr`: Call 1's 1778-byte
   `PreKeySignalMessage` emits only the 18-byte recipient address in protobuf field 6 instead of the
   36-byte `sender || recipient` address required by `GhostWF`.
2. `¬ CollisionAfterExplainedPrefix iw.1 r S trace` via
   `Common.RealPrimsMemoInjGt.not_collisionAfterExplainedPrefix_init_send_lt32_real`: Call 0 matches
   `CliBridge.evInit` and Call 1's `"hello bob"` plaintext has length `9 < 32`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cv2fstar26WrongSenderUks.Top

open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Composed.Refinement (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics)
open Symbolic.BugInjection
  (CliSetupMatchesReal cliCompShape cliCompShapeRealSpec hexBytes specHalf_realSpec_of_specHalf)
open Symbolic.BugInjection.Witnesses.Cv2fstar26WrongSenderUksCli (setup trace)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit nil_eq_hexBytes)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (not_collisionAfterExplainedPrefix_init_send_lt32_real)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire (hexBytes_ofList hexDigit)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq_hex)
open Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.NoFullExplains
  (invalidPreKeySendAddr not_explains_init_send_invalidAddr)

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

private def wsEv0 : RunEvent :=
  match trace with
  | .run e0 :: _ => e0
  | _ => dummyRunEvent

private def wsEv1 : RunEvent :=
  match trace with
  | _ :: .run e1 :: _ => e1
  | _ => dummyRunEvent

private def wsEv1Pt : HwBytes := wsEv1.input

private def wsEv1Out : HwBytes :=
  match wsEv1.exit with
  | some (_, out) => out
  | none => []

section FastWsHex

attribute [local irreducible] Symbolic.BugInjection.hexBytes

local elab "chars_of_hex_ws" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => Lean.throwError "not strVal: {sLit}"

local elab "str_of_hex_ws" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  return sLit

private def wsC1PtChars : List Char := chars_of_hex_ws wsEv1Pt

private theorem wsEv1Pt_head_eq : wsEv1Pt = hexBytes (str_of_hex_ws wsEv1Pt) := rfl

private theorem wsEv1Pt_str_eq : (str_of_hex_ws wsEv1Pt) = String.ofList wsC1PtChars := rfl

private def wsC1Pt : HwBytes := hexBytes.go hexDigit wsC1PtChars

private def wsC1OutChars : List Char := chars_of_hex_ws wsEv1Out

private theorem wsEv1Out_head_eq : wsEv1Out = hexBytes (str_of_hex_ws wsEv1Out) := rfl

private theorem wsEv1Out_str_eq : (str_of_hex_ws wsEv1Out) = String.ofList wsC1OutChars := rfl

private def wsC1Out : HwBytes := hexBytes.go hexDigit wsC1OutChars

end FastWsHex

private theorem wsEv1Pt_eq_wsC1Pt : wsEv1Pt = wsC1Pt := by
  change wsEv1Pt = hexBytes.go hexDigit wsC1PtChars
  rw [wsEv1Pt_head_eq, wsEv1Pt_str_eq, hexBytes_ofList]

private theorem wsEv1Out_eq_wsC1Out : wsEv1Out = wsC1Out := by
  change wsEv1Out = hexBytes.go hexDigit wsC1OutChars
  rw [wsEv1Out_head_eq, wsEv1Out_str_eq, hexBytes_ofList]

private theorem trace_eq_two : trace = [.run wsEv0, .run wsEv1] := rfl

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem wsEv0_eq_evInit : wsEv0 = evInit := by
  unfold wsEv0 trace evInit cliCoins0
  dsimp only
  rw [bunBytes_eq_hex, nil_eq_hexBytes]

private theorem wsEv1_exit : wsEv1.exit = some (0, wsC1Out) := by
  change some (0, wsEv1Out) = some (0, wsC1Out)
  rw [wsEv1Out_eq_wsC1Out]

private theorem wsEv1_input_lt_32 : wsEv1.input.length < 32 := by
  change wsEv1Pt.length < 32
  rw [wsEv1Pt_eq_wsC1Pt]
  decide +kernel

private theorem wsC1Out_invalidAddr : invalidPreKeySendAddr wsC1Out = true := by
  decide +kernel

/-- Real-primitive spec-half disproof (`cliCompShape.SpecHalf`) on
`Cv2fstar26WrongSenderUksCli.trace` at unpinned `CliSetupMatchesReal setup`. -/
theorem spec_half_real_base :
    cliCompShape.SpecHalf (CliSetupMatchesReal setup) trace := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  rw [trace_eq_two] at hdisj
  rcases hdisj with hex | hcol
  · exact not_explains_init_send_invalidAddr rfl rfl wsEv1_exit wsC1Out_invalidAddr hex
  · exact not_collisionAfterExplainedPrefix_init_send_lt32_real hfits.2.1 hfits.2.2 hwf
      wsEv0_eq_evInit rfl wsEv1_input_lt_32 hcol

/-- Real-primitive spec-half disproof (`cliCompShapeRealSpec.SpecHalf`, including `RealSpqrMatch`)
on `Cv2fstar26WrongSenderUksCli.trace` at unpinned `CliSetupMatchesReal setup`. -/
theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf (CliSetupMatchesReal setup) trace :=
  specHalf_realSpec_of_specHalf spec_half_real_base

private theorem wsKg_bad_addr :
    invalidPreKeySendAddr
      (match Symbolic.BugInjection.Witnesses.Cv2fstar26WrongSenderUksCli.traceKg with
       | [_, .run ev₁] => match ev₁.exit with | some (_, out₁) => out₁ | none => []
       | _ => []) = true := by
  decide +kernel

private theorem wsKg_col_free :
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift.checkCollisionFreeTraceKg
      Symbolic.BugInjection.Witnesses.Cv2fstar26WrongSenderUksCli.traceKg = true := by
  decide +kernel

/-- Directory-opaque `keygen` spec half `(S)` (`(cliCompShapeKeygen elf).SpecHalf`) for
`Cv2fstar26WrongSenderUksCli.traceKg`, holding for arbitrary `elf`, `rawDirA`, and `rawDirB`. -/
theorem spec_half_keygen
    (elf : Arm64.Process.ElfImage)
    (rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot) :
    (Symbolic.BugInjection.cliCompShapeKeygen elf).SpecHalf
      (Symbolic.BugInjection.KeygenFitsPinned
        Symbolic.BugInjection.Witnesses.Cv2fstar26WrongSenderUksCli.keygenSetup
        rawDirA rawDirB elf)
      Symbolic.BugInjection.Witnesses.Cv2fstar26WrongSenderUksCli.traceKg :=
  BugInjection.Proofs.Spec.Common.KeygenSpecBridge.InvalidAddrLift.specHalfKeygen_init_send_invalidAddr
    rfl rfl rfl (Or.inl rfl) rfl rfl rfl wsKg_bad_addr wsKg_col_free elf rawDirA rawDirB

end Symbolic.BugInjection.Proofs.Cv2fstar26WrongSenderUks.Top
