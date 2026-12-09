/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug10.Witness
public import BugInjection.Proofs.Spec.Common.CompFitsSatisfiable
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard
import BugInjection.Proofs.Spec.Common443.CompRPlantWire

/-!
# Witness Constants and CLI Call Inputs/Outputs for `PqxdhKemSsOmittedCli`

Provides the concrete witness run events (`pqEv0..pqEv2`), fast kernel-reducible wire bytes
(`pqC1Out`, `pqC1Pt`, `pqC2Msg`, `pqC2Out`), CLI call records (`pqCall0..pqCall2`,
`pqInp0..pqInp2`, `pqOut0..pqOut2`), and `ValidPqCall0Files` for
`SyntheticPqxdhKemSsOmitted.RealDisproof` and `Binary.PqxdhKemSsOmitted.Nodes`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.ImplTrace

open Arm64 (normalizePath)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.SignalSession (Inputs Outcome PqParty filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Composed.Refinement.Cli (CliCall bobUuid)
open Symbolic.BugInjection (hexBytes)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compSha256Rows compTag4)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (aliceSessPath sameCliEval scrubList ssC1Coins ssC2Coins ssCall0 ssCall2 ssInp0 ssInp2 ssOut0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (checkPartyWF compP0 encodeDirFast)
open Symbolic.Proofs.Tests.Refinement.Cli (CliFilePath cliEvalAt)

def dummyRunEvent : RunEvent :=
  { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

/-- Call 0 (`alice init`) run event from `Witnesses.PqxdhKemSsOmittedCli.trace`. -/
def pqEv0 : RunEvent :=
  match Witnesses.PqxdhKemSsOmittedCli.trace with
  | .run e0 :: _ => e0
  | _ => dummyRunEvent

/-- Call 1 (`alice send`) run event from `Witnesses.PqxdhKemSsOmittedCli.trace`. -/
def pqEv1 : RunEvent :=
  match Witnesses.PqxdhKemSsOmittedCli.trace with
  | _ :: .run e1 :: _ => e1
  | _ => dummyRunEvent

/-- Call 2 (`bob recv`) run event from `Witnesses.PqxdhKemSsOmittedCli.trace`. -/
def pqEv2 : RunEvent :=
  match Witnesses.PqxdhKemSsOmittedCli.trace with
  | _ :: _ :: .run e2 :: _ => e2
  | _ => dummyRunEvent

/-- Raw Call 1 stdout (`PreKeySignalMessage`, 1813 bytes) from the witness trace. -/
def pqEv1Out : HwBytes :=
  match pqEv1.exit with
  | some (_, out) => out
  | none => []

section FastPqWire

attribute [local irreducible] Symbolic.BugInjection.hexBytes

local elab "chars_of_hex_pq" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

local elab "str_of_hex_pq" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  return sLit

def pqC1OutChars : List Char := chars_of_hex_pq pqEv1Out

private theorem pqEv1Out_head_eq : pqEv1Out = hexBytes (str_of_hex_pq pqEv1Out) := rfl

private theorem pqEv1Out_str_eq : (str_of_hex_pq pqEv1Out) = String.ofList pqC1OutChars := rfl

/-- Fast kernel-reducible Call 1 stdout (`PreKeySignalMessage`, 1813 bytes). -/
def pqC1Out : HwBytes :=
  hexBytes.go Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.hexDigit pqC1OutChars

end FastPqWire

theorem pqEv1Out_eq_pqC1Out : pqEv1Out = pqC1Out := by
  change pqEv1Out =
    hexBytes.go Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.hexDigit pqC1OutChars
  rw [pqEv1Out_head_eq, pqEv1Out_str_eq,
      Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.hexBytes_ofList]

/-- Call 1 plaintext `"pqxdh-kem-downgrade"` (19 bytes) in constructor WHNF. -/
def pqC1Pt : HwBytes :=
  [0x70#8, 0x71#8, 0x78#8, 0x64#8, 0x68#8, 0x2d#8, 0x6b#8, 0x65#8, 0x6d#8, 0x2d#8,
   0x64#8, 0x6f#8, 0x77#8, 0x6e#8, 0x67#8, 0x72#8, 0x61#8, 0x64#8, 0x65#8]

theorem pqC1Pt_eq_hex :
    pqC1Pt = hexBytes "70717864682d6b656d2d646f776e6772616465" := by
  decide +kernel

/-- Call 2 stdin: identical to Call 1's `PreKeySignalMessage` stdout (`pqC1Out`, 1813 bytes). -/
def pqC2Msg : HwBytes := pqC1Out

/-- Call 2 stdout: decrypted plaintext `"pqxdh-kem-downgrade"` (19 bytes). -/
def pqC2Out : HwBytes := pqC1Pt

def pqCall0 : CliCall := ssCall0 Witnesses.PqxdhKemSsOmittedCli.setup

def pqCall1 : CliCall where
  party := "alice"
  cmd := .send ⟨bobUuid, 1⟩
  bundle := []
  stdin := pqC1Pt
  coins := ssC1Coins

def pqCall2 : CliCall := ssCall2 pqC2Msg ssC2Coins

def pqInp0 : Inputs := ssInp0 Witnesses.PqxdhKemSsOmittedCli.setup

def pqInp1 (files0 : List (String × HwBytes)) : Inputs where
  argv := ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"]
  dirs := CryptoVerification.SignalSession.partyDirs
  files := scrubList files0 ++ pqCall1.extra
  stdin := pqC1Pt

def pqInp2 : Inputs := ssInp2 Witnesses.PqxdhKemSsOmittedCli.setup pqC2Msg ssC2Coins

def pqOut0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
def pqOut1 (files1 : List (String × HwBytes)) : Outcome := .exited 0 pqC1Out (filesOf files1)
def pqOut2 (files2 : List (String × HwBytes)) : Outcome := .exited 0 pqC2Out (filesOf files2)

/-- Big-endian first 32-bit word (`H₀`) of a SHA-256 digest byte string. -/
def low32Bytes (v : HwBytes) : Nat :=
  (v.getD 3 0#8).toNat + 256 * (v.getD 2 0#8).toNat +
  65536 * (v.getD 1 0#8).toNat + 16777216 * (v.getD 0 0#8).toNat

/-- Decidable check that a 256-bit `rootKey` is unreachable under `compP0`. -/
def rootKeyUnreachable (rk : BitVec 256) : Bool :=
  let bs := keyToBytes32 rk
  (bs.take 4 != compTag4) &&
    compSha256Rows.all fun r => r.2.2 % 4294967296 != low32Bytes bs

/-- Decidable check validating Call 0's output files `files0` against a concrete party state `st₀`
whose `rootKey` is unreachable under `compP0`. -/
def ValidPqCall0Files (st₀ : PqParty) (files0 : List (String × HwBytes)) : Bool :=
  files0.all (fun f => decide (CliFilePath f.1)) &&
  (scrubList files0).all (fun f => decide (f.2.length < 2 ^ 31)) &&
  (match cliEvalAt (normalizePath aliceSessPath) none (scrubList files0) with
   | some rec_ => !rec_.isEmpty
   | none => false) &&
  (encodeDirFast compP0 st₀).all (fun f => decide (CliFilePath f.1)) &&
  sameCliEval (scrubList files0) (encodeDirFast compP0 st₀) &&
  checkPartyWF compP0 st₀ &&
  (st₀.party == .A) &&
  (match st₀.session with
   | none => false
   | some (_, g₀) => rootKeyUnreachable g₀.session.rootKey)

end Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.ImplTrace
