/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Framework.KeygenShape
public import BugInjection.Historical.WrongReceiverUks.Witness
meta import Lean
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.InvalidAddrLift
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.SyntheticAddrKeyLeak.NoFullExplains

/-!
# Spec-Half Disproof for `cv2fstar26-wrong-receiver-uks` (`Cv2fstar26WrongReceiverUksCli`)

Machine-free real-primitive specification refutation (`spec_half_real`, `(S)`) for the 2-call
`[alice init (honest bundle), alice send "hello bob"]` witness of `cv2fstar26-wrong-receiver-uks`:
- No symbolic execution satisfies `Explains` (`not_explains_init_send_invalidAddr`): Alice's Call 1
  `PreKeySignalMessage` stdout (1758 B, `0x03`-framed) omits protobuf field 6 (`addresses`),
  failing `GhostWF`'s 36-byte `(sender || recipient)` address-binding check checked by
  `invalidPreKeySendAddr`.
- `CollisionAfterExplainedPrefix` is ruled out (`not_collisionAfterExplainedPrefix_init_send_lt32_real`)
  because Call 0 matches `CliBridge.evInit` byte-for-byte and Call 1 sends a 9-byte (`< 32` B)
  plaintext `"hello bob"`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cv2fstar26WrongReceiverUks.Top

open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Explains)
open DY.Libsignal.Composed.Refinement.Cli (CollisionAfterExplainedPrefix)
open Symbolic.BugInjection
  (CliSetupMatchesReal cliCompShape cliCompShapeRealSpec hexBytes specHalf_realSpec_of_specHalf)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit nil_eq_hexBytes)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (not_collisionAfterExplainedPrefix_init_send_lt32_real)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.NoFullExplains
  (invalidPreKeySendAddr not_explains_init_send_invalidAddr)

private abbrev wrTrace : List CliEvent :=
  Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.trace

private noncomputable def hexBytesChars (cs : List Char) : HwBytes :=
  hexBytes.go
    (fun c => if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10) cs

private theorem hexBytes_eq_hexBytesChars (s : String) : hexBytes s = hexBytesChars s.toList := rfl

section FastHex

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem hexBytes_of_ofList (s : String) (cs : List Char) (bs : HwBytes)
    (hs : s = String.ofList cs) (hb : hexBytesChars cs = bs) : hexBytes s = bs := by
  rw [hexBytes_eq_hexBytesChars, hs, String.toList_ofList, hb]

private noncomputable def sentWire1Raw : HwBytes :=
  match (wrTrace[1]? : Option CliEvent) with
  | some (.run ev) =>
    match ev.exit with
    | some (_, out) => out
    | none => []
  | _ => []

private noncomputable def coins1Raw : HwBytes :=
  match (wrTrace[1]? : Option CliEvent) with
  | some (.run ev) => ev.coins
  | _ => []

private noncomputable def pt1Fast : HwBytes :=
  [0x68#8, 0x65#8, 0x6c#8, 0x6c#8, 0x6f#8, 0x20#8, 0x62#8, 0x6f#8, 0x62#8]

private theorem pt1Fast_eq_hex : pt1Fast = hexBytes "68656c6c6f20626f62" := by
  refine (hexBytes_of_ofList _ "68656c6c6f20626f62".toList pt1Fast rfl ?_).symm
  rfl

private theorem pt1Fast_length_lt_32 : pt1Fast.length < 32 := by decide

section MetaHex
open Lean Meta Elab

private meta def hexDigitVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

private meta def parseHexStr (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * hexDigitVal a + hexDigitVal b) :: go rest
    | _ => []
  go s.toList

private meta def extractHexLit (id : Ident) : TermElabM String := do
  let e := mkConst (← resolveGlobalConstNoOverload id)
  let eWhnf ← whnf e
  let args := eWhnf.getAppArgs
  if args.isEmpty then
    throwError "expected `hexBytes <lit>`, got {eWhnf}"
  let sLit ← whnf args[0]!
  match sLit with
  | .lit (.strVal s) => return s
  | _ => throwError "expected string literal inside `hexBytes`, got {sLit}"

local elab "wr_str_of_hex " id:ident : term => do
  return mkStrLit (← extractHexLit id)

local elab "wr_chars_of_hex " id:ident : term => do
  let s ← extractHexLit id
  let charTy := mkConst ``Char
  let mut csExpr := mkApp (mkConst ``List.nil [0]) charTy
  for c in s.toList.reverse do
    csExpr := mkApp3 (mkConst ``List.cons [0]) charTy (toExpr c) csExpr
  return csExpr

local elab "wr_bytes_of_hex " id:ident : term => do
  let s ← extractHexLit id
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mut bsExpr := mkApp (mkConst ``List.nil [0]) bv8Ty
  for b in (parseHexStr s).reverse do
    bsExpr := mkApp3 (mkConst ``List.cons [0]) bv8Ty
      (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit b.toNat)) bsExpr
  return bsExpr

private noncomputable def sentWire1Chars : List Char := wr_chars_of_hex sentWire1Raw
private noncomputable def sentWire1Fast : HwBytes := wr_bytes_of_hex sentWire1Raw

private theorem sentWire1Str_eq :
    wr_str_of_hex sentWire1Raw = String.ofList sentWire1Chars := rfl

private theorem sentWire1Fast_eq_hex :
    sentWire1Fast = hexBytes (wr_str_of_hex sentWire1Raw) :=
  (hexBytes_of_ofList _ sentWire1Chars sentWire1Fast sentWire1Str_eq (by rfl)).symm

end MetaHex

private theorem invalidPreKeySendAddr_sentWire1Fast :
    invalidPreKeySendAddr sentWire1Fast = true := by
  decide +kernel

private noncomputable def evSend : RunEvent :=
  { party := "alice"
    cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
    input := pt1Fast
    coins := coins1Raw
    exit := some (0, sentWire1Fast) }

private theorem trace_eq :
    [.run evInit, .run evSend] =
      Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.trace := by
  unfold evInit evSend cliCoins0 coins1Raw wrTrace
    Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.trace
  dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunBytes_eq_hex,
    nil_eq_hexBytes, pt1Fast_eq_hex, sentWire1Fast_eq_hex]

/-- Real-primitive spec-half disproof (`cliCompShape.SpecHalf`, independent of `RealSpqrMatch`)
for `Cv2fstar26WrongReceiverUksCli.trace` at `CliSetupMatchesReal setup`. -/
theorem spec_half_real_base :
    cliCompShape.SpecHalf
      (CliSetupMatchesReal Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.setup)
      Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.trace := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  rcases hdisj with hex | hcol
  · rw [← trace_eq] at hex
    exact not_explains_init_send_invalidAddr rfl rfl rfl invalidPreKeySendAddr_sentWire1Fast hex
  · rw [← trace_eq] at hcol
    exact not_collisionAfterExplainedPrefix_init_send_lt32_real
      hfits.2.1 hfits.2.2 hwf rfl rfl pt1Fast_length_lt_32 hcol

/-- Spec half `(S)` (`cliCompShapeRealSpec.SpecHalf`) for `Cv2fstar26WrongReceiverUksCli.trace`
at `CliSetupMatchesReal setup`. -/
theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesReal Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.setup)
      Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.trace :=
  specHalf_realSpec_of_specHalf spec_half_real_base

end FastHex

private theorem wrKg_bad_addr :
    invalidPreKeySendAddr
      (match Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.traceKg with
       | [_, .run ev₁] => match ev₁.exit with | some (_, out₁) => out₁ | none => []
       | _ => []) = true := by
  decide +kernel

private theorem wrKg_col_free :
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift.checkCollisionFreeTraceKg
      Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.traceKg = true := by
  decide +kernel

/-- Directory-opaque `keygen` spec half `(S)` (`(cliCompShapeKeygen elf).SpecHalf`) for
`Cv2fstar26WrongReceiverUksCli.traceKg`, holding for arbitrary `elf`, `rawDirA`, and `rawDirB`. -/
theorem spec_half_keygen
    (elf : Arm64.Process.ElfImage)
    (rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot) :
    (Symbolic.BugInjection.cliCompShapeKeygen elf).SpecHalf
      (Symbolic.BugInjection.KeygenFitsPinned
        Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.keygenSetup
        rawDirA rawDirB elf)
      Symbolic.BugInjection.Witnesses.Cv2fstar26WrongReceiverUksCli.traceKg :=
  BugInjection.Proofs.Spec.Common.KeygenSpecBridge.InvalidAddrLift.specHalfKeygen_init_send_invalidAddr
    rfl rfl rfl (Or.inl rfl) rfl rfl rfl wrKg_bad_addr wrKg_col_free elf rawDirA rawDirB

end Symbolic.BugInjection.Proofs.Cv2fstar26WrongReceiverUks.Top
