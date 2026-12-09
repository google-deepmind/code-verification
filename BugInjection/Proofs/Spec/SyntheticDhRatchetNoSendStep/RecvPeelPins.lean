/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.DefsI0
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.NoPrefixExplains
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvDagData
public import BugInjection.Proofs.Spec.Common443.Census443Defs
public import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
public import Symbolic.Proofs.Tests.CliNonvacuity.Witness

/-!
# Witness Byte Literals & Setup Normalization for `DhRatchetNoSendStepCli` Call 2 (`RecvPeelPins.lean`)

1. Fast byte conversions for `dhEv0..dhEv2` and parsed `dhP0 : PreKeyFields`.
2. Setup normalization (`r` vs `r0 := mkRecords false`).
3. Concrete `ofByteArray` string-literal equations matching `RecvDagData`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins

open scoped DY.Libsignal.Composed
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet (TRSignalMsg)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup Step PreKeyFields PreKeyRep ofByteArray
   setupTrace setupRandoms setupRandomsAt setupSecret setupPublic
   runTrace storedStates honestSaltsOf bobTrials ModelRunWF
   parsePreKeyWire preKeySpqrIndex)
open Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner (InnerWireCanonical)
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (mkRecords)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps (setupTrace_false_eq)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0 (dhAesPt0)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.NoPrefixExplains
  (dhEv0 dhEv1 dhEv2)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagData

/-! ## 1. Fast Byte Literals for `dhEv0..dhEv2` & Parsed `dhP0` -/

def dhEv0Inp : HwBytes := dhEv0.input
def dhEv0Coins : HwBytes := dhEv0.coins
def dhEv0Out : HwBytes :=
  match dhEv0.exit with
  | some (_, out) => out
  | none => []
def dhEv1Inp : HwBytes := dhEv1.input
def dhEv1Coins : HwBytes := dhEv1.coins
def dhEv1Out : HwBytes :=
  match dhEv1.exit with
  | some (_, out) => out
  | none => []
def dhEv2Coins : HwBytes := dhEv2.coins
def dhEv2Out : HwBytes :=
  match dhEv2.exit with
  | some (_, out) => out
  | none => []

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

private theorem hexBytes_ofList (cs : List Char) :
    Symbolic.BugInjection.hexBytes (String.ofList cs) =
      Symbolic.BugInjection.hexBytes.go hexDigit cs := by
  unfold Symbolic.BugInjection.hexBytes hexDigit; rw [String.toList_ofList]

attribute [local irreducible] Symbolic.BugInjection.hexBytes

local elab "chars_of_hex_out" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

local elab "str_of_hex_out" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  return sLit

def dhEv0InpChars : List Char := chars_of_hex_out dhEv0Inp
private theorem dhEv0Inp_eq_hex : dhEv0Inp = Symbolic.BugInjection.hexBytes (str_of_hex_out dhEv0Inp) := rfl
private theorem dhEv0InpStr_eq : (str_of_hex_out dhEv0Inp) = String.ofList dhEv0InpChars := rfl
def dhEv0InpFast : HwBytes := Symbolic.BugInjection.hexBytes.go hexDigit dhEv0InpChars
theorem dhEv0_inp_eq : dhEv0.input = dhEv0InpFast := by
  change dhEv0Inp = Symbolic.BugInjection.hexBytes.go hexDigit dhEv0InpChars
  rw [dhEv0Inp_eq_hex, dhEv0InpStr_eq, hexBytes_ofList]

def dhEv0CoinsChars : List Char := chars_of_hex_out dhEv0Coins
private theorem dhEv0Coins_eq_hex : dhEv0Coins = Symbolic.BugInjection.hexBytes (str_of_hex_out dhEv0Coins) := rfl
private theorem dhEv0CoinsStr_eq : (str_of_hex_out dhEv0Coins) = String.ofList dhEv0CoinsChars := rfl
def dhEv0CoinsFast : HwBytes := Symbolic.BugInjection.hexBytes.go hexDigit dhEv0CoinsChars
theorem dhEv0_coins_eq : dhEv0.coins = dhEv0CoinsFast := by
  change dhEv0Coins = Symbolic.BugInjection.hexBytes.go hexDigit dhEv0CoinsChars
  rw [dhEv0Coins_eq_hex, dhEv0CoinsStr_eq, hexBytes_ofList]

def dhEv1InpChars : List Char := chars_of_hex_out dhEv1Inp
private theorem dhEv1Inp_eq_hex : dhEv1Inp = Symbolic.BugInjection.hexBytes (str_of_hex_out dhEv1Inp) := rfl
private theorem dhEv1InpStr_eq : (str_of_hex_out dhEv1Inp) = String.ofList dhEv1InpChars := rfl
def dhEv1InpFast : HwBytes := Symbolic.BugInjection.hexBytes.go hexDigit dhEv1InpChars
theorem dhEv1_inp_eq : dhEv1.input = dhEv1InpFast := by
  change dhEv1Inp = Symbolic.BugInjection.hexBytes.go hexDigit dhEv1InpChars
  rw [dhEv1Inp_eq_hex, dhEv1InpStr_eq, hexBytes_ofList]

def dhEv1CoinsChars : List Char := chars_of_hex_out dhEv1Coins
private theorem dhEv1Coins_eq_hex : dhEv1Coins = Symbolic.BugInjection.hexBytes (str_of_hex_out dhEv1Coins) := rfl
private theorem dhEv1CoinsStr_eq : (str_of_hex_out dhEv1Coins) = String.ofList dhEv1CoinsChars := rfl
def dhEv1CoinsFast : HwBytes := Symbolic.BugInjection.hexBytes.go hexDigit dhEv1CoinsChars
theorem dhEv1_coins_eq : dhEv1.coins = dhEv1CoinsFast := by
  change dhEv1Coins = Symbolic.BugInjection.hexBytes.go hexDigit dhEv1CoinsChars
  rw [dhEv1Coins_eq_hex, dhEv1CoinsStr_eq, hexBytes_ofList]

def dhEv1OutChars : List Char := chars_of_hex_out dhEv1Out
private theorem dhEv1Out_eq_hex : dhEv1Out = Symbolic.BugInjection.hexBytes (str_of_hex_out dhEv1Out) := rfl
private theorem dhEv1OutStr_eq : (str_of_hex_out dhEv1Out) = String.ofList dhEv1OutChars := rfl
def dhEv1OutFast : HwBytes := Symbolic.BugInjection.hexBytes.go hexDigit dhEv1OutChars
theorem dhEv1Out_eq_fast : dhEv1Out = dhEv1OutFast := by
  change dhEv1Out = Symbolic.BugInjection.hexBytes.go hexDigit dhEv1OutChars
  rw [dhEv1Out_eq_hex, dhEv1OutStr_eq, hexBytes_ofList]

theorem dhEv1_exit_eq : dhEv1.exit = some (0, dhEv1OutFast) := by
  rw [← dhEv1Out_eq_fast]; rfl

theorem dhEv2_inp_eq : dhEv2.input = dhEv1OutFast := by
  change dhEv1Out = dhEv1OutFast; exact dhEv1Out_eq_fast

theorem dhEv2_inp_cons : dhEv2.input = wirePrekeyTag :: dhEv1OutFast.tail := by
  rw [dhEv2_inp_eq]; decide +kernel

theorem dhEv1OutFast_parses : (parsePreKeyWire dhEv1OutFast).isSome = true := by
  decide +kernel

def dhP0 : PreKeyFields := (parsePreKeyWire dhEv1OutFast).get dhEv1OutFast_parses

theorem parse_dhEv1OutFast : parsePreKeyWire dhEv1OutFast = some dhP0 :=
  (Option.some_get dhEv1OutFast_parses).symm

theorem parse_dhEv2_input : parsePreKeyWire dhEv2.input = some dhP0 := by
  rw [dhEv2_inp_eq]; exact parse_dhEv1OutFast

theorem parse_dhEv2_cons : parsePreKeyWire (wirePrekeyTag :: dhEv1OutFast.tail) = some dhP0 := by
  rw [← dhEv2_inp_cons]; exact parse_dhEv2_input

theorem dhEv1OutFast_lt : dhEv1OutFast.length < 2 ^ 63 := by decide +kernel
theorem dhEv1InpFast_eq_pt0 : dhEv1InpFast = dhAesPt0 := by decide +kernel
theorem dhEv1CoinsFast_len : dhEv1CoinsFast.length = 64 := by decide +kernel
theorem dhP0_version : dhP0.version = 4 := by decide +kernel
theorem dhP0_preKeyId : dhP0.preKeyId = none := by decide +kernel
theorem dhP0_spkId : dhP0.signedPreKeyId = 7 := by decide +kernel
theorem dhP0_kpkId : dhP0.kyberPreKeyId = some 9 := by decide +kernel
theorem dhP0_baseKey : dhP0.baseKey = 0x05#8 :: bytesOf ekId := by decide +kernel
theorem dhP0_identityKey : dhP0.identityKey = 0x05#8 :: bytesOf pk0Id := by decide +kernel
theorem dhP0_kyberCt : dhP0.kyberCiphertext = some (0x08#8 :: bytesOf ctKemId) := by decide +kernel
theorem dhP0_pqRatchet : dhP0.inner.pqRatchet = bytesOf pqMsg0Id := by decide +kernel
theorem dhP0_ciphertext : dhP0.inner.ciphertext = bytesOf ct0Id := by decide +kernel
theorem dhP0_counter : dhP0.inner.counter = 0 := by decide +kernel
theorem dhP0_prevCounter : dhP0.inner.previousCounter = 0 := by decide +kernel
theorem dhP0_msg_eq : dhP0.message = bytesOf wmac0Id := by decide +kernel
theorem dhP0_mac_drop : dhP0.message.drop (dhP0.message.length - 8) = bytesOf mac0Id := by
  decide +kernel
theorem dhP0_spqrIdx : preKeySpqrIndex dhP0 = 1 := by decide +kernel
theorem dhP0_innerCanonical : InnerWireCanonical dhP0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

theorem dhEv0_cmd : dhEv0.cmd = .init ⟨DY.Libsignal.Composed.Refinement.Cli.bobUuid, 1⟩ "bundle" := rfl
theorem dhEv1_cmd : dhEv1.cmd = .send ⟨DY.Libsignal.Composed.Refinement.Cli.bobUuid, 1⟩ := rfl

/-! ## 2. Setup Normalization (`r` vs `r0 := mkRecords false`) -/

abbrev r0 : ProtocolSetup := mkRecords false

theorem setupTrace_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupTrace r = setupTrace r0 := by
  unfold setupTrace r0 mkRecords; rw [ha, hb, hopk]

theorem setupTrace_eq_t4 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupTrace r = HonestSession.t4 := by
  rw [setupTrace_eq_r0 ha hb hopk, setupTrace_false_eq]

theorem setupRandoms_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupRandoms r = setupRandoms r0 := by
  unfold setupRandoms; rw [setupTrace_eq_r0 ha hb hopk]

theorem setupRandomsAt_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupRandomsAt r = setupRandomsAt r0 := by
  unfold setupRandomsAt; rw [setupTrace_eq_r0 ha hb hopk]

theorem setupSecret_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (k : Nat) :
    setupSecret r k = setupSecret r0 k := by
  unfold setupSecret; rw [setupRandoms_eq_r0 ha hb hopk]

theorem setupPublic_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (k : Nat) :
    setupPublic r k = setupPublic r0 k := by
  unfold setupPublic DY.Libsignal.Composed.Refinement.setupSent
  rw [setupTrace_eq_r0 ha hb hopk]

theorem runTrace_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (ss : List Step) :
    runTrace r ss = runTrace r0 ss := by
  unfold runTrace; rw [setupTrace_eq_r0 ha hb hopk]

theorem storedStates_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (tr : ExecTrace) :
    storedStates r tr = storedStates r0 tr := by
  unfold storedStates; rw [setupTrace_eq_r0 ha hb hopk]

theorem honestSaltsOf_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (ss : List Step) :
    honestSaltsOf r ss = honestSaltsOf r0 ss := by
  unfold honestSaltsOf; rw [setupTrace_eq_r0 ha hb hopk]

theorem stepsStateFaithful_iff_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (ss : List Step) :
    DY.Libsignal.Composed.Refinement.StepsStateFaithful r ss ↔
      DY.Libsignal.Composed.Refinement.StepsStateFaithful r0 ss := by
  unfold DY.Libsignal.Composed.Refinement.StepsStateFaithful
  simp only [runTrace_eq_r0 ha hb hopk]

theorem modelRunWF_iff_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (ss : List Step) :
    ModelRunWF r ss ↔ ModelRunWF r0 ss := by
  have hr0 : r0.withOpk = false := rfl
  unfold ModelRunWF
  rw [setupRandoms_eq_r0 ha hb hopk, setupTrace_eq_r0 ha hb hopk, hopk, hr0,
      stepsStateFaithful_iff_r0 ha hb hopk]

theorem bobTrials_dhP0_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (tr tr' : ExecTrace) (x : PreKeyRep) (msg : TRSignalMsg) :
    bobTrials r tr dhP0 x msg = bobTrials r0 tr' dhP0 x msg := by
  unfold bobTrials DY.Libsignal.Composed.Refinement.ProtocolSetup.ikAPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqskSecTerm
  rw [dhP0_preKeyId]
  dsimp only [Option.all]
  rw [setupSecret_eq_r0 ha hb hopk 1,
      setupSecret_eq_r0 ha hb hopk 2,
      setupSecret_eq_r0 ha hb hopk 4,
      setupPublic_eq_r0 ha hb hopk 0,
      setupPublic_eq_r0 ha hb hopk 2]

/-! ## 3. Concrete String Literal Equations Matching `RecvDagData` -/

theorem ofByteArray_pqxdhLabel :
    ofByteArray "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8 = bytesOf pqxdhLblId := by
  unfold ofByteArray
  rw [String.toUTF8_eq_toByteArray,
      ← String.ofList_toList (s := "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"),
      String.toByteArray_ofList]
  decide +kernel

theorem ofByteArray_whisperRatchet :
    ofByteArray "WhisperRatchet".toUTF8 = bytesOf wrLblId := by
  unfold ofByteArray
  rw [String.toUTF8_eq_toByteArray,
      ← String.ofList_toList (s := "WhisperRatchet"),
      String.toByteArray_ofList]
  decide +kernel

theorem ofByteArray_whisperMsgKeys :
    ofByteArray "WhisperMessageKeys".toUTF8 = bytesOf wmkLblId := by
  unfold ofByteArray
  rw [String.toUTF8_eq_toByteArray,
      ← String.ofList_toList (s := "WhisperMessageKeys"),
      String.toByteArray_ofList]
  decide +kernel

theorem ofByteArray_alice :
    ofByteArray "alice".toUTF8 = bytesOf aliceLitId := by
  unfold ofByteArray
  rw [String.toUTF8_eq_toByteArray,
      ← String.ofList_toList (s := "alice"),
      String.toByteArray_ofList]
  decide +kernel

theorem ofByteArray_bob :
    ofByteArray "bob".toUTF8 = bytesOf bobLitId := by
  unfold ofByteArray
  rw [String.toUTF8_eq_toByteArray,
      ← String.ofList_toList (s := "bob"),
      String.toByteArray_ofList]
  decide +kernel

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins
