/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import BugInjection.Mutants.Synthetic.Bug08.Witness
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhSessionModel
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Concrete Trace Events and Fast Byte Constants for `EvictedChainSkippedKeyCli`

Defines fast `leBytes` byte constants for every input, coin tape, wire message, and body in
`EvictedChainSkippedKeyCli.trace` (`Calls 0..24`), proves exact `hexBytes` equalities without kernel
string reduction blowup, and exports the structured event list `evEvents` equal to `trace` by `rfl`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoVerification.E2E (wirePrekey wireWhisper)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement (leBytes)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (hexBytes)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli (trace)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

/-! ## Fast Hex Conversion Infrastructure -/

@[expose] def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

private theorem hexBytes_ofList (cs : List Char) :
    hexBytes (String.ofList cs) = hexBytes.go hexDigit cs := by
  unfold hexBytes hexDigit
  rw [String.toList_ofList]

attribute [local irreducible] Symbolic.BugInjection.hexBytes

local elab "chars_of_hex_ev" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let sLit ← Lean.Meta.whnf eWhnf.getAppArgs[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

local elab "str_of_hex_ev" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  Lean.Meta.whnf eWhnf.getAppArgs[0]!

/-! ## Raw Witness Event Projections & Trace Equality -/

@[expose] def peerAddrBob : CryptoVerification.SignalSession.Address :=
  ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩

@[expose] def peerAddrAlice : CryptoVerification.SignalSession.Address :=
  ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩

@[expose] def bun0Raw : HwBytes :=
  match trace with
  | .run ev :: _ => ev.input
  | _ => []

@[expose] def coins0Raw : HwBytes :=
  match trace with
  | .run ev :: _ => ev.coins
  | _ => []

@[expose] def out0Raw : HwBytes :=
  match trace with
  | .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def pt1Raw : HwBytes :=
  match trace with
  | _ :: .run ev :: _ => ev.input
  | _ => []

@[expose] def coins1Raw : HwBytes :=
  match trace with
  | _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def out1Raw : HwBytes :=
  match trace with
  | _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def pt2Raw : HwBytes :=
  match trace with
  | _ :: _ :: .run ev :: _ => ev.input
  | _ => []

@[expose] def coins2Raw : HwBytes :=
  match trace with
  | _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def out2Raw : HwBytes :=
  match trace with
  | _ :: _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def coins3Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def pt4Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: .run ev :: _ => ev.input
  | _ => []

@[expose] def coins4Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def out4Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def coins5Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def pt6Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.input
  | _ => []

@[expose] def coins6Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def out6Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def coins7Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def pt8Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.input
  | _ => []

@[expose] def coins8Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def out8Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def coins9Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def pt10Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.input
  | _ => []

@[expose] def coins10Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def out10Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def coins11Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def pt12Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.input
  | _ => []

@[expose] def coins12Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def out12Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def coins13Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def pt14Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.input
  | _ => []

@[expose] def coins14Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def out14Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def coins15Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def pt16Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.input
  | _ => []

@[expose] def coins16Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def out16Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def coins17Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def pt18Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.input
  | _ => []

@[expose] def coins18Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def out18Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def coins19Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def pt20Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.input
  | _ => []

@[expose] def coins20Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def out20Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def coins21Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def pt22Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.input
  | _ => []

@[expose] def coins22Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def out22Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def coins23Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def coins24Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def ev0 : RunEvent :=
  { party := "alice", cmd := .init peerAddrBob "bundle",
    input := bun0Raw, coins := coins0Raw, exit := some (0, out0Raw) }

@[expose] def ev1 : RunEvent :=
  { party := "alice", cmd := .send peerAddrBob,
    input := pt1Raw, coins := coins1Raw, exit := some (0, out1Raw) }

@[expose] def ev2 : RunEvent :=
  { party := "alice", cmd := .send peerAddrBob,
    input := pt2Raw, coins := coins2Raw, exit := some (0, out2Raw) }

@[expose] def ev3 : RunEvent :=
  { party := "bob", cmd := .recv peerAddrAlice,
    input := out2Raw, coins := coins3Raw, exit := some (0, pt2Raw) }

@[expose] def ev4 : RunEvent :=
  { party := "bob", cmd := .send peerAddrAlice,
    input := pt4Raw, coins := coins4Raw, exit := some (0, out4Raw) }

@[expose] def ev5 : RunEvent :=
  { party := "alice", cmd := .recv peerAddrBob,
    input := out4Raw, coins := coins5Raw, exit := some (0, pt4Raw) }

@[expose] def ev6 : RunEvent :=
  { party := "alice", cmd := .send peerAddrBob,
    input := pt6Raw, coins := coins6Raw, exit := some (0, out6Raw) }

@[expose] def ev7 : RunEvent :=
  { party := "bob", cmd := .recv peerAddrAlice,
    input := out6Raw, coins := coins7Raw, exit := some (0, pt6Raw) }

@[expose] def ev8 : RunEvent :=
  { party := "bob", cmd := .send peerAddrAlice,
    input := pt8Raw, coins := coins8Raw, exit := some (0, out8Raw) }

@[expose] def ev9 : RunEvent :=
  { party := "alice", cmd := .recv peerAddrBob,
    input := out8Raw, coins := coins9Raw, exit := some (0, pt8Raw) }

@[expose] def ev10 : RunEvent :=
  { party := "alice", cmd := .send peerAddrBob,
    input := pt10Raw, coins := coins10Raw, exit := some (0, out10Raw) }

@[expose] def ev11 : RunEvent :=
  { party := "bob", cmd := .recv peerAddrAlice,
    input := out10Raw, coins := coins11Raw, exit := some (0, pt10Raw) }

@[expose] def ev12 : RunEvent :=
  { party := "bob", cmd := .send peerAddrAlice,
    input := pt12Raw, coins := coins12Raw, exit := some (0, out12Raw) }

@[expose] def ev13 : RunEvent :=
  { party := "alice", cmd := .recv peerAddrBob,
    input := out12Raw, coins := coins13Raw, exit := some (0, pt12Raw) }

@[expose] def ev14 : RunEvent :=
  { party := "alice", cmd := .send peerAddrBob,
    input := pt14Raw, coins := coins14Raw, exit := some (0, out14Raw) }

@[expose] def ev15 : RunEvent :=
  { party := "bob", cmd := .recv peerAddrAlice,
    input := out14Raw, coins := coins15Raw, exit := some (0, pt14Raw) }

@[expose] def ev16 : RunEvent :=
  { party := "bob", cmd := .send peerAddrAlice,
    input := pt16Raw, coins := coins16Raw, exit := some (0, out16Raw) }

@[expose] def ev17 : RunEvent :=
  { party := "alice", cmd := .recv peerAddrBob,
    input := out16Raw, coins := coins17Raw, exit := some (0, pt16Raw) }

@[expose] def ev18 : RunEvent :=
  { party := "alice", cmd := .send peerAddrBob,
    input := pt18Raw, coins := coins18Raw, exit := some (0, out18Raw) }

@[expose] def ev19 : RunEvent :=
  { party := "bob", cmd := .recv peerAddrAlice,
    input := out18Raw, coins := coins19Raw, exit := some (0, pt18Raw) }

@[expose] def ev20 : RunEvent :=
  { party := "bob", cmd := .send peerAddrAlice,
    input := pt20Raw, coins := coins20Raw, exit := some (0, out20Raw) }

@[expose] def ev21 : RunEvent :=
  { party := "alice", cmd := .recv peerAddrBob,
    input := out20Raw, coins := coins21Raw, exit := some (0, pt20Raw) }

@[expose] def ev22 : RunEvent :=
  { party := "alice", cmd := .send peerAddrBob,
    input := pt22Raw, coins := coins22Raw, exit := some (0, out22Raw) }

@[expose] def ev23 : RunEvent :=
  { party := "bob", cmd := .recv peerAddrAlice,
    input := out22Raw, coins := coins23Raw, exit := some (0, pt22Raw) }

@[expose] def ev24 : RunEvent :=
  { party := "bob", cmd := .recv peerAddrAlice,
    input := out1Raw, coins := coins24Raw, exit := some (0, pt1Raw) }

@[expose] def evEvents : List CliEvent :=
  [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4, .run ev5, .run ev6, .run ev7, .run ev8, .run ev9, .run ev10, .run ev11, .run ev12, .run ev13, .run ev14, .run ev15, .run ev16, .run ev17, .run ev18, .run ev19, .run ev20, .run ev21, .run ev22, .run ev23, .run ev24]

theorem evEvents_eq : evEvents = trace := rfl

/-! ## Fast `leBytes` Constants & Raw-to-Fast Bridges -/

@[expose] def bun0Bytes : HwBytes := leBytes 1813 0x627fac8bff0348b0c032b515e585e882aa28244c58ceadfb6f2c8876f3506df7050575a2a18d250abc139a223a67c035f2662ca6f6beb211de1200671c8323fe325df9a41280bb4aba6ad40bf0575cb612f816e75b9f8efe23a88f6b6bb02019c7089f6a44a4192619751ad2bfbd97786f69f870782bc1437a1c5432910070899f9861bf6442bfc650aa3795797e2ae2460699a71a2d491830adf1bfc435559d0a393bdae80abce052688e0c0a6c59369137d6287b5c4c6a89e40905fcafa29b87755e722bb9454a7b8759136f0ba9ac38fca225ed0ea618a542e67c35e81a5b8776129d5867eaca617f82831c8509b6b48b5d013b90b2d4526ad80faa8b4c32c79c6ab01db989b7706bc215a6e4cc84ed2339dc481a861d83cb1beb82cf21bf7ba1cf422cd8b829089cc54b9a34028b04df24c90fbf6a96506c8d03925e55ab4f99397236f9f13462c5cf26bf8d90f7c6407062aaa082527cc4e2031758b92765d2a57551892968adfa5d113c72955a02c9333955072fcd8bb835e2e814d4161349cb6c92475de6b980874e796a339ff66058e32cbca8f390b76f3be9cb637c8622ac2a8ed8a18f5386c95133c3b9206bd64e5913464220f1410af120141c42907303f1e61287d43ee913ab868c38738a3b08c15ebc9141fba83f78f3a64451626adfc966c7af03b1bddbaa77d4a4cb252a06c8eba6e8734a2c0bcdaa2c2782d959e236a396b93e2ba14769485b3bd1bf623725870fc3f6a886933d0e43105f87478db30f31dce0af1541a764100ce5b292303e74766957a28e4bd4a45140844254387eeaac3402acc1fc2f58325a3f50ff1e173686511712e3db626631bbb1fbb58cb3929287cada9d4773d155344a15c4ed60990e5a9a326ff17952265ba293a88646d922998fb7baf8b868dd24f850118bffca0c889d56de0751538c665fac0688282bd6ae80051e59ed5a1b4da525994561f9632c0b02468db5ab480cf3fabfec860d0b4250316d723bc84b2693183bb53a3ca2ce378b79813c3588b2b74344660a1a6b9c5c3d27f77c03a41615c686c99b2e78070f841650624110b688318c561cc03ac65ba3a1419a60bb58b451997c50ea1b2ab32899d86a80b510632f64191316134c2ac46f8fe4fc61141baf92864942356a358f7002b27a96f92a14e59ffca5cb3bdb02ac9b9292ec6fb24c42922216bca5a8865d77bbc05f09486459929897b3bf3ac17070d697807e7915582289de265787ad287a2828329e21bda629ad15d7922879a68c88ccbb69a9107a5fcdb27119170540e469aae1f64149f08f86c14b666294941578b8a6674bdd5926b996d7410df6bea443c2a4c10ec161ca954009ac0b931626283a69834ae15542267744f4e85ecad5ad695f90f23a0016474f6561892125982c6021f7857c60ae534cb79e2941c80642aeb2fe257a69c6126326a5a58fa58d1157f2cf7a8a5d1cb98cc7e55c1637b33b917d8b7774b367cae5f54a645e260327adb5bc3155a00c555174b68005256b52263bb6a7dc2c5c7e29c3e91f346534f1e3387688520100ab94e333f06c7468707be0bc32d783579018ce60c03346052b86523b19becd6a0cba09f14381d235217045a448b637e501b48872f3c5625c3e644282b430b18198c130e1a22cec8e7a9c6133605649550532b33111e34ec8dbd550c8611b7c9816da026ac53e856772b789b80828a281641e7430986e12969e746159539ca0b68a53ab460952ef9423ad05e77a74e9cf52582d3b07837566be4fc8527e3b2414e41b84857148416e974962c7864db3116a3a52b21e5c7e227ae749f09bb981aca30aa58716c30061d0620904b5618c7991f0c025ec2f31d8b8576c072172295c6d20a4d290e5586cfca61508af37450f5e55c2a4167358f5327d02f1260b27113b0abc5922b1e4718736dcb4845f56e44b2bf58c35198d74819e40785223f0352ed8dc2bb2061224864f9b2833ac09ca25ac09c7b31a7c9b9f28a87c9367bf96e5117bd96d8a748db2ed84c0eda8768c3de01670c1879d215cbb5c710dea5c6efc78a143476465e614597d37e7744622aeb4d743b5f04711171f1e02d666665d7c67985518fe27475a1725cb2194e7856aef7236acb84cb6668960a5dc9a5d7a5ea2118da6c0bc1493522078fb7431206e116f78072d436c174ddcd75acafe7df6a53bf915786a4eb371a13bfba99f505c7ac2a7458303919715aa6432c259a4235c3476c9ed682ad40790646b72afb4a83442745374f7a1a1e69d8238969dc46267f23b7cf184cde0e9a5e6e9b6379399711f1b102ac3fab372a617bc50b981a8d760c988bc0c015864930e73a808000000090ac1aa990a4cbd3b772e51b1e8e2656d9df2297ff1af29c98244a78c3fcfea64689653e280aa7564f9a4f48fd1437cb87e75435627bb9c96abc674fb9158bd691814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b605000000070000000000000000000000000000000000000000000000000000000000000000000000000000000008ae
private def bun0Chars : List Char := chars_of_hex_ev bun0Raw
private theorem bun0Raw_eq_hex : bun0Raw = hexBytes (str_of_hex_ev bun0Raw) := rfl
private theorem bun0Str_eq : (str_of_hex_ev bun0Raw) = String.ofList bun0Chars := rfl
set_option maxRecDepth 4000000 in
private theorem bun0Go_eq : hexBytes.go hexDigit bun0Chars = bun0Bytes := by rfl_kernel
theorem bun0Raw_eq : bun0Raw = bun0Bytes := by
  rw [bun0Raw_eq_hex, bun0Str_eq, hexBytes_ofList, bun0Go_eq]

@[expose] def coins0Bytes : HwBytes := leBytes 192 0x26964f30e299608354c3ce2401e61e48206f8f36b8468efae8fb77c01904264ab2daea269c83cedb4f7616bca4c120c0a7f0fd3fbac816d142a87c8c5ca00e06194c2f1c9d341dfcb87821080bc6a13f41633107a522561e2ee31e14080ac5d5bd7a37ba2d11d2f43afbc79de71abd84347a2a84d8fe373f947abafc34fa96431f2a1aa46a997f38cc8b043bffce0a32afdd5412d90a34e6f2508b05e31013059ebeb27d522a4e8b1b9ec6ebbda97281992ffac69a7acd4c118e846ea93bc949
private def coins0Chars : List Char := chars_of_hex_ev coins0Raw
private theorem coins0Raw_eq_hex : coins0Raw = hexBytes (str_of_hex_ev coins0Raw) := rfl
private theorem coins0Str_eq : (str_of_hex_ev coins0Raw) = String.ofList coins0Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins0Go_eq : hexBytes.go hexDigit coins0Chars = coins0Bytes := by rfl_kernel
theorem coins0Raw_eq : coins0Raw = coins0Bytes := by
  rw [coins0Raw_eq_hex, coins0Str_eq, hexBytes_ofList, coins0Go_eq]

@[expose] def out0Bytes : HwBytes := []
private def out0Chars : List Char := chars_of_hex_ev out0Raw
private theorem out0Raw_eq_hex : out0Raw = hexBytes (str_of_hex_ev out0Raw) := rfl
private theorem out0Str_eq : (str_of_hex_ev out0Raw) = String.ofList out0Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out0Go_eq : hexBytes.go hexDigit out0Chars = out0Bytes := by rfl_kernel
theorem out0Raw_eq : out0Raw = out0Bytes := by
  rw [out0Raw_eq_hex, out0Str_eq, hexBytes_ofList, out0Go_eq]

@[expose] def pt1Bytes : HwBytes := leBytes 6 0x302d70696b73
private def pt1Chars : List Char := chars_of_hex_ev pt1Raw
private theorem pt1Raw_eq_hex : pt1Raw = hexBytes (str_of_hex_ev pt1Raw) := rfl
private theorem pt1Str_eq : (str_of_hex_ev pt1Raw) = String.ofList pt1Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt1Go_eq : hexBytes.go hexDigit pt1Chars = pt1Bytes := by rfl_kernel
theorem pt1Raw_eq : pt1Raw = pt1Bytes := by
  rw [pt1Raw_eq_hex, pt1Str_eq, hexBytes_ofList, pt1Go_eq]

@[expose] def coins1Bytes : HwBytes := leBytes 64 0xd29f4b1ebb34c5fb9a88a065d0c64af252f6b36390ab32da16b3db3cf2c0f2e13e0edf525b5b21aa9072c613b3758df356802ad08725469c98b873b9461f2523
private def coins1Chars : List Char := chars_of_hex_ev coins1Raw
private theorem coins1Raw_eq_hex : coins1Raw = hexBytes (str_of_hex_ev coins1Raw) := rfl
private theorem coins1Str_eq : (str_of_hex_ev coins1Raw) = String.ofList coins1Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins1Go_eq : hexBytes.go hexDigit coins1Chars = coins1Bytes := by rfl_kernel
theorem coins1Raw_eq : coins1Raw = coins1Bytes := by
  rw [coins1Raw_eq_hex, coins1Str_eq, hexBytes_ofList, coins1Go_eq]

@[expose] def out1Bytes : HwBytes := leBytes 1797 0xb42a96dfc7a8a6d25abee582e4b78cea7fadac372a1824a1e626760fe6ff6c9e34b2c6f03cb0501a903a303f516d73b2db2a00072963704437743abdce9db0dc84fd0ba040ec002e7baf168e128381ea90c450e953c86ccb291155d636cbd1b560de601ba52819dc2272f5e82e1fa3962fb32205351bc1ffdc5466b3db95ac329db4a737713a2b490456ae8fada2e9ba4550f9153fa011cc5d9cd2f0a3bf536fedf72c797f8f0582d2a1dd5cec9691a837e7d5f74e8993b8126331de8288bb54d6f29b2bd3ac0fc96ce62e013b07ea8cf6796c7b526ed61f4eadc6d9672a5c71b5b4d1e69d374456f3b914a23a0c58ddc2e0cfdb434ca164fa8928d637d9434e9f4a19a7d57785ee084ca2d9350115ec2a56fdfe5e6e4d36c992a9ff42598279e32cda1c5b345c77f6fcace6d3c05989c16443b0198a4430dd5f2201b6bc024ce4abf131369ed8e983942e19e39930ed26ed7c7461c962453cfa647e37c58b7a72730db8a5d60dd8a2a9afb3beb9bacf4657b7926aac6e524367ebee8716bcb68cace7e857b472fa59325e7df90a65f75ed132b5c410b80565daf1cbd26ef53ef459de28227ec0500ff994facb3e97925f187e902475c8b0b4deac39a887024e09c951dd07b1c8ec6f88b457144b6711f37789a0800cd689d2bbf117ca9302a01824d436c19bf7ca05c27d5ecb8d535098fcb6bcd1ec09d1fa58c0dc810cc9b53238d8d89ad152c4059e12095b07977a07b68006c97255d442475b5491d0497885d69dbcf3b1b4545c8e767e26e87f270d0aed90e54e267d0b4c48ca1090e437135bdaddea439d7d0fa04c446d4d45b5f11cae388f7956e01edc102b0766384ebd775eb816a5a9ac26143ec6c849ef7931ab44c83ea3d47dc0f0f06893f8e344aec2387347f66b1a7a2887f6c608721283f1778bc2bebc1a2347ddb961ec2c4d198f4c9516f05b7b570a4bce3fd8a2ddf5e5fecca255f209c0e5bea962fdceff96dbb7a8e8fad916f9058e4ce958339f95ed69432f6e4a3a9d33bf35b03b59cb896782b88bff16e27c11311ec4c006a58b8c1532bb525a72a3b7dc90e757c1b01647ac36b866bad55fa2f0da38a0139d21f079be85160334fdac98bdfeb68871e35213db43035f7ba38a456b0e29841ac3d4ced36c5f0b184b1fb44c3dd2993bb179ed6108d317bcf62d556c1366f797a44bd7d1b2585dd9fce77b25f32fc4ab1b1fa46b7ff2bc5adb73a0fbef2a60c09d3fdea2b1a5ed88b6da60c3bd3b2be0c331e6ce080835561884cf82745d1265b3d8a0d5726292c1d4191ae51ed8bf94125accd3aaf8fdde3a34218457bc05916295707c07e299a86856ec3fd6d30c73d709e4c5dd70dda07c29998c03f726117b5ec13279b904e3b715faf9761744f292833392fd0950fc7b2e6308e08fcabe7d852440067aa9dc4da1e2c3e5342580fd96a8a9c7b30bac80c5a4902989a7399a01da490bbc70b48f02fc3d11d9416c4e46eb691e2c663138cd576cc79ac8d5adf247b36b6cd9e5e8a04c374ca8cecb14159a294b149a6401eb19a4def3c4a0f66c4ac306b91292c477fabb4e282cdf2edb540ce09c61bf7f134f2ceaf617bc03fe047b4d5fe42bc7486bc2dd43e98e0d4baea36a4cbc16ff724df76ef4adaec83fde1d7001aad07b7ce3ce98a5829dc13f22f44c152cd6cb6245aefc3d7e2764bf795c64a1959fb6445c00293fd380ea76a052840184a2bb786a83f260b3ae9a4a32bda75fa24bdb4130d8c1ddd36f948b548557852eb7890f1194eb5d1e929a57c0d304666e3909429b4d2eb1eb5040febd7e88c7d16695fa45af26587a82e36f7655a39190bdde536d501169a29df89e38ad467374b25201a1057d2dfb2ff41261c1c039138ec8a41b1b80d7dcfd525bb84e94a1f126a5010f04414c22c107f7de161d2e7390cb291c163285dd4d816fb137d8c1887007fb458eee73beecd9289453829e6869b6e4240a18c5334ba3f64144ed7b58ac1cdbf6ddef93aa64ce716c130cb6419e10a0a1b38b07cb4ab66348a7f03624ee33ebcb3cb81b4cbf9204b7f6ac5edb9a2bfd8b27f8d037534f41a994293a1aa2a1fe72c59e9f45af08afcb7f995a36e1ea386abd57873249e8a85374526a9ddd5bf2b94d5813d9792c1fac610337404fe8b49af34604b0c177ad64ea0b19c5cf3f96a292dce6860e598e3a06d184059f6ef89cb80872c8e4080ca1420938073008d728dd443eccbcfae66001f6e5d4c3b2a10f8e9d4c8b7a102f3e5d00016b5a4f3e2d1c0b9a5f4e4d3b2e1c6f8a0024320b8cdd0fe997174ce780528bf9ecc13020f000fc44144b1638e063bc8c1218a50001010101252a9e7a06d29250e3a2674e9f20473de0bc1022001800103fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b05210a44018f223c01432d659f6956d79efdb84cf363bd3effef89cb39f4513184d598b479f75a05211a4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab0521124403
private def out1Chars : List Char := chars_of_hex_ev out1Raw
private theorem out1Raw_eq_hex : out1Raw = hexBytes (str_of_hex_ev out1Raw) := rfl
private theorem out1Str_eq : (str_of_hex_ev out1Raw) = String.ofList out1Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out1Go_eq : hexBytes.go hexDigit out1Chars = out1Bytes := by rfl_kernel
theorem out1Raw_eq : out1Raw = out1Bytes := by
  rw [out1Raw_eq_hex, out1Str_eq, hexBytes_ofList, out1Go_eq]

@[expose] def pt2Bytes : HwBytes := leBytes 6 0x312d74696e69
private def pt2Chars : List Char := chars_of_hex_ev pt2Raw
private theorem pt2Raw_eq_hex : pt2Raw = hexBytes (str_of_hex_ev pt2Raw) := rfl
private theorem pt2Str_eq : (str_of_hex_ev pt2Raw) = String.ofList pt2Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt2Go_eq : hexBytes.go hexDigit pt2Chars = pt2Bytes := by rfl_kernel
theorem pt2Raw_eq : pt2Raw = pt2Bytes := by
  rw [pt2Raw_eq_hex, pt2Str_eq, hexBytes_ofList, pt2Go_eq]

@[expose] def coins2Bytes : HwBytes := leBytes 64 0x93be3b938e1c1bdc84ab9a4b668286edb5e044ad5e685c2894166463ea1f01b2dc7f85979eaf14f7fb49936bd882f71348114868c9e6902973986d357f2a7e27
private def coins2Chars : List Char := chars_of_hex_ev coins2Raw
private theorem coins2Raw_eq_hex : coins2Raw = hexBytes (str_of_hex_ev coins2Raw) := rfl
private theorem coins2Str_eq : (str_of_hex_ev coins2Raw) = String.ofList coins2Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins2Go_eq : hexBytes.go hexDigit coins2Chars = coins2Bytes := by rfl_kernel
theorem coins2Raw_eq : coins2Raw = coins2Bytes := by
  rw [coins2Raw_eq_hex, coins2Str_eq, hexBytes_ofList, coins2Go_eq]

@[expose] def out2Bytes : HwBytes := leBytes 1797 0xb42a96dfc7a8a6d25abee582e4b78cea7fadac372a1824a1e626760fe6ff6c9e34b2c6f03cb0501a903a303f516d73b2db2a00072963704437743abdce9db0dc84fd0ba040ec002e7baf168e128381ea90c450e953c86ccb291155d636cbd1b560de601ba52819dc2272f5e82e1fa3962fb32205351bc1ffdc5466b3db95ac329db4a737713a2b490456ae8fada2e9ba4550f9153fa011cc5d9cd2f0a3bf536fedf72c797f8f0582d2a1dd5cec9691a837e7d5f74e8993b8126331de8288bb54d6f29b2bd3ac0fc96ce62e013b07ea8cf6796c7b526ed61f4eadc6d9672a5c71b5b4d1e69d374456f3b914a23a0c58ddc2e0cfdb434ca164fa8928d637d9434e9f4a19a7d57785ee084ca2d9350115ec2a56fdfe5e6e4d36c992a9ff42598279e32cda1c5b345c77f6fcace6d3c05989c16443b0198a4430dd5f2201b6bc024ce4abf131369ed8e983942e19e39930ed26ed7c7461c962453cfa647e37c58b7a72730db8a5d60dd8a2a9afb3beb9bacf4657b7926aac6e524367ebee8716bcb68cace7e857b472fa59325e7df90a65f75ed132b5c410b80565daf1cbd26ef53ef459de28227ec0500ff994facb3e97925f187e902475c8b0b4deac39a887024e09c951dd07b1c8ec6f88b457144b6711f37789a0800cd689d2bbf117ca9302a01824d436c19bf7ca05c27d5ecb8d535098fcb6bcd1ec09d1fa58c0dc810cc9b53238d8d89ad152c4059e12095b07977a07b68006c97255d442475b5491d0497885d69dbcf3b1b4545c8e767e26e87f270d0aed90e54e267d0b4c48ca1090e437135bdaddea439d7d0fa04c446d4d45b5f11cae388f7956e01edc102b0766384ebd775eb816a5a9ac26143ec6c849ef7931ab44c83ea3d47dc0f0f06893f8e344aec2387347f66b1a7a2887f6c608721283f1778bc2bebc1a2347ddb961ec2c4d198f4c9516f05b7b570a4bce3fd8a2ddf5e5fecca255f209c0e5bea962fdceff96dbb7a8e8fad916f9058e4ce958339f95ed69432f6e4a3a9d33bf35b03b59cb896782b88bff16e27c11311ec4c006a58b8c1532bb525a72a3b7dc90e757c1b01647ac36b866bad55fa2f0da38a0139d21f079be85160334fdac98bdfeb68871e35213db43035f7ba38a456b0e29841ac3d4ced36c5f0b184b1fb44c3dd2993bb179ed6108d317bcf62d556c1366f797a44bd7d1b2585dd9fce77b25f32fc4ab1b1fa46b7ff2bc5adb73a0fbef2a60c09d3fdea2b1a5ed88b6da60c3bd3b2be0c331e6ce080835561884cf82745d1265b3d8a0d5726292c1d4191ae51ed8bf94125accd3aaf8fdde3a34218457bc05916295707c07e299a86856ec3fd6d30c73d709e4c5dd70dda07c29998c03f726117b5ec13279b904e3b715faf9761744f292833392fd0950fc7b2e6308e08fcabe7d852440067aa9dc4da1e2c3e5342580fd96a8a9c7b30bac80c5a4902989a7399a01da490bbc70b48f02fc3d11d9416c4e46eb691e2c663138cd576cc79ac8d5adf247b36b6cd9e5e8a04c374ca8cecb14159a294b149a6401eb19a4def3c4a0f66c4ac306b91292c477fabb4e282cdf2edb540ce09c61bf7f134f2ceaf617bc03fe047b4d5fe42bc7486bc2dd43e98e0d4baea36a4cbc16ff724df76ef4adaec83fde1d7001aad07b7ce3ce98a5829dc13f22f44c152cd6cb6245aefc3d7e2764bf795c64a1959fb6445c00293fd380ea76a052840184a2bb786a83f260b3ae9a4a32bda75fa24bdb4130d8c1ddd36f948b548557852eb7890f1194eb5d1e929a57c0d304666e3909429b4d2eb1eb5040febd7e88c7d16695fa45af26587a82e36f7655a39190bdde536d501169a29df89e38ad467374b25201a1057d2dfb2ff41261c1c039138ec8a41b1b80d7dcfd525bb84e94a1f126a5010f04414c22c107f7de161d2e7390cb291c163285dd4d816fb137d8c1887007fb458eee73beecd9289453829e6869b6e4240a18c5334ba3f64144ed7b58ac1cdbf6ddef93aa64ce716c130cb6419e10a0a1b38b07cb4ab66348a7f03624ee33ebcb3cb81b4cbf9204b7f6ac5edb9a2bfd8b27f8d037534f41a994293a1aa2a1fe72c59e9f45af08afcb7f995a36e1ea386abd57873249e8a85374526a9ddd5bf2b94d5813d9792c1fac610337404fe8b49af34604b0c177ad64ea0b19c5cf3f96a292dce6860e598e3a06d184059f6ef89cb80872c8e4080ca1420938073008d728b54269d7f42fee9001f6e5d4c3b2a10f8e9d4c8b7a102f3e5d00016b5a4f3e2d1c0b9a5f4e4d3b2e1c6f8a0024325ac2f4ce6d5b71c22b23d97cc15fd3dfd708a3bd1e6fbddc7d7cbb0b08bac6000101020101252af9feb1107ca28e6604d0154a873bcc7b1022001801103fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b05210a44018f223c01432d659f6956d79efdb84cf363bd3effef89cb39f4513184d598b479f75a05211a4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab0521124403
private def out2Chars : List Char := chars_of_hex_ev out2Raw
private theorem out2Raw_eq_hex : out2Raw = hexBytes (str_of_hex_ev out2Raw) := rfl
private theorem out2Str_eq : (str_of_hex_ev out2Raw) = String.ofList out2Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out2Go_eq : hexBytes.go hexDigit out2Chars = out2Bytes := by rfl_kernel
theorem out2Raw_eq : out2Raw = out2Bytes := by
  rw [out2Raw_eq_hex, out2Str_eq, hexBytes_ofList, out2Go_eq]

@[expose] def coins3Bytes : HwBytes := leBytes 32 0x57904732f1bc41dd3191d85cef29f61ab333f1de246c0abcddcea107072d8550
private def coins3Chars : List Char := chars_of_hex_ev coins3Raw
private theorem coins3Raw_eq_hex : coins3Raw = hexBytes (str_of_hex_ev coins3Raw) := rfl
private theorem coins3Str_eq : (str_of_hex_ev coins3Raw) = String.ofList coins3Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins3Go_eq : hexBytes.go hexDigit coins3Chars = coins3Bytes := by rfl_kernel
theorem coins3Raw_eq : coins3Raw = coins3Bytes := by
  rw [coins3Raw_eq_hex, coins3Str_eq, hexBytes_ofList, coins3Go_eq]

@[expose] def pt4Bytes : HwBytes := leBytes 2 0x3062
private def pt4Chars : List Char := chars_of_hex_ev pt4Raw
private theorem pt4Raw_eq_hex : pt4Raw = hexBytes (str_of_hex_ev pt4Raw) := rfl
private theorem pt4Str_eq : (str_of_hex_ev pt4Raw) = String.ofList pt4Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt4Go_eq : hexBytes.go hexDigit pt4Chars = pt4Bytes := by rfl_kernel
theorem pt4Raw_eq : pt4Raw = pt4Bytes := by
  rw [pt4Raw_eq_hex, pt4Str_eq, hexBytes_ofList, pt4Go_eq]

@[expose] def coins4Bytes : HwBytes := leBytes 64 0xb566b07a5051aae227ffe176aeafe677e738e134d3d605a0f330876a71be544bb31598a71ae6cb2ceb02128d190795a79a42da916338bef1b32ea039432b9be
private def coins4Chars : List Char := chars_of_hex_ev coins4Raw
private theorem coins4Raw_eq_hex : coins4Raw = hexBytes (str_of_hex_ev coins4Raw) := rfl
private theorem coins4Str_eq : (str_of_hex_ev coins4Raw) = String.ofList coins4Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins4Go_eq : hexBytes.go hexDigit coins4Chars = coins4Bytes := by rfl_kernel
theorem coins4Raw_eq : coins4Raw = coins4Bytes := by
  rw [coins4Raw_eq_hex, coins4Str_eq, hexBytes_ofList, coins4Go_eq]

@[expose] def out4Bytes : HwBytes := leBytes 73 0xdd0f9c2a7b43e7bc00010101042afdcc0bbccbdec4ddc06c5a664b77a8061022001800104a0f460fe301182fc1f6649d265293f6015b9d019228dea3dd6c6dab69c19b0005210a4402
private def out4Chars : List Char := chars_of_hex_ev out4Raw
private theorem out4Raw_eq_hex : out4Raw = hexBytes (str_of_hex_ev out4Raw) := rfl
private theorem out4Str_eq : (str_of_hex_ev out4Raw) = String.ofList out4Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out4Go_eq : hexBytes.go hexDigit out4Chars = out4Bytes := by rfl_kernel
theorem out4Raw_eq : out4Raw = out4Bytes := by
  rw [out4Raw_eq_hex, out4Str_eq, hexBytes_ofList, out4Go_eq]

@[expose] def coins5Bytes : HwBytes := leBytes 32 0x98baa6d6b82ec49a37fe1082ccf397e5d48f29e208dffc4beb01bffe1aa79952
private def coins5Chars : List Char := chars_of_hex_ev coins5Raw
private theorem coins5Raw_eq_hex : coins5Raw = hexBytes (str_of_hex_ev coins5Raw) := rfl
private theorem coins5Str_eq : (str_of_hex_ev coins5Raw) = String.ofList coins5Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins5Go_eq : hexBytes.go hexDigit coins5Chars = coins5Bytes := by rfl_kernel
theorem coins5Raw_eq : coins5Raw = coins5Bytes := by
  rw [coins5Raw_eq_hex, coins5Str_eq, hexBytes_ofList, coins5Go_eq]

@[expose] def pt6Bytes : HwBytes := leBytes 2 0x3161
private def pt6Chars : List Char := chars_of_hex_ev pt6Raw
private theorem pt6Raw_eq_hex : pt6Raw = hexBytes (str_of_hex_ev pt6Raw) := rfl
private theorem pt6Str_eq : (str_of_hex_ev pt6Raw) = String.ofList pt6Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt6Go_eq : hexBytes.go hexDigit pt6Chars = pt6Bytes := by rfl_kernel
theorem pt6Raw_eq : pt6Raw = pt6Bytes := by
  rw [pt6Raw_eq_hex, pt6Str_eq, hexBytes_ofList, pt6Go_eq]

@[expose] def coins6Bytes : HwBytes := leBytes 64 0x4b9a28133892df1f7b87997379d29dc0ea685d600bc24d75ed998f8bfc215a3559e9bde5ee77a98509b438f6c638d372edfb75b8af97ef748e856bd4be8d3701
private def coins6Chars : List Char := chars_of_hex_ev coins6Raw
private theorem coins6Raw_eq_hex : coins6Raw = hexBytes (str_of_hex_ev coins6Raw) := rfl
private theorem coins6Str_eq : (str_of_hex_ev coins6Raw) = String.ofList coins6Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins6Go_eq : hexBytes.go hexDigit coins6Chars = coins6Bytes := by rfl_kernel
theorem coins6Raw_eq : coins6Raw = coins6Bytes := by
  rw [coins6Raw_eq_hex, coins6Str_eq, hexBytes_ofList, coins6Go_eq]

@[expose] def out6Bytes : HwBytes := leBytes 106 0xc1612330ccbf5c3cce849e0a450f61afb64592dc66986e1aee6c76148888a8a1efd5398f9e8f1d380201030101252a4b973d32db9f7ab99d68a15504d9636110220118001031a193d2d1dc63dd261d38fbf84e92cb27fedda510a9f301e2e9f33292755d8b05210a4402
private def out6Chars : List Char := chars_of_hex_ev out6Raw
private theorem out6Raw_eq_hex : out6Raw = hexBytes (str_of_hex_ev out6Raw) := rfl
private theorem out6Str_eq : (str_of_hex_ev out6Raw) = String.ofList out6Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out6Go_eq : hexBytes.go hexDigit out6Chars = out6Bytes := by rfl_kernel
theorem out6Raw_eq : out6Raw = out6Bytes := by
  rw [out6Raw_eq_hex, out6Str_eq, hexBytes_ofList, out6Go_eq]

@[expose] def coins7Bytes : HwBytes := leBytes 32 0xf599def579678f793d17bfa4d0db9d626035fccdadd3d8e4759b35eaf6c2da09
private def coins7Chars : List Char := chars_of_hex_ev coins7Raw
private theorem coins7Raw_eq_hex : coins7Raw = hexBytes (str_of_hex_ev coins7Raw) := rfl
private theorem coins7Str_eq : (str_of_hex_ev coins7Raw) = String.ofList coins7Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins7Go_eq : hexBytes.go hexDigit coins7Chars = coins7Bytes := by rfl_kernel
theorem coins7Raw_eq : coins7Raw = coins7Bytes := by
  rw [coins7Raw_eq_hex, coins7Str_eq, hexBytes_ofList, coins7Go_eq]

@[expose] def pt8Bytes : HwBytes := leBytes 2 0x3162
private def pt8Chars : List Char := chars_of_hex_ev pt8Raw
private theorem pt8Raw_eq_hex : pt8Raw = hexBytes (str_of_hex_ev pt8Raw) := rfl
private theorem pt8Str_eq : (str_of_hex_ev pt8Raw) = String.ofList pt8Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt8Go_eq : hexBytes.go hexDigit pt8Chars = pt8Bytes := by rfl_kernel
theorem pt8Raw_eq : pt8Raw = pt8Bytes := by
  rw [pt8Raw_eq_hex, pt8Str_eq, hexBytes_ofList, pt8Go_eq]

@[expose] def coins8Bytes : HwBytes := leBytes 64 0xefbc8dc10ae678d7ad67c5f5f857b18bc08f226bc0990d9e965daa165eed00f037afc153a54759872d9a4b9c10f09b5f0804c96dfbc9bed6b27cc8d6e48e0aab
private def coins8Chars : List Char := chars_of_hex_ev coins8Raw
private theorem coins8Raw_eq_hex : coins8Raw = hexBytes (str_of_hex_ev coins8Raw) := rfl
private theorem coins8Str_eq : (str_of_hex_ev coins8Raw) = String.ofList coins8Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins8Go_eq : hexBytes.go hexDigit coins8Chars = coins8Bytes := by rfl_kernel
theorem coins8Raw_eq : coins8Raw = coins8Bytes := by
  rw [coins8Raw_eq_hex, coins8Str_eq, hexBytes_ofList, coins8Go_eq]

@[expose] def out8Bytes : HwBytes := leBytes 73 0xef3762d246e7e81e00020101042a9e7737646ce8c7f18168443ed8470ba81022001800102d1ef979d09ad8d12aaf718716a3749d3f803d4692788d23f063c6eac5c77d9b05210a4402
private def out8Chars : List Char := chars_of_hex_ev out8Raw
private theorem out8Raw_eq_hex : out8Raw = hexBytes (str_of_hex_ev out8Raw) := rfl
private theorem out8Str_eq : (str_of_hex_ev out8Raw) = String.ofList out8Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out8Go_eq : hexBytes.go hexDigit out8Chars = out8Bytes := by rfl_kernel
theorem out8Raw_eq : out8Raw = out8Bytes := by
  rw [out8Raw_eq_hex, out8Str_eq, hexBytes_ofList, out8Go_eq]

@[expose] def coins9Bytes : HwBytes := leBytes 32 0x6ca66941f779b6dfd783e5be92f36f357a2c0df73dba180da59759d7ac7ee8af
private def coins9Chars : List Char := chars_of_hex_ev coins9Raw
private theorem coins9Raw_eq_hex : coins9Raw = hexBytes (str_of_hex_ev coins9Raw) := rfl
private theorem coins9Str_eq : (str_of_hex_ev coins9Raw) = String.ofList coins9Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins9Go_eq : hexBytes.go hexDigit coins9Chars = coins9Bytes := by rfl_kernel
theorem coins9Raw_eq : coins9Raw = coins9Bytes := by
  rw [coins9Raw_eq_hex, coins9Str_eq, hexBytes_ofList, coins9Go_eq]

@[expose] def pt10Bytes : HwBytes := leBytes 2 0x3261
private def pt10Chars : List Char := chars_of_hex_ev pt10Raw
private theorem pt10Raw_eq_hex : pt10Raw = hexBytes (str_of_hex_ev pt10Raw) := rfl
private theorem pt10Str_eq : (str_of_hex_ev pt10Raw) = String.ofList pt10Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt10Go_eq : hexBytes.go hexDigit pt10Chars = pt10Bytes := by rfl_kernel
theorem pt10Raw_eq : pt10Raw = pt10Bytes := by
  rw [pt10Raw_eq_hex, pt10Str_eq, hexBytes_ofList, pt10Go_eq]

@[expose] def coins10Bytes : HwBytes := leBytes 64 0xd14e2fa6247a819018c207e8c0e21ced4122ba38851ceea4f61f917d9696310364f66f25f15f1ff76a9843846e035a09aa7674c069876d6100c7e3c3c094235e
private def coins10Chars : List Char := chars_of_hex_ev coins10Raw
private theorem coins10Raw_eq_hex : coins10Raw = hexBytes (str_of_hex_ev coins10Raw) := rfl
private theorem coins10Str_eq : (str_of_hex_ev coins10Raw) = String.ofList coins10Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins10Go_eq : hexBytes.go hexDigit coins10Chars = coins10Bytes := by rfl_kernel
theorem coins10Raw_eq : coins10Raw = coins10Bytes := by
  rw [coins10Raw_eq_hex, coins10Str_eq, hexBytes_ofList, coins10Go_eq]

@[expose] def out10Bytes : HwBytes := leBytes 106 0x75f9b55e3137a1f9fcab7cbc1c307217ae6192b5e2b7cf51994d555d2f35e6baa49e1381a27c39d0301040101252af57d7fe0b54c4f64d06176c8f69224181022001800105c65bf5107c81941152795f6dd56dfb6209c462f5b5f1d21a44e96e24cece8f405210a4402
private def out10Chars : List Char := chars_of_hex_ev out10Raw
private theorem out10Raw_eq_hex : out10Raw = hexBytes (str_of_hex_ev out10Raw) := rfl
private theorem out10Str_eq : (str_of_hex_ev out10Raw) = String.ofList out10Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out10Go_eq : hexBytes.go hexDigit out10Chars = out10Bytes := by rfl_kernel
theorem out10Raw_eq : out10Raw = out10Bytes := by
  rw [out10Raw_eq_hex, out10Str_eq, hexBytes_ofList, out10Go_eq]

@[expose] def coins11Bytes : HwBytes := leBytes 32 0x7ab96faeb8bb35f4df5632246358c5e535a3cd3e82f2d20485fd23477fd7a349
private def coins11Chars : List Char := chars_of_hex_ev coins11Raw
private theorem coins11Raw_eq_hex : coins11Raw = hexBytes (str_of_hex_ev coins11Raw) := rfl
private theorem coins11Str_eq : (str_of_hex_ev coins11Raw) = String.ofList coins11Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins11Go_eq : hexBytes.go hexDigit coins11Chars = coins11Bytes := by rfl_kernel
theorem coins11Raw_eq : coins11Raw = coins11Bytes := by
  rw [coins11Raw_eq_hex, coins11Str_eq, hexBytes_ofList, coins11Go_eq]

@[expose] def pt12Bytes : HwBytes := leBytes 2 0x3262
private def pt12Chars : List Char := chars_of_hex_ev pt12Raw
private theorem pt12Raw_eq_hex : pt12Raw = hexBytes (str_of_hex_ev pt12Raw) := rfl
private theorem pt12Str_eq : (str_of_hex_ev pt12Raw) = String.ofList pt12Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt12Go_eq : hexBytes.go hexDigit pt12Chars = pt12Bytes := by rfl_kernel
theorem pt12Raw_eq : pt12Raw = pt12Bytes := by
  rw [pt12Raw_eq_hex, pt12Str_eq, hexBytes_ofList, pt12Go_eq]

@[expose] def coins12Bytes : HwBytes := leBytes 64 0x742c923f4492a8ffdc3b6f1bdff3238327d5b7c65c16fb1ff2fa3e543ed0adb80199c171ed842fe6110a0964c66c7b8937371c59c4621db0fb7c79d64651732b
private def coins12Chars : List Char := chars_of_hex_ev coins12Raw
private theorem coins12Raw_eq_hex : coins12Raw = hexBytes (str_of_hex_ev coins12Raw) := rfl
private theorem coins12Str_eq : (str_of_hex_ev coins12Raw) = String.ofList coins12Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins12Go_eq : hexBytes.go hexDigit coins12Chars = coins12Bytes := by rfl_kernel
theorem coins12Raw_eq : coins12Raw = coins12Bytes := by
  rw [coins12Raw_eq_hex, coins12Str_eq, hexBytes_ofList, coins12Go_eq]

@[expose] def out12Bytes : HwBytes := leBytes 106 0x7c5c429c76ae75fc93ee525d1fcb1bbca1f02e6b6a038245b0adf6dd7f99d3c10d49b7479be4f5b60005030101252a2628fa4ead2772a031ee2c12827c470b1022001800107c0e10b00809707b115a4c64e94f790efbe4807883c50d7ef7e577808154bbea05210a4402
private def out12Chars : List Char := chars_of_hex_ev out12Raw
private theorem out12Raw_eq_hex : out12Raw = hexBytes (str_of_hex_ev out12Raw) := rfl
private theorem out12Str_eq : (str_of_hex_ev out12Raw) = String.ofList out12Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out12Go_eq : hexBytes.go hexDigit out12Chars = out12Bytes := by rfl_kernel
theorem out12Raw_eq : out12Raw = out12Bytes := by
  rw [out12Raw_eq_hex, out12Str_eq, hexBytes_ofList, out12Go_eq]

@[expose] def coins13Bytes : HwBytes := leBytes 32 0x4fee0c5fe38fe45d19634e04d985437210dddca13203719935c91bf9f1e469d
private def coins13Chars : List Char := chars_of_hex_ev coins13Raw
private theorem coins13Raw_eq_hex : coins13Raw = hexBytes (str_of_hex_ev coins13Raw) := rfl
private theorem coins13Str_eq : (str_of_hex_ev coins13Raw) = String.ofList coins13Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins13Go_eq : hexBytes.go hexDigit coins13Chars = coins13Bytes := by rfl_kernel
theorem coins13Raw_eq : coins13Raw = coins13Bytes := by
  rw [coins13Raw_eq_hex, coins13Str_eq, hexBytes_ofList, coins13Go_eq]

@[expose] def pt14Bytes : HwBytes := leBytes 2 0x3361
private def pt14Chars : List Char := chars_of_hex_ev pt14Raw
private theorem pt14Raw_eq_hex : pt14Raw = hexBytes (str_of_hex_ev pt14Raw) := rfl
private theorem pt14Str_eq : (str_of_hex_ev pt14Raw) = String.ofList pt14Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt14Go_eq : hexBytes.go hexDigit pt14Chars = pt14Bytes := by rfl_kernel
theorem pt14Raw_eq : pt14Raw = pt14Bytes := by
  rw [pt14Raw_eq_hex, pt14Str_eq, hexBytes_ofList, pt14Go_eq]

@[expose] def coins14Bytes : HwBytes := leBytes 64 0xe7b9242f6e17501c8fdc402b242bfa807b751dc639c3f5a8250c3aa81a9b144dc32475e952b7b68cd1c6552198bfc0755478940e2be6d6ad8ff4f71ac8bb976e
private def coins14Chars : List Char := chars_of_hex_ev coins14Raw
private theorem coins14Raw_eq_hex : coins14Raw = hexBytes (str_of_hex_ev coins14Raw) := rfl
private theorem coins14Str_eq : (str_of_hex_ev coins14Raw) = String.ofList coins14Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins14Go_eq : hexBytes.go hexDigit coins14Chars = coins14Bytes := by rfl_kernel
theorem coins14Raw_eq : coins14Raw = coins14Bytes := by
  rw [coins14Raw_eq_hex, coins14Str_eq, hexBytes_ofList, coins14Go_eq]

@[expose] def out14Bytes : HwBytes := leBytes 106 0x95808ecd62948dbce116ad60c1a3611baabc7a4c8bbc674b70a0300f96d7d097d3c80aac330c59c30002050101252a0e70d92781494b24f411dea4940f4eae10220018001018afcd3b2c45a6e31513c147125cebd8d36c51224a16162a08e1133ddb4adde705210a4402
private def out14Chars : List Char := chars_of_hex_ev out14Raw
private theorem out14Raw_eq_hex : out14Raw = hexBytes (str_of_hex_ev out14Raw) := rfl
private theorem out14Str_eq : (str_of_hex_ev out14Raw) = String.ofList out14Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out14Go_eq : hexBytes.go hexDigit out14Chars = out14Bytes := by rfl_kernel
theorem out14Raw_eq : out14Raw = out14Bytes := by
  rw [out14Raw_eq_hex, out14Str_eq, hexBytes_ofList, out14Go_eq]

@[expose] def coins15Bytes : HwBytes := leBytes 32 0x3158c9d0ee929e19955f3885cbc39b16521866c8710ca1293668f94ac25d1ef9
private def coins15Chars : List Char := chars_of_hex_ev coins15Raw
private theorem coins15Raw_eq_hex : coins15Raw = hexBytes (str_of_hex_ev coins15Raw) := rfl
private theorem coins15Str_eq : (str_of_hex_ev coins15Raw) = String.ofList coins15Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins15Go_eq : hexBytes.go hexDigit coins15Chars = coins15Bytes := by rfl_kernel
theorem coins15Raw_eq : coins15Raw = coins15Bytes := by
  rw [coins15Raw_eq_hex, coins15Str_eq, hexBytes_ofList, coins15Go_eq]

@[expose] def pt16Bytes : HwBytes := leBytes 2 0x3362
private def pt16Chars : List Char := chars_of_hex_ev pt16Raw
private theorem pt16Raw_eq_hex : pt16Raw = hexBytes (str_of_hex_ev pt16Raw) := rfl
private theorem pt16Str_eq : (str_of_hex_ev pt16Raw) = String.ofList pt16Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt16Go_eq : hexBytes.go hexDigit pt16Chars = pt16Bytes := by rfl_kernel
theorem pt16Raw_eq : pt16Raw = pt16Bytes := by
  rw [pt16Raw_eq_hex, pt16Str_eq, hexBytes_ofList, pt16Go_eq]

@[expose] def coins16Bytes : HwBytes := leBytes 64 0x22946575994420fc98d01f2ad1ecc6d94bf5ca4aa8982b870a7b30d01a6a1fc06cd7c91b38ce1040898f9d231508b28df7072e8c6e09ef47d5b555a3ed28ffaf
private def coins16Chars : List Char := chars_of_hex_ev coins16Raw
private theorem coins16Raw_eq_hex : coins16Raw = hexBytes (str_of_hex_ev coins16Raw) := rfl
private theorem coins16Str_eq : (str_of_hex_ev coins16Raw) = String.ofList coins16Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins16Go_eq : hexBytes.go hexDigit coins16Chars = coins16Bytes := by rfl_kernel
theorem coins16Raw_eq : coins16Raw = coins16Bytes := by
  rw [coins16Raw_eq_hex, coins16Str_eq, hexBytes_ofList, coins16Go_eq]

@[expose] def out16Bytes : HwBytes := leBytes 106 0x615dce456bbd51432cfb2ff7515829ba7499224eb40a86f06cf8849edc9e2bd774b4fd36deb765cf0105040101252aa7f77227b21364bb198d1edfdbe9a650102200180010749b1fbb508f1add1ef2300ed875e28b197eed8a81275c1e88eaf963c2e6c0ae05210a4402
private def out16Chars : List Char := chars_of_hex_ev out16Raw
private theorem out16Raw_eq_hex : out16Raw = hexBytes (str_of_hex_ev out16Raw) := rfl
private theorem out16Str_eq : (str_of_hex_ev out16Raw) = String.ofList out16Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out16Go_eq : hexBytes.go hexDigit out16Chars = out16Bytes := by rfl_kernel
theorem out16Raw_eq : out16Raw = out16Bytes := by
  rw [out16Raw_eq_hex, out16Str_eq, hexBytes_ofList, out16Go_eq]

@[expose] def coins17Bytes : HwBytes := leBytes 32 0x24f3d1f254b205c98b0f68af93eb3bab2c0cea6681f44bd72d39ecee087f99ea
private def coins17Chars : List Char := chars_of_hex_ev coins17Raw
private theorem coins17Raw_eq_hex : coins17Raw = hexBytes (str_of_hex_ev coins17Raw) := rfl
private theorem coins17Str_eq : (str_of_hex_ev coins17Raw) = String.ofList coins17Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins17Go_eq : hexBytes.go hexDigit coins17Chars = coins17Bytes := by rfl_kernel
theorem coins17Raw_eq : coins17Raw = coins17Bytes := by
  rw [coins17Raw_eq_hex, coins17Str_eq, hexBytes_ofList, coins17Go_eq]

@[expose] def pt18Bytes : HwBytes := leBytes 2 0x3461
private def pt18Chars : List Char := chars_of_hex_ev pt18Raw
private theorem pt18Raw_eq_hex : pt18Raw = hexBytes (str_of_hex_ev pt18Raw) := rfl
private theorem pt18Str_eq : (str_of_hex_ev pt18Raw) = String.ofList pt18Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt18Go_eq : hexBytes.go hexDigit pt18Chars = pt18Bytes := by rfl_kernel
theorem pt18Raw_eq : pt18Raw = pt18Bytes := by
  rw [pt18Raw_eq_hex, pt18Str_eq, hexBytes_ofList, pt18Go_eq]

@[expose] def coins18Bytes : HwBytes := leBytes 64 0x5657db222ccc909d92b5304702518f9277fe65a34e109e8eb3e537df94528fc9348f34b90ffe67ad6f32970cf2148944d237c5ca51bf1d6c0d2da7a926faae92
private def coins18Chars : List Char := chars_of_hex_ev coins18Raw
private theorem coins18Raw_eq_hex : coins18Raw = hexBytes (str_of_hex_ev coins18Raw) := rfl
private theorem coins18Str_eq : (str_of_hex_ev coins18Raw) = String.ofList coins18Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins18Go_eq : hexBytes.go hexDigit coins18Chars = coins18Bytes := by rfl_kernel
theorem coins18Raw_eq : coins18Raw = coins18Bytes := by
  rw [coins18Raw_eq_hex, coins18Str_eq, hexBytes_ofList, coins18Go_eq]

@[expose] def out18Bytes : HwBytes := leBytes 106 0xcda15b7dba4bdb320dcc157209618639f0a994e94705a4d55a564959b74a6526b96565ab883330280102060101252abff3bca9a5306b51806be1bd6aebba95102200180010775b26c0639d006eeee088cf6ce8a4c11e608beea345328b0e3018913401068b05210a4402
private def out18Chars : List Char := chars_of_hex_ev out18Raw
private theorem out18Raw_eq_hex : out18Raw = hexBytes (str_of_hex_ev out18Raw) := rfl
private theorem out18Str_eq : (str_of_hex_ev out18Raw) = String.ofList out18Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out18Go_eq : hexBytes.go hexDigit out18Chars = out18Bytes := by rfl_kernel
theorem out18Raw_eq : out18Raw = out18Bytes := by
  rw [out18Raw_eq_hex, out18Str_eq, hexBytes_ofList, out18Go_eq]

@[expose] def coins19Bytes : HwBytes := leBytes 32 0x5091e46c8a462fafa36f7cd4701d28a9af37bdd2ec8556c2efaeba78adf3fe10
private def coins19Chars : List Char := chars_of_hex_ev coins19Raw
private theorem coins19Raw_eq_hex : coins19Raw = hexBytes (str_of_hex_ev coins19Raw) := rfl
private theorem coins19Str_eq : (str_of_hex_ev coins19Raw) = String.ofList coins19Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins19Go_eq : hexBytes.go hexDigit coins19Chars = coins19Bytes := by rfl_kernel
theorem coins19Raw_eq : coins19Raw = coins19Bytes := by
  rw [coins19Raw_eq_hex, coins19Str_eq, hexBytes_ofList, coins19Go_eq]

@[expose] def pt20Bytes : HwBytes := leBytes 2 0x3462
private def pt20Chars : List Char := chars_of_hex_ev pt20Raw
private theorem pt20Raw_eq_hex : pt20Raw = hexBytes (str_of_hex_ev pt20Raw) := rfl
private theorem pt20Str_eq : (str_of_hex_ev pt20Raw) = String.ofList pt20Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt20Go_eq : hexBytes.go hexDigit pt20Chars = pt20Bytes := by rfl_kernel
theorem pt20Raw_eq : pt20Raw = pt20Bytes := by
  rw [pt20Raw_eq_hex, pt20Str_eq, hexBytes_ofList, pt20Go_eq]

@[expose] def coins20Bytes : HwBytes := leBytes 64 0xb717e0d2e5169bfcba75d5403dc002c50343bdd555e445ace75cd7239e18048a2705a83c9344acc3ef8e096d6884baabda0a64eb89c98b089673eda699c22bbf
private def coins20Chars : List Char := chars_of_hex_ev coins20Raw
private theorem coins20Raw_eq_hex : coins20Raw = hexBytes (str_of_hex_ev coins20Raw) := rfl
private theorem coins20Str_eq : (str_of_hex_ev coins20Raw) = String.ofList coins20Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins20Go_eq : hexBytes.go hexDigit coins20Chars = coins20Bytes := by rfl_kernel
theorem coins20Raw_eq : coins20Raw = coins20Bytes := by
  rw [coins20Raw_eq_hex, coins20Str_eq, hexBytes_ofList, coins20Go_eq]

@[expose] def out20Bytes : HwBytes := leBytes 106 0xf05dd292ffd3a3e66d80397be9e5f5cdc86dd98705d2df571d741d5bd2dcfdbcac4ceaecbe00229c0205050101252a5c745640e7705f59a9d0c29d3c20dc141022001800101dfa6a8312923fc0a5dea23acd80e95ab1ab9034286f199aba42da1f4d4b0c9305210a4402
private def out20Chars : List Char := chars_of_hex_ev out20Raw
private theorem out20Raw_eq_hex : out20Raw = hexBytes (str_of_hex_ev out20Raw) := rfl
private theorem out20Str_eq : (str_of_hex_ev out20Raw) = String.ofList out20Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out20Go_eq : hexBytes.go hexDigit out20Chars = out20Bytes := by rfl_kernel
theorem out20Raw_eq : out20Raw = out20Bytes := by
  rw [out20Raw_eq_hex, out20Str_eq, hexBytes_ofList, out20Go_eq]

@[expose] def coins21Bytes : HwBytes := leBytes 32 0xd1f6004c25efd78deca62602331a243772cbd56f6f37b952d8721c97b87fefe8
private def coins21Chars : List Char := chars_of_hex_ev coins21Raw
private theorem coins21Raw_eq_hex : coins21Raw = hexBytes (str_of_hex_ev coins21Raw) := rfl
private theorem coins21Str_eq : (str_of_hex_ev coins21Raw) = String.ofList coins21Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins21Go_eq : hexBytes.go hexDigit coins21Chars = coins21Bytes := by rfl_kernel
theorem coins21Raw_eq : coins21Raw = coins21Bytes := by
  rw [coins21Raw_eq_hex, coins21Str_eq, hexBytes_ofList, coins21Go_eq]

@[expose] def pt22Bytes : HwBytes := leBytes 2 0x3561
private def pt22Chars : List Char := chars_of_hex_ev pt22Raw
private theorem pt22Raw_eq_hex : pt22Raw = hexBytes (str_of_hex_ev pt22Raw) := rfl
private theorem pt22Str_eq : (str_of_hex_ev pt22Raw) = String.ofList pt22Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt22Go_eq : hexBytes.go hexDigit pt22Chars = pt22Bytes := by rfl_kernel
theorem pt22Raw_eq : pt22Raw = pt22Bytes := by
  rw [pt22Raw_eq_hex, pt22Str_eq, hexBytes_ofList, pt22Go_eq]

@[expose] def coins22Bytes : HwBytes := leBytes 64 0xb7f6c08341369fc4d5fde7e002380a56770eac830491f2902f31b7fdd530815be4238643a21d2235f480aaa7a11c527677e967f99e3585d246bc1a6140f4e676
private def coins22Chars : List Char := chars_of_hex_ev coins22Raw
private theorem coins22Raw_eq_hex : coins22Raw = hexBytes (str_of_hex_ev coins22Raw) := rfl
private theorem coins22Str_eq : (str_of_hex_ev coins22Raw) = String.ofList coins22Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins22Go_eq : hexBytes.go hexDigit coins22Chars = coins22Bytes := by rfl_kernel
theorem coins22Raw_eq : coins22Raw = coins22Bytes := by
  rw [coins22Raw_eq_hex, coins22Str_eq, hexBytes_ofList, coins22Go_eq]

@[expose] def out22Bytes : HwBytes := leBytes 106 0xb01b46ddf9ae824c6df83f4ac22a65b224bfc5b52a8b53a98345c4496076430f8c730058fb773ff90202070101252afb9c9e92acaab885fdeb9de32cf6f2071022001800104b52caeff9817db663605252f70d8c479b7c027de60916a16d63da853be8e42305210a4402
private def out22Chars : List Char := chars_of_hex_ev out22Raw
private theorem out22Raw_eq_hex : out22Raw = hexBytes (str_of_hex_ev out22Raw) := rfl
private theorem out22Str_eq : (str_of_hex_ev out22Raw) = String.ofList out22Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out22Go_eq : hexBytes.go hexDigit out22Chars = out22Bytes := by rfl_kernel
theorem out22Raw_eq : out22Raw = out22Bytes := by
  rw [out22Raw_eq_hex, out22Str_eq, hexBytes_ofList, out22Go_eq]

@[expose] def coins23Bytes : HwBytes := leBytes 32 0xe6e22059750f93dd3088c0266cc3be301c13adb2a7842c190c7fc19c19164668
private def coins23Chars : List Char := chars_of_hex_ev coins23Raw
private theorem coins23Raw_eq_hex : coins23Raw = hexBytes (str_of_hex_ev coins23Raw) := rfl
private theorem coins23Str_eq : (str_of_hex_ev coins23Raw) = String.ofList coins23Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins23Go_eq : hexBytes.go hexDigit coins23Chars = coins23Bytes := by rfl_kernel
theorem coins23Raw_eq : coins23Raw = coins23Bytes := by
  rw [coins23Raw_eq_hex, coins23Str_eq, hexBytes_ofList, coins23Go_eq]

@[expose] def coins24Bytes : HwBytes := leBytes 32 0x4b0a92ca99b23609343033841d8a1336324cb3099fc54b5aa1f38072001e0449
private def coins24Chars : List Char := chars_of_hex_ev coins24Raw
private theorem coins24Raw_eq_hex : coins24Raw = hexBytes (str_of_hex_ev coins24Raw) := rfl
private theorem coins24Str_eq : (str_of_hex_ev coins24Raw) = String.ofList coins24Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins24Go_eq : hexBytes.go hexDigit coins24Chars = coins24Bytes := by rfl_kernel
theorem coins24Raw_eq : coins24Raw = coins24Bytes := by
  rw [coins24Raw_eq_hex, coins24Str_eq, hexBytes_ofList, coins24Go_eq]

/-! ## Stripped Wire Bodies (`drop 1`) & Split Theorems -/

@[expose] def body1Bytes : HwBytes := leBytes 1796 0xb42a96dfc7a8a6d25abee582e4b78cea7fadac372a1824a1e626760fe6ff6c9e34b2c6f03cb0501a903a303f516d73b2db2a00072963704437743abdce9db0dc84fd0ba040ec002e7baf168e128381ea90c450e953c86ccb291155d636cbd1b560de601ba52819dc2272f5e82e1fa3962fb32205351bc1ffdc5466b3db95ac329db4a737713a2b490456ae8fada2e9ba4550f9153fa011cc5d9cd2f0a3bf536fedf72c797f8f0582d2a1dd5cec9691a837e7d5f74e8993b8126331de8288bb54d6f29b2bd3ac0fc96ce62e013b07ea8cf6796c7b526ed61f4eadc6d9672a5c71b5b4d1e69d374456f3b914a23a0c58ddc2e0cfdb434ca164fa8928d637d9434e9f4a19a7d57785ee084ca2d9350115ec2a56fdfe5e6e4d36c992a9ff42598279e32cda1c5b345c77f6fcace6d3c05989c16443b0198a4430dd5f2201b6bc024ce4abf131369ed8e983942e19e39930ed26ed7c7461c962453cfa647e37c58b7a72730db8a5d60dd8a2a9afb3beb9bacf4657b7926aac6e524367ebee8716bcb68cace7e857b472fa59325e7df90a65f75ed132b5c410b80565daf1cbd26ef53ef459de28227ec0500ff994facb3e97925f187e902475c8b0b4deac39a887024e09c951dd07b1c8ec6f88b457144b6711f37789a0800cd689d2bbf117ca9302a01824d436c19bf7ca05c27d5ecb8d535098fcb6bcd1ec09d1fa58c0dc810cc9b53238d8d89ad152c4059e12095b07977a07b68006c97255d442475b5491d0497885d69dbcf3b1b4545c8e767e26e87f270d0aed90e54e267d0b4c48ca1090e437135bdaddea439d7d0fa04c446d4d45b5f11cae388f7956e01edc102b0766384ebd775eb816a5a9ac26143ec6c849ef7931ab44c83ea3d47dc0f0f06893f8e344aec2387347f66b1a7a2887f6c608721283f1778bc2bebc1a2347ddb961ec2c4d198f4c9516f05b7b570a4bce3fd8a2ddf5e5fecca255f209c0e5bea962fdceff96dbb7a8e8fad916f9058e4ce958339f95ed69432f6e4a3a9d33bf35b03b59cb896782b88bff16e27c11311ec4c006a58b8c1532bb525a72a3b7dc90e757c1b01647ac36b866bad55fa2f0da38a0139d21f079be85160334fdac98bdfeb68871e35213db43035f7ba38a456b0e29841ac3d4ced36c5f0b184b1fb44c3dd2993bb179ed6108d317bcf62d556c1366f797a44bd7d1b2585dd9fce77b25f32fc4ab1b1fa46b7ff2bc5adb73a0fbef2a60c09d3fdea2b1a5ed88b6da60c3bd3b2be0c331e6ce080835561884cf82745d1265b3d8a0d5726292c1d4191ae51ed8bf94125accd3aaf8fdde3a34218457bc05916295707c07e299a86856ec3fd6d30c73d709e4c5dd70dda07c29998c03f726117b5ec13279b904e3b715faf9761744f292833392fd0950fc7b2e6308e08fcabe7d852440067aa9dc4da1e2c3e5342580fd96a8a9c7b30bac80c5a4902989a7399a01da490bbc70b48f02fc3d11d9416c4e46eb691e2c663138cd576cc79ac8d5adf247b36b6cd9e5e8a04c374ca8cecb14159a294b149a6401eb19a4def3c4a0f66c4ac306b91292c477fabb4e282cdf2edb540ce09c61bf7f134f2ceaf617bc03fe047b4d5fe42bc7486bc2dd43e98e0d4baea36a4cbc16ff724df76ef4adaec83fde1d7001aad07b7ce3ce98a5829dc13f22f44c152cd6cb6245aefc3d7e2764bf795c64a1959fb6445c00293fd380ea76a052840184a2bb786a83f260b3ae9a4a32bda75fa24bdb4130d8c1ddd36f948b548557852eb7890f1194eb5d1e929a57c0d304666e3909429b4d2eb1eb5040febd7e88c7d16695fa45af26587a82e36f7655a39190bdde536d501169a29df89e38ad467374b25201a1057d2dfb2ff41261c1c039138ec8a41b1b80d7dcfd525bb84e94a1f126a5010f04414c22c107f7de161d2e7390cb291c163285dd4d816fb137d8c1887007fb458eee73beecd9289453829e6869b6e4240a18c5334ba3f64144ed7b58ac1cdbf6ddef93aa64ce716c130cb6419e10a0a1b38b07cb4ab66348a7f03624ee33ebcb3cb81b4cbf9204b7f6ac5edb9a2bfd8b27f8d037534f41a994293a1aa2a1fe72c59e9f45af08afcb7f995a36e1ea386abd57873249e8a85374526a9ddd5bf2b94d5813d9792c1fac610337404fe8b49af34604b0c177ad64ea0b19c5cf3f96a292dce6860e598e3a06d184059f6ef89cb80872c8e4080ca1420938073008d728dd443eccbcfae66001f6e5d4c3b2a10f8e9d4c8b7a102f3e5d00016b5a4f3e2d1c0b9a5f4e4d3b2e1c6f8a0024320b8cdd0fe997174ce780528bf9ecc13020f000fc44144b1638e063bc8c1218a50001010101252a9e7a06d29250e3a2674e9f20473de0bc1022001800103fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b05210a44018f223c01432d659f6956d79efdb84cf363bd3effef89cb39f4513184d598b479f75a05211a4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab05211244
@[expose] def body2Bytes : HwBytes := leBytes 1796 0xb42a96dfc7a8a6d25abee582e4b78cea7fadac372a1824a1e626760fe6ff6c9e34b2c6f03cb0501a903a303f516d73b2db2a00072963704437743abdce9db0dc84fd0ba040ec002e7baf168e128381ea90c450e953c86ccb291155d636cbd1b560de601ba52819dc2272f5e82e1fa3962fb32205351bc1ffdc5466b3db95ac329db4a737713a2b490456ae8fada2e9ba4550f9153fa011cc5d9cd2f0a3bf536fedf72c797f8f0582d2a1dd5cec9691a837e7d5f74e8993b8126331de8288bb54d6f29b2bd3ac0fc96ce62e013b07ea8cf6796c7b526ed61f4eadc6d9672a5c71b5b4d1e69d374456f3b914a23a0c58ddc2e0cfdb434ca164fa8928d637d9434e9f4a19a7d57785ee084ca2d9350115ec2a56fdfe5e6e4d36c992a9ff42598279e32cda1c5b345c77f6fcace6d3c05989c16443b0198a4430dd5f2201b6bc024ce4abf131369ed8e983942e19e39930ed26ed7c7461c962453cfa647e37c58b7a72730db8a5d60dd8a2a9afb3beb9bacf4657b7926aac6e524367ebee8716bcb68cace7e857b472fa59325e7df90a65f75ed132b5c410b80565daf1cbd26ef53ef459de28227ec0500ff994facb3e97925f187e902475c8b0b4deac39a887024e09c951dd07b1c8ec6f88b457144b6711f37789a0800cd689d2bbf117ca9302a01824d436c19bf7ca05c27d5ecb8d535098fcb6bcd1ec09d1fa58c0dc810cc9b53238d8d89ad152c4059e12095b07977a07b68006c97255d442475b5491d0497885d69dbcf3b1b4545c8e767e26e87f270d0aed90e54e267d0b4c48ca1090e437135bdaddea439d7d0fa04c446d4d45b5f11cae388f7956e01edc102b0766384ebd775eb816a5a9ac26143ec6c849ef7931ab44c83ea3d47dc0f0f06893f8e344aec2387347f66b1a7a2887f6c608721283f1778bc2bebc1a2347ddb961ec2c4d198f4c9516f05b7b570a4bce3fd8a2ddf5e5fecca255f209c0e5bea962fdceff96dbb7a8e8fad916f9058e4ce958339f95ed69432f6e4a3a9d33bf35b03b59cb896782b88bff16e27c11311ec4c006a58b8c1532bb525a72a3b7dc90e757c1b01647ac36b866bad55fa2f0da38a0139d21f079be85160334fdac98bdfeb68871e35213db43035f7ba38a456b0e29841ac3d4ced36c5f0b184b1fb44c3dd2993bb179ed6108d317bcf62d556c1366f797a44bd7d1b2585dd9fce77b25f32fc4ab1b1fa46b7ff2bc5adb73a0fbef2a60c09d3fdea2b1a5ed88b6da60c3bd3b2be0c331e6ce080835561884cf82745d1265b3d8a0d5726292c1d4191ae51ed8bf94125accd3aaf8fdde3a34218457bc05916295707c07e299a86856ec3fd6d30c73d709e4c5dd70dda07c29998c03f726117b5ec13279b904e3b715faf9761744f292833392fd0950fc7b2e6308e08fcabe7d852440067aa9dc4da1e2c3e5342580fd96a8a9c7b30bac80c5a4902989a7399a01da490bbc70b48f02fc3d11d9416c4e46eb691e2c663138cd576cc79ac8d5adf247b36b6cd9e5e8a04c374ca8cecb14159a294b149a6401eb19a4def3c4a0f66c4ac306b91292c477fabb4e282cdf2edb540ce09c61bf7f134f2ceaf617bc03fe047b4d5fe42bc7486bc2dd43e98e0d4baea36a4cbc16ff724df76ef4adaec83fde1d7001aad07b7ce3ce98a5829dc13f22f44c152cd6cb6245aefc3d7e2764bf795c64a1959fb6445c00293fd380ea76a052840184a2bb786a83f260b3ae9a4a32bda75fa24bdb4130d8c1ddd36f948b548557852eb7890f1194eb5d1e929a57c0d304666e3909429b4d2eb1eb5040febd7e88c7d16695fa45af26587a82e36f7655a39190bdde536d501169a29df89e38ad467374b25201a1057d2dfb2ff41261c1c039138ec8a41b1b80d7dcfd525bb84e94a1f126a5010f04414c22c107f7de161d2e7390cb291c163285dd4d816fb137d8c1887007fb458eee73beecd9289453829e6869b6e4240a18c5334ba3f64144ed7b58ac1cdbf6ddef93aa64ce716c130cb6419e10a0a1b38b07cb4ab66348a7f03624ee33ebcb3cb81b4cbf9204b7f6ac5edb9a2bfd8b27f8d037534f41a994293a1aa2a1fe72c59e9f45af08afcb7f995a36e1ea386abd57873249e8a85374526a9ddd5bf2b94d5813d9792c1fac610337404fe8b49af34604b0c177ad64ea0b19c5cf3f96a292dce6860e598e3a06d184059f6ef89cb80872c8e4080ca1420938073008d728b54269d7f42fee9001f6e5d4c3b2a10f8e9d4c8b7a102f3e5d00016b5a4f3e2d1c0b9a5f4e4d3b2e1c6f8a0024325ac2f4ce6d5b71c22b23d97cc15fd3dfd708a3bd1e6fbddc7d7cbb0b08bac6000101020101252af9feb1107ca28e6604d0154a873bcc7b1022001801103fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b05210a44018f223c01432d659f6956d79efdb84cf363bd3effef89cb39f4513184d598b479f75a05211a4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab05211244
@[expose] def body4Bytes : HwBytes := leBytes 72 0xdd0f9c2a7b43e7bc00010101042afdcc0bbccbdec4ddc06c5a664b77a8061022001800104a0f460fe301182fc1f6649d265293f6015b9d019228dea3dd6c6dab69c19b0005210a44
@[expose] def body6Bytes : HwBytes := leBytes 105 0xc1612330ccbf5c3cce849e0a450f61afb64592dc66986e1aee6c76148888a8a1efd5398f9e8f1d380201030101252a4b973d32db9f7ab99d68a15504d9636110220118001031a193d2d1dc63dd261d38fbf84e92cb27fedda510a9f301e2e9f33292755d8b05210a44
@[expose] def body8Bytes : HwBytes := leBytes 72 0xef3762d246e7e81e00020101042a9e7737646ce8c7f18168443ed8470ba81022001800102d1ef979d09ad8d12aaf718716a3749d3f803d4692788d23f063c6eac5c77d9b05210a44
@[expose] def body10Bytes : HwBytes := leBytes 105 0x75f9b55e3137a1f9fcab7cbc1c307217ae6192b5e2b7cf51994d555d2f35e6baa49e1381a27c39d0301040101252af57d7fe0b54c4f64d06176c8f69224181022001800105c65bf5107c81941152795f6dd56dfb6209c462f5b5f1d21a44e96e24cece8f405210a44
@[expose] def body12Bytes : HwBytes := leBytes 105 0x7c5c429c76ae75fc93ee525d1fcb1bbca1f02e6b6a038245b0adf6dd7f99d3c10d49b7479be4f5b60005030101252a2628fa4ead2772a031ee2c12827c470b1022001800107c0e10b00809707b115a4c64e94f790efbe4807883c50d7ef7e577808154bbea05210a44
@[expose] def body14Bytes : HwBytes := leBytes 105 0x95808ecd62948dbce116ad60c1a3611baabc7a4c8bbc674b70a0300f96d7d097d3c80aac330c59c30002050101252a0e70d92781494b24f411dea4940f4eae10220018001018afcd3b2c45a6e31513c147125cebd8d36c51224a16162a08e1133ddb4adde705210a44
@[expose] def body16Bytes : HwBytes := leBytes 105 0x615dce456bbd51432cfb2ff7515829ba7499224eb40a86f06cf8849edc9e2bd774b4fd36deb765cf0105040101252aa7f77227b21364bb198d1edfdbe9a650102200180010749b1fbb508f1add1ef2300ed875e28b197eed8a81275c1e88eaf963c2e6c0ae05210a44
@[expose] def body18Bytes : HwBytes := leBytes 105 0xcda15b7dba4bdb320dcc157209618639f0a994e94705a4d55a564959b74a6526b96565ab883330280102060101252abff3bca9a5306b51806be1bd6aebba95102200180010775b26c0639d006eeee088cf6ce8a4c11e608beea345328b0e3018913401068b05210a44
@[expose] def body20Bytes : HwBytes := leBytes 105 0xf05dd292ffd3a3e66d80397be9e5f5cdc86dd98705d2df571d741d5bd2dcfdbcac4ceaecbe00229c0205050101252a5c745640e7705f59a9d0c29d3c20dc141022001800101dfa6a8312923fc0a5dea23acd80e95ab1ab9034286f199aba42da1f4d4b0c9305210a44
@[expose] def body22Bytes : HwBytes := leBytes 105 0xb01b46ddf9ae824c6df83f4ac22a65b224bfc5b52a8b53a98345c4496076430f8c730058fb773ff90202070101252afb9c9e92acaab885fdeb9de32cf6f2071022001800104b52caeff9817db663605252f70d8c479b7c027de60916a16d63da853be8e42305210a44

set_option maxRecDepth 4000000 in
theorem body1_eq_drop : out1Bytes.drop 1 = body1Bytes := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem out1_eq_prekey : out1Bytes = wirePrekey :: body1Bytes := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem body2_eq_drop : out2Bytes.drop 1 = body2Bytes := by rfl_kernel

set_option maxRecDepth 4000000 in
theorem out2_eq_prekey : out2Bytes = wirePrekey :: body2Bytes := by rfl_kernel

theorem out4_split_eq : out4Bytes = wireWhisperTag :: body4Bytes := by
  decide +kernel

theorem out4_eq_whisper : out4Bytes = wireWhisper :: body4Bytes := out4_split_eq

theorem out6_split_eq : out6Bytes = wireWhisperTag :: body6Bytes := by
  decide +kernel

theorem out6_eq_whisper : out6Bytes = wireWhisper :: body6Bytes := out6_split_eq

theorem out8_split_eq : out8Bytes = wireWhisperTag :: body8Bytes := by
  decide +kernel

theorem out8_eq_whisper : out8Bytes = wireWhisper :: body8Bytes := out8_split_eq

theorem out10_split_eq : out10Bytes = wireWhisperTag :: body10Bytes := by
  decide +kernel

theorem out10_eq_whisper : out10Bytes = wireWhisper :: body10Bytes := out10_split_eq

theorem out12_split_eq : out12Bytes = wireWhisperTag :: body12Bytes := by
  decide +kernel

theorem out12_eq_whisper : out12Bytes = wireWhisper :: body12Bytes := out12_split_eq

theorem out14_split_eq : out14Bytes = wireWhisperTag :: body14Bytes := by
  decide +kernel

theorem out14_eq_whisper : out14Bytes = wireWhisper :: body14Bytes := out14_split_eq

theorem out16_split_eq : out16Bytes = wireWhisperTag :: body16Bytes := by
  decide +kernel

theorem out16_eq_whisper : out16Bytes = wireWhisper :: body16Bytes := out16_split_eq

theorem out18_split_eq : out18Bytes = wireWhisperTag :: body18Bytes := by
  decide +kernel

theorem out18_eq_whisper : out18Bytes = wireWhisper :: body18Bytes := out18_split_eq

theorem out20_split_eq : out20Bytes = wireWhisperTag :: body20Bytes := by
  decide +kernel

theorem out20_eq_whisper : out20Bytes = wireWhisper :: body20Bytes := out20_split_eq

theorem out22_split_eq : out22Bytes = wireWhisperTag :: body22Bytes := by
  decide +kernel

theorem out22_eq_whisper : out22Bytes = wireWhisper :: body22Bytes := out22_split_eq

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents
