/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import BugInjection.Mutants.Synthetic.Bug03.Witness
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0 -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Concrete Trace Events and Fast Byte Constants for `RecvChainPrivRetainedCli`

Defines fast `leBytes` byte constants for every input, coin tape, output, and leak in
`DefsI0.rcprTrace` (`Calls 0..4`, two Alice leaks `rcprLeakKey1` and `rcprSpqrState1`, and
trailing exit-1 `rcprStopEv`), proves exact `hexBytes` equalities without kernel string reduction
blowup, and exports the structured event list `rcprEvents` equal to `rcprTrace` by `rfl`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.TraceEvents

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement (leBytes)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (hexBytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0 (
  rcprLeakKey1 rcprSpqrState1 rcprStopEv rcprTrace
)
open Symbolic.BugInjection.Synthetic.Witnesses.RecvChainPrivRetainedCli (trace)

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

local elab "chars_of_hex_rcpr" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let sLit ← Lean.Meta.whnf eWhnf.getAppArgs[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

local elab "str_of_hex_rcpr" id:ident : term => do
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

@[expose] def coins2Raw : HwBytes :=
  match trace with
  | _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def pt3Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: .run ev :: _ => ev.input
  | _ => []

@[expose] def coins3Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def out3Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: .run ev :: _ => match ev.exit with | some (_, b) => b | none => []
  | _ => []

@[expose] def coins4Raw : HwBytes :=
  match trace with
  | _ :: _ :: _ :: _ :: .run ev :: _ => ev.coins
  | _ => []

@[expose] def ev0 : RunEvent :=
  { party := "alice", cmd := .init peerAddrBob "bundle",
    input := bun0Raw, coins := coins0Raw, exit := some (0, out0Raw) }

@[expose] def ev1 : RunEvent :=
  { party := "alice", cmd := .send peerAddrBob,
    input := pt1Raw, coins := coins1Raw, exit := some (0, out1Raw) }

@[expose] def ev2 : RunEvent :=
  { party := "bob", cmd := .recv peerAddrAlice,
    input := out1Raw, coins := coins2Raw, exit := some (0, pt1Raw) }

@[expose] def ev3 : RunEvent :=
  { party := "bob", cmd := .send peerAddrAlice,
    input := pt3Raw, coins := coins3Raw, exit := some (0, out3Raw) }

@[expose] def ev4 : RunEvent :=
  { party := "alice", cmd := .recv peerAddrBob,
    input := out3Raw, coins := coins4Raw, exit := some (0, pt3Raw) }

@[expose] def rcprEvents : List CliEvent :=
  [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4,
   .env (.leak "alice" rcprLeakKey1),
   .env (.leak "alice" rcprSpqrState1),
   .run rcprStopEv]

theorem rcprEvents_eq : rcprEvents = rcprTrace := rfl

/-! ## Fast `leBytes` Constants & Raw-to-Fast Bridges -/

@[expose] def bun0Bytes : HwBytes := leBytes 1813 0x627fac8bff0348b0c032b515e585e882aa28244c58ceadfb6f2c8876f3506df7050575a2a18d250abc139a223a67c035f2662ca6f6beb211de1200671c8323fe325df9a41280bb4aba6ad40bf0575cb612f816e75b9f8efe23a88f6b6bb02019c7089f6a44a4192619751ad2bfbd97786f69f870782bc1437a1c5432910070899f9861bf6442bfc650aa3795797e2ae2460699a71a2d491830adf1bfc435559d0a393bdae80abce052688e0c0a6c59369137d6287b5c4c6a89e40905fcafa29b87755e722bb9454a7b8759136f0ba9ac38fca225ed0ea618a542e67c35e81a5b8776129d5867eaca617f82831c8509b6b48b5d013b90b2d4526ad80faa8b4c32c79c6ab01db989b7706bc215a6e4cc84ed2339dc481a861d83cb1beb82cf21bf7ba1cf422cd8b829089cc54b9a34028b04df24c90fbf6a96506c8d03925e55ab4f99397236f9f13462c5cf26bf8d90f7c6407062aaa082527cc4e2031758b92765d2a57551892968adfa5d113c72955a02c9333955072fcd8bb835e2e814d4161349cb6c92475de6b980874e796a339ff66058e32cbca8f390b76f3be9cb637c8622ac2a8ed8a18f5386c95133c3b9206bd64e5913464220f1410af120141c42907303f1e61287d43ee913ab868c38738a3b08c15ebc9141fba83f78f3a64451626adfc966c7af03b1bddbaa77d4a4cb252a06c8eba6e8734a2c0bcdaa2c2782d959e236a396b93e2ba14769485b3bd1bf623725870fc3f6a886933d0e43105f87478db30f31dce0af1541a764100ce5b292303e74766957a28e4bd4a45140844254387eeaac3402acc1fc2f58325a3f50ff1e173686511712e3db626631bbb1fbb58cb3929287cada9d4773d155344a15c4ed60990e5a9a326ff17952265ba293a88646d922998fb7baf8b868dd24f850118bffca0c889d56de0751538c665fac0688282bd6ae80051e59ed5a1b4da525994561f9632c0b02468db5ab480cf3fabfec860d0b4250316d723bc84b2693183bb53a3ca2ce378b79813c3588b2b74344660a1a6b9c5c3d27f77c03a41615c686c99b2e78070f841650624110b688318c561cc03ac65ba3a1419a60bb58b451997c50ea1b2ab32899d86a80b510632f64191316134c2ac46f8fe4fc61141baf92864942356a358f7002b27a96f92a14e59ffca5cb3bdb02ac9b9292ec6fb24c42922216bca5a8865d77bbc05f09486459929897b3bf3ac17070d697807e7915582289de265787ad287a2828329e21bda629ad15d7922879a68c88ccbb69a9107a5fcdb27119170540e469aae1f64149f08f86c14b666294941578b8a6674bdd5926b996d7410df6bea443c2a4c10ec161ca954009ac0b931626283a69834ae15542267744f4e85ecad5ad695f90f23a0016474f6561892125982c6021f7857c60ae534cb79e2941c80642aeb2fe257a69c6126326a5a58fa58d1157f2cf7a8a5d1cb98cc7e55c1637b33b917d8b7774b367cae5f54a645e260327adb5bc3155a00c555174b68005256b52263bb6a7dc2c5c7e29c3e91f346534f1e3387688520100ab94e333f06c7468707be0bc32d783579018ce60c03346052b86523b19becd6a0cba09f14381d235217045a448b637e501b48872f3c5625c3e644282b430b18198c130e1a22cec8e7a9c6133605649550532b33111e34ec8dbd550c8611b7c9816da026ac53e856772b789b80828a281641e7430986e12969e746159539ca0b68a53ab460952ef9423ad05e77a74e9cf52582d3b07837566be4fc8527e3b2414e41b84857148416e974962c7864db3116a3a52b21e5c7e227ae749f09bb981aca30aa58716c30061d0620904b5618c7991f0c025ec2f31d8b8576c072172295c6d20a4d290e5586cfca61508af37450f5e55c2a4167358f5327d02f1260b27113b0abc5922b1e4718736dcb4845f56e44b2bf58c35198d74819e40785223f0352ed8dc2bb2061224864f9b2833ac09ca25ac09c7b31a7c9b9f28a87c9367bf96e5117bd96d8a748db2ed84c0eda8768c3de01670c1879d215cbb5c710dea5c6efc78a143476465e614597d37e7744622aeb4d743b5f04711171f1e02d666665d7c67985518fe27475a1725cb2194e7856aef7236acb84cb6668960a5dc9a5d7a5ea2118da6c0bc1493522078fb7431206e116f78072d436c174ddcd75acafe7df6a53bf915786a4eb371a13bfba99f505c7ac2a7458303919715aa6432c259a4235c3476c9ed682ad40790646b72afb4a83442745374f7a1a1e69d8238969dc46267f23b7cf184cde0e9a5e6e9b6379399711f1b102ac3fab372a617bc50b981a8d760c988bc0c015864930e73a808000000090ac1aa990a4cbd3b772e51b1e8e2656d9df2297ff1af29c98244a78c3fcfea64689653e280aa7564f9a4f48fd1437cb87e75435627bb9c96abc674fb9158bd691814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b605000000070000000000000000000000000000000000000000000000000000000000000000000000000000000008ae
private def bun0Chars : List Char := chars_of_hex_rcpr bun0Raw
private theorem bun0Raw_eq_hex : bun0Raw = hexBytes (str_of_hex_rcpr bun0Raw) := rfl
private theorem bun0Str_eq : (str_of_hex_rcpr bun0Raw) = String.ofList bun0Chars := rfl
set_option maxRecDepth 4000000 in
private theorem bun0Go_eq : hexBytes.go hexDigit bun0Chars = bun0Bytes := by rfl_kernel
theorem bun0Raw_eq : bun0Raw = bun0Bytes := by
  rw [bun0Raw_eq_hex, bun0Str_eq, hexBytes_ofList, bun0Go_eq]

@[expose] def coins0Bytes : HwBytes := leBytes 192 0x12461536c4ec47f2f627d8acad21a894997606a9f69e103e2b90d87b87062925f78ebba122909d7c39eb1f64f62e1fc809bd4821cd0a89d709f9695c1569c02d5492956713eac06859180db07af88e6bb1e16dddd7443c0de5949c8c692630d21ebf40bab4edf8d1bf0051b146c9f6602e21fd3418fe7dd2a680b5bfb92dac96e22a53d064a0b63a523fb4dd5d162e8818e47d0995aecbfe006ff81b72d591ffd49ffe504bfdab7f6ec624aa856858679cde98852e60034bba69ec90eb4fef88
private def coins0Chars : List Char := chars_of_hex_rcpr coins0Raw
private theorem coins0Raw_eq_hex : coins0Raw = hexBytes (str_of_hex_rcpr coins0Raw) := rfl
private theorem coins0Str_eq : (str_of_hex_rcpr coins0Raw) = String.ofList coins0Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins0Go_eq : hexBytes.go hexDigit coins0Chars = coins0Bytes := by rfl_kernel
theorem coins0Raw_eq : coins0Raw = coins0Bytes := by
  rw [coins0Raw_eq_hex, coins0Str_eq, hexBytes_ofList, coins0Go_eq]

@[expose] def out0Bytes : HwBytes := []
private def out0Chars : List Char := chars_of_hex_rcpr out0Raw
private theorem out0Raw_eq_hex : out0Raw = hexBytes (str_of_hex_rcpr out0Raw) := rfl
private theorem out0Str_eq : (str_of_hex_rcpr out0Raw) = String.ofList out0Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out0Go_eq : hexBytes.go hexDigit out0Chars = out0Bytes := by rfl_kernel
theorem out0Raw_eq : out0Raw = out0Bytes := by
  rw [out0Raw_eq_hex, out0Str_eq, hexBytes_ofList, out0Go_eq]

@[expose] def pt1Bytes : HwBytes := leBytes 2 0x306d
private def pt1Chars : List Char := chars_of_hex_rcpr pt1Raw
private theorem pt1Raw_eq_hex : pt1Raw = hexBytes (str_of_hex_rcpr pt1Raw) := rfl
private theorem pt1Str_eq : (str_of_hex_rcpr pt1Raw) = String.ofList pt1Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt1Go_eq : hexBytes.go hexDigit pt1Chars = pt1Bytes := by rfl_kernel
theorem pt1Raw_eq : pt1Raw = pt1Bytes := by
  rw [pt1Raw_eq_hex, pt1Str_eq, hexBytes_ofList, pt1Go_eq]

@[expose] def coins1Bytes : HwBytes := leBytes 64 0xe433633e690c580d48a845f432baed2d9d4eacd4dd31530387efc357272635b4886bf03de19054c2320a13e03f67b0a3ea550f16370a2a9ba446ea8eb1ecad6e
private def coins1Chars : List Char := chars_of_hex_rcpr coins1Raw
private theorem coins1Raw_eq_hex : coins1Raw = hexBytes (str_of_hex_rcpr coins1Raw) := rfl
private theorem coins1Str_eq : (str_of_hex_rcpr coins1Raw) = String.ofList coins1Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins1Go_eq : hexBytes.go hexDigit coins1Chars = coins1Bytes := by rfl_kernel
theorem coins1Raw_eq : coins1Raw = coins1Bytes := by
  rw [coins1Raw_eq_hex, coins1Str_eq, hexBytes_ofList, coins1Go_eq]

@[expose] def out1Bytes : HwBytes := leBytes 1797 0xc42e541922e8a39abf22c68aa63f74447fa1f625ee7c866f16053738f3c8c9362d5bdd5c5a576634f4c25d460ba49396faf3b52e827e37a38d8b05d2945e0758babd1732645b2726ea0b47abe94e9caa39ea58826c56ba8925c24498d5a07aaed8905a8a616c41f5617cfed5c8cbedc59b100320d7898a04c504b895d1a2db279630c467f3efcbdde15d9bf59f04a88ca623943d272ab09c31370a2bc7401d7396fd700cdb1109e9af06a61fb2829ae11615aec9e3705e7ec5e9262d190c8fd76d6301f219cb86d440b07db73ef14535322bc5662cc423e4d2671c24ed8d226ead09ed38f1cdaa0b6cba7cc4e8b65dcbd3c78ab45cafa13cd867f6b68d9f89dd397b5a5482a29b4bb977bd6d69b292aced14d1616661de2e32dfbc80565d74774b6def3177edcc0761a5102ec0a3fd3bdd8c699719661c5d1e01c0658506668c211586aa1a7f593e6cacd6142e1372ea3a55ae20b0b772235fae44270da4f016ace974738ca9acc86f009806ba993b87edc1cbe8a80b782882a11c7232bc0b50dc1e06a884a30a7ed86ba33d479a00a2309149aadac61704eb1e056e113c51da935b01cdbd53379c5c11f55c3a8ea6f8f96730ce16533a7e1371f3aa35c3804f381b84990ccb664ec20337aa2d390d11db0bc30377b7f0339121b41ddd61bb01adff92493f81b7fb3499bcd04c675bb3bef6a7edd8dd88224d7cf3614233f84fbdd922a91711bb0dadc9a8f33f870820fd2f8ee5eeabeb9db9a94ae86c3b99e102055ad188abe4bb32fa6cd9085fbb3b1297ea22d659cfc10a193e764dea4e2ba5551ffc68a5ff98a223e7b7ca7b6dab6279ace199c4d8a25d5d9ae9316a71609392275bed36a441e5aaeec7a0784601f854e4b78d0689ececc31c53b3bc5c5c7c08c851772f2992c7ee4a68af9365991af6cf6f8df98d8a8b3d01cdc38a5e2c2919ba7372b4e018e71c56946bd996724393a909d048bd434f1311889f4309ce1ae6246f8eef0d7809bdac04209d1e70289d448345b6e294c29bd4ae442b7528aca3107a9df0a2b7e2d3345b8213fe687f1186ad20b4736e424e034e367f675abdf35688585ef5cec91e9372573691c30a9320545ad88a083a5383cca3b6a41b9edf6a65c615d73c3bec360679315d9235414dc7f6a71ddde06a84b21be59e9a796e11e5b52e4d9665139d1333eb9799499c02c1c40bbfea2c356f8f522a5bb2b99e0887ab254657de053163599c8fa4efb01b0cd0369d9bd0346fcf8544407dfe3e08f81b6ba255f69255c8683055b2917e43c32572488b1c435cf7f705adf1ca927ae43544f92b965704aed934418fb8eb66d101523a978f0eecaa8f1b690df0d24900eb76c259041071c36037304f831a133cdbf273988ad7005b4638d2e379b04861332bec53afa1cc8d2159f563a7f1686d17b3776bded1d01b6452c46e9021304feca426c41b88d37acb4f651b2652c16eaeffd034a7f037979436408e2748c0160497be9cbb273b62d3fa862600676c5cbce90abb176a339e7f98b0d03cd4a8d138e36336853375f23533da7a1569cc6e4b09e539ae62ee2bae273292d00ec3c1c9b066c1176fa768e51c91b0af5db8b4d1f8e90fdba3dff867086feaeda6f0904ecc37c963cfa484665e3f75699d8cbc06f77115d10667dd1dd4ed9900cc4d6be5d78b18928f371711fbf01f76c9e2684ad3362ee37debc5cdb5b6bcef772222970bfa11ad056af9dda81e5acbc6885e626d347764a555b5ee1d29fb838644071293e9719c82545ccf87de02789d313b26b1c8798771cd570d8a330a4cb3a9c962e05ae6be74114c5168101456a617c5af83e3ad2552fb400825a7d067821791b303e55a31b90d5aaec46c47b266967de7befb8598e2745d4c9c0a11e2b40d43fbce4e7dbabbb72d63e80bb0982c2e30b00b8c0615e3c048193c5ce4885bddb113860ebbb390cb0052afd94cdd22e5d04f2a63830c14c8118a9609be2e6e0473b10f1a518879dca5c450b01c90e7f4b8dfdb01e3a8e236136bb8d054c753db37a5f7c63c1dba376e30d3d25f35ac50f81a9a200dc4429972af25aedae2eb1a4368615d291fb670caedcb9ebffe30167e2dc4657524168716d277ff0bd3824804f19be5b71191d446cb3d696a1039cfce61ef10701d5e0ef6e622591d57c0ae9e0b83d193eddb38a56cc2408fe898c2ee5b191a0ca8f6623ffdd6a70b080ca1420938073008d728577fddf163188f5301f6e5d4c3b2a10f8e9d4c8b7a102f3e5d00016b5a4f3e2d1c0b9a5f4e4d3b2e1c6f8a002432b03846914a49bb4426876200e8a712484bb2386963aab9bcd113547372b8d6710001010101252a2c7fc49019bb039c3639ab4942d023e61022001800104ae020f0133ecd4a8abe6ff58f162cef8c18ef9d7411918dad639572eb5d162705210a44018f223c01432d659f6956d79efdb84cf363bd3effef89cb39f4513184d598b479f75a05211a3876d0f225aa2d85682498e61e2fe97bc189e4815c96aee21e8218cf997b078f0521124403
private def out1Chars : List Char := chars_of_hex_rcpr out1Raw
private theorem out1Raw_eq_hex : out1Raw = hexBytes (str_of_hex_rcpr out1Raw) := rfl
private theorem out1Str_eq : (str_of_hex_rcpr out1Raw) = String.ofList out1Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out1Go_eq : hexBytes.go hexDigit out1Chars = out1Bytes := by rfl_kernel
theorem out1Raw_eq : out1Raw = out1Bytes := by
  rw [out1Raw_eq_hex, out1Str_eq, hexBytes_ofList, out1Go_eq]

@[expose] def coins2Bytes : HwBytes := leBytes 32 0x2bc2db31b837085ac90af993ad2b2fbc7357b25cdbbcecb5fc2f976ba2f56967
private def coins2Chars : List Char := chars_of_hex_rcpr coins2Raw
private theorem coins2Raw_eq_hex : coins2Raw = hexBytes (str_of_hex_rcpr coins2Raw) := rfl
private theorem coins2Str_eq : (str_of_hex_rcpr coins2Raw) = String.ofList coins2Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins2Go_eq : hexBytes.go hexDigit coins2Chars = coins2Bytes := by rfl_kernel
theorem coins2Raw_eq : coins2Raw = coins2Bytes := by
  rw [coins2Raw_eq_hex, coins2Str_eq, hexBytes_ofList, coins2Go_eq]

@[expose] def pt3Bytes : HwBytes := leBytes 2 0x316d
private def pt3Chars : List Char := chars_of_hex_rcpr pt3Raw
private theorem pt3Raw_eq_hex : pt3Raw = hexBytes (str_of_hex_rcpr pt3Raw) := rfl
private theorem pt3Str_eq : (str_of_hex_rcpr pt3Raw) = String.ofList pt3Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt3Go_eq : hexBytes.go hexDigit pt3Chars = pt3Bytes := by rfl_kernel
theorem pt3Raw_eq : pt3Raw = pt3Bytes := by
  rw [pt3Raw_eq_hex, pt3Str_eq, hexBytes_ofList, pt3Go_eq]

@[expose] def coins3Bytes : HwBytes := leBytes 64 0xe264601f3e57cc7b01d4d961486f4f76c69227f456ddcf04d2fe0ce30504f8b2272ac7d60afce8c7310d27f8701852b69c3573f25981e4776965e031b76e08fd
private def coins3Chars : List Char := chars_of_hex_rcpr coins3Raw
private theorem coins3Raw_eq_hex : coins3Raw = hexBytes (str_of_hex_rcpr coins3Raw) := rfl
private theorem coins3Str_eq : (str_of_hex_rcpr coins3Raw) = String.ofList coins3Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins3Go_eq : hexBytes.go hexDigit coins3Chars = coins3Bytes := by rfl_kernel
theorem coins3Raw_eq : coins3Raw = coins3Bytes := by
  rw [coins3Raw_eq_hex, coins3Str_eq, hexBytes_ofList, coins3Go_eq]

@[expose] def out3Bytes : HwBytes := leBytes 73 0x5c4a266a313d87d500010101042aa357eda0f7f69c6f99ba49117cef150f10220018001005d3a7106880dc94921a70cd5a2b93338c35651a8a0df9a8b4166397336db25d05210a4402
private def out3Chars : List Char := chars_of_hex_rcpr out3Raw
private theorem out3Raw_eq_hex : out3Raw = hexBytes (str_of_hex_rcpr out3Raw) := rfl
private theorem out3Str_eq : (str_of_hex_rcpr out3Raw) = String.ofList out3Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out3Go_eq : hexBytes.go hexDigit out3Chars = out3Bytes := by rfl_kernel
theorem out3Raw_eq : out3Raw = out3Bytes := by
  rw [out3Raw_eq_hex, out3Str_eq, hexBytes_ofList, out3Go_eq]

@[expose] def coins4Bytes : HwBytes := leBytes 32 0x7f62e60296fdfd995c0ef0e79e17027f62ee6dbfe35320b65c29f2075b719612
private def coins4Chars : List Char := chars_of_hex_rcpr coins4Raw
private theorem coins4Raw_eq_hex : coins4Raw = hexBytes (str_of_hex_rcpr coins4Raw) := rfl
private theorem coins4Str_eq : (str_of_hex_rcpr coins4Raw) = String.ofList coins4Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins4Go_eq : hexBytes.go hexDigit coins4Chars = coins4Bytes := by rfl_kernel
theorem coins4Raw_eq : coins4Raw = coins4Bytes := by
  rw [coins4Raw_eq_hex, coins4Str_eq, hexBytes_ofList, coins4Go_eq]

@[expose] def leakKey1Bytes : HwBytes := leBytes 32 0x52461536c4ec47f2f627d8acad21a894997606a9f69e103e2b90d87b87062920
private def leakKey1Chars : List Char := chars_of_hex_rcpr rcprLeakKey1
private theorem leakKey1Raw_eq_hex : rcprLeakKey1 = hexBytes (str_of_hex_rcpr rcprLeakKey1) := rfl
private theorem leakKey1Str_eq : (str_of_hex_rcpr rcprLeakKey1) = String.ofList leakKey1Chars := rfl
set_option maxRecDepth 4000000 in
private theorem leakKey1Go_eq : hexBytes.go hexDigit leakKey1Chars = leakKey1Bytes := by rfl_kernel
theorem rcprLeakKey1_eq : rcprLeakKey1 = leakKey1Bytes := by
  rw [leakKey1Raw_eq_hex, leakKey1Str_eq, hexBytes_ofList, leakKey1Go_eq]

@[expose] def body1Bytes : HwBytes := leBytes 1796 0xc42e541922e8a39abf22c68aa63f74447fa1f625ee7c866f16053738f3c8c9362d5bdd5c5a576634f4c25d460ba49396faf3b52e827e37a38d8b05d2945e0758babd1732645b2726ea0b47abe94e9caa39ea58826c56ba8925c24498d5a07aaed8905a8a616c41f5617cfed5c8cbedc59b100320d7898a04c504b895d1a2db279630c467f3efcbdde15d9bf59f04a88ca623943d272ab09c31370a2bc7401d7396fd700cdb1109e9af06a61fb2829ae11615aec9e3705e7ec5e9262d190c8fd76d6301f219cb86d440b07db73ef14535322bc5662cc423e4d2671c24ed8d226ead09ed38f1cdaa0b6cba7cc4e8b65dcbd3c78ab45cafa13cd867f6b68d9f89dd397b5a5482a29b4bb977bd6d69b292aced14d1616661de2e32dfbc80565d74774b6def3177edcc0761a5102ec0a3fd3bdd8c699719661c5d1e01c0658506668c211586aa1a7f593e6cacd6142e1372ea3a55ae20b0b772235fae44270da4f016ace974738ca9acc86f009806ba993b87edc1cbe8a80b782882a11c7232bc0b50dc1e06a884a30a7ed86ba33d479a00a2309149aadac61704eb1e056e113c51da935b01cdbd53379c5c11f55c3a8ea6f8f96730ce16533a7e1371f3aa35c3804f381b84990ccb664ec20337aa2d390d11db0bc30377b7f0339121b41ddd61bb01adff92493f81b7fb3499bcd04c675bb3bef6a7edd8dd88224d7cf3614233f84fbdd922a91711bb0dadc9a8f33f870820fd2f8ee5eeabeb9db9a94ae86c3b99e102055ad188abe4bb32fa6cd9085fbb3b1297ea22d659cfc10a193e764dea4e2ba5551ffc68a5ff98a223e7b7ca7b6dab6279ace199c4d8a25d5d9ae9316a71609392275bed36a441e5aaeec7a0784601f854e4b78d0689ececc31c53b3bc5c5c7c08c851772f2992c7ee4a68af9365991af6cf6f8df98d8a8b3d01cdc38a5e2c2919ba7372b4e018e71c56946bd996724393a909d048bd434f1311889f4309ce1ae6246f8eef0d7809bdac04209d1e70289d448345b6e294c29bd4ae442b7528aca3107a9df0a2b7e2d3345b8213fe687f1186ad20b4736e424e034e367f675abdf35688585ef5cec91e9372573691c30a9320545ad88a083a5383cca3b6a41b9edf6a65c615d73c3bec360679315d9235414dc7f6a71ddde06a84b21be59e9a796e11e5b52e4d9665139d1333eb9799499c02c1c40bbfea2c356f8f522a5bb2b99e0887ab254657de053163599c8fa4efb01b0cd0369d9bd0346fcf8544407dfe3e08f81b6ba255f69255c8683055b2917e43c32572488b1c435cf7f705adf1ca927ae43544f92b965704aed934418fb8eb66d101523a978f0eecaa8f1b690df0d24900eb76c259041071c36037304f831a133cdbf273988ad7005b4638d2e379b04861332bec53afa1cc8d2159f563a7f1686d17b3776bded1d01b6452c46e9021304feca426c41b88d37acb4f651b2652c16eaeffd034a7f037979436408e2748c0160497be9cbb273b62d3fa862600676c5cbce90abb176a339e7f98b0d03cd4a8d138e36336853375f23533da7a1569cc6e4b09e539ae62ee2bae273292d00ec3c1c9b066c1176fa768e51c91b0af5db8b4d1f8e90fdba3dff867086feaeda6f0904ecc37c963cfa484665e3f75699d8cbc06f77115d10667dd1dd4ed9900cc4d6be5d78b18928f371711fbf01f76c9e2684ad3362ee37debc5cdb5b6bcef772222970bfa11ad056af9dda81e5acbc6885e626d347764a555b5ee1d29fb838644071293e9719c82545ccf87de02789d313b26b1c8798771cd570d8a330a4cb3a9c962e05ae6be74114c5168101456a617c5af83e3ad2552fb400825a7d067821791b303e55a31b90d5aaec46c47b266967de7befb8598e2745d4c9c0a11e2b40d43fbce4e7dbabbb72d63e80bb0982c2e30b00b8c0615e3c048193c5ce4885bddb113860ebbb390cb0052afd94cdd22e5d04f2a63830c14c8118a9609be2e6e0473b10f1a518879dca5c450b01c90e7f4b8dfdb01e3a8e236136bb8d054c753db37a5f7c63c1dba376e30d3d25f35ac50f81a9a200dc4429972af25aedae2eb1a4368615d291fb670caedcb9ebffe30167e2dc4657524168716d277ff0bd3824804f19be5b71191d446cb3d696a1039cfce61ef10701d5e0ef6e622591d57c0ae9e0b83d193eddb38a56cc2408fe898c2ee5b191a0ca8f6623ffdd6a70b080ca1420938073008d728577fddf163188f5301f6e5d4c3b2a10f8e9d4c8b7a102f3e5d00016b5a4f3e2d1c0b9a5f4e4d3b2e1c6f8a002432b03846914a49bb4426876200e8a712484bb2386963aab9bcd113547372b8d6710001010101252a2c7fc49019bb039c3639ab4942d023e61022001800104ae020f0133ecd4a8abe6ff58f162cef8c18ef9d7411918dad639572eb5d162705210a44018f223c01432d659f6956d79efdb84cf363bd3effef89cb39f4513184d598b479f75a05211a3876d0f225aa2d85682498e61e2fe97bc189e4815c96aee21e8218cf997b078f05211244
@[expose] def body3Bytes : HwBytes := leBytes 72 0x5c4a266a313d87d500010101042aa357eda0f7f69c6f99ba49117cef150f10220018001005d3a7106880dc94921a70cd5a2b93338c35651a8a0df9a8b4166397336db25d05210a44

set_option maxRecDepth 4000000 in
theorem body1_eq_drop : out1Bytes.drop 1 = body1Bytes := by rfl_kernel

theorem out3_split_eq : out3Bytes = wireWhisperTag :: body3Bytes := by
  decide +kernel

end

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.TraceEvents
