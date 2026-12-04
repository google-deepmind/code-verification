/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import BugInjection.Mutants.Synthetic.Bug11.Witness
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Concrete Trace Events and Fast Byte Constants for `DhRatchetNoSendStepCli`

Defines fast `leBytes` byte constants for every input, coin tape, and output in
`trace`, proves exact `hexBytes` equalities without kernel string
reduction blowup, and exports the structured event list `dhEvents` equal to
`trace` by `rfl`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.TraceEvents

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement (leBytes)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (hexBytes)
open Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli (trace)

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

local elab "chars_of_hex_dh" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let sLit ← Lean.Meta.whnf eWhnf.getAppArgs[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

local elab "str_of_hex_dh" id:ident : term => do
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
  | [_, _, _, _, .run ev] => ev.coins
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

@[expose] def dhEvents : List CliEvent := [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4]

theorem dhEvents_eq : dhEvents = trace := rfl

/-! ## Fast `leBytes` Constants & Raw-to-Fast Bridges -/

@[expose] def bun0Bytes : HwBytes := leBytes 1813 0x627fac8bff0348b0c032b515e585e882aa28244c58ceadfb6f2c8876f3506df7050575a2a18d250abc139a223a67c035f2662ca6f6beb211de1200671c8323fe325df9a41280bb4aba6ad40bf0575cb612f816e75b9f8efe23a88f6b6bb02019c7089f6a44a4192619751ad2bfbd97786f69f870782bc1437a1c5432910070899f9861bf6442bfc650aa3795797e2ae2460699a71a2d491830adf1bfc435559d0a393bdae80abce052688e0c0a6c59369137d6287b5c4c6a89e40905fcafa29b87755e722bb9454a7b8759136f0ba9ac38fca225ed0ea618a542e67c35e81a5b8776129d5867eaca617f82831c8509b6b48b5d013b90b2d4526ad80faa8b4c32c79c6ab01db989b7706bc215a6e4cc84ed2339dc481a861d83cb1beb82cf21bf7ba1cf422cd8b829089cc54b9a34028b04df24c90fbf6a96506c8d03925e55ab4f99397236f9f13462c5cf26bf8d90f7c6407062aaa082527cc4e2031758b92765d2a57551892968adfa5d113c72955a02c9333955072fcd8bb835e2e814d4161349cb6c92475de6b980874e796a339ff66058e32cbca8f390b76f3be9cb637c8622ac2a8ed8a18f5386c95133c3b9206bd64e5913464220f1410af120141c42907303f1e61287d43ee913ab868c38738a3b08c15ebc9141fba83f78f3a64451626adfc966c7af03b1bddbaa77d4a4cb252a06c8eba6e8734a2c0bcdaa2c2782d959e236a396b93e2ba14769485b3bd1bf623725870fc3f6a886933d0e43105f87478db30f31dce0af1541a764100ce5b292303e74766957a28e4bd4a45140844254387eeaac3402acc1fc2f58325a3f50ff1e173686511712e3db626631bbb1fbb58cb3929287cada9d4773d155344a15c4ed60990e5a9a326ff17952265ba293a88646d922998fb7baf8b868dd24f850118bffca0c889d56de0751538c665fac0688282bd6ae80051e59ed5a1b4da525994561f9632c0b02468db5ab480cf3fabfec860d0b4250316d723bc84b2693183bb53a3ca2ce378b79813c3588b2b74344660a1a6b9c5c3d27f77c03a41615c686c99b2e78070f841650624110b688318c561cc03ac65ba3a1419a60bb58b451997c50ea1b2ab32899d86a80b510632f64191316134c2ac46f8fe4fc61141baf92864942356a358f7002b27a96f92a14e59ffca5cb3bdb02ac9b9292ec6fb24c42922216bca5a8865d77bbc05f09486459929897b3bf3ac17070d697807e7915582289de265787ad287a2828329e21bda629ad15d7922879a68c88ccbb69a9107a5fcdb27119170540e469aae1f64149f08f86c14b666294941578b8a6674bdd5926b996d7410df6bea443c2a4c10ec161ca954009ac0b931626283a69834ae15542267744f4e85ecad5ad695f90f23a0016474f6561892125982c6021f7857c60ae534cb79e2941c80642aeb2fe257a69c6126326a5a58fa58d1157f2cf7a8a5d1cb98cc7e55c1637b33b917d8b7774b367cae5f54a645e260327adb5bc3155a00c555174b68005256b52263bb6a7dc2c5c7e29c3e91f346534f1e3387688520100ab94e333f06c7468707be0bc32d783579018ce60c03346052b86523b19becd6a0cba09f14381d235217045a448b637e501b48872f3c5625c3e644282b430b18198c130e1a22cec8e7a9c6133605649550532b33111e34ec8dbd550c8611b7c9816da026ac53e856772b789b80828a281641e7430986e12969e746159539ca0b68a53ab460952ef9423ad05e77a74e9cf52582d3b07837566be4fc8527e3b2414e41b84857148416e974962c7864db3116a3a52b21e5c7e227ae749f09bb981aca30aa58716c30061d0620904b5618c7991f0c025ec2f31d8b8576c072172295c6d20a4d290e5586cfca61508af37450f5e55c2a4167358f5327d02f1260b27113b0abc5922b1e4718736dcb4845f56e44b2bf58c35198d74819e40785223f0352ed8dc2bb2061224864f9b2833ac09ca25ac09c7b31a7c9b9f28a87c9367bf96e5117bd96d8a748db2ed84c0eda8768c3de01670c1879d215cbb5c710dea5c6efc78a143476465e614597d37e7744622aeb4d743b5f04711171f1e02d666665d7c67985518fe27475a1725cb2194e7856aef7236acb84cb6668960a5dc9a5d7a5ea2118da6c0bc1493522078fb7431206e116f78072d436c174ddcd75acafe7df6a53bf915786a4eb371a13bfba99f505c7ac2a7458303919715aa6432c259a4235c3476c9ed682ad40790646b72afb4a83442745374f7a1a1e69d8238969dc46267f23b7cf184cde0e9a5e6e9b6379399711f1b102ac3fab372a617bc50b981a8d760c988bc0c015864930e73a808000000090ac1aa990a4cbd3b772e51b1e8e2656d9df2297ff1af29c98244a78c3fcfea64689653e280aa7564f9a4f48fd1437cb87e75435627bb9c96abc674fb9158bd691814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b605000000070000000000000000000000000000000000000000000000000000000000000000000000000000000008ae
private def bun0Chars : List Char := chars_of_hex_dh bun0Raw
private theorem bun0Raw_eq_hex : bun0Raw = hexBytes (str_of_hex_dh bun0Raw) := rfl
private theorem bun0Str_eq : (str_of_hex_dh bun0Raw) = String.ofList bun0Chars := rfl
set_option maxRecDepth 4000000 in
private theorem bun0Go_eq : hexBytes.go hexDigit bun0Chars = bun0Bytes := by rfl_kernel
theorem bun0Raw_eq : bun0Raw = bun0Bytes := by
  rw [bun0Raw_eq_hex, bun0Str_eq, hexBytes_ofList, bun0Go_eq]

@[expose] def coins0Bytes : HwBytes := leBytes 192 0x26964f30e299608354c3ce2401e61e48206f8f36b8468efae8fb77c01904264ab2daea269c83cedb4f7616bca4c120c0a7f0fd3fbac816d142a87c8c5ca00e06194c2f1c9d341dfcb87821080bc6a13f41633107a522561e2ee31e14080ac5d5bd7a37ba2d11d2f43afbc79de71abd84347a2a84d8fe373f947abafc34fa96431f2a1aa46a997f38cc8b043bffce0a32afdd5412d90a34e6f2508b05e31013059ebeb27d522a4e8b1b9ec6ebbda97281992ffac69a7acd4c118e846ea93bc949
private def coins0Chars : List Char := chars_of_hex_dh coins0Raw
private theorem coins0Raw_eq_hex : coins0Raw = hexBytes (str_of_hex_dh coins0Raw) := rfl
private theorem coins0Str_eq : (str_of_hex_dh coins0Raw) = String.ofList coins0Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins0Go_eq : hexBytes.go hexDigit coins0Chars = coins0Bytes := by rfl_kernel
theorem coins0Raw_eq : coins0Raw = coins0Bytes := by
  rw [coins0Raw_eq_hex, coins0Str_eq, hexBytes_ofList, coins0Go_eq]

@[expose] def out0Bytes : HwBytes := []
private def out0Chars : List Char := chars_of_hex_dh out0Raw
private theorem out0Raw_eq_hex : out0Raw = hexBytes (str_of_hex_dh out0Raw) := rfl
private theorem out0Str_eq : (str_of_hex_dh out0Raw) = String.ofList out0Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out0Go_eq : hexBytes.go hexDigit out0Chars = out0Bytes := by rfl_kernel
theorem out0Raw_eq : out0Raw = out0Bytes := by
  rw [out0Raw_eq_hex, out0Str_eq, hexBytes_ofList, out0Go_eq]

@[expose] def pt1Bytes : HwBytes := leBytes 19 0x6f6c6c65682d6c616974696e692d6563696c61
private def pt1Chars : List Char := chars_of_hex_dh pt1Raw
private theorem pt1Raw_eq_hex : pt1Raw = hexBytes (str_of_hex_dh pt1Raw) := rfl
private theorem pt1Str_eq : (str_of_hex_dh pt1Raw) = String.ofList pt1Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt1Go_eq : hexBytes.go hexDigit pt1Chars = pt1Bytes := by rfl_kernel
theorem pt1Raw_eq : pt1Raw = pt1Bytes := by
  rw [pt1Raw_eq_hex, pt1Str_eq, hexBytes_ofList, pt1Go_eq]

@[expose] def coins1Bytes : HwBytes := leBytes 64 0xd29f4b1ebb34c5fb9a88a065d0c64af252f6b36390ab32da16b3db3cf2c0f2e13e0edf525b5b21aa9072c613b3758df356802ad08725469c98b873b9461f2523
private def coins1Chars : List Char := chars_of_hex_dh coins1Raw
private theorem coins1Raw_eq_hex : coins1Raw = hexBytes (str_of_hex_dh coins1Raw) := rfl
private theorem coins1Str_eq : (str_of_hex_dh coins1Raw) = String.ofList coins1Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins1Go_eq : hexBytes.go hexDigit coins1Chars = coins1Bytes := by rfl_kernel
theorem coins1Raw_eq : coins1Raw = coins1Bytes := by
  rw [coins1Raw_eq_hex, coins1Str_eq, hexBytes_ofList, coins1Go_eq]

@[expose] def out1Bytes : HwBytes := leBytes 1813 0xb42a96dfc7a8a6d25abee582e4b78cea7fadac372a1824a1e626760fe6ff6c9e34b2c6f03cb0501a903a303f516d73b2db2a00072963704437743abdce9db0dc84fd0ba040ec002e7baf168e128381ea90c450e953c86ccb291155d636cbd1b560de601ba52819dc2272f5e82e1fa3962fb32205351bc1ffdc5466b3db95ac329db4a737713a2b490456ae8fada2e9ba4550f9153fa011cc5d9cd2f0a3bf536fedf72c797f8f0582d2a1dd5cec9691a837e7d5f74e8993b8126331de8288bb54d6f29b2bd3ac0fc96ce62e013b07ea8cf6796c7b526ed61f4eadc6d9672a5c71b5b4d1e69d374456f3b914a23a0c58ddc2e0cfdb434ca164fa8928d637d9434e9f4a19a7d57785ee084ca2d9350115ec2a56fdfe5e6e4d36c992a9ff42598279e32cda1c5b345c77f6fcace6d3c05989c16443b0198a4430dd5f2201b6bc024ce4abf131369ed8e983942e19e39930ed26ed7c7461c962453cfa647e37c58b7a72730db8a5d60dd8a2a9afb3beb9bacf4657b7926aac6e524367ebee8716bcb68cace7e857b472fa59325e7df90a65f75ed132b5c410b80565daf1cbd26ef53ef459de28227ec0500ff994facb3e97925f187e902475c8b0b4deac39a887024e09c951dd07b1c8ec6f88b457144b6711f37789a0800cd689d2bbf117ca9302a01824d436c19bf7ca05c27d5ecb8d535098fcb6bcd1ec09d1fa58c0dc810cc9b53238d8d89ad152c4059e12095b07977a07b68006c97255d442475b5491d0497885d69dbcf3b1b4545c8e767e26e87f270d0aed90e54e267d0b4c48ca1090e437135bdaddea439d7d0fa04c446d4d45b5f11cae388f7956e01edc102b0766384ebd775eb816a5a9ac26143ec6c849ef7931ab44c83ea3d47dc0f0f06893f8e344aec2387347f66b1a7a2887f6c608721283f1778bc2bebc1a2347ddb961ec2c4d198f4c9516f05b7b570a4bce3fd8a2ddf5e5fecca255f209c0e5bea962fdceff96dbb7a8e8fad916f9058e4ce958339f95ed69432f6e4a3a9d33bf35b03b59cb896782b88bff16e27c11311ec4c006a58b8c1532bb525a72a3b7dc90e757c1b01647ac36b866bad55fa2f0da38a0139d21f079be85160334fdac98bdfeb68871e35213db43035f7ba38a456b0e29841ac3d4ced36c5f0b184b1fb44c3dd2993bb179ed6108d317bcf62d556c1366f797a44bd7d1b2585dd9fce77b25f32fc4ab1b1fa46b7ff2bc5adb73a0fbef2a60c09d3fdea2b1a5ed88b6da60c3bd3b2be0c331e6ce080835561884cf82745d1265b3d8a0d5726292c1d4191ae51ed8bf94125accd3aaf8fdde3a34218457bc05916295707c07e299a86856ec3fd6d30c73d709e4c5dd70dda07c29998c03f726117b5ec13279b904e3b715faf9761744f292833392fd0950fc7b2e6308e08fcabe7d852440067aa9dc4da1e2c3e5342580fd96a8a9c7b30bac80c5a4902989a7399a01da490bbc70b48f02fc3d11d9416c4e46eb691e2c663138cd576cc79ac8d5adf247b36b6cd9e5e8a04c374ca8cecb14159a294b149a6401eb19a4def3c4a0f66c4ac306b91292c477fabb4e282cdf2edb540ce09c61bf7f134f2ceaf617bc03fe047b4d5fe42bc7486bc2dd43e98e0d4baea36a4cbc16ff724df76ef4adaec83fde1d7001aad07b7ce3ce98a5829dc13f22f44c152cd6cb6245aefc3d7e2764bf795c64a1959fb6445c00293fd380ea76a052840184a2bb786a83f260b3ae9a4a32bda75fa24bdb4130d8c1ddd36f948b548557852eb7890f1194eb5d1e929a57c0d304666e3909429b4d2eb1eb5040febd7e88c7d16695fa45af26587a82e36f7655a39190bdde536d501169a29df89e38ad467374b25201a1057d2dfb2ff41261c1c039138ec8a41b1b80d7dcfd525bb84e94a1f126a5010f04414c22c107f7de161d2e7390cb291c163285dd4d816fb137d8c1887007fb458eee73beecd9289453829e6869b6e4240a18c5334ba3f64144ed7b58ac1cdbf6ddef93aa64ce716c130cb6419e10a0a1b38b07cb4ab66348a7f03624ee33ebcb3cb81b4cbf9204b7f6ac5edb9a2bfd8b27f8d037534f41a994293a1aa2a1fe72c59e9f45af08afcb7f995a36e1ea386abd57873249e8a85374526a9ddd5bf2b94d5813d9792c1fac610337404fe8b49af34604b0c177ad64ea0b19c5cf3f96a292dce6860e598e3a06d184059f6ef89cb80872c8e4080ca1420938073008d728b8c86a4b7a46164201f6e5d4c3b2a10f8e9d4c8b7a102f3e5d00016b5a4f3e2d1c0b9a5f4e4d3b2e1c6f8a0024320b8cdd0fe997174ce780528bf9ecc13020f000fc44144b1638e063bc8c1218a50001010101252adbc5fd668244bee2b702b903547bc7e9761bdc96f03ff507deb278ea5657291a2022001800103fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b05210a44019f223c01432d659f6956d79efdb84cf363bd3effef89cb39f4513184d598b479f75a05211a4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab0521124403
private def out1Chars : List Char := chars_of_hex_dh out1Raw
private theorem out1Raw_eq_hex : out1Raw = hexBytes (str_of_hex_dh out1Raw) := rfl
private theorem out1Str_eq : (str_of_hex_dh out1Raw) = String.ofList out1Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out1Go_eq : hexBytes.go hexDigit out1Chars = out1Bytes := by rfl_kernel
theorem out1Raw_eq : out1Raw = out1Bytes := by
  rw [out1Raw_eq_hex, out1Str_eq, hexBytes_ofList, out1Go_eq]

@[expose] def coins2Bytes : HwBytes := leBytes 32 0xdc7f85979eaf14f7fb49936bd882f71348114868c9e6902973986d357f2a7e27
private def coins2Chars : List Char := chars_of_hex_dh coins2Raw
private theorem coins2Raw_eq_hex : coins2Raw = hexBytes (str_of_hex_dh coins2Raw) := rfl
private theorem coins2Str_eq : (str_of_hex_dh coins2Raw) = String.ofList coins2Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins2Go_eq : hexBytes.go hexDigit coins2Chars = coins2Bytes := by rfl_kernel
theorem coins2Raw_eq : coins2Raw = coins2Bytes := by
  rw [coins2Raw_eq_hex, coins2Str_eq, hexBytes_ofList, coins2Go_eq]

@[expose] def pt3Bytes : HwBytes := leBytes 21 0x796c7065722d6465746568637461726e752d626f62
private def pt3Chars : List Char := chars_of_hex_dh pt3Raw
private theorem pt3Raw_eq_hex : pt3Raw = hexBytes (str_of_hex_dh pt3Raw) := rfl
private theorem pt3Str_eq : (str_of_hex_dh pt3Raw) = String.ofList pt3Chars := rfl
set_option maxRecDepth 4000000 in
private theorem pt3Go_eq : hexBytes.go hexDigit pt3Chars = pt3Bytes := by rfl_kernel
theorem pt3Raw_eq : pt3Raw = pt3Bytes := by
  rw [pt3Raw_eq_hex, pt3Str_eq, hexBytes_ofList, pt3Go_eq]

@[expose] def coins3Bytes : HwBytes := leBytes 64 0x57904732f1bc41dd3191d85cef29f61ab333f1de246c0abcddcea107072d855093be3b938e1c1bdc84ab9a4b668286edb5e044ad5e685c2894166463ea1f01b2
private def coins3Chars : List Char := chars_of_hex_dh coins3Raw
private theorem coins3Raw_eq_hex : coins3Raw = hexBytes (str_of_hex_dh coins3Raw) := rfl
private theorem coins3Str_eq : (str_of_hex_dh coins3Raw) = String.ofList coins3Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins3Go_eq : hexBytes.go hexDigit coins3Chars = coins3Bytes := by rfl_kernel
theorem coins3Raw_eq : coins3Raw = coins3Bytes := by
  rw [coins3Raw_eq_hex, coins3Str_eq, hexBytes_ofList, coins3Go_eq]

@[expose] def out3Bytes : HwBytes := leBytes 89 0x12cd9613ffc7df0400010101042a504bb84259e0794d9931b632053c423ec387082bd97e3a0efb86c108bfb90a982022001800101814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b605210a4402
private def out3Chars : List Char := chars_of_hex_dh out3Raw
private theorem out3Raw_eq_hex : out3Raw = hexBytes (str_of_hex_dh out3Raw) := rfl
private theorem out3Str_eq : (str_of_hex_dh out3Raw) = String.ofList out3Chars := rfl
set_option maxRecDepth 4000000 in
private theorem out3Go_eq : hexBytes.go hexDigit out3Chars = out3Bytes := by rfl_kernel
theorem out3Raw_eq : out3Raw = out3Bytes := by
  rw [out3Raw_eq_hex, out3Str_eq, hexBytes_ofList, out3Go_eq]

@[expose] def coins4Bytes : HwBytes := leBytes 32 0xbb31598a71ae6cb2ceb02128d190795a79a42da916338bef1b32ea039432b9be
private def coins4Chars : List Char := chars_of_hex_dh coins4Raw
private theorem coins4Raw_eq_hex : coins4Raw = hexBytes (str_of_hex_dh coins4Raw) := rfl
private theorem coins4Str_eq : (str_of_hex_dh coins4Raw) = String.ofList coins4Chars := rfl
set_option maxRecDepth 4000000 in
private theorem coins4Go_eq : hexBytes.go hexDigit coins4Chars = coins4Bytes := by rfl_kernel
theorem coins4Raw_eq : coins4Raw = coins4Bytes := by
  rw [coins4Raw_eq_hex, coins4Str_eq, hexBytes_ofList, coins4Go_eq]

@[expose] def body1Bytes : HwBytes := leBytes 1812 0xb42a96dfc7a8a6d25abee582e4b78cea7fadac372a1824a1e626760fe6ff6c9e34b2c6f03cb0501a903a303f516d73b2db2a00072963704437743abdce9db0dc84fd0ba040ec002e7baf168e128381ea90c450e953c86ccb291155d636cbd1b560de601ba52819dc2272f5e82e1fa3962fb32205351bc1ffdc5466b3db95ac329db4a737713a2b490456ae8fada2e9ba4550f9153fa011cc5d9cd2f0a3bf536fedf72c797f8f0582d2a1dd5cec9691a837e7d5f74e8993b8126331de8288bb54d6f29b2bd3ac0fc96ce62e013b07ea8cf6796c7b526ed61f4eadc6d9672a5c71b5b4d1e69d374456f3b914a23a0c58ddc2e0cfdb434ca164fa8928d637d9434e9f4a19a7d57785ee084ca2d9350115ec2a56fdfe5e6e4d36c992a9ff42598279e32cda1c5b345c77f6fcace6d3c05989c16443b0198a4430dd5f2201b6bc024ce4abf131369ed8e983942e19e39930ed26ed7c7461c962453cfa647e37c58b7a72730db8a5d60dd8a2a9afb3beb9bacf4657b7926aac6e524367ebee8716bcb68cace7e857b472fa59325e7df90a65f75ed132b5c410b80565daf1cbd26ef53ef459de28227ec0500ff994facb3e97925f187e902475c8b0b4deac39a887024e09c951dd07b1c8ec6f88b457144b6711f37789a0800cd689d2bbf117ca9302a01824d436c19bf7ca05c27d5ecb8d535098fcb6bcd1ec09d1fa58c0dc810cc9b53238d8d89ad152c4059e12095b07977a07b68006c97255d442475b5491d0497885d69dbcf3b1b4545c8e767e26e87f270d0aed90e54e267d0b4c48ca1090e437135bdaddea439d7d0fa04c446d4d45b5f11cae388f7956e01edc102b0766384ebd775eb816a5a9ac26143ec6c849ef7931ab44c83ea3d47dc0f0f06893f8e344aec2387347f66b1a7a2887f6c608721283f1778bc2bebc1a2347ddb961ec2c4d198f4c9516f05b7b570a4bce3fd8a2ddf5e5fecca255f209c0e5bea962fdceff96dbb7a8e8fad916f9058e4ce958339f95ed69432f6e4a3a9d33bf35b03b59cb896782b88bff16e27c11311ec4c006a58b8c1532bb525a72a3b7dc90e757c1b01647ac36b866bad55fa2f0da38a0139d21f079be85160334fdac98bdfeb68871e35213db43035f7ba38a456b0e29841ac3d4ced36c5f0b184b1fb44c3dd2993bb179ed6108d317bcf62d556c1366f797a44bd7d1b2585dd9fce77b25f32fc4ab1b1fa46b7ff2bc5adb73a0fbef2a60c09d3fdea2b1a5ed88b6da60c3bd3b2be0c331e6ce080835561884cf82745d1265b3d8a0d5726292c1d4191ae51ed8bf94125accd3aaf8fdde3a34218457bc05916295707c07e299a86856ec3fd6d30c73d709e4c5dd70dda07c29998c03f726117b5ec13279b904e3b715faf9761744f292833392fd0950fc7b2e6308e08fcabe7d852440067aa9dc4da1e2c3e5342580fd96a8a9c7b30bac80c5a4902989a7399a01da490bbc70b48f02fc3d11d9416c4e46eb691e2c663138cd576cc79ac8d5adf247b36b6cd9e5e8a04c374ca8cecb14159a294b149a6401eb19a4def3c4a0f66c4ac306b91292c477fabb4e282cdf2edb540ce09c61bf7f134f2ceaf617bc03fe047b4d5fe42bc7486bc2dd43e98e0d4baea36a4cbc16ff724df76ef4adaec83fde1d7001aad07b7ce3ce98a5829dc13f22f44c152cd6cb6245aefc3d7e2764bf795c64a1959fb6445c00293fd380ea76a052840184a2bb786a83f260b3ae9a4a32bda75fa24bdb4130d8c1ddd36f948b548557852eb7890f1194eb5d1e929a57c0d304666e3909429b4d2eb1eb5040febd7e88c7d16695fa45af26587a82e36f7655a39190bdde536d501169a29df89e38ad467374b25201a1057d2dfb2ff41261c1c039138ec8a41b1b80d7dcfd525bb84e94a1f126a5010f04414c22c107f7de161d2e7390cb291c163285dd4d816fb137d8c1887007fb458eee73beecd9289453829e6869b6e4240a18c5334ba3f64144ed7b58ac1cdbf6ddef93aa64ce716c130cb6419e10a0a1b38b07cb4ab66348a7f03624ee33ebcb3cb81b4cbf9204b7f6ac5edb9a2bfd8b27f8d037534f41a994293a1aa2a1fe72c59e9f45af08afcb7f995a36e1ea386abd57873249e8a85374526a9ddd5bf2b94d5813d9792c1fac610337404fe8b49af34604b0c177ad64ea0b19c5cf3f96a292dce6860e598e3a06d184059f6ef89cb80872c8e4080ca1420938073008d728b8c86a4b7a46164201f6e5d4c3b2a10f8e9d4c8b7a102f3e5d00016b5a4f3e2d1c0b9a5f4e4d3b2e1c6f8a0024320b8cdd0fe997174ce780528bf9ecc13020f000fc44144b1638e063bc8c1218a50001010101252adbc5fd668244bee2b702b903547bc7e9761bdc96f03ff507deb278ea5657291a2022001800103fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b05210a44019f223c01432d659f6956d79efdb84cf363bd3effef89cb39f4513184d598b479f75a05211a4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab05211244
@[expose] def body3Bytes : HwBytes := leBytes 88 0x12cd9613ffc7df0400010101042a504bb84259e0794d9931b632053c423ec387082bd97e3a0efb86c108bfb90a982022001800101814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b605210a44

set_option maxRecDepth 4000000 in
theorem body1_eq_drop : out1Bytes.drop 1 = body1Bytes := by rfl_kernel

theorem out3_split_eq : out3Bytes = wireWhisperTag :: body3Bytes := by
  decide +kernel

end

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.TraceEvents
