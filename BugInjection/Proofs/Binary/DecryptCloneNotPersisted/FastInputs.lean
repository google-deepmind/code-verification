/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import BugInjection.Proofs.Binary.CkptMacro
public import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public import BugInjection.Proofs.Binary.SharedFastBlobs

/-! Pre-elaborated WHNF `Inputs`, stdout, and exit files for `keygen`-bootstrapped `DecryptCloneNotPersisted` (`FastInputs`). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs
open scoped Symbolic.BugInjection.Disproofs.Impl.CkptMacro

def lblob0 : List (BitVec 8) := fast_hex_chunks ["7265706c61792d776972652d7472616e73666572"]
def lblob1 : List (BitVec 8) := fast_hex_chunks [
  "034412210594d7e246b2890e335b04438f3c8971df34ce84677562878cc202dda50cd091411a210554e67ce81204598f67329b5b5dd77702b6c9461a89cd2f2f9ed9df3ca2c3706f229f01440a21051dc3948c03e9693ceb16f7",
  "05bb6c862e4437952b5e18437bf3eff9a87d64765f100018002220033a55ba9f4e59d27c1ecc2b6aaf2198185c3d451b91dfd0a22dfb33d9acfc772a2501010101002f78272d6fed647709a743b6f37fe6c9b9b068f8c85b7008",
  "c851f16d0a0e0fc23224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f601836fc3eb36fffa7728d7083001380142a10c080f12d9e4e89059ae37b96109b15efc20bcc474d2171e55bc1a",
  "ec1551447897b8ee4b5bcadb6e946db7aa28a3dd10c6874c83a0cff7f317df005f66f018805323c7ff422744f84bf1b530731b062c92ac0d3ffda9a083a85ee3bb88121eb401eb5528e9286f28b60a8482978834a7b325a53394",
  "04f2d7311e4884fb3611c89f055cb65113b1cd67ccd6ba657c290595c2e3020584879b5fcf2d06fddb36bbb900b678081549bd13dabb41cdd97dee168045bd559cf6518d95f1f8a66852e0921b78eafcb06291ef9eb58e4460fc",
  "cd82fdef86c6f3de035f29b83447898cfb0ca6305d998489a52b19478d3fa7d629159d6eaaaef18f538106e2b4ea90b2f2497f35d96bf6ff19e003d00656cdc8743798a11e8680280a98ff18e78327ac78ef7033d7ac2a31f54b",
  "660305741b92fd7de61f8810a7dad59b8979c6e80532016192c0287a091b154c2e78727241a8fafcdd4c7a496665e39abdf5dcac40d72e0b1c68332a16998ba485de0b459506987c234ea56fbb41c08f3406907491d785377572",
  "66109e9d07ba3d102174c408bae90c435b5ce6d64b64412944e24b5637a238bd633bb1402b9915133b83879623d278c47793fa600223fae7faf0d067e1cba97589285b8369766bf2743911067da5b496ec99bfbce495eae78355",
  "760c34c57568057de8bf809d84696c4547e3979cc8432dd5b114b53e641ef231e25874d746a569c5125bc7ba95b1a9ce8c72e9ac91fd760f3c755590b471bd6b253d197eec26028bbeccbe7acb5cdeb06a307449d191709b0441",
  "eeb75a8dbc45e018c643a67be2853c4f2dc947e2f6ca310f494ce0ca05ef3bd2b3eb97d174170f5e4ae74fd932e055e3b92e022bbd0d70673d912fa4e14c86277911eb65d7e72c7b24214613ad8ee46b361218abeb8fafa30e3f",
  "4b6077b46b1efc162e0589374d9d4076a49f6a2737dfb01151abbc431f27d3566e38e1db6a58621c20a58697d7867da3c938a04bdbf89cf44bca033ae16860b94caf3a0c5b584bffd8e74edbe75c9be39d2e9911fb860f50101e",
  "f5d7b1df15f4fe44f69be0eb927e18321a7d866c358730be2e408edd68e2c68353ff4867e701911614450de61a79c67f999a0702daaae04be9fffeb92943227987bff34d69ecff090ab3f9595aacd9c51cc6b30f762b7c980228",
  "913e05ca9f540f6f79d485b3ffb2808b03a4c80679dcd00b782c72c3768abc9b53829fe30aa91e709928744b604e0efb3201bab35a9e0fbbc9b58af0b997f343d70ba5094bc5da166e3df22559f5f406945d0ef958b717d5877b",
  "8be7704f2f2cc5501eb8d8780e491c07b0ecec17936ece4967db01651cb4e5c31fe37880776756317a585b486cc7e6d37148df2a9a125e0276d780bbaf2c4b959bbe34f86381c48125e9a1618490be7966886284f9fdd774b08d",
  "a83ab0ab67c51b71a1f22039efc94ac50726a06729e7e62ad850a1b99347c8da349656770ae5ff7bc906824179e016c7976d72ea0b563a2417e73a99dbfb42f38d7ad92b14d0b6bd1d2c6d840ed232f0130dbef19c4a3b98b6ec",
  "9c89bda3a66c2fd7cefe8a43d4dad129390096ba9a96f481b57999c93af654e2cf01b06fcab1aff459392e6942b490581ffbfca84e489466330c36452d6a87123b4c701099e0cf1c5a8bfaf94975e39e4a8d0a930b8e461cae2b",
  "15018160db86e1754e531a40e8f624c509274ef5b36e5389644315412c7e5ec1949152e42633082a9f0b9252fd5f5112877f95030b976cbe17237c9bf8c3eb6934c24b668523b6c46b2b1b0493abcb84bd42f1c38d6029d757ad",
  "3495ba6aba8c096b708fb7df68525abaf87c773f361e388d5939b4c7ecaa8ad557892ef726c235def5b003a6e7f3898f8be168beb88e84eaee02516c16e4c2a7f2c2d4cffb7ffca8428ba6f74c3c2c1ac9c13a664da350480c49",
  "7630aeb65f35dfd62b2d0f44ab934f4153ada291ee50d1ad98bfa75b2c165cbe1761b684191a4b7b870f47b969b258d5c89780247868c5da2fd352b1d684a409ec000e2c8d0604771463224f2510399a89c86e6deaab521a61ed",
  "9037c19a40553776345ba823bd14653d1a3173ebf39203b68a37e03e538bf9fc8fe59acb3aae022a4b6795f0db5164249ede53f7538811f6342d6f7532a92bb7bfbe6b734d0a710e85ad1a658dedd9ab4566aeaf7f1f6c0b3f46",
  "0088e0e143af67c3d142731508"
]
def lblob2 : List (BitVec 8) := fast_hex_chunks [
  "0a9f0308041221056fa4f0e3e5bbfcfd9b6bb7dc17baf2ce95056b57540e69408b43221ae74bdb391a210554e67ce81204598f67329b5b5dd77702b6c9461a89cd2f2f9ed9df3ca2c3706f222008cd5e840558697c3888cc964f",
  "d7c9a7318677b181656f9c320d0a6f0541e25b32690a2105a943607d8efbc4b27e0dbfe6bb85849ce0bfabc0a2e5d8080b4df662e72dfb371220c82a47d926eabd999c0efe61c56709734ee8fd07a998dea49755a50873901945",
  "1a22122022bb8282955ce26c445585ff522818d4d6ed27f249bee0f1843b113331cb063b50d70858ae116a210594d7e246b2890e335b04438f3c8971df34ce84677562878cc202dda50cd091417a9e010a280a20881a27f7d1c0",
  "da9a785813f7fdc840cacefe4b8fc0431ce9d558b511dd2b6db41001180122001a7232700a48080112440a206ac26f1dcfe8e8d8df63da4fdc1a310f4daca8392c8e5084ee85b4c9264d67da12200bfbebe397a9045d56930678",
  "49932dbb174be8f445b8d178415a9657bf50367e1224083010101a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a00"
]
def lblob3 : List (BitVec 8) := fast_hex_chunks ["683c25b9cafec9e97af95bc422f440826bf7a4f45655c941c5fff0fc38f9d929"]

def dcpFastKgInpARaw : FastCliInputs := sInp21
def dcpFastKgInpA : ProcessInputs := dcpFastKgInpARaw.toProcessInputs
def dcpKgFilesA : List (String × List (BitVec 8)) := sFiles20
def dcpFastKgInpBRaw : FastCliInputs := sInp20
def dcpFastKgInpB : ProcessInputs := dcpFastKgInpBRaw.toProcessInputs
def dcpKgFilesB : List (String × List (BitVec 8)) := sFiles19
def dcpFastInp0Raw : FastCliInputs := sInp12
def dcpFastInp0 : ProcessInputs := dcpFastInp0Raw.toProcessInputs
def dcpFiles0 : List (String × List (BitVec 8)) := sFiles14
def dcpFastInp1Raw : FastCliInputs := mkStdInp ["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] (sPfx3 ++ [("sessions/5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1", sblob62), ("coins", sblob72)]) lblob0
def dcpFastInp1 : ProcessInputs := dcpFastInp1Raw.toProcessInputs
def dcpFiles1 : List (String × List (BitVec 8)) := sFiles16
def dcpFastOut1 : List (BitVec 8) := lblob1
def dcpFastInp2Raw : FastCliInputs := mkStdInp ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] (sPfx2 ++ [("coins", sblob71)]) lblob1
def dcpFastInp2 : ProcessInputs := dcpFastInp2Raw.toProcessInputs
def dcpFiles2 : List (String × List (BitVec 8)) := sPfx2 ++ [
    ("coins", sblob71),
    ("last-resort-kyber-pre-keys/1.base-keys", sblob59),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", lblob2)
  ]
def dcpFastOut2 : List (BitVec 8) := lblob0
def dcpFastInp3Raw : FastCliInputs := {
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := stdDirs
  files := sPfx2 ++ [
    ("last-resort-kyber-pre-keys/1.base-keys", sblob59),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", lblob2),
    ("coins", lblob3)
  ]
  stdin := lblob1
}
def dcpFastInp3 : ProcessInputs := dcpFastInp3Raw.toProcessInputs
def dcpFiles3 : List (String × List (BitVec 8)) := sPfx2 ++ [
    ("last-resort-kyber-pre-keys/1.base-keys", sblob59),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", lblob2),
    ("coins", lblob3)
  ]
def dcpFastOut3 : List (BitVec 8) := lblob0

end Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.FastInputs
