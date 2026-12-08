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

/-! Pre-elaborated WHNF `Inputs`, stdout, and exit files for `keygen`-bootstrapped `PromotedPrekeyHeaders` (`FastInputs`). -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.FastInputs

open Arm64.Process (ProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.SharedFastBlobs
open scoped Symbolic.BugInjection.Disproofs.Impl.CkptMacro

def lblob0 : List (BitVec 8) := fast_hex_chunks [
  "03441221058f077b99cf18821ee2ae965c81e489c17be92f1ee6982468852daa25f2d076381a21054242424242424242424242424242424242424242424242424242424242424202228f01440a210527165deb729563ad8d9111",
  "749def188cef2c168ff56fbe8a4acd3e13f020e04a100018002210f6d1587ca74787803f3db7a7acff53d12a25010101010071d6b872735413d1bcb9aa636938b24b4812a7e80062872644bb494a914638b03224008a6f1c2e3b",
  "4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0fa1b2c3d4e5f60119bd0c2d2712bcb728d7083001380142a10c080ba7d6fd3f62f6a80c1a195beec298e88f40c26ca538dbed93d1830b9eaec0571d5922e6f60e5e1d70",
  "10ef61cecf39106a693dcb46d49111b7e59bf1044882d30bff77d2168716247565c42d7e1630febf9ecbedca70b61f295d6168431aebe2daae25af729942c40d209a1af850ac355fd2d3306e37ba1d3cc6f7a537db53c754d0b8",
  "6b1336e2a8e301dbdfb8f4e7901cb050c4a5dc7988511a0fb173046e2ebe09968a11c8140c83632a4fd0e522dd4cd9af5200cb90b3bb0e8613b1dd5b88e45c3c1948c0e315068c0bb0302e2c98b00be8632db7bbba7d4ecefb43",
  "0db4e2110a9c4c5d74e29885fbbee77d9666b2476cc4ae5a0db9315ae503b391178267d0a7250840fb5225ade383afc517a656141068514c1174bee65ae062c9a9b34c0a338a0d57cd718779c8b1263b319d7802de87cf5c5482",
  "9c71e9931207448683fb291deeb555a56477346d625e88c6cb5a1ea8ddf96a05ad11fa0b97222277efbcb6b5cdc5eb7de32e36d34a68e2c9761ff0fb1117378f92188bd7e56b4dcc0099edd41ddd6706d11571f706bc8c9d6975",
  "3f5e6684a4cf63c937cc4e90f0a6edea6f0867f8dfa3db0fe9f8d1b4b85dafb0911ce568a76f17c166b0c9c1c30ed0923227ae2bee62ae39e5094b6ecc69157ada3335f27533853663e338d1a8d43cd0b0987f9e336a17bb0ae9",
  "bc5c6c67002686fad3623b27bb9cbe970416c048278e4036949737f0a734d0ffae6ec152261b654fcb7ad3881bc426a4ec4f3021906ec452641bd0d1de6b77b3176d68f1a763f559218dcca1af53ec2b336148b079e3d238465b",
  "00d78a9873f2db3c131a834f303760c371100459c276eb0049d2f00d691b8faaec0e8f973a5201d166ebb88f4134d9ae0457962bf94435e47a92caf1ad05f7f75c431c8b487225c3437e91b2553068c85592f655a26b1bf8083e",
  "fe7d404485cf6f34d09b9d36d00c1bb0efa48f9c59633105de574625ab87089eb9b25b2a528f6f352ceabf0bc4c1029c499997eb33139d1365964d2eb5e5116e799a9ee51bb2846ae0dd1da7f6c74d4135925d31790636ec3b3c",
  "d715c6656adf9e1ba4b6a3cc83533a088ad85a5420930ac391365772931ec9cef55e588856f3bd5a677f364e034e426e73b420ad86117f68fe13825b34d3e2b7a2f09d7a10a3ac28752b44aed49bc294e2b64583449d28701e9d",
  "2004acbd09780def8e6f24e61ace09439f8811134f43bd48d009a993437296d96b94561ce718e0b47273ba19292c5e8ac3cd013d8b8a8df98d6fcff61a996593af684aeec792292f7751c8087c5c5cbcb3531cc3ecec89068db7",
  "e454f8014678a0c7eeaae541a436ed5b27929360716a31e99a5d5da2d8c499e1ac7962ab6d7bcab7e723a298ffa568fc1f55a52b4eea4d763e190ac1cf59d622ea97123bbb5f08d96cfa32bbe4ab88d15a0502e1993b6ce84aa9",
  "b99debabeee58e2ffd2008873ff3a8c9ad0dbb1117a922d9bd4ff8334261f37c4d2288ddd8eda7f6beb35b674cd0bc9934fbb7813f4992ffad01bb61dd1db4219133f0b77703c30bdb110d392daa3703c24e66cb0c99841b384f",
  "80c335aaf371137e3a5316ce3067f9f8a68e3a5cf5115c9c3753bdcd015b93da513c116e051eeb0417c6daaa499130a2009a473da36bd87e0aa384a8061edc500bbc32721ca18228780ba8e8cbc1ed873b99ba0698006fc8aca9",
  "8c7374e9ac16f0a40d2744ae5f2372b7b020ae553aea72132e14d6ac6c3e597f1aaa8615218c66068565c0011e5d1c661997698cdd3bfda3c02e10a56107cced7731ef6d4b77745d5680bcdf322ede616661d114edac92b2696d",
  "bd77b94b9ba282545a7b39dd899f8db6f667d83ca1af5cb48ac7d3cb5db6e8c47cba6c0baacdf138ed09ad6e228ded241c67d2e423c42c66c52b323545f13eb77db040d486cb19f201636dd78f0c192d26e9c57e5e70e3c9ae15",
  "16e19a82b21fa606afe90911db0c70fd96731d40c72b0a37319cb02a273d9423a68ca8049ff59b5de1ddcbeff367c4309627dba2d195b804c5048a89d72003109bc5edcbc8d5fe7c61f5416c618a5a90d8ae7aa0d59844c22589",
  "ba566c8258ea39aa9c4ee9ab470bea26275b643217bdba58075e94d2058b8da3377e822eb5f3fa9693a40b465dc2f43466575a5cdd5b2d36c9c8f3383705166f867cee25f6a17f44743fa68ac622bf9aa3e82219542ec4"
]
def lblob1 : List (BitVec 8) := fast_hex_chunks ["054242424242424242424242424242424242424242424242424242424242424202"]
def lblob2 : List (BitVec 8) := fast_hex_chunks [
  "0ab7050804122105f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f621a21055af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c2220b0a675dd6dafde09970f2e955c",
  "4b16b7a54d3680751aa0cd28cc24996a6e90c732690a210545687ff72448518d00d60910373f21ab4715b06eef7d988efe7c359ceb6e28721220b0f80405e30cfed204cfdd56f42792c6764f6f4861d9d4017bcc573e1f606462",
  "1a2212209dc1327437d475468b78d5843710125730a4e600b3ab6eba31e15a9346555b793a490a210527165deb729563ad8d9111749def188cef2c168ff56fbe8a4acd3e13f020e04a1a24080212203d0f21844c15d6f539f72d",
  "2cd1858ed38d5808a82a646f762d3f8a0b05bbfd1950d70858ae116a21058f077b99cf18821ee2ae965c81e489c17be92f1ee6982468852daa25f2d076387aeb02127208011a4a0a2212206f583be3bb5ced751ac44a45e1d0b6",
  "3a7156a9e08812527c64973a8a19d0c69b122408021220462cdee466be55f60b8d2a01fe0e0b35c6b892c66e5154ecb8900b2c84fd44b622201392ab06b598c5700a5fe3becfc5658595dbae70ec9f8e48ceadb659c97b57be32",
  "001af40132f1010a48080112440a208df9a6c612dbe14941bb0dd2016a938fce596241c7d603781e50ccc6665dcab41220fb3bb31127313a5f3b234b4ea127370d0c953439d747222fbcd878ccf93195da12a401083010101a08",
  "000071d6000186021a080000b8720001e5c41a08000073540001b4081a08000013d10001554b1a080000bcb9000107c71a080000aa630001d3581a08000069380001fb0d1a080000b24b000106221a08000048120001578d1a08",
  "0000a7e80001fb951a08000000620001d6af1a08000087260001c2a91a08000044bb0001df5a1a080000494a0001ac081a0800009146000137a51a08000038b00001dfc5"
]

def pphFastKgInpARaw : FastCliInputs := sInp0
def pphFastKgInpA : ProcessInputs := pphFastKgInpARaw.toProcessInputs
def pphKgFilesA : List (String × List (BitVec 8)) := sFiles0
def pphFastKgInpBRaw : FastCliInputs := sInp1
def pphFastKgInpB : ProcessInputs := pphFastKgInpBRaw.toProcessInputs
def pphKgFilesB : List (String × List (BitVec 8)) := sFiles1
def pphFastInp0Raw : FastCliInputs := sInp4
def pphFastInp0 : ProcessInputs := pphFastInp0Raw.toProcessInputs
def pphFiles0 : List (String × List (BitVec 8)) := sFiles4
def pphFastInp1Raw : FastCliInputs := sInp5
def pphFastInp1 : ProcessInputs := pphFastInp1Raw.toProcessInputs
def pphFiles1 : List (String × List (BitVec 8)) := sFiles6
def pphFastOut1 : List (BitVec 8) := sblob39
def pphFastInp2Raw : FastCliInputs := sInp6
def pphFastInp2 : ProcessInputs := pphFastInp2Raw.toProcessInputs
def pphFiles2 : List (String × List (BitVec 8)) := sFiles8
def pphFastOut2 : List (BitVec 8) := sblob34
def pphFastInp3Raw : FastCliInputs := sInp7
def pphFastInp3 : ProcessInputs := pphFastInp3Raw.toProcessInputs
def pphFiles3 : List (String × List (BitVec 8)) := sFiles7
def pphFastOut3 : List (BitVec 8) := sblob37
def pphFastInp4Raw : FastCliInputs := {
  argv := ["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"]
  dirs := stdDirs
  files := sPfx1 ++ [
    ("last-resort-kyber-pre-keys/1.base-keys", sblob26),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", sblob32),
    ("coins", sblob35)
  ]
  stdin := lblob0
}
def pphFastInp4 : ProcessInputs := pphFastInp4Raw.toProcessInputs
def pphFiles4 : List (String × List (BitVec 8)) := [
    ("address", sblob3),
    ("identity-key-pair", sblob15),
    ("registration-id", sblob1),
    ("signed-pre-keys/1", sblob13),
    ("last-resort-kyber-pre-keys/1", sblob14),
    ("public/identity-key", sblob4),
    ("public/registration-id", sblob1),
    ("public/signed-pre-keys/1", sblob11),
    ("public/last-resort-kyber-pre-keys/1", sblob12),
    ("identities/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", lblob1),
    ("last-resort-kyber-pre-keys/1.base-keys", sblob26),
    ("sessions/8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1", lblob2),
    ("coins", sblob35)
  ]
def pphFastOut4 : List (BitVec 8) := sblob33

end Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.FastInputs
