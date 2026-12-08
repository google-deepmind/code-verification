/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealSpqrCerts
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealX25519Certs
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval

/-!
# Pre-Computed HMAC-SHA-256 & AES-256-CBC Certificate Literals for `Cheval26WeakStateIdx1`
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCertsData

open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (aesCbcEncryptFast hmacSha256Fast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs (ikAPkCert ikBPkCert)

section HexElab
open Lean (Expr mkApp mkApp2 mkApp3 mkConst mkNatLit)

private meta def hexNib (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

private meta def mkByteListFromHex (s : String) : Expr := Id.run do
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mut acc := mkApp (mkConst ``List.nil [0]) bv8
  let arr := s.toByteArray
  let n := arr.size / 2
  for idx in [0:n] do
    let revIdx := n - 1 - idx
    let hi := hexNib (Char.ofNat (arr.get! (2 * revIdx)).toNat)
    let lo := hexNib (Char.ofNat (arr.get! (2 * revIdx + 1)).toNat)
    acc := mkApp3 (mkConst ``List.cons [0]) bv8
      (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit (16 * hi + lo))) acc
  return acc

end HexElab

local elab "fast_hex " s:str : term => return mkByteListFromHex s.getString

local elab "fast_hex_chunks " "[" chunks:str,* "]" : term => do
  return mkByteListFromHex (String.join (chunks.getElems.map (·.getString)).toList)

@[expose] def kdfZeroSaltBytes : HwBytes := List.replicate 32 0#8
@[expose] def kdfFf32Bytes : HwBytes := List.replicate 32 0xff#8
@[expose] def kdfPqxdhLabelBytes : HwBytes := fast_hex "57686973706572546578745f5832353531395f5348412d3235365f4352595354414c532d4b594245522d31303234"
@[expose] def kdfWhisperRatchetBytes : HwBytes := fast_hex "5768697370657252617463686574"
@[expose] def kdfWhisperMsgKeysBytes : HwBytes := fast_hex "576869737065724d6573736167654b657973"

@[expose] def serIkACert : HwBytes := [5#8] ++ ikAPkCert
@[expose] def serIkBCert : HwBytes := [5#8] ++ ikBPkCert

structure HkCert where
  prk : HwBytes
  rk : HwBytes
  ck : HwBytes
  pqr : HwBytes

@[expose] def HkCertOk (dh1 dh2 dh3 ss : HwBytes) (c : HkCert) : Prop :=
  hmacSha256Fast kdfZeroSaltBytes (kdfFf32Bytes ++ (dh1 ++ (dh2 ++ (dh3 ++ ss)))) = c.prk ∧
  hmacSha256Fast c.prk (kdfPqxdhLabelBytes ++ [1#8]) = c.rk ∧
  hmacSha256Fast c.prk (c.rk ++ (kdfPqxdhLabelBytes ++ [2#8])) = c.ck ∧
  hmacSha256Fast c.prk (c.ck ++ (kdfPqxdhLabelBytes ++ [3#8])) = c.pqr

structure RkCert where
  prk : HwBytes
  b1 : HwBytes
  b2 : HwBytes

@[expose] def RkCertOk (rkBs dhBs : HwBytes) (c : RkCert) : Prop :=
  hmacSha256Fast rkBs dhBs = c.prk ∧
  hmacSha256Fast c.prk (kdfWhisperRatchetBytes ++ [1#8]) = c.b1 ∧
  hmacSha256Fast c.prk (c.b1 ++ (kdfWhisperRatchetBytes ++ [2#8])) = c.b2

structure CkCert where
  c1 : HwBytes
  c2 : HwBytes

@[expose] def CkCertOk (ckBs : HwBytes) (c : CkCert) : Prop :=
  hmacSha256Fast ckBs [2#8] = c.c1 ∧
  hmacSha256Fast ckBs [1#8] = c.c2

structure MkCert where
  prk : HwBytes
  ck : HwBytes
  macKey : HwBytes
  iv : HwBytes

@[expose] def MkCertOk (saltBs seedBs : HwBytes) (c : MkCert) : Prop :=
  hmacSha256Fast saltBs seedBs = c.prk ∧
  hmacSha256Fast c.prk (kdfWhisperMsgKeysBytes ++ [1#8]) = c.ck ∧
  hmacSha256Fast c.prk (c.ck ++ (kdfWhisperMsgKeysBytes ++ [2#8])) = c.macKey ∧
  hmacSha256Fast c.prk (c.macKey ++ (kdfWhisperMsgKeysBytes ++ [3#8])) = c.iv

structure TrialCert where
  keys : MkCert
  hmac : HwBytes

@[expose] def TrialCertOk (saltBs seedBs sikBs rikBs wireBs : HwBytes) (c : TrialCert) : Prop :=
  MkCertOk saltBs seedBs c.keys ∧
  hmacSha256Fast c.keys.macKey (sikBs ++ (rikBs ++ wireBs)) = c.hmac

@[expose] def innerWire37Cert : HwBytes := fast_hex_chunks [
  "440a210527165deb729563ad8d9111749def188cef2c168ff56fbe8a4acd3e13f020e04a100018002210f6d1587ca74787803f3db7a7acff53d12a25010101010071d6b872735413d1bcb9aa636938b24b4812a7e80062872644bb494a914638b03224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0f",
  "a1b2c3d4e5f601"]

@[expose] def innerWire40Cert : HwBytes := fast_hex_chunks [
  "440a210527165deb729563ad8d9111749def188cef2c168ff56fbe8a4acd3e13f020e04a100118002210a05c5b48492d286787e147d0bd404f882a2501010201018602e5c4b408554b07c7d358fb0d0622578dfb95d6afc2a9df5aac0837a5dfc53224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0f",
  "a1b2c3d4e5f601"]

@[expose] def innerWire80Cert : HwBytes := fast_hex_chunks [
  "440a210583979a6035d018ecf0fb453461b93bcfb9735cd7d545faa52f22614df4e13f40100018002210cf33930a7a585459e3eae6ddf357d92b2a250101010100ccb3bc02c56f1cb004d85344dee22d86d9d3a0f1b96e683f78a2200c4d6c39c03224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0f",
  "a1b2c3d4e5f601"]

@[expose] def hk1Cert : HkCert where
  prk := fast_hex "aa6c42bf234525e1a87dfafde6853fcdfec372cd94ac117a057e7c3552d96937"
  rk := fast_hex "74e9af1a58097005b57794be517872346e3db41dba572b696cd65a66323099ff"
  ck := fast_hex "f6f89823c7f73c10f82b8053ad26166b0aa3f0fc308e34e87b34543ce62fb205"
  pqr := fast_hex "c39436e6c3ed2ae8e711ce8ebc8e5b83b8a1de4ae7bb1ba3e4d4e9371b539b57"

@[expose] def chain1Cert : RkCert where
  prk := fast_hex "b2507c1511d40a5aa4bb98ad3f646d633743d2740f12c66829083605c08d9c6a"
  b1 := fast_hex "e9e2c8ce77da48a29f9da7fe9ffb7d4c73cfa30b35a9514de6001859a450c884"
  b2 := fast_hex "ffd1d6b74c1bf84bd8c49788b8076ae98c606198b40a8e056a497074ee83bd55"

@[expose] def step1Cert : CkCert where
  c1 := fast_hex "8ace84d7aa289d97a6c878ebd67f1aa53e7055989959a75f858fb2e234420e81"
  c2 := fast_hex "04cbfe3649d99fc19291fc939c355b4f11c6194e926e3ade585f32d73846661b"

@[expose] def step2Cert : CkCert where
  c1 := fast_hex "3d0f21844c15d6f539f72d2cd1858ed38d5808a82a646f762d3f8a0b05bbfd19"
  c2 := fast_hex "62562015ba15c97a8220f9135b77965e7c5b4ad80f0ab37517b12c5f15ec974f"

@[expose] def mk1Cert : MkCert where
  prk := fast_hex "bb36e204ae0a131130fd45aa3adb9b4b16aee9ec5c96ef9c76005abadc3919f0"
  ck := fast_hex "1a022a97d38edd9092eefb15fbcb214a9709313b8c53c10c580a532734f09ae6"
  macKey := fast_hex "3900d0a345c1e8d47c5f7fda41c27f42ecbcb812d820b489deeda7330f255611"
  iv := fast_hex "a610e77dff71aad9c2baf78f67ddce8d2d0d1a9fb38dec14963bafb001be1e0a"

@[expose] def sym1Cert : HwBytes := fast_hex "f6d1587ca74787803f3db7a7acff53d1"

@[expose] def mac1HmacCert : HwBytes := fast_hex "19bd0c2d2712bcb75ab17998522cff58ca935d28b02b11622c8f26d0d7694fc5"

@[expose] def mk2Cert : MkCert where
  prk := fast_hex "da3c7055a805c658004344f8fa6a56630a7513edb9661f915af26b7ed2a66c0f"
  ck := fast_hex "f13b6630c5988c3de83da50882ddcad94c9353132a909358f4615e410d58eaef"
  macKey := fast_hex "727fa93c5b34c75065c003863869073472f1effa50c3083d129f2e01a6e57c03"
  iv := fast_hex "79a6ab5ce337bf4a2160831eb950fcc96c5a882e4d2f9d6ed408065e43b65222"

@[expose] def sym2Cert : HwBytes := fast_hex "a05c5b48492d286787e147d0bd404f88"

@[expose] def mac2HmacCert : HwBytes := fast_hex "1ba3bf4619b3015975549cbe9070ade3ad3fdc5d981aec6bc2f4ed37d264df00"

@[expose] def trZ40Cert : TrialCert where
  keys :=
    { prk := fast_hex "303ca5c58f2a0ad3ca30899deb2a853e27fefd08176f2f5833667bd6cd9c7e9a"
      ck := fast_hex "b989ababe20904672b5f9e9bc957461e2b16c1ad716b6fe7a92dd01f410d7ee9"
      macKey := fast_hex "7293bc30b141bf1b76306b862d45dc3c980866fcf93c201b0d105a64a9eea20e"
      iv := fast_hex "420fb843c00dc11a32f210f76c1743889d957968dc67520f26023c203a79f5ba" }
  hmac := fast_hex "825840a29acf0247c1059b0379685407ebc660fd281c6cd98bd55369056e61f9"

@[expose] def trS1_40Cert : TrialCert where
  keys :=
    { prk := fast_hex "59420ead19fa5cf4b1fc39bbe93399426037abfdd2963d215628fccded37ab78"
      ck := fast_hex "9c1a1a15a34eedfe41b329dfc6f8548cc8ec75f93775aff93965d71b86c33cee"
      macKey := fast_hex "4dd4ee917f5056d24c8752004ff5e3281bd410192f3e2a79d83771abf3658202"
      iv := fast_hex "868dc0c0d6f00eadeadede4117234d861879c4949a2a27ee23fa05b6b8caa84f" }
  hmac := fast_hex "daee65e5e1d1b75dc22cc303ac9a69c6414212d49e7e2c5a6e187c560f284a25"

@[expose] def chainBobCert : RkCert where
  prk := fast_hex "3afdb80eaea4007857c75b4acc921209639410f62c87a837f162a7c0e0b4f2ad"
  b1 := fast_hex "b0a675dd6dafde09970f2e955c4b16b7a54d3680751aa0cd28cc24996a6e90c7"
  b2 := fast_hex "9dc1327437d475468b78d5843710125730a4e600b3ab6eba31e15a9346555b79"

@[expose] def hk2Cert : HkCert where
  prk := fast_hex "8577824edc27ea64b6007442bee2b8de8090ccd5acfbcb4c16387d6cd92d95c2"
  rk := fast_hex "b1ec4fe8b8153d77bde1113485a7f23ef4659b0c3ae23fcfeee90564a0e4b941"
  ck := fast_hex "63992812274cdae2b5cf09c0e99ea32b73782b6a5a26b01ece9e2e553e78f157"
  pqr := fast_hex "e054cb8ac4561ef413211cf114e418c8d9e9950669484c29374a5dbf1fbddc11"

@[expose] def chain2Cert : RkCert where
  prk := fast_hex "2a76837b5658535a3435e31d548e647a1ad0048ade1bd4eb8f4d2ba26f7b1d3a"
  b1 := fast_hex "a11d67cd274770dcdef7007f52929bedc3260bbcd6468de819e0c5eb4eb5125e"
  b2 := fast_hex "84c20e6f03334288e2d1ec8496c703b1e9b0dd8f12f33d5c5c44915a184b9ec3"

@[expose] def step5Cert : CkCert where
  c1 := fast_hex "a44e51404277c41d880f647b73b615cfbfb4cfb950f6965a76007576b656dd01"
  c2 := fast_hex "332c1abdd3410197ff6e013c13231a7928922727d03ee800a0f234f0d135becf"

@[expose] def mk5Cert : MkCert where
  prk := fast_hex "aaba5cf2f28c43b94fb866d47c367fa850bfa1dd57ac898dddfd160a8d457b0f"
  ck := fast_hex "f57314777a86239e3fba162bfc7bcb72e91eae7686e28b89b4137bed6f4f52dc"
  macKey := fast_hex "3cee22bf71d8c973be373672f2d654ebb1319c658616cf6bf73b2419fbe94e42"
  iv := fast_hex "e1e92bd0e77fdc7875d5254f167691eb973e0d4a24ade881327be17e07406347"

@[expose] def sym5Cert : HwBytes := fast_hex "cf33930a7a585459e3eae6ddf357d92b"

@[expose] def mac5HmacCert : HwBytes := fast_hex "830b0f13f21c71ff1a45cc8b6c37777569324bcb321b415bcb6562eda758fa2f"

@[expose] def chain81Cert : RkCert where
  prk := fast_hex "84128e91818067b8e66371e7c9352437459de3229cd023f67cc2ef927e3f98dc"
  b1 := fast_hex "5c5ac1415ffb94b98a9c68ab9290994db816c6f73e77748c684643cd50edeaa4"
  b2 := fast_hex "c78647e083cd73569cb5dde530da197e7684b0d7900af4240358345395657e3a"

@[expose] def step81Cert : CkCert where
  c1 := fast_hex "8b5cf9fe4cf67f840b0543bdd9884b21407381a75d9800baf065833e5263a46d"
  c2 := fast_hex "89f1fa255a68a74b6aecccacdc2109f25c95c64a66b76e50af2ec43dcbd75b4f"

@[expose] def trZ81Cert : TrialCert where
  keys :=
    { prk := fast_hex "a5292f0246e95adc5a05bca302aa0515785904ab76d271486f26238877ac5461"
      ck := fast_hex "29ece53e75a083fc9e98fab5843f7e978b7e9fb853a855241437d16cd9e5531f"
      macKey := fast_hex "9854cfdbe955414215c97e10b9bbe5b118d5a1c7312d70dd236b4d6e569622b0"
      iv := fast_hex "517429de33f53da641f6316dc105918a67cae475958ba0e056190e7726b44e53" }
  hmac := fast_hex "7ff1fd4c9cf05b1fd0a8c8e5a329db944214db5a865c48392670c09acb6fd6d6"

@[expose] def trS1_81Cert : TrialCert where
  keys :=
    { prk := fast_hex "9244de92584b73856bcc954cefd82c5dea9ad99aae4b4cf1f990c7f73e32d2ea"
      ck := fast_hex "9e2e342f1b9f7cead8daee03a9ef53efb17d9f5c35f26fc5e7bb639657d27152"
      macKey := fast_hex "6ace81079421fb8e3dbf98ada909f831c482dc5d81c16b9a87ef1927c99b0dc1"
      iv := fast_hex "150a74bf72166d32c319ec96911a6987d5a693b71d1429ed9e92eaef34aaedac" }
  hmac := fast_hex "513d9f6213924b67ec96621fd6ad40a13e2bd9ec2b16a8dcff4ca8582da7f814"

@[expose] def trS2_81Cert : TrialCert where
  keys :=
    { prk := fast_hex "6de9f6493b936306573c54b79ee9fab90f1cd5e1ca086bf3f755fd899c05ebd7"
      ck := fast_hex "6ef780791b70f2350d29806660ff50178654b8472c9de7957cfec1bb66cae744"
      macKey := fast_hex "75b949906d2e35304bc853db2285d9aaeb1bcea90163a481e971aae5a18b3af8"
      iv := fast_hex "de42b32b8fbb0f53fdbc379524de5c0b4f2ba1ffa3a154e8fba574e56debf0b7" }
  hmac := fast_hex "0a6169a33f57e43208da500152f2fcc9ee8cbc854fe26f3a30942746e98543d7"

@[expose] def trS5_81Cert : TrialCert where
  keys :=
    { prk := fast_hex "deb6a4171610cce9a031c6c4a5da3dac8b1032f5c8a49ec5a4e909d8cd25b21a"
      ck := fast_hex "4be248fd451b75ce96c595fe5593cc0ada87de329e20cac1290c211efcc64e81"
      macKey := fast_hex "ab0e9eafc26eae6f66e242ade7862d1d877d063c4897c05dbd1da5cbc00f5a4f"
      iv := fast_hex "7bd39b5209b5c1a65417ac1281c397834bb7f1fab305541513ce148f4a2b8564" }
  hmac := fast_hex "b9e89f3854ef2b8419e92b975f1ad69f84d09bae8c04d060cb1f2c96f713f8c9"

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCertsData
