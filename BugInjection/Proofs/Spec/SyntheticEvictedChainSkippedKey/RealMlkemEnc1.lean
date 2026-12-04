/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemMat0A
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemMat0B

/-!
# Certified Call-12 `mlkem768::incremental::encapsulate1` Wrapper (`evMlkemHybrid`)

Extends `CompHooks0RealMlkem.mlkem768Hybrid` with a single `rfl_kernel`-certified `encaps1` row
for Bob's Call 12 (`bob send "b2"`). Its header matches `(mlkemDk0.drop 2304).take 64`, so its
`3×3` transposed NTT matrix `sampleMatrixWith sampleNtt 3 compMlkemRho0Lit false` is obtained
directly by transposing the already-certified `compMlkemMat0Lit` (`mlkem_mat0_01_ok` and
`mlkem_mat0_2_ok`), requiring zero SHAKE-128 recomputation.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealMlkemEnc1

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoGames.MLKEM (
  Poly compressAndEncode mlkem768Encaps1With mlkem768Incremental mlkemQ polyAdd polyInvNtt polyNtt
  polyToCenteredI16Bytes sampleMatrixWith sampleNtt samplePolyCbd2 sampleVecCbd2 toByteVec
  vecDotNtt zeroPoly
)
open CryptoGames.SHA3 (sha3_512List shake256List)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayGetDFast arrayGetDFast_eq arrayMapFast arrayMapFast_eq arrayOfFnFast arrayOfFnFast_eq
  forceListBV8 forceListBV8_eq leBytesFast leBytesFast_length sha3_512Fast sha3_512Fast_eq
  shake256Fast shake256Fast_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (
  compressAndEncodeFast compressAndEncodeFast_eq forceMatrix forceMatrix_eq forcePoly forcePoly_eq
  forcePolyVec forcePolyVec_eq pad256 polyAddFast polyAddFast_eq polyInvNttFast polyInvNttFast_eq
  polyNttFast polyNttFast_eq samplePolyCbd2Fast samplePolyCbd2Fast_eq sampleVecCbd2Fast
  sampleVecCbd2Fast_eq toByteVec_toList_of_length vecDotNttFast vecDotNttFast_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem (mlkem768Hybrid mlkem768Hybrid_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemDefs (mlkem_aMat_eq_of_rows)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits (
  compMlkemMat0Lit compMlkemRho0Lit
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemMat0A (mlkem_mat0_01_ok)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemMat0B (mlkem_mat0_2_ok)

public section
set_option autoImplicit false
set_option maxRecDepth 400000

/-! ## Ground Literals for Call 12 `encaps1` -/

@[expose] def evMlkemHdrLit : List (BitVec 8) :=
  leBytesFast 64 0x5ac2f4ce6d5b71c22b23d97cc15fd3dfd708a3bd1e6fbddc7d7cbb0b08bac6000b8cdd0fe997174ce780528bf9ecc13020f000fc44144b1638e063bc8c1218a5

@[expose] def evMlkemRndLit : List (BitVec 8) :=
  leBytesFast 32 0x199c171ed842fe6110a0964c66c7b8937371c59c4621db0fb7c79d64651732b

@[expose] def evMlkemCt1Lit : List (BitVec 8) :=
  leBytesFast 960 0x2567a3ac96fb37e3f7e4abd8d76606e0d70f8a28ea52d211faffe89af954662c0d9bc7bad5950aff8ec97c9ef6044402ecab2d868a501c770af2d4e03acb418c6c27b48ffbaf14ec6a1131266970fac4eaa9ad7a9331ed7d214dc5a96ec79cbcaf379ba45d4a736561d9abafcc754698670954f1af1db97af1063e3ea730408554fc76fb06a6d94e219d5bdc2cae60121195a1fefb4346d5a534ee42827862bb1c111d6631250903395ed675d52b97eb1bcc12f4d6ffa62b53b4428f28f4a4cca60b0a5fd7a80a3d6da4f9decd811a4cbccc362581071bc156dabd75f548c5e901b0dc76a7aa54848c63c4bf28306f75243ac60848c497e456c2bdc3a9a4a500d64e851d3c4b3dfa5e565e0735e845d5ffbd4466e0bd50b5651ed3fc70020a5dec56b84e83c4db81bc59d5641735d88dcad97349d0d4859a6dfd408d73bfff12db5dab078766f94a2bf0decbbd0dec7c9ef37002b3861f1dcfc026076bc903401b3df13e1f7612f7fe5550db64d93d9567a7d8c6f7a60b843be25c2c2f6c44a286245d87d1586b3353593f4d46c4015365306654b061c4ac8b712ac9f7eeb7a881ab0f2f20500dbe8ea2ed3e3b99166856ad5eb0861732e787b3f458e46542a0e02e90dff8c1e7ac3922a1a052cf99b0af98872d4f31e350d94cd9cd1cd65682e187a2bca63516a263c18bb5cc5cd96e0fc693652445f076879a1fca2cd03ff37c95f3747c3c8d5c90c9a77e1b642e7f2424df6df64042a53ef3b4275a563b5dbb74ef48d826ca575e76fde5d93f584e557c746583450b2a9c1fe38c0de20fb1882238475380201a6b8f4caf1be5156e9dbd5348a5d9cf0198b0d7a6763d89fa7b605102486ca9cb075a22a7089d07d7ca8844e9f139bca09ed0880cce44b631c65baf37b137448d4c216fbd961ba1a70bafd4fcecb2bf098ccbf1addcc6f4f220a0f74c4746479381fa988cab717cd5c6384c6cdef9ec74a9f23b19c98c94e7817102f7a0a7799e20fa27981f29d3bf7cd0cbd6cc45125ee49eb6acc238beee88e6bed96c4b9b5f1178f4cd3f4ff2424f4e5d9d37c4ead305e0fc0b3700fdf2df142b6002a63da917756a0196e7b4fffdac50cdb81617962c76a533e59da8fa5071f5ea060d9d8ca4f81c2b85d68d9354e4fe4e01b0194a44ee8f8bab878a8e5e20c787c364ef1446965937b9048e2353a8351cf5501cf08ed7605448aad5526d80397be9e5f5cdc86dd98705d2df571d741d5bd2dcfdbcac4ceaecbe00229c2cfb2ff7515829ba7499224eb40a86f06cf8849edc9e2bd774b4fd36deb765cf93ee525d1fcb1bbca1f02e6b6a038245b0adf6dd7f99d3c10d49b7479be4f5b6

@[expose] def evMlkemEsLit : List (BitVec 8) :=
  leBytesFast 2080 0x199c171ed842fe6110a0964c66c7b8937371c59c4621db0fb7c79d64651732bfffffffe0000ffffffff00000001fffe00020000ffffffffffff00000000000000010000000000010000ffff00000002000000000000000100010001ffff0000ffff00000001fffffffeffff00000001ffff00000002ffff000000010001ffff0000000000000001000000010000fffe00010001000100000000ffff000100020001ffff00000000000100000001ffff00000000ffff000200010001ffff00000000ffff00010000000100000000fffe0001ffff0000ffff00010000000200010001ffff000100020000000200010001ffffffff00010000ffff000000000000000100000001000100010001ffff00000000fffe0000000000010001000100010001ffff0000ffff0000000000000000ffff0000ffff000100010000fffffffffffe0000ffffffffffffffff0000ffff00020002ffffffff0000ffffffff00010001fffffffefffffffe000000000002000000000000000000010002000100000000ffff0000fffe000000010001ffffffff0002ffff0001000000020000fffffffffffe00010000ffff0000000000000001000100020000fffffffeffff000000000000ffff00000000fffe000100000001000100010001ffff0000000200000000000000010000ffff000000010001000000000001000200000000ffff0002ffff00010000ffffffff000100000000fffffffe000000010001fffefffe0000fce4048305b504feff9104faff3efb1505c3fe6ffd34fdedfc99fff703fffff5030ffa21010b03f3fe0afd21fb7afdfcffa8fbb8faadff7604160044fded0485fa3f03adfb93014504c704ff058404c204cd04100426fdeefc4a02b0022d064404d7fd0304a2ffa0ff93fab8047c0030062e01a3036906320306ff860389fd2006620672fa3dfc4df99c03bd0348037afc54fc99014102fb05340152ffd5fffd002d0635fc1300ad03da00ce05b6ff0ffeb1050dfff3000505f60073fb450314f9dc0673fbaf0321ff54fa6cfcce00ecfe8ffb7605b3fc5b060c05fbfce7fc30006e04a4f988fc9f03c6ff3ffc7403fc0192fafd0584fd3a035002b3ffd903f900a1ffcffdcefafd00cfffcf00be0075052304f90360018705e3fc68ff8402620466044d0253fd630531ffb4feff0011fcb80393fcf9fe06fee105bcfadefc67fa30fbe905870397fe67fe4a04a5fe42fbe0ff4afb9cfe28060004d404b4fd37ffb903f1007d0220fd40fd2f0677fa0b0472fd8c011ffe99fe32fe3a0672fa70fe3a04aafd5302f9fd39041904cafbd5fb1bfe14fae4fbbd03cdfa3103d8ff1bfec7023ffbd9ff99fedd04b0ff2cfbe9fd38032f01540225053905f7fac9015affddfbe8003f06030593ff4d006affc6006c0580036904a6fc40feda02d0fe13fda30061fb3cf9a10383fbf00470fb39fe12fee1fcc0fe36fdec02ca05f5004ffee10615fbbafbb3fd4b00d40331059001450075fccdf9dc04adfd6dfdc8fae701c50492020c03bd0640039000aefc26016ffc96fc9502aeff4800f6fc450239fcfa01a0013804d10326ff43ff22040d05f1062a01d3fe38f9d004a50308033701040597034903c0fc78006bfd710369ffb40437fe7702f4032c02400051029dfca3ff12fb5d00ae01e20165fffcfa75fe92fc4f0329ff2efdbffdd8fa48fd9d0601011f04f501aa067005a5064efe5601e000f5fd75047f065604ba02e8feef015e01e4ff5bfcd7ffcbffe705ab0174fa0800aefd47035afa3cfc89fa55fdbf03830455fffff9e4fa3a062afe91fd4efa6401f8faab0256fff30496fd9b04410284049f002a014000b1fbd4050c04e10127fbeffe570055061d060afb7b017d0380fc1a023301e7fe3503a4038c00330187ff80fe85fecd02b801da0242062c03a804100356fb7bff340142006afb05fc9c023bfd1bfbb8039ffbdb042f00e504ad029dfc0b05bcfa75fcddfdec02def9f0059eff0c0325fbb2fa0101a403730568f9c300fa0612faa1fa06f9c6fd82fd570421f9faff54fa780477049fff4bfff005b4ff0efc2c052c00050139ff14fb010435fca6046301b6012ffc79ffd702750159008e007effad05b7fad2fc4801e3fa2dfa35067bff0a0545fa3d053903b0fcbcfaeffeb604da0416fcd40461027afd4c064ffa78fe15fcbd0540fbf9fa97fa67035705fffd1aff06006afaaffe76f9d6f98afd1001f1fb4cfcc1ffb40186fe2f003e04befc2bfcd8063205cfffd80038004101a300a70665ff330425fa93ffd2fcc603affb09002301a4030600690261fad6007201bf01cefa34fa2c044602ad044705b400b8ffa8ffd1030ffb64fcf8fbc4007ffa18043c04befd05fc60fa00fd7a02e9ffb200b6008cfe6dfc16f9e9fb6d0462015f05dffaeeff8900f8010bfb97fd13fb17fad8feecffe1039300ab063a04b4fe900367055a02260166ffbafab6fdf2f994ff20fc31fed201e5ffddff21fb77fd8afc2e0436fc5a0165fab7fc450266026effac03450426fb6a0617ffaf04cefd6cfa27fbfdfa480264fab3fed1009dfc47036c016efcbd02a6fbbffd1dfd92fa1eff57ff05046afdfd058c0374fbb5fc81fdd7ff5dfb650439fb3a042704c4fd64faa9ff47002a02aefc37fd69fc8df9d9ffe6024703350217fb76ff550552fe12fcf6fd8afb7bfd970238fbd7035cf998fbbafd00064ffff704a9049f02b60655fe7404f702defb3302d80084006d045d050dfda3fd68fce4017902170164063d035f00a2022bfaacfab1fdabfa1905f20071fe3bff69ffcb065c032d00e80622006cffedfac2fd5c018301f4fae7052bfbe6ff6202c6ffddfb33fda0067ffbf2008f02bf05d402eefd3e028805c002cb01f2ffd80525ff3001e9fb79fdcb02ad003efe59fad8

@[expose] def evMlkemSsLit : List (BitVec 8) :=
  leBytesFast 32 0x2fc9f1af03668a722ef219bfe5ee865647dcf1f0f9626bde082a3c6ab0858b19

theorem evMlkemCt1Lit_length : evMlkemCt1Lit.length = 960 := leBytesFast_length 960 _
theorem evMlkemEsLit_length : evMlkemEsLit.length = 2080 := leBytesFast_length 2080 _
theorem evMlkemSsLit_length : evMlkemSsLit.length = 32 := leBytesFast_length 32 _

/-! ## Fast Centered `i16` Serialization (`polyToCenteredI16BytesFast`) -/

@[expose] def coeffToCenteredI16BytesFast (raw : Nat) : List (BitVec 8) :=
  let c := raw % mlkemQ
  let w : Nat := if c ≤ 1664 then c else 65536 + c - 3329
  [BitVec.ofNat 8 (w % 256), BitVec.ofNat 8 (w / 256)]

private theorem bytes_of_bv16_eq {w : Nat} (hw : w < 65536) :
    [BitVec.ofNat 8 (w % 256), BitVec.ofNat 8 (w / 256)] =
      [(BitVec.ofNat 16 w).truncate 8, ((BitVec.ofNat 16 w) >>> 8).truncate 8] := by
  have h1 : BitVec.ofNat 8 (w % 256) = (BitVec.ofNat 16 w).truncate 8 := by
    apply BitVec.eq_of_toNat_eq
    change (w % 256) % 256 = (w % 65536) % 256
    omega
  have h2 : BitVec.ofNat 8 (w / 256) = ((BitVec.ofNat 16 w) >>> 8).truncate 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    change (w / 256) % 256 = ((w % 65536) / 256) % 256
    omega
  rw [h1, h2]

private theorem coeffToCenteredI16BytesFast_eq (raw : Nat) :
    coeffToCenteredI16BytesFast raw =
      let c := raw % mlkemQ
      let s : Int := if c ≤ 1664 then (c : Int) else (c : Int) - 3329
      let w : BitVec 16 := BitVec.ofInt 16 s
      [w.truncate 8, (w >>> 8).truncate 8] := by
  have hc_lt : raw % mlkemQ < 3329 := Nat.mod_lt raw (by decide : 0 < mlkemQ)
  dsimp only [coeffToCenteredI16BytesFast]
  set c := raw % mlkemQ
  by_cases hle : c ≤ 1664
  · simp only [hle, ↓reduceIte]
    have hbv : BitVec.ofInt 16 (c : Int) = BitVec.ofNat 16 c := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      change ((c : Int) % 65536).toNat = c % 65536
      omega
    rw [hbv]
    exact bytes_of_bv16_eq (by omega)
  · simp only [hle, ↓reduceIte]
    have hbv : BitVec.ofInt 16 ((c : Int) - 3329) = BitVec.ofNat 16 (65536 + c - 3329) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      change (((c : Int) - 3329) % 65536).toNat = (65536 + c - 3329) % 65536
      omega
    rw [hbv]
    exact bytes_of_bv16_eq (by omega)

@[expose] def polyToCenteredAux : List Nat → List (BitVec 8)
  | [] => []
  | raw :: rest => coeffToCenteredI16BytesFast raw ++ polyToCenteredAux rest

private theorem polyToCenteredAux_eq_flatMap (xs : List Nat) :
    polyToCenteredAux xs = (xs.map coeffToCenteredI16BytesFast).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [polyToCenteredAux, ih]

@[expose] def polyToCenteredI16BytesFast (p : Poly) : List (BitVec 8) :=
  forcePoly p fun p' => polyToCenteredAux (pad256 p'.toList)

theorem polyToCenteredI16BytesFast_eq (p : Poly) :
    polyToCenteredI16BytesFast p = polyToCenteredI16Bytes p := by
  unfold polyToCenteredI16BytesFast polyToCenteredI16Bytes
  rw [forcePoly_eq, polyToCenteredAux_eq_flatMap]
  congr 1
  have hlen : (pad256 p.toList).length = 256 := by simp [pad256]; omega
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    have hi : i < 256 := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    have hpad : (pad256 p.toList)[i]'(by rw [hlen]; exact hi) = p.getD i 0 := by
      unfold pad256
      have hps : p.toList.length = p.size := rfl
      by_cases hlt : i < p.size
      · have ht : i < (p.toList.take 256).length := by simp [List.length_take, hps]; omega
        rw [List.getElem_append_left ht, List.getElem_take]
        simp [Array.getD, hlt]
      · have ht : (p.toList.take 256).length ≤ i := by simp [List.length_take, hps]; omega
        rw [List.getElem_append_right ht, List.getElem_replicate]
        simp [Array.getD, hlt]
    rw [hpad]
    exact coeffToCenteredI16BytesFast_eq (p.getD i 0)

/-! ## Transposing Certified `compMlkemMat0Lit` (`transpose = true` → `false`) -/

private def compMlkemMat0Trans : Array (Array Poly) :=
  let g (r c : Nat) :=
    arrayGetDFast (arrayGetDFast compMlkemMat0Lit c (Array.mk [])) r zeroPoly
  Array.mk [
    Array.mk [g 0 0, g 0 1, g 0 2],
    Array.mk [g 1 0, g 1 1, g 1 2],
    Array.mk [g 2 0, g 2 1, g 2 2]
  ]

private theorem compMlkemMat0_eq :
    compMlkemMat0Lit = sampleMatrixWith sampleNtt 3 compMlkemRho0Lit true :=
  mlkem_aMat_eq_of_rows (by rfl) mlkem_mat0_01_ok mlkem_mat0_2_ok

private theorem compMlkemMat0Trans_eq :
    compMlkemMat0Trans = sampleMatrixWith sampleNtt 3 compMlkemRho0Lit false := by
  have hm := compMlkemMat0_eq
  have hget : ∀ (r c : Nat), r < 3 → c < 3 →
      arrayGetDFast (arrayGetDFast compMlkemMat0Lit c (Array.mk [])) r zeroPoly =
        sampleNtt (compMlkemRho0Lit.take 32 ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]) := by
    intro r c hr hc
    rw [arrayGetDFast_eq, arrayGetDFast_eq, hm]
    unfold sampleMatrixWith
    simp [Array.getD, hr, hc]
  unfold sampleMatrixWith compMlkemMat0Trans
  apply Array.ext
  · simp [Array.size_ofFn]
  · intro r hr1 hr2
    have hr : r < 3 := by simpa [Array.size_ofFn] using hr2
    rw [Array.getElem_ofFn]
    apply Array.ext
    · rcases r with _ | _ | _ | r <;> first | omega | simp [Array.size_ofFn]
    · intro c hc1 hc2
      have hc : c < 3 := by simpa [Array.size_ofFn] using hc2
      rw [Array.getElem_ofFn]
      rcases r with _ | _ | _ | r
      · rcases c with _ | _ | _ | c
        · exact hget 0 0 (by decide) (by decide)
        · exact hget 0 1 (by decide) (by decide)
        · exact hget 0 2 (by decide) (by decide)
        · omega
      · rcases c with _ | _ | _ | c
        · exact hget 1 0 (by decide) (by decide)
        · exact hget 1 1 (by decide) (by decide)
        · exact hget 1 2 (by decide) (by decide)
        · omega
      · rcases c with _ | _ | _ | c
        · exact hget 2 0 (by decide) (by decide)
        · exact hget 2 1 (by decide) (by decide)
        · exact hget 2 2 (by decide) (by decide)
        · omega
      · omega

/-! ## Fast Precomputed-Matrix `encaps1` Checker and Soundness -/

@[expose] def checkMlkemEnc1GivenMat (aTrans : Array (Array Poly))
    (rhoLit hdr rnd ct1Exp esExp ssExp : List (BitVec 8)) : Bool :=
  if hdr.length != 64 then false else
  forceListBV8 hdr fun hdr' =>
  forceListBV8 rnd fun rnd' =>
  forceListBV8 ct1Exp fun ct1Exp' =>
  forceListBV8 esExp fun esExp' =>
  forceListBV8 ssExp fun ssExp' =>
  let seed := hdr'.take 32
  let pkHash := (hdr'.drop 32).take 32
  let m := rnd'.take 32
  forceListBV8 (sha3_512Fast (m ++ pkHash)) fun hashed =>
  let ss := hashed.take 32
  let coins := (hashed.drop 32).take 32
  forceMatrix aTrans fun aTrans' =>
  forcePolyVec (arrayMapFast polyNttFast (sampleVecCbd2Fast 3 coins 0)) fun rHat =>
  forcePolyVec (sampleVecCbd2Fast 3 coins 3) fun e1 =>
  forcePoly (samplePolyCbd2Fast (shake256Fast 128 (coins ++ [6#8]))) fun e2 =>
  forcePolyVec (arrayOfFnFast 3 fun i =>
    polyAddFast (polyInvNttFast (vecDotNttFast 3 (arrayGetDFast aTrans' i (Array.mk [])) rHat))
      (arrayGetDFast e1 i zeroPoly)) fun uVec =>
  let ct1 :=
    ((List.range 3).map fun i => compressAndEncodeFast 10 (arrayGetDFast uVec i zeroPoly)).flatten
  let es :=
    ((List.range 3).map fun i =>
      polyToCenteredI16BytesFast (arrayGetDFast rHat i zeroPoly)).flatten ++
    polyToCenteredI16BytesFast e2 ++ m
  (seed == rhoLit) && (ct1 == ct1Exp') && (es == esExp') && (ss == ssExp')

private theorem mlkemEnc1GivenMat_sound
    {aTrans : Array (Array Poly)} {rhoLit hdr ct1Exp esExp ssExp : List (BitVec 8)}
    (rnd : List.Vector (BitVec 8) 32)
    (ha : aTrans = sampleMatrixWith sampleNtt 3 rhoLit false)
    (hct1_len : ct1Exp.length = 960)
    (hes_len : esExp.length = 2080)
    (hss_len : ssExp.length = 32)
    (hchk : checkMlkemEnc1GivenMat aTrans rhoLit hdr rnd.toList ct1Exp esExp ssExp = true) :
    mlkem768Incremental.encaps1 hdr rnd =
      some (⟨ct1Exp, hct1_len⟩, ⟨esExp, hes_len⟩, ⟨ssExp, hss_len⟩) := by
  unfold checkMlkemEnc1GivenMat at hchk
  by_cases hhdr : hdr.length != 64
  · simp [hhdr] at hchk
  · have hhdr_eq : hdr.length = 64 := by
      have : ¬ (hdr.length != 64) = true := hhdr
      simp at this; exact this
    simp only [hhdr, Bool.false_eq_true, ↓reduceIte, forceListBV8_eq, forceMatrix_eq,
      forcePolyVec_eq, forcePoly_eq, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hseed', hct1'⟩, hes'⟩, hss'⟩
    have hseed : hdr.take 32 = rhoLit := beq_iff_eq.mp hseed'
    have hct1 := beq_iff_eq.mp hct1'
    have hes := beq_iff_eq.mp hes'
    have hss := beq_iff_eq.mp hss'
    have hempty : Array.mk ([] : List Poly) = #[] := rfl
    rw [hempty] at hct1
    simp only [sha3_512Fast_eq, shake256Fast_eq, sampleVecCbd2Fast_eq, samplePolyCbd2Fast_eq,
      arrayMapFast_eq, arrayOfFnFast_eq, arrayGetDFast_eq,
      show polyNttFast = polyNtt from funext polyNttFast_eq,
      polyInvNttFast_eq, polyAddFast_eq, vecDotNttFast_eq, compressAndEncodeFast_eq,
      polyToCenteredI16BytesFast_eq] at hct1 hes hss
    have hlt : ¬ hdr.length < 64 := by omega
    have hwith : mlkem768Encaps1With sampleNtt hdr rnd.toList = some (ct1Exp, esExp, ssExp) := by
      unfold mlkem768Encaps1With
      simp only [hlt, ↓reduceIte]
      rw [hseed, ← ha]
      rw [hct1, hes, hss]
    show (mlkem768Encaps1With sampleNtt hdr rnd.toList).map
        (fun (ct1, es, ss) => (toByteVec 960 ct1, toByteVec 2080 es, toByteVec 32 ss)) = _
    rw [hwith, Option.map_some]
    exact congrArg some (Prod.ext (Subtype.ext (toByteVec_toList_of_length hct1_len))
      (Prod.ext (Subtype.ext (toByteVec_toList_of_length hes_len))
        (Subtype.ext (toByteVec_toList_of_length hss_len))))

set_option maxRecDepth 4000000 in
private theorem ev_enc1_ok :
    checkMlkemEnc1GivenMat compMlkemMat0Trans compMlkemRho0Lit
      evMlkemHdrLit evMlkemRndLit evMlkemCt1Lit evMlkemEsLit evMlkemSsLit = true := by
  rfl_kernel

private theorem ev_enc1_sound :
    mlkem768Incremental.encaps1 evMlkemHdrLit ⟨evMlkemRndLit, leBytesFast_length 32 _⟩ =
      some (⟨evMlkemCt1Lit, evMlkemCt1Lit_length⟩,
            ⟨evMlkemEsLit, evMlkemEsLit_length⟩,
            ⟨evMlkemSsLit, evMlkemSsLit_length⟩) :=
  mlkemEnc1GivenMat_sound ⟨evMlkemRndLit, leBytesFast_length 32 _⟩
    compMlkemMat0Trans_eq evMlkemCt1Lit_length evMlkemEsLit_length evMlkemSsLit_length ev_enc1_ok

/-! ## Exported Certified Hybrid `MlKem` Wrapper -/

/-- Table-accelerated `MlKem` certified equal to `mlkem768Incremental`, extending
`CompHooks0RealMlkem.mlkem768Hybrid` with the Call 12 `encaps1` certificate. -/
@[expose] noncomputable def evMlkemHybrid : MlKem :=
  { mlkem768Hybrid with
    encaps1 := fun hdr rnd =>
      if hdr == evMlkemHdrLit && rnd.toList == evMlkemRndLit then
        some (⟨evMlkemCt1Lit, evMlkemCt1Lit_length⟩,
              ⟨evMlkemEsLit, evMlkemEsLit_length⟩,
              ⟨evMlkemSsLit, evMlkemSsLit_length⟩)
      else
        mlkem768Incremental.encaps1 hdr rnd }

theorem evMlkemHybrid_eq : evMlkemHybrid = mlkem768Incremental := by
  have hbase : mlkem768Hybrid = mlkem768Incremental := mlkem768Hybrid_eq
  unfold evMlkemHybrid
  rw [hbase]
  cases h : mlkem768Incremental with
  | mk kp enc1 enc2 dec vpk =>
    dsimp only
    congr 1
    funext hdr rnd
    by_cases hmatch : (hdr == evMlkemHdrLit && rnd.toList == evMlkemRndLit) = true
    · simp only [hmatch, ↓reduceIte]
      rcases (Bool.and_eq_true _ _).mp hmatch with ⟨hh, hr⟩
      have hh' : hdr = evMlkemHdrLit := beq_iff_eq.mp hh
      have hr' : rnd = ⟨evMlkemRndLit, leBytesFast_length 32 _⟩ :=
        Subtype.ext (beq_iff_eq.mp hr)
      subst hh'
      subst hr'
      have hs := ev_enc1_sound
      rw [h] at hs
      exact hs.symm
    · simp [hmatch]

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealMlkemEnc1
