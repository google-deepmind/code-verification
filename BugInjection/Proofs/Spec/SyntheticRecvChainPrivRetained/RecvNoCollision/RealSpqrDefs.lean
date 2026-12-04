/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.NoCollision -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RealShaNat
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase

/-!
# Ground Byte Literals for Real SPQR States & Call-4 Trial Salts (`RecvNoCollision/RealSpqrDefs.lean`)
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrDefs

open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
  (leBytesFast forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (hkdfBlock1Fast hkdfBlock2Fast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (whisperMessageKeysBytes computeTrMacFast)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (spqrSendStateFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealShaNat
  (hmacPureFast hmacPureFast_eq hkdfBlock2PureFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
  (realDagBytes)

def stA0SpqrBytes : HwBytes :=
  leBytesFast 118 0xda9531f9cc78d8bc2f2247d73934950c0d3727a14e4b233b5f3a312711b33bfb2012b4ca5d66c6cc501e7803d6c7416259ce8f936a01d20dbb4149e1db12c6a6f98d200a44120108480a4a0a4c1a00220118579b531b37e9d4e4a31bbbe74adea1b8835b8ebc8ece11e7e82aedc3e63694c3200a260a

def stA1SpqrBytes : HwBytes :=
  spqrSendStateFast 4 stA0SpqrBytes (realDagBytes 97)

def stB0SpqrBytes : HwBytes :=
  leBytesFast 158 0x001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a001a101030082412da9531f9cc78d8bc2f2247d73934950c0d3727a14e4b233b5f3a312711b33bfb2012b4ca5d66c6cc501e7803d6c7416259ce8f936a01d20dbb4149e1db12c6a6f98d200a44120108480a7032721a002201180110579b531b37e9d4e4a31bbbe74adea1b8835b8ebc8ece11e7e82aedc3e63694c3200a280a

def stB2SpqrBytes : HwBytes :=
  leBytesFast 298 0xb0380000041a46910000041a4a490000041abb440000041a26870000041a62000000041ae8a70000041a12480000041a4bb20000041a38690000041a63aa0000041ab9bc0000041ad1130000041a54730000041a72b80000041ad6710000041a101030086412da9531f9cc78d8bc2f2247d73934950c0d3727a14e4b233b5f3a312711b33bfb2012b4ca5d66c6cc501e7803d6c7416259ce8f936a01d20dbb4149e1db12c6a6f98d200a44120108480a01b03201b31a0032be577bc959b6adce488e9fec70aedb958565c5cfbee35f0a70c598b506ab921320224a8f98db4f49a7ac7839d4e64feff7fda3348cd0ba55264c9a38d3fff8489b372012010824129bc6d0198a3a97647c521288e0a956713ab6d0e1454ac41a75ed5cbbe33b586f2012220a4a1a01087212

def stB3SpqrBytes : HwBytes :=
  leBytesFast 300 0xb0380000041a46910000041a4a490000041abb440000041a26870000041a62000000041ae8a70000041a12480000041a4bb20000041a38690000041a63aa0000041ab9bc0000041ad1130000041a54730000041a72b80000041ad6710000041a101030086412da9531f9cc78d8bc2f2247d73934950c0d3727a14e4b233b5f3a312711b33bfb2012b4ca5d66c6cc501e7803d6c7416259ce8f936a01d20dbb4149e1db12c6a6f98d200a44120108480a01b03201b31a0032be577bc959b6adce488e9fec70aedb958565c5cfbee35f0a70c598b506ab921320224a8f98db4f49a7ac7839d4e64feff7fda3348cd0ba55264c9a38d3fff8489b3720120108241227161cfe31750c76d04fab65fc73a73630b9e8fdb15c913fe03acd901191ee9d20120108240a4c1a01087412

def k1RawSpqrBytes : HwBytes :=
  leBytesFast 32 0x5f659d08a0d9766dbec0820df603796842eef3152b7d64a5e22b31794f6351a7

def aliceOwnSalt0Bytes : HwBytes :=
  leBytesFast 32 0x5f659d08a0d9766dbec0820df603796842eef3152b7d64a5e22b31794f6351a7

def aliceOwnSalt1Bytes : HwBytes :=
  leBytesFast 32 0x5f659d08a0d9766dbec0820df603796842eef3152b7d64a5e22b31794f6351a7

def bobOwnSalt2Bytes : HwBytes :=
  leBytesFast 32 0x0000000000000000000000000000000000000000000000000000000000000000

def bobOwnSalt3Bytes : HwBytes :=
  leBytesFast 32 0x0000000000000000000000000000000000000000000000000000000000000000

def computeTrMacPureFast (salt seed senderIk receiverIk wire : HwBytes) : HwBytes :=
  let prk := hmacPureFast salt seed
  let macKey := hkdfBlock2PureFast prk (realDagBytes 11)
  (hmacPureFast macKey (senderIk ++ (receiverIk ++ wire))).take 8

private theorem whisperMessageKeysBytes_eq :
    whisperMessageKeysBytes = realDagBytes 11 := by
  unfold whisperMessageKeysBytes
  have hs : "WhisperMessageKeys".toUTF8 = "WhisperMessageKeys".toList.utf8Encode := by
    conv_lhs => rw [← String.ofList_toList (s := "WhisperMessageKeys")]
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  rw [hs]
  decide +kernel

private theorem hkdfBlock2PureFast_eq (prk info : HwBytes) :
    hkdfBlock2PureFast prk info = hkdfBlock2Fast prk info := by
  unfold hkdfBlock2PureFast hkdfBlock2Fast hkdfBlock1Fast
  simp only [forceListBV8_eq, hmacPureFast_eq]

theorem computeTrMacPureFast_eq (salt seed senderIk receiverIk wire : HwBytes) :
    computeTrMacPureFast salt seed senderIk receiverIk wire =
      computeTrMacFast salt seed senderIk receiverIk wire := by
  unfold computeTrMacPureFast computeTrMacFast
  simp only [forceListBV8_eq, hmacPureFast_eq, hkdfBlock2PureFast_eq, whisperMessageKeysBytes_eq]

def aliceSaltCovered (s : HwBytes) : Bool :=
  (s == realDagBytes 8) || (s == realDagBytes 100) || (s == realDagBytes 126) ||
  !(computeTrMacPureFast s (realDagBytes 124) (realDagBytes 31) (realDagBytes 30) (realDagBytes 135) ==
      realDagBytes 139)

def bobSaltNeMac (s : HwBytes) : Bool :=
  !(computeTrMacPureFast s (realDagBytes 146) (realDagBytes 30) (realDagBytes 31) (realDagBytes 135) ==
      realDagBytes 139)

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrDefs
