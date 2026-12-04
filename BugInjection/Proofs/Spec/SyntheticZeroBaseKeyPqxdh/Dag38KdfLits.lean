/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.NoCollision
public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38X25519Lits
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38WireLits
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsB
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Defs
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Memo

/-!
# Pre-Evaluated Ciphertext/MAC/Zero-Key Literals and Full `allDagCands38` Table (`Shard C`)

Proves `encCipFast_eq`..`zHmacFast_eq` and rewrites `allDagCands38`, `anchorSfxs38`, and
`zbkExtraCands` to pure byte literals under `-M 4096`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits

open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (CandEntry)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (adFast adTailFast allDagCands38 anchorSfxs38 anchorSfxs38Of concatPrefixCands coreSingleCands38
   encCipFast encHmacFast encMacFast encOutFast ff32Bytes hkdf123CandsOf hkdf12CandsOf myIkFast
   peerIkFast pqxdhLabelBytes pqxdhSecretPrefixes recvTailCands38 sidFast spqrA2BBytes
   spqrIdx1Bytes tailDagCands38 u32Bytes0000 u32Bytes0001 u32Bytes0002 u32Bytes1000 u32Bytes2000
   utf8HwBytes whisperMsgKeysBytes whisperRatchetBytes zHmacFast zMacFast zPrkFast zeroSaltBytes
   zkCkFast zkIvFast zkMkFast)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38X25519Lits
  (b0BytesLit b0Bytes_eq cBBytesLit cBBytes_eq compKyberCt0Lit compKyberCt0_eq compKyberE0Lit
   compKyberE0_eq compKyberSs0Lit compKyberSs0_eq dh1Fast_eq dh1Lit dh2Fast_eq dh2Lit dh3Fast_eq
   dh3Lit dh4Fast_eq dh4Lit dhsBytesLit dhsBytes_eq fresh16_64Lit fresh16_64_eq hbAliceIdLit
   hbAliceId_eq hbBobIdLit hbBobId_eq hbSpkLit hbSpk_eq pk0Fast_eq pk0Lit pk10Fast_eq pk10Lit
   pk5Fast_eq pk5Lit pkDhsFast_eq pkDhsLit pkEkFast_eq pkEkLit ptBytesLit ptBytes_eq)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38WireLits
  (sentWireInnerLit sentWireInner_eq wireZbkLit wireZbk_eq)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA
  (chPrkFast_eq chPrkLit ck0Fast_eq ck0Lit cks0Fast_eq cks0Lit cks1Fast_eq cks1Lit ikm1Fast_eq
   ikm1Lit ikm2Fast_eq ikm2Lit ikm3Fast_eq ikm3Lit ikmFast_eq ikmLit pqPrkFast_eq pqPrkLit
   pqr0Fast_eq pqr0Lit rk0Fast_eq rk0Lit seed0Fast_eq seed0Lit stARkFast_eq stARkLit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsB
  (akCkFast_eq akCkLit akIvFast_eq akIvLit akMkFast_eq akMkLit encPrkFast_eq encPrkLit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Defs (ctZbk16 macZbk8)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Memo (wireZbkBytes zbkMsgBytes)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

@[expose] def encCipLit : HwBytes := [
  0xfc#8, 0xa4#8, 0xe8#8, 0x7c#8, 0x39#8, 0xd3#8, 0x9d#8, 0x1f#8, 0x29#8, 0xf4#8, 0x10#8, 0x85#8,
  0xec#8, 0x2a#8, 0x6c#8, 0x7c#8
]

@[expose] def adTailLit : HwBytes := [
  0x05#8, 0xf7#8, 0x6d#8, 0x50#8, 0xf3#8, 0x76#8, 0x88#8, 0x2c#8, 0x6f#8, 0xfb#8, 0xad#8, 0xce#8,
  0x58#8, 0x4c#8, 0x24#8, 0x28#8, 0xaa#8, 0x82#8, 0xe8#8, 0x85#8, 0xe5#8, 0x15#8, 0xb5#8, 0x32#8,
  0xc0#8, 0xb0#8, 0x48#8, 0x03#8, 0xff#8, 0x8b#8, 0xac#8, 0x7f#8, 0x62#8, 0x44#8, 0x0a#8, 0x21#8,
  0x05#8, 0x5b#8, 0xfc#8, 0x85#8, 0xa3#8, 0xb0#8, 0x8f#8, 0x59#8, 0x13#8, 0x72#8, 0x40#8, 0xd4#8,
  0x2f#8, 0xa1#8, 0x30#8, 0x80#8, 0x96#8, 0xa3#8, 0x73#8, 0x10#8, 0xc8#8, 0x6b#8, 0x3a#8, 0xe2#8,
  0xbc#8, 0x82#8, 0x0d#8, 0x6f#8, 0x0a#8, 0x37#8, 0xbf#8, 0xd3#8, 0x3f#8, 0x10#8, 0x00#8, 0x18#8,
  0x00#8, 0x22#8, 0x10#8, 0xfc#8, 0xa4#8, 0xe8#8, 0x7c#8, 0x39#8, 0xd3#8, 0x9d#8, 0x1f#8, 0x29#8,
  0xf4#8, 0x10#8, 0x85#8, 0xec#8, 0x2a#8, 0x6c#8, 0x7c#8, 0x2a#8, 0x25#8, 0x01#8, 0x01#8, 0x01#8,
  0x01#8, 0x00#8, 0xa5#8, 0x18#8, 0x12#8, 0x8c#8, 0xbc#8, 0x63#8, 0xe0#8, 0x38#8, 0x16#8, 0x4b#8,
  0x14#8, 0x44#8, 0xfc#8, 0x00#8, 0xf0#8, 0x20#8, 0x30#8, 0xc1#8, 0xec#8, 0xf9#8, 0x8b#8, 0x52#8,
  0x80#8, 0xe7#8, 0x4c#8, 0x17#8, 0x97#8, 0xe9#8, 0x0f#8, 0xdd#8, 0x8c#8, 0x0b#8, 0x32#8, 0x24#8,
  0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8, 0x9a#8, 0x0b#8, 0x1c#8,
  0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8, 0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8,
  0x8b#8, 0x4c#8, 0x9d#8, 0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8
]

@[expose] def adLit : HwBytes := [
  0x05#8, 0x5a#8, 0xf7#8, 0x79#8, 0xb4#8, 0x98#8, 0xd5#8, 0x84#8, 0x31#8, 0x51#8, 0xf4#8, 0x39#8,
  0xcb#8, 0x89#8, 0xef#8, 0xff#8, 0x3e#8, 0xbd#8, 0x63#8, 0xf3#8, 0x4c#8, 0xb8#8, 0xfd#8, 0x9e#8,
  0xd7#8, 0x56#8, 0x69#8, 0x9f#8, 0x65#8, 0x2d#8, 0x43#8, 0x01#8, 0x3c#8, 0x05#8, 0xf7#8, 0x6d#8,
  0x50#8, 0xf3#8, 0x76#8, 0x88#8, 0x2c#8, 0x6f#8, 0xfb#8, 0xad#8, 0xce#8, 0x58#8, 0x4c#8, 0x24#8,
  0x28#8, 0xaa#8, 0x82#8, 0xe8#8, 0x85#8, 0xe5#8, 0x15#8, 0xb5#8, 0x32#8, 0xc0#8, 0xb0#8, 0x48#8,
  0x03#8, 0xff#8, 0x8b#8, 0xac#8, 0x7f#8, 0x62#8, 0x44#8, 0x0a#8, 0x21#8, 0x05#8, 0x5b#8, 0xfc#8,
  0x85#8, 0xa3#8, 0xb0#8, 0x8f#8, 0x59#8, 0x13#8, 0x72#8, 0x40#8, 0xd4#8, 0x2f#8, 0xa1#8, 0x30#8,
  0x80#8, 0x96#8, 0xa3#8, 0x73#8, 0x10#8, 0xc8#8, 0x6b#8, 0x3a#8, 0xe2#8, 0xbc#8, 0x82#8, 0x0d#8,
  0x6f#8, 0x0a#8, 0x37#8, 0xbf#8, 0xd3#8, 0x3f#8, 0x10#8, 0x00#8, 0x18#8, 0x00#8, 0x22#8, 0x10#8,
  0xfc#8, 0xa4#8, 0xe8#8, 0x7c#8, 0x39#8, 0xd3#8, 0x9d#8, 0x1f#8, 0x29#8, 0xf4#8, 0x10#8, 0x85#8,
  0xec#8, 0x2a#8, 0x6c#8, 0x7c#8, 0x2a#8, 0x25#8, 0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x00#8, 0xa5#8,
  0x18#8, 0x12#8, 0x8c#8, 0xbc#8, 0x63#8, 0xe0#8, 0x38#8, 0x16#8, 0x4b#8, 0x14#8, 0x44#8, 0xfc#8,
  0x00#8, 0xf0#8, 0x20#8, 0x30#8, 0xc1#8, 0xec#8, 0xf9#8, 0x8b#8, 0x52#8, 0x80#8, 0xe7#8, 0x4c#8,
  0x17#8, 0x97#8, 0xe9#8, 0x0f#8, 0xdd#8, 0x8c#8, 0x0b#8, 0x32#8, 0x24#8, 0x00#8, 0x8a#8, 0x6f#8,
  0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8, 0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8,
  0x5a#8, 0x6b#8, 0x01#8, 0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8,
  0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8
]

@[expose] def encHmacLit : HwBytes := [
  0xe9#8, 0x29#8, 0x26#8, 0xfb#8, 0xc7#8, 0xcf#8, 0xaa#8, 0x39#8, 0x08#8, 0xda#8, 0xb8#8, 0xc1#8,
  0x24#8, 0xfc#8, 0x8f#8, 0x6e#8, 0xdc#8, 0xc5#8, 0xd9#8, 0xbb#8, 0xf8#8, 0xd1#8, 0xaa#8, 0x90#8,
  0x03#8, 0x97#8, 0x99#8, 0x73#8, 0xc3#8, 0x28#8, 0x19#8, 0x70#8
]

@[expose] def zPrkLit : HwBytes := [
  0x56#8, 0x89#8, 0xaa#8, 0xf4#8, 0xc7#8, 0x6d#8, 0xf7#8, 0x15#8, 0xdf#8, 0xfe#8, 0xf0#8, 0xb2#8,
  0x5e#8, 0x66#8, 0x39#8, 0xa8#8, 0x31#8, 0xa9#8, 0x01#8, 0x85#8, 0x83#8, 0xb2#8, 0xfd#8, 0xc4#8,
  0x17#8, 0xd9#8, 0x1d#8, 0xd5#8, 0x7b#8, 0x3a#8, 0xe5#8, 0xb5#8
]

@[expose] def zkCkLit : HwBytes := [
  0x37#8, 0xd1#8, 0x2f#8, 0x87#8, 0x4e#8, 0x52#8, 0xcf#8, 0x3f#8, 0x7b#8, 0x8e#8, 0xb1#8, 0x49#8,
  0x7b#8, 0x6b#8, 0x41#8, 0x14#8, 0xba#8, 0x41#8, 0xc7#8, 0x89#8, 0xd8#8, 0x3f#8, 0x29#8, 0x6b#8,
  0x17#8, 0xf5#8, 0x30#8, 0xe3#8, 0x01#8, 0x17#8, 0x41#8, 0xbc#8
]

@[expose] def zkMkLit : HwBytes := [
  0x28#8, 0x9a#8, 0xa7#8, 0x93#8, 0x2c#8, 0x60#8, 0xd1#8, 0x5e#8, 0x30#8, 0x6b#8, 0x81#8, 0x4e#8,
  0x31#8, 0x37#8, 0x1b#8, 0x25#8, 0x1d#8, 0xea#8, 0x27#8, 0x61#8, 0x80#8, 0xf8#8, 0x61#8, 0xad#8,
  0x27#8, 0x1d#8, 0x64#8, 0x24#8, 0xc2#8, 0xd3#8, 0xab#8, 0xc9#8
]

@[expose] def zkIvLit : HwBytes := [
  0xf6#8, 0xf1#8, 0xad#8, 0xa5#8, 0x5e#8, 0x61#8, 0xfb#8, 0x0a#8, 0x45#8, 0xde#8, 0x8c#8, 0xed#8,
  0xcd#8, 0xa1#8, 0x3e#8, 0xec#8, 0x3c#8, 0x74#8, 0xb2#8, 0x1c#8, 0x3b#8, 0x9f#8, 0x62#8, 0x30#8,
  0x81#8, 0xe0#8, 0x47#8, 0xb8#8, 0xc3#8, 0x7b#8, 0x48#8, 0xbf#8
]

@[expose] def zHmacLit : HwBytes := [
  0xb6#8, 0xc5#8, 0x9c#8, 0xb5#8, 0x6e#8, 0x12#8, 0xb1#8, 0x41#8, 0x6e#8, 0x67#8, 0x46#8, 0x40#8,
  0xb2#8, 0x80#8, 0x93#8, 0xb2#8, 0xec#8, 0x55#8, 0x10#8, 0xbc#8, 0xc3#8, 0xe9#8, 0xaf#8, 0xe6#8,
  0x9a#8, 0xf1#8, 0x10#8, 0x5a#8, 0x57#8, 0x8d#8, 0x9a#8, 0x6d#8
]

private theorem encCipFast_eq : encCipFast = encCipLit := by
  unfold encCipFast; rw [akCkFast_eq, akIvFast_eq, ptBytes_eq]; decide +kernel

private theorem adTailFast_eq : adTailFast = adTailLit := by
  unfold adTailFast peerIkFast; rw [pk5Fast_eq, sentWireInner_eq]; decide +kernel

private theorem adFast_eq : adFast = adLit := by
  unfold adFast myIkFast; rw [pk0Fast_eq, adTailFast_eq]; decide +kernel

private theorem encHmacFast_eq : encHmacFast = encHmacLit := by
  unfold encHmacFast; rw [akMkFast_eq, adFast_eq]; decide +kernel

private theorem zPrkFast_eq : zPrkFast = zPrkLit := by
  unfold zPrkFast; rw [seed0Fast_eq]; decide +kernel

private theorem zkCkFast_eq : zkCkFast = zkCkLit := by
  unfold zkCkFast; rw [zPrkFast_eq]; decide +kernel

private theorem zkMkFast_eq : zkMkFast = zkMkLit := by
  unfold zkMkFast; rw [zPrkFast_eq]; decide +kernel

private theorem zkIvFast_eq : zkIvFast = zkIvLit := by
  unfold zkIvFast; rw [zPrkFast_eq]; decide +kernel

private theorem zHmacFast_eq : zHmacFast = zHmacLit := by
  unfold zHmacFast; rw [zkMkFast_eq, adFast_eq]; decide +kernel

@[expose] def coreSingleCands38Lit : List CandEntry :=
  [ { shapeTag := 1, ai := true, isPt := false, bytes := hbAliceIdLit }
  , { shapeTag := 2, ai := true, isPt := false, bytes := hbBobIdLit }
  , { shapeTag := 3, ai := true, isPt := false, bytes := hbSpkLit }
  , { shapeTag := 4, ai := true, isPt := false, bytes := fresh16_64Lit }
  , { shapeTag := 5, ai := true, isPt := false, bytes := b0BytesLit }
  , { shapeTag := 6, ai := true, isPt := false, bytes := compKyberE0Lit }
  , { shapeTag := 7, ai := true, isPt := false, bytes := dhsBytesLit }
  , { shapeTag := 8, ai := true, isPt := true, bytes := ptBytesLit }
  , { shapeTag := 9, ai := true, isPt := false, bytes := cBBytesLit }
  , { shapeTag := 10, ai := true, isPt := false, bytes := pk0Lit }
  , { shapeTag := 11, ai := true, isPt := false, bytes := pk5Lit }
  , { shapeTag := 12, ai := true, isPt := false, bytes := pk10Lit }
  , { shapeTag := 13, ai := true, isPt := false, bytes := pkEkLit }
  , { shapeTag := 14, ai := true, isPt := false, bytes := pkDhsLit }
  , { shapeTag := 15, ai := true, isPt := false, bytes := compKyberCt0Lit }
  , { shapeTag := 16, ai := true, isPt := false, bytes := compKyberSs0Lit }
  , { shapeTag := 17, ai := true, isPt := false, bytes := dh1Lit }
  , { shapeTag := 18, ai := true, isPt := false, bytes := dh2Lit }
  , { shapeTag := 19, ai := true, isPt := false, bytes := dh3Lit }
  , { shapeTag := 20, ai := true, isPt := false, bytes := dh4Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := ff32Bytes }
  , { shapeTag := 0, ai := false, isPt := false, bytes := ikm3Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := ikm2Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := ikm1Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := ikmLit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := zeroSaltBytes }
  , { shapeTag := 21, ai := true, isPt := false, bytes := pqPrkLit }
  , { shapeTag := 25, ai := true, isPt := false, bytes := chPrkLit }
  , { shapeTag := 28, ai := true, isPt := false, bytes := cks1Lit }
  , { shapeTag := 29, ai := true, isPt := false, bytes := seed0Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x05#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x05#8] ++ pk0Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x05#8] ++ pk5Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := pkDhsLit ++ rk0Lit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := spqrA2BBytes }
  , { shapeTag := 0, ai := false, isPt := false, bytes := spqrIdx1Bytes }
  , { shapeTag := 30, ai := true, isPt := false, bytes := encPrkLit }
  , { shapeTag := 34, ai := true, isPt := false, bytes := encCipLit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := sentWireInnerLit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := adTailLit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := adLit }
  , { shapeTag := 35, ai := true, isPt := false, bytes := encHmacLit }
  , { shapeTag := 36, ai := true, isPt := false, bytes := encHmacLit.take 8 }
  , { shapeTag := 0, ai := false, isPt := false, bytes := sentWireInnerLit ++ encHmacLit.take 8 }
  , { shapeTag := 37, ai := true, isPt := false, bytes := zPrkLit }
  , { shapeTag := 41, ai := true, isPt := false, bytes := zHmacLit }
  , { shapeTag := 42, ai := true, isPt := false, bytes := zHmacLit.take 8 }
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x01#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x02#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x00#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := utf8HwBytes "alice" }
  , { shapeTag := 0, ai := false, isPt := false, bytes := utf8HwBytes "bob" }
  , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes0000 }
  , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes0001 }
  , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes1000 }
  , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes0002 }
  , { shapeTag := 0, ai := false, isPt := false, bytes := u32Bytes2000 }
  , { shapeTag := 0, ai := false, isPt := false, bytes := [] } ]

@[expose] def tailDagCands38Lit : List CandEntry :=
  hkdf123CandsOf 22 23 24 pqxdhLabelBytes rk0Lit ck0Lit pqr0Lit ++
  (hkdf12CandsOf 26 27 whisperRatchetBytes stARkLit cks0Lit ++
  (hkdf123CandsOf 31 32 33 whisperMsgKeysBytes akCkLit akMkLit akIvLit ++
  (hkdf123CandsOf 38 39 40 whisperMsgKeysBytes zkCkLit zkMkLit zkIvLit ++
  (recvTailCands38 ++
  (concatPrefixCands (pqxdhSecretPrefixes "alice" false false) hbAliceIdLit ++
  (concatPrefixCands (pqxdhSecretPrefixes "bob" false false) hbBobIdLit ++
  (concatPrefixCands (pqxdhSecretPrefixes "bob" false true) hbSpkLit ++
   concatPrefixCands (pqxdhSecretPrefixes "bob" true false) fresh16_64Lit)))))))

private theorem coreSingleCands38_eq : coreSingleCands38 = coreSingleCands38Lit := by
  simp only [coreSingleCands38, coreSingleCands38Lit, myIkFast, peerIkFast, sidFast,
    encMacFast, encOutFast, zMacFast,
    hbAliceId_eq, hbBobId_eq, hbSpk_eq, fresh16_64_eq, b0Bytes_eq, compKyberE0_eq, dhsBytes_eq,
    ptBytes_eq, cBBytes_eq, sentWireInner_eq,
    pk0Fast_eq, pk5Fast_eq, pk10Fast_eq, pkEkFast_eq, pkDhsFast_eq,
    compKyberCt0_eq, compKyberSs0_eq,
    dh1Fast_eq, dh2Fast_eq, dh3Fast_eq, dh4Fast_eq,
    ikm3Fast_eq, ikm2Fast_eq, ikm1Fast_eq, ikmFast_eq,
    pqPrkFast_eq, rk0Fast_eq, chPrkFast_eq, cks1Fast_eq, seed0Fast_eq,
    encPrkFast_eq, encCipFast_eq, adTailFast_eq, adFast_eq, encHmacFast_eq,
    zPrkFast_eq, zHmacFast_eq]

private theorem tailDagCands38_eq : tailDagCands38 = tailDagCands38Lit := by
  simp only [tailDagCands38, tailDagCands38Lit,
    rk0Fast_eq, ck0Fast_eq, pqr0Fast_eq, stARkFast_eq, cks0Fast_eq,
    akCkFast_eq, akMkFast_eq, akIvFast_eq, zkCkFast_eq, zkMkFast_eq, zkIvFast_eq,
    hbAliceId_eq, hbBobId_eq, hbSpk_eq, fresh16_64_eq]

theorem allDagCands38_eq :
    allDagCands38 = coreSingleCands38Lit ++ tailDagCands38Lit := by
  simp only [allDagCands38, coreSingleCands38_eq, tailDagCands38_eq]

theorem anchorSfxs38_eq : anchorSfxs38 = anchorSfxs38Of ck0Lit := by
  simp only [anchorSfxs38, ck0Fast_eq]

@[expose] def zbkExtraCands : List CandEntry :=
  [ { shapeTag := 0, ai := false, isPt := false, bytes := CompRI0Census.zeroDh }
  , { shapeTag := 0, ai := false, isPt := false, bytes := ctZbk16 }
  , { shapeTag := 0, ai := false, isPt := false, bytes := macZbk8 }
  , { shapeTag := 0, ai := false, isPt := false, bytes := wireZbkBytes }
  , { shapeTag := 0, ai := false, isPt := false, bytes := zbkMsgBytes } ]

@[expose] def zbkExtraCandsLit : List CandEntry :=
  [ { shapeTag := 0, ai := false, isPt := false, bytes := CompRI0Census.zeroDh }
  , { shapeTag := 0, ai := false, isPt := false, bytes := ctZbk16 }
  , { shapeTag := 0, ai := false, isPt := false, bytes := macZbk8 }
  , { shapeTag := 0, ai := false, isPt := false, bytes := wireZbkLit }
  , { shapeTag := 0, ai := false, isPt := false, bytes := wireZbkLit ++ macZbk8 } ]

theorem zbkExtraCands_eq : zbkExtraCands = zbkExtraCandsLit := by
  simp only [zbkExtraCands, zbkExtraCandsLit, zbkMsgBytes, wireZbk_eq]

end

end Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
