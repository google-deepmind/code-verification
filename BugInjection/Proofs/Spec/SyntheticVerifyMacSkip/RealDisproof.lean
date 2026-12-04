/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
public import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.Defs
public import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.ImplTrace
public import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.NoRecvCollision
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.MacGuardGen
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
# Real-Primitive `SpecHalf`, `ImplHalf`, and Security Disproof for `VerifyMacSkipCli`

Proves the real-primitive specification half (`spec_half_real`), direct-ELF implementation half
(`impl_half_real_of_three_calls_elf`), coin freshness (`coinsFresh_verifyMacSkipCli_real`),
setup satisfiability (`cliSetupMatchesRealPinned_satisfiable`), and `SignalSessionSecureLegacy`
refutation (`not_signalSessionSecureReal_of_implHalf`) for the 3-call `VerifyMacSkipCli` carrier
trace `cliEventsVMS` under `CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open DY (ExecTrace Participant Trace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent MachineEvent RunEvent)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open Symbolic.BugInjection
  (cliCompShapeReal cliCompShapeRealSpec not_signalSessionSecureReal_of_realSpec_witness)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned realPubKeysMatchTable_hb)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma_concat gamma_litOf_eq hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast
   x25519DhBytesFast x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics spqrChainKeyFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry ListCovers listCovers_mono noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (RealCoins38 SameSetupAsHB adFast adTailFast akCkFast akIvFast akMkFast allDagCands38
   anchorSfxs38 anchorSfxs38Of anchors_mem_anchorSfxs38 b0Bytes cBBytes canonicalOut
   canonicalOut_eq_iniAliceOut canonicalStA canonicalStA_eq_iniAliceStartState chPrkFast ck0Fast
   cks0Fast cks1Fast cliEventsGen concatPrefixCands coreSingleCands38 dh1Fast dh2Fast dh3Fast
   dh4Fast dhsBytes encCipFast encHmacFast encMacFast encOutFast encPrkFast encSaltFast ff32Bytes
   fresh16_64 gamma_o_ek_ct_real hbAliceId hbBobId hbSpk hkdf123CandsOf hkdf12CandsOf ikm1Fast
   ikm2Fast ikm3Fast ikmFast inDag_concat inDag_core38 inDag_litOf inDag_mono
   listCovers_bobTerms14 listCovers_flatMap_of_forall listCovers_proxyRoots38 myIkFast
   not_kyberMismatchOn_o_ct_real not_memoCollisionOn_of_candHsBool_subset peerIkFast pk0Fast
   pk10Fast pk5Fast pkDhsFast pkEkFast pqPrkFast pqr0Fast pqxdhLabelBytes pqxdhSecretPrefixes
   preKeyOuterMatches_of_sameSetupAsHB proxyRoots38 ptBytes recvTailCands38 rk0Fast seed0Fast
   sentWireInnerBytes shapeFn38 sidFast spec_half_real3Call_of_gen spqrA2BBytes spqrIdx1Bytes
   ss_impl_half_real_of_three_calls_elf stARkFast storedSecrets_sub_proxyRoots38
   swap_and_mem_real38 tailDagCands38 trStateProxyRoots_sub_proxyRoots38 u32Bytes0000 u32Bytes0001
   u32Bytes0002 u32Bytes1000 u32Bytes2000 utf8HwBytes whisperMsgKeysBytes whisperRatchetBytes
   zHmacFast zMacFast zPrkFast zeroSaltBytes zkCkFast zkIvFast zkMkFast)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files hbBundle_blob_eq ssC2Out)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1
open Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.Defs
  (cliEventsVMS cliEventsVMS_runs drop_sub_eight_append evRecvVMS msg38VmsFast msg38_vms
   msg38_vms_eq_fast msg38_vms_props ones8 ones8_len)
open Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.ImplTrace
  (vmsC2Msg vmsInp0 vmsInp1 vmsInp2 vmsOut0 vmsOut1 vmsOut2 vms_ev2_eq vms_pqFromHonest)
open Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.NoRecvCollision
  (InnerFieldsEq attackerKnows_xVmsMsg msgVms parseTrSignalMsg_xVmsMsg spqrHeaded_litOf
   take_sub_eight_append wirePairVms_spec xVms xVmsMsg)
open Symbolic.Swarm.CREF
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (eventLoggedAt_iff_at? getEventAt_eq_at? length_nil_eq x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (trStateProxyRoots)

/-! ## 1. Sharded Concrete Byte Certificates (`< 500 MiB` per declaration under `-M 12288`) -/

theorem sameSetupAsHB_vms : SameSetupAsHB Witnesses.VerifyMacSkipCli.setup where
  hopk := rfl
  haliceId := rfl
  hbobId := rfl
  hspk := rfl
  hkyberPk := by decide +kernel
  hkyberSk := by decide +kernel
  hregIdA := rfl
  hspkId := rfl
  hkpkId := rfl

def hbAliceId_val : HwBytes :=
  [0x18#8, 0x53#8, 0x21#8, 0x40#8, 0x62#8, 0x56#8, 0xb1#8, 0x29#8, 0x59#8, 0x05#8, 0x17#8, 0x5e#8,
   0x2a#8, 0xa1#8, 0x82#8, 0x06#8, 0xf7#8, 0x3b#8, 0x7e#8, 0x3c#8, 0xca#8, 0x5b#8, 0x12#8, 0xa8#8,
   0x0c#8, 0x75#8, 0x73#8, 0x0d#8, 0x1d#8, 0x5b#8, 0x38#8, 0x65#8]

private theorem hbAliceId_eq : hbAliceId = hbAliceId_val := by
  decide +kernel

def hbBobId_val : HwBytes :=
  [0x00#8, 0xdf#8, 0xf8#8, 0xf5#8, 0x50#8, 0x26#8, 0xac#8, 0x13#8, 0xac#8, 0xd4#8, 0xd5#8, 0x41#8,
   0x30#8, 0x7b#8, 0x93#8, 0x50#8, 0x19#8, 0x1d#8, 0xe5#8, 0x33#8, 0x72#8, 0xbb#8, 0x8e#8, 0xc2#8,
   0xa8#8, 0x63#8, 0x67#8, 0xed#8, 0x82#8, 0x42#8, 0x9c#8, 0x5e#8]

private theorem hbBobId_eq : hbBobId = hbBobId_val := by
  decide +kernel

def hbSpk_val : HwBytes :=
  [0x80#8, 0x20#8, 0xd5#8, 0x4b#8, 0x6b#8, 0xa0#8, 0xf0#8, 0x2f#8, 0x93#8, 0xc5#8, 0x32#8, 0x91#8,
   0xf9#8, 0xf4#8, 0x2a#8, 0x7a#8, 0x4f#8, 0xd3#8, 0x5d#8, 0x9c#8, 0xd1#8, 0xfc#8, 0x39#8, 0x90#8,
   0x1d#8, 0x09#8, 0xdf#8, 0x79#8, 0x25#8, 0x62#8, 0x85#8, 0x63#8]

private theorem hbSpk_eq : hbSpk = hbSpk_val := by
  decide +kernel

def b0Bytes_val : HwBytes :=
  [0x49#8, 0xc9#8, 0x3b#8, 0xa9#8, 0x6e#8, 0x84#8, 0x8e#8, 0x11#8, 0x4c#8, 0xcd#8, 0x7a#8, 0x9a#8,
   0xc6#8, 0xfa#8, 0x2f#8, 0x99#8, 0x81#8, 0x72#8, 0xa9#8, 0xbd#8, 0xeb#8, 0xc6#8, 0x9e#8, 0x1b#8,
   0x8b#8, 0x4e#8, 0x2a#8, 0x52#8, 0x7d#8, 0xb2#8, 0xbe#8, 0x9e#8]

private theorem b0Bytes_eq : b0Bytes = b0Bytes_val := by
  decide +kernel

def dhsBytes_val : HwBytes :=
  [0x4a#8, 0x26#8, 0x04#8, 0x19#8, 0xc0#8, 0x77#8, 0xfb#8, 0xe8#8, 0xfa#8, 0x8e#8, 0x46#8, 0xb8#8,
   0x36#8, 0x8f#8, 0x6f#8, 0x20#8, 0x48#8, 0x1e#8, 0xe6#8, 0x01#8, 0x24#8, 0xce#8, 0xc3#8, 0x54#8,
   0x83#8, 0x60#8, 0x99#8, 0xe2#8, 0x30#8, 0x4f#8, 0x96#8, 0x26#8]

private theorem dhsBytes_eq : dhsBytes = dhsBytes_val := by
  decide +kernel

def ptBytes_val : HwBytes :=
  [0x68#8, 0x65#8, 0x6c#8, 0x6c#8, 0x6f#8, 0x20#8, 0x62#8, 0x6f#8, 0x62#8]

private theorem ptBytes_eq : ptBytes = ptBytes_val := by
  decide +kernel

def cBBytes_val : HwBytes :=
  [0x23#8, 0x25#8, 0x1f#8, 0x46#8, 0xb9#8, 0x73#8, 0xb8#8, 0x98#8, 0x9c#8, 0x46#8, 0x25#8, 0x87#8,
   0xd0#8, 0x2a#8, 0x80#8, 0x56#8, 0xf3#8, 0x8d#8, 0x75#8, 0xb3#8, 0x13#8, 0xc6#8, 0x72#8, 0x90#8,
   0xaa#8, 0x21#8, 0x5b#8, 0x5b#8, 0x52#8, 0xdf#8, 0x0e#8, 0x3e#8, 0xe1#8, 0xf2#8, 0xc0#8, 0xf2#8,
   0x3c#8, 0xdb#8, 0xb3#8, 0x16#8, 0xda#8, 0x32#8, 0xab#8, 0x90#8, 0x63#8, 0xb3#8, 0xf6#8, 0x52#8,
   0xf2#8, 0x4a#8, 0xc6#8, 0xd0#8, 0x65#8, 0xa0#8, 0x88#8, 0x9a#8, 0xfb#8, 0xc5#8, 0x34#8, 0xbb#8,
   0x1e#8, 0x4b#8, 0x9f#8, 0xd2#8]

private theorem cBBytes_eq : cBBytes = cBBytes_val := by
  decide +kernel

def sentWireInnerBytes_val : HwBytes :=
  [0x44#8, 0x0a#8, 0x21#8, 0x05#8, 0x5b#8, 0xfc#8, 0x85#8, 0xa3#8, 0xb0#8, 0x8f#8, 0x59#8, 0x13#8,
   0x72#8, 0x40#8, 0xd4#8, 0x2f#8, 0xa1#8, 0x30#8, 0x80#8, 0x96#8, 0xa3#8, 0x73#8, 0x10#8, 0xc8#8,
   0x6b#8, 0x3a#8, 0xe2#8, 0xbc#8, 0x82#8, 0x0d#8, 0x6f#8, 0x0a#8, 0x37#8, 0xbf#8, 0xd3#8, 0x3f#8,
   0x10#8, 0x00#8, 0x18#8, 0x00#8, 0x22#8, 0x10#8, 0xfc#8, 0xa4#8, 0xe8#8, 0x7c#8, 0x39#8, 0xd3#8,
   0x9d#8, 0x1f#8, 0x29#8, 0xf4#8, 0x10#8, 0x85#8, 0xec#8, 0x2a#8, 0x6c#8, 0x7c#8, 0x2a#8, 0x25#8,
   0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x00#8, 0xa5#8, 0x18#8, 0x12#8, 0x8c#8, 0xbc#8, 0x63#8, 0xe0#8,
   0x38#8, 0x16#8, 0x4b#8, 0x14#8, 0x44#8, 0xfc#8, 0x00#8, 0xf0#8, 0x20#8, 0x30#8, 0xc1#8, 0xec#8,
   0xf9#8, 0x8b#8, 0x52#8, 0x80#8, 0xe7#8, 0x4c#8, 0x17#8, 0x97#8, 0xe9#8, 0x0f#8, 0xdd#8, 0x8c#8,
   0x0b#8, 0x32#8, 0x24#8, 0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8,
   0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8, 0x00#8, 0x5d#8, 0x3e#8,
   0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8, 0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8,
   0xe5#8, 0xf6#8, 0x01#8]

theorem sentWireInnerBytes_eq : sentWireInnerBytes = sentWireInnerBytes_val := by
  decide +kernel

def pk0Fast_val : HwBytes :=
  [0x5a#8, 0xf7#8, 0x79#8, 0xb4#8, 0x98#8, 0xd5#8, 0x84#8, 0x31#8, 0x51#8, 0xf4#8, 0x39#8, 0xcb#8,
   0x89#8, 0xef#8, 0xff#8, 0x3e#8, 0xbd#8, 0x63#8, 0xf3#8, 0x4c#8, 0xb8#8, 0xfd#8, 0x9e#8, 0xd7#8,
   0x56#8, 0x69#8, 0x9f#8, 0x65#8, 0x2d#8, 0x43#8, 0x01#8, 0x3c#8]

private theorem pk0Fast_eq : pk0Fast = pk0Fast_val := by
  unfold pk0Fast; rw [hbAliceId_eq]; decide +kernel

def pk5Fast_val : HwBytes :=
  [0xf7#8, 0x6d#8, 0x50#8, 0xf3#8, 0x76#8, 0x88#8, 0x2c#8, 0x6f#8, 0xfb#8, 0xad#8, 0xce#8, 0x58#8,
   0x4c#8, 0x24#8, 0x28#8, 0xaa#8, 0x82#8, 0xe8#8, 0x85#8, 0xe5#8, 0x15#8, 0xb5#8, 0x32#8, 0xc0#8,
   0xb0#8, 0x48#8, 0x03#8, 0xff#8, 0x8b#8, 0xac#8, 0x7f#8, 0x62#8]

private theorem pk5Fast_eq : pk5Fast = pk5Fast_val := by
  unfold pk5Fast; rw [hbBobId_eq]; decide +kernel

def pk10Fast_val : HwBytes :=
  [0xb6#8, 0xb8#8, 0x88#8, 0x96#8, 0xbc#8, 0xe6#8, 0xc2#8, 0x72#8, 0x05#8, 0x3a#8, 0xbf#8, 0x1c#8,
   0x77#8, 0x17#8, 0xac#8, 0xa1#8, 0x51#8, 0xd4#8, 0x72#8, 0x72#8, 0x83#8, 0x03#8, 0xff#8, 0x4c#8,
   0xea#8, 0x12#8, 0x49#8, 0x6c#8, 0x9f#8, 0xe3#8, 0x14#8, 0x18#8]

private theorem pk10Fast_eq : pk10Fast = pk10Fast_val := by
  unfold pk10Fast; rw [hbSpk_eq]; decide +kernel

def pkEkFast_val : HwBytes :=
  [0xab#8, 0xbb#8, 0x90#8, 0x4f#8, 0x2c#8, 0x8f#8, 0x86#8, 0xf7#8, 0x13#8, 0x32#8, 0xb8#8, 0x05#8,
   0x93#8, 0x13#8, 0xb1#8, 0xa1#8, 0xcb#8, 0xad#8, 0x7b#8, 0x33#8, 0x2d#8, 0x85#8, 0x92#8, 0x7b#8,
   0x48#8, 0x5e#8, 0x5b#8, 0x0e#8, 0x10#8, 0x49#8, 0xc3#8, 0x4d#8]

private theorem pkEkFast_eq : pkEkFast = pkEkFast_val := by
  unfold pkEkFast; rw [b0Bytes_eq]; decide +kernel

def pkDhsFast_val : HwBytes :=
  [0x5b#8, 0xfc#8, 0x85#8, 0xa3#8, 0xb0#8, 0x8f#8, 0x59#8, 0x13#8, 0x72#8, 0x40#8, 0xd4#8, 0x2f#8,
   0xa1#8, 0x30#8, 0x80#8, 0x96#8, 0xa3#8, 0x73#8, 0x10#8, 0xc8#8, 0x6b#8, 0x3a#8, 0xe2#8, 0xbc#8,
   0x82#8, 0x0d#8, 0x6f#8, 0x0a#8, 0x37#8, 0xbf#8, 0xd3#8, 0x3f#8]

private theorem pkDhsFast_eq : pkDhsFast = pkDhsFast_val := by
  unfold pkDhsFast; rw [dhsBytes_eq]; decide +kernel

def dh1Fast_val : HwBytes :=
  [0x3b#8, 0x37#8, 0x3e#8, 0x68#8, 0x1e#8, 0xd0#8, 0xdf#8, 0x41#8, 0x0c#8, 0x7e#8, 0xb2#8, 0x6a#8,
   0x60#8, 0xb0#8, 0xe5#8, 0x7e#8, 0xea#8, 0x67#8, 0x1b#8, 0x57#8, 0xd3#8, 0xa9#8, 0x3d#8, 0x8a#8,
   0xf3#8, 0xd4#8, 0xe8#8, 0xf1#8, 0xed#8, 0x07#8, 0x15#8, 0x2b#8]

private theorem dh1Fast_eq : dh1Fast = dh1Fast_val := by
  unfold dh1Fast; rw [hbAliceId_eq, pk10Fast_eq]; decide +kernel

def dh2Fast_val : HwBytes :=
  [0xf3#8, 0xcd#8, 0x36#8, 0x04#8, 0xff#8, 0x7c#8, 0x36#8, 0x10#8, 0x6f#8, 0xb2#8, 0x67#8, 0x69#8,
   0xfc#8, 0x64#8, 0x7e#8, 0xd1#8, 0xba#8, 0x06#8, 0x6c#8, 0x9b#8, 0x25#8, 0x4f#8, 0x35#8, 0x8b#8,
   0xf7#8, 0xd6#8, 0x3d#8, 0xfa#8, 0x71#8, 0x12#8, 0x15#8, 0x54#8]

private theorem dh2Fast_eq : dh2Fast = dh2Fast_val := by
  unfold dh2Fast; rw [b0Bytes_eq, pk5Fast_eq]; decide +kernel

def dh3Fast_val : HwBytes :=
  [0xe3#8, 0x90#8, 0xf3#8, 0xf2#8, 0xa4#8, 0xef#8, 0x5b#8, 0x65#8, 0xaf#8, 0x37#8, 0x8d#8, 0x08#8,
   0x67#8, 0xe1#8, 0x7c#8, 0x01#8, 0x9f#8, 0x5f#8, 0x13#8, 0xd8#8, 0x89#8, 0x37#8, 0xce#8, 0xb9#8,
   0x03#8, 0x66#8, 0x55#8, 0xb6#8, 0x65#8, 0xc7#8, 0x77#8, 0x6b#8]

private theorem dh3Fast_eq : dh3Fast = dh3Fast_val := by
  unfold dh3Fast; rw [b0Bytes_eq, pk10Fast_eq]; decide +kernel

def dh4Fast_val : HwBytes :=
  [0xbf#8, 0x24#8, 0xd4#8, 0x24#8, 0x5a#8, 0x79#8, 0xb5#8, 0xb3#8, 0xed#8, 0xee#8, 0x5a#8, 0x05#8,
   0xc0#8, 0xdb#8, 0x9d#8, 0xd2#8, 0xbc#8, 0xc0#8, 0x3b#8, 0xef#8, 0x77#8, 0xd4#8, 0x07#8, 0xa7#8,
   0xca#8, 0x38#8, 0xa5#8, 0x59#8, 0x7d#8, 0x17#8, 0x63#8, 0x08#8]

private theorem dh4Fast_eq : dh4Fast = dh4Fast_val := by
  unfold dh4Fast; rw [dhsBytes_eq, pk10Fast_eq]; decide +kernel

def compKyberSs0_val : HwBytes :=
  [0xe4#8, 0xac#8, 0x0c#8, 0x0b#8, 0x90#8, 0x24#8, 0x18#8, 0x37#8, 0xee#8, 0x96#8, 0x20#8, 0xdc#8,
   0x05#8, 0x3b#8, 0x52#8, 0x3e#8, 0x94#8, 0x60#8, 0x3d#8, 0xc9#8, 0xe3#8, 0x4f#8, 0x51#8, 0x3d#8,
   0x29#8, 0x01#8, 0x58#8, 0xbe#8, 0x17#8, 0x1a#8, 0xe8#8, 0x86#8]

private theorem compKyberSs0_eq : compKyberSs0 = compKyberSs0_val := by
  decide +kernel

def ikm3Fast_val : HwBytes :=
  [0xe3#8, 0x90#8, 0xf3#8, 0xf2#8, 0xa4#8, 0xef#8, 0x5b#8, 0x65#8, 0xaf#8, 0x37#8, 0x8d#8, 0x08#8,
   0x67#8, 0xe1#8, 0x7c#8, 0x01#8, 0x9f#8, 0x5f#8, 0x13#8, 0xd8#8, 0x89#8, 0x37#8, 0xce#8, 0xb9#8,
   0x03#8, 0x66#8, 0x55#8, 0xb6#8, 0x65#8, 0xc7#8, 0x77#8, 0x6b#8, 0xe4#8, 0xac#8, 0x0c#8, 0x0b#8,
   0x90#8, 0x24#8, 0x18#8, 0x37#8, 0xee#8, 0x96#8, 0x20#8, 0xdc#8, 0x05#8, 0x3b#8, 0x52#8, 0x3e#8,
   0x94#8, 0x60#8, 0x3d#8, 0xc9#8, 0xe3#8, 0x4f#8, 0x51#8, 0x3d#8, 0x29#8, 0x01#8, 0x58#8, 0xbe#8,
   0x17#8, 0x1a#8, 0xe8#8, 0x86#8]

private theorem ikm3Fast_eq : ikm3Fast = ikm3Fast_val := by
  unfold ikm3Fast; rw [dh3Fast_eq, compKyberSs0_eq]; decide +kernel

def ikm2Fast_val : HwBytes :=
  [0xf3#8, 0xcd#8, 0x36#8, 0x04#8, 0xff#8, 0x7c#8, 0x36#8, 0x10#8, 0x6f#8, 0xb2#8, 0x67#8, 0x69#8,
   0xfc#8, 0x64#8, 0x7e#8, 0xd1#8, 0xba#8, 0x06#8, 0x6c#8, 0x9b#8, 0x25#8, 0x4f#8, 0x35#8, 0x8b#8,
   0xf7#8, 0xd6#8, 0x3d#8, 0xfa#8, 0x71#8, 0x12#8, 0x15#8, 0x54#8, 0xe3#8, 0x90#8, 0xf3#8, 0xf2#8,
   0xa4#8, 0xef#8, 0x5b#8, 0x65#8, 0xaf#8, 0x37#8, 0x8d#8, 0x08#8, 0x67#8, 0xe1#8, 0x7c#8, 0x01#8,
   0x9f#8, 0x5f#8, 0x13#8, 0xd8#8, 0x89#8, 0x37#8, 0xce#8, 0xb9#8, 0x03#8, 0x66#8, 0x55#8, 0xb6#8,
   0x65#8, 0xc7#8, 0x77#8, 0x6b#8, 0xe4#8, 0xac#8, 0x0c#8, 0x0b#8, 0x90#8, 0x24#8, 0x18#8, 0x37#8,
   0xee#8, 0x96#8, 0x20#8, 0xdc#8, 0x05#8, 0x3b#8, 0x52#8, 0x3e#8, 0x94#8, 0x60#8, 0x3d#8, 0xc9#8,
   0xe3#8, 0x4f#8, 0x51#8, 0x3d#8, 0x29#8, 0x01#8, 0x58#8, 0xbe#8, 0x17#8, 0x1a#8, 0xe8#8, 0x86#8]

private theorem ikm2Fast_eq : ikm2Fast = ikm2Fast_val := by
  unfold ikm2Fast; rw [dh2Fast_eq, ikm3Fast_eq]; decide +kernel

def ikm1Fast_val : HwBytes :=
  [0x3b#8, 0x37#8, 0x3e#8, 0x68#8, 0x1e#8, 0xd0#8, 0xdf#8, 0x41#8, 0x0c#8, 0x7e#8, 0xb2#8, 0x6a#8,
   0x60#8, 0xb0#8, 0xe5#8, 0x7e#8, 0xea#8, 0x67#8, 0x1b#8, 0x57#8, 0xd3#8, 0xa9#8, 0x3d#8, 0x8a#8,
   0xf3#8, 0xd4#8, 0xe8#8, 0xf1#8, 0xed#8, 0x07#8, 0x15#8, 0x2b#8, 0xf3#8, 0xcd#8, 0x36#8, 0x04#8,
   0xff#8, 0x7c#8, 0x36#8, 0x10#8, 0x6f#8, 0xb2#8, 0x67#8, 0x69#8, 0xfc#8, 0x64#8, 0x7e#8, 0xd1#8,
   0xba#8, 0x06#8, 0x6c#8, 0x9b#8, 0x25#8, 0x4f#8, 0x35#8, 0x8b#8, 0xf7#8, 0xd6#8, 0x3d#8, 0xfa#8,
   0x71#8, 0x12#8, 0x15#8, 0x54#8, 0xe3#8, 0x90#8, 0xf3#8, 0xf2#8, 0xa4#8, 0xef#8, 0x5b#8, 0x65#8,
   0xaf#8, 0x37#8, 0x8d#8, 0x08#8, 0x67#8, 0xe1#8, 0x7c#8, 0x01#8, 0x9f#8, 0x5f#8, 0x13#8, 0xd8#8,
   0x89#8, 0x37#8, 0xce#8, 0xb9#8, 0x03#8, 0x66#8, 0x55#8, 0xb6#8, 0x65#8, 0xc7#8, 0x77#8, 0x6b#8,
   0xe4#8, 0xac#8, 0x0c#8, 0x0b#8, 0x90#8, 0x24#8, 0x18#8, 0x37#8, 0xee#8, 0x96#8, 0x20#8, 0xdc#8,
   0x05#8, 0x3b#8, 0x52#8, 0x3e#8, 0x94#8, 0x60#8, 0x3d#8, 0xc9#8, 0xe3#8, 0x4f#8, 0x51#8, 0x3d#8,
   0x29#8, 0x01#8, 0x58#8, 0xbe#8, 0x17#8, 0x1a#8, 0xe8#8, 0x86#8]

private theorem ikm1Fast_eq : ikm1Fast = ikm1Fast_val := by
  unfold ikm1Fast; rw [dh1Fast_eq, ikm2Fast_eq]; decide +kernel

def ikmFast_val : HwBytes :=
  [0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
   0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
   0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0x3b#8, 0x37#8, 0x3e#8, 0x68#8,
   0x1e#8, 0xd0#8, 0xdf#8, 0x41#8, 0x0c#8, 0x7e#8, 0xb2#8, 0x6a#8, 0x60#8, 0xb0#8, 0xe5#8, 0x7e#8,
   0xea#8, 0x67#8, 0x1b#8, 0x57#8, 0xd3#8, 0xa9#8, 0x3d#8, 0x8a#8, 0xf3#8, 0xd4#8, 0xe8#8, 0xf1#8,
   0xed#8, 0x07#8, 0x15#8, 0x2b#8, 0xf3#8, 0xcd#8, 0x36#8, 0x04#8, 0xff#8, 0x7c#8, 0x36#8, 0x10#8,
   0x6f#8, 0xb2#8, 0x67#8, 0x69#8, 0xfc#8, 0x64#8, 0x7e#8, 0xd1#8, 0xba#8, 0x06#8, 0x6c#8, 0x9b#8,
   0x25#8, 0x4f#8, 0x35#8, 0x8b#8, 0xf7#8, 0xd6#8, 0x3d#8, 0xfa#8, 0x71#8, 0x12#8, 0x15#8, 0x54#8,
   0xe3#8, 0x90#8, 0xf3#8, 0xf2#8, 0xa4#8, 0xef#8, 0x5b#8, 0x65#8, 0xaf#8, 0x37#8, 0x8d#8, 0x08#8,
   0x67#8, 0xe1#8, 0x7c#8, 0x01#8, 0x9f#8, 0x5f#8, 0x13#8, 0xd8#8, 0x89#8, 0x37#8, 0xce#8, 0xb9#8,
   0x03#8, 0x66#8, 0x55#8, 0xb6#8, 0x65#8, 0xc7#8, 0x77#8, 0x6b#8, 0xe4#8, 0xac#8, 0x0c#8, 0x0b#8,
   0x90#8, 0x24#8, 0x18#8, 0x37#8, 0xee#8, 0x96#8, 0x20#8, 0xdc#8, 0x05#8, 0x3b#8, 0x52#8, 0x3e#8,
   0x94#8, 0x60#8, 0x3d#8, 0xc9#8, 0xe3#8, 0x4f#8, 0x51#8, 0x3d#8, 0x29#8, 0x01#8, 0x58#8, 0xbe#8,
   0x17#8, 0x1a#8, 0xe8#8, 0x86#8]

private theorem ikmFast_eq : ikmFast = ikmFast_val := by
  unfold ikmFast; rw [ikm1Fast_eq]; decide +kernel

def pqPrkFast_val : HwBytes :=
  [0xdf#8, 0x22#8, 0xc6#8, 0xd9#8, 0x05#8, 0x79#8, 0xe0#8, 0xb6#8, 0xf6#8, 0x43#8, 0x56#8, 0xe9#8,
   0x2e#8, 0x9b#8, 0x97#8, 0xe6#8, 0x15#8, 0xf4#8, 0xc7#8, 0x7c#8, 0x2d#8, 0xb2#8, 0x28#8, 0xa0#8,
   0x80#8, 0x86#8, 0xb0#8, 0x84#8, 0x73#8, 0x59#8, 0x19#8, 0xec#8]

private theorem pqPrkFast_eq : pqPrkFast = pqPrkFast_val := by
  unfold pqPrkFast; rw [ikmFast_eq]; decide +kernel

def rk0Fast_val : HwBytes :=
  [0xc9#8, 0x86#8, 0x7e#8, 0x50#8, 0x35#8, 0x08#8, 0xb4#8, 0x31#8, 0x7f#8, 0xaa#8, 0x25#8, 0x0a#8,
   0xa3#8, 0x7c#8, 0x45#8, 0x9e#8, 0x31#8, 0x3e#8, 0x49#8, 0x9c#8, 0x98#8, 0xc8#8, 0x5d#8, 0x1d#8,
   0x23#8, 0x18#8, 0x62#8, 0x7c#8, 0x4c#8, 0x11#8, 0xee#8, 0x61#8]

private theorem rk0Fast_eq : rk0Fast = rk0Fast_val := by
  unfold rk0Fast; rw [pqPrkFast_eq]; decide +kernel

def ck0Fast_val : HwBytes :=
  [0xaf#8, 0xe3#8, 0xec#8, 0x71#8, 0x2c#8, 0x7b#8, 0xe7#8, 0x63#8, 0x32#8, 0xa6#8, 0xee#8, 0x0e#8,
   0x12#8, 0x1f#8, 0x62#8, 0x7d#8, 0xe6#8, 0xb0#8, 0x24#8, 0x13#8, 0x75#8, 0x5f#8, 0xbb#8, 0x4e#8,
   0xb6#8, 0x58#8, 0x89#8, 0x02#8, 0x86#8, 0x73#8, 0x4d#8, 0xe4#8]

private theorem ck0Fast_eq : ck0Fast = ck0Fast_val := by
  unfold ck0Fast hkdfBlock2Fast; rw [forceListBV8_eq]; change hmacSha256Fast pqPrkFast (rk0Fast ++ (pqxdhLabelBytes ++ [2#8])) = _; rw [rk0Fast_eq, pqPrkFast_eq]; decide +kernel

def pqr0Fast_val : HwBytes :=
  [0x11#8, 0xfb#8, 0xe3#8, 0x77#8, 0x12#8, 0x1d#8, 0x34#8, 0x6c#8, 0xa0#8, 0xaa#8, 0x42#8, 0x92#8,
   0x17#8, 0x30#8, 0x66#8, 0x8a#8, 0xd4#8, 0x39#8, 0xda#8, 0xb3#8, 0x71#8, 0x4f#8, 0x4c#8, 0xdd#8,
   0xf2#8, 0x0e#8, 0x3f#8, 0xcb#8, 0xd7#8, 0xc7#8, 0xb1#8, 0x4d#8]

private theorem pqr0Fast_eq : pqr0Fast = pqr0Fast_val := by
  unfold pqr0Fast hkdfBlock3Fast; rw [forceListBV8_eq]; change hmacSha256Fast pqPrkFast (ck0Fast ++ (pqxdhLabelBytes ++ [3#8])) = _; rw [ck0Fast_eq, pqPrkFast_eq]; decide +kernel

def chPrkFast_val : HwBytes :=
  [0x6a#8, 0x39#8, 0xc6#8, 0x83#8, 0x52#8, 0xa4#8, 0x85#8, 0xdb#8, 0xfb#8, 0x95#8, 0x41#8, 0xf7#8,
   0x98#8, 0x18#8, 0x09#8, 0xba#8, 0x81#8, 0xe5#8, 0x05#8, 0xb1#8, 0xde#8, 0x78#8, 0xc7#8, 0xdb#8,
   0x82#8, 0x9c#8, 0x79#8, 0x96#8, 0x13#8, 0x54#8, 0x29#8, 0x24#8]

private theorem chPrkFast_eq : chPrkFast = chPrkFast_val := by
  unfold chPrkFast; rw [rk0Fast_eq, dh4Fast_eq]; decide +kernel

def stARkFast_val : HwBytes :=
  [0xca#8, 0xae#8, 0x2d#8, 0xdc#8, 0x4d#8, 0x9a#8, 0xaf#8, 0x42#8, 0xa3#8, 0xcd#8, 0xf0#8, 0x7b#8,
   0xab#8, 0x02#8, 0x70#8, 0x81#8, 0xab#8, 0xd9#8, 0x7a#8, 0xd6#8, 0xd5#8, 0xea#8, 0xfc#8, 0x0e#8,
   0x95#8, 0x83#8, 0xd6#8, 0x5b#8, 0x48#8, 0x9b#8, 0x1e#8, 0x18#8]

private theorem stARkFast_eq : stARkFast = stARkFast_val := by
  unfold stARkFast; rw [chPrkFast_eq]; decide +kernel

def cks0Fast_val : HwBytes :=
  [0x95#8, 0x20#8, 0xca#8, 0x1e#8, 0xd0#8, 0xf4#8, 0xbb#8, 0x30#8, 0x0d#8, 0x42#8, 0xc4#8, 0xc4#8,
   0xa0#8, 0xbf#8, 0x81#8, 0x32#8, 0x21#8, 0x91#8, 0xcb#8, 0x06#8, 0x09#8, 0x85#8, 0xaa#8, 0x1e#8,
   0x59#8, 0x8d#8, 0x52#8, 0xa7#8, 0x3b#8, 0x06#8, 0xb7#8, 0xdc#8]

private theorem cks0Fast_eq : cks0Fast = cks0Fast_val := by
  unfold cks0Fast hkdfBlock2Fast; rw [forceListBV8_eq]; change hmacSha256Fast chPrkFast (stARkFast ++ (whisperRatchetBytes ++ [2#8])) = _; rw [stARkFast_eq, chPrkFast_eq]; decide +kernel

def cks1Fast_val : HwBytes :=
  [0x83#8, 0xc2#8, 0x25#8, 0x13#8, 0xf9#8, 0x08#8, 0x74#8, 0xf6#8, 0x3c#8, 0x93#8, 0x8a#8, 0xdb#8,
   0x83#8, 0x8f#8, 0xb9#8, 0xc1#8, 0xb9#8, 0x4d#8, 0x83#8, 0xbd#8, 0xf5#8, 0x09#8, 0x0d#8, 0xda#8,
   0x0c#8, 0x68#8, 0x3d#8, 0x2c#8, 0x24#8, 0x1f#8, 0x6e#8, 0x2a#8]

private theorem cks1Fast_eq : cks1Fast = cks1Fast_val := by
  unfold cks1Fast; rw [cks0Fast_eq]; decide +kernel

def seed0Fast_val : HwBytes :=
  [0x64#8, 0x7c#8, 0xea#8, 0x47#8, 0xb1#8, 0xc8#8, 0x8e#8, 0x32#8, 0xf2#8, 0x31#8, 0x8f#8, 0xb5#8,
   0x44#8, 0x76#8, 0xbe#8, 0x41#8, 0x0a#8, 0x87#8, 0x06#8, 0xb2#8, 0x8f#8, 0x5b#8, 0xd2#8, 0x83#8,
   0xc5#8, 0x6a#8, 0x3e#8, 0xad#8, 0x78#8, 0x4f#8, 0x06#8, 0x8f#8]

private theorem seed0Fast_eq : seed0Fast = seed0Fast_val := by
  unfold seed0Fast; rw [cks0Fast_eq]; decide +kernel

def myIkFast_val : HwBytes :=
  [0x05#8, 0x5a#8, 0xf7#8, 0x79#8, 0xb4#8, 0x98#8, 0xd5#8, 0x84#8, 0x31#8, 0x51#8, 0xf4#8, 0x39#8,
   0xcb#8, 0x89#8, 0xef#8, 0xff#8, 0x3e#8, 0xbd#8, 0x63#8, 0xf3#8, 0x4c#8, 0xb8#8, 0xfd#8, 0x9e#8,
   0xd7#8, 0x56#8, 0x69#8, 0x9f#8, 0x65#8, 0x2d#8, 0x43#8, 0x01#8, 0x3c#8]

private theorem myIkFast_eq : myIkFast = myIkFast_val := by
  unfold myIkFast; rw [pk0Fast_eq]; decide +kernel

def peerIkFast_val : HwBytes :=
  [0x05#8, 0xf7#8, 0x6d#8, 0x50#8, 0xf3#8, 0x76#8, 0x88#8, 0x2c#8, 0x6f#8, 0xfb#8, 0xad#8, 0xce#8,
   0x58#8, 0x4c#8, 0x24#8, 0x28#8, 0xaa#8, 0x82#8, 0xe8#8, 0x85#8, 0xe5#8, 0x15#8, 0xb5#8, 0x32#8,
   0xc0#8, 0xb0#8, 0x48#8, 0x03#8, 0xff#8, 0x8b#8, 0xac#8, 0x7f#8, 0x62#8]

private theorem peerIkFast_eq : peerIkFast = peerIkFast_val := by
  unfold peerIkFast; rw [pk5Fast_eq]; decide +kernel

def sidFast_val : HwBytes :=
  [0x5b#8, 0xfc#8, 0x85#8, 0xa3#8, 0xb0#8, 0x8f#8, 0x59#8, 0x13#8, 0x72#8, 0x40#8, 0xd4#8, 0x2f#8,
   0xa1#8, 0x30#8, 0x80#8, 0x96#8, 0xa3#8, 0x73#8, 0x10#8, 0xc8#8, 0x6b#8, 0x3a#8, 0xe2#8, 0xbc#8,
   0x82#8, 0x0d#8, 0x6f#8, 0x0a#8, 0x37#8, 0xbf#8, 0xd3#8, 0x3f#8, 0xc9#8, 0x86#8, 0x7e#8, 0x50#8,
   0x35#8, 0x08#8, 0xb4#8, 0x31#8, 0x7f#8, 0xaa#8, 0x25#8, 0x0a#8, 0xa3#8, 0x7c#8, 0x45#8, 0x9e#8,
   0x31#8, 0x3e#8, 0x49#8, 0x9c#8, 0x98#8, 0xc8#8, 0x5d#8, 0x1d#8, 0x23#8, 0x18#8, 0x62#8, 0x7c#8,
   0x4c#8, 0x11#8, 0xee#8, 0x61#8]

private theorem sidFast_eq : sidFast = sidFast_val := by
  unfold sidFast; rw [pkDhsFast_eq, rk0Fast_eq]; decide +kernel

def encSaltFast_val : HwBytes :=
  [0xb5#8, 0x39#8, 0x9b#8, 0x21#8, 0x32#8, 0x11#8, 0xf1#8, 0x88#8, 0x7f#8, 0x0f#8, 0xc5#8, 0x85#8,
   0x35#8, 0xe0#8, 0x76#8, 0x77#8, 0x5a#8, 0xaf#8, 0xf1#8, 0x29#8, 0x9a#8, 0x41#8, 0x82#8, 0x83#8,
   0xe1#8, 0x87#8, 0xa9#8, 0xa7#8, 0x1a#8, 0xc6#8, 0xa7#8, 0xdc#8]

private theorem encSaltFast_eq : encSaltFast = encSaltFast_val := by
  unfold encSaltFast; rw [pqr0Fast_eq]; decide +kernel

def encPrkFast_val : HwBytes :=
  [0xec#8, 0x28#8, 0xfc#8, 0x96#8, 0x69#8, 0xc7#8, 0xc6#8, 0x80#8, 0x23#8, 0x46#8, 0xd9#8, 0xbd#8,
   0xd3#8, 0x3f#8, 0x6f#8, 0xcf#8, 0x16#8, 0x81#8, 0x7b#8, 0x4f#8, 0x3b#8, 0xcc#8, 0xb8#8, 0x5f#8,
   0xb9#8, 0x83#8, 0x4e#8, 0xc1#8, 0x45#8, 0x28#8, 0x7b#8, 0xfd#8]

private theorem encPrkFast_eq : encPrkFast = encPrkFast_val := by
  unfold encPrkFast; rw [encSaltFast_eq, seed0Fast_eq]; decide +kernel

def akCkFast_val : HwBytes :=
  [0x51#8, 0xaa#8, 0xae#8, 0x66#8, 0x65#8, 0xa2#8, 0xfd#8, 0x42#8, 0x8b#8, 0xd8#8, 0x9d#8, 0xc9#8,
   0x2b#8, 0x29#8, 0x91#8, 0x6b#8, 0x03#8, 0xad#8, 0x4f#8, 0x38#8, 0x19#8, 0x9f#8, 0xab#8, 0x5a#8,
   0x16#8, 0x91#8, 0xad#8, 0x1f#8, 0x93#8, 0xd8#8, 0x5c#8, 0x67#8]

private theorem akCkFast_eq : akCkFast = akCkFast_val := by
  unfold akCkFast; rw [encPrkFast_eq]; decide +kernel

def akMkFast_val : HwBytes :=
  [0x14#8, 0x03#8, 0xbc#8, 0x82#8, 0x77#8, 0x8f#8, 0xd9#8, 0x48#8, 0x9d#8, 0xef#8, 0x43#8, 0x69#8,
   0xb2#8, 0xb2#8, 0xa4#8, 0x2e#8, 0x1e#8, 0xba#8, 0xb7#8, 0x13#8, 0x99#8, 0x68#8, 0x7b#8, 0x02#8,
   0x47#8, 0x63#8, 0xc8#8, 0x97#8, 0xeb#8, 0x86#8, 0x06#8, 0xfa#8]

private theorem akMkFast_eq : akMkFast = akMkFast_val := by
  unfold akMkFast hkdfBlock2Fast; rw [forceListBV8_eq]; change hmacSha256Fast encPrkFast (akCkFast ++ (whisperMsgKeysBytes ++ [2#8])) = _; rw [akCkFast_eq, encPrkFast_eq]; decide +kernel

def akIvFast_val : HwBytes :=
  [0x26#8, 0xc3#8, 0x6f#8, 0x73#8, 0x89#8, 0x1a#8, 0x0a#8, 0x3f#8, 0x76#8, 0xee#8, 0xdb#8, 0xcb#8,
   0x35#8, 0x7a#8, 0xca#8, 0xb7#8, 0xcc#8, 0x06#8, 0x8a#8, 0x02#8, 0x9b#8, 0xa9#8, 0x4c#8, 0xa6#8,
   0x3b#8, 0x29#8, 0xbf#8, 0x0d#8, 0x65#8, 0x67#8, 0xb8#8, 0x7a#8]

private theorem akIvFast_eq : akIvFast = akIvFast_val := by
  unfold akIvFast hkdfBlock3Fast; rw [forceListBV8_eq]; change hmacSha256Fast encPrkFast (akMkFast ++ (whisperMsgKeysBytes ++ [3#8])) = _; rw [akMkFast_eq, encPrkFast_eq]; decide +kernel

def encCipFast_val : HwBytes :=
  [0xfc#8, 0xa4#8, 0xe8#8, 0x7c#8, 0x39#8, 0xd3#8, 0x9d#8, 0x1f#8, 0x29#8, 0xf4#8, 0x10#8, 0x85#8,
   0xec#8, 0x2a#8, 0x6c#8, 0x7c#8]

private theorem encCipFast_eq : encCipFast = encCipFast_val := by
  unfold encCipFast; rw [akCkFast_eq, akIvFast_eq, ptBytes_eq]; decide +kernel

def adTailFast_val : HwBytes :=
  [0x05#8, 0xf7#8, 0x6d#8, 0x50#8, 0xf3#8, 0x76#8, 0x88#8, 0x2c#8, 0x6f#8, 0xfb#8, 0xad#8, 0xce#8,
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
   0x8b#8, 0x4c#8, 0x9d#8, 0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8]

private theorem adTailFast_eq : adTailFast = adTailFast_val := by
  unfold adTailFast; rw [peerIkFast_eq, sentWireInnerBytes_eq]; decide +kernel

def adFast_val : HwBytes :=
  [0x05#8, 0x5a#8, 0xf7#8, 0x79#8, 0xb4#8, 0x98#8, 0xd5#8, 0x84#8, 0x31#8, 0x51#8, 0xf4#8, 0x39#8,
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
   0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8]

private theorem adFast_eq : adFast = adFast_val := by
  unfold adFast; rw [myIkFast_eq, adTailFast_eq]; decide +kernel

def encHmacFast_val : HwBytes :=
  [0xe9#8, 0x29#8, 0x26#8, 0xfb#8, 0xc7#8, 0xcf#8, 0xaa#8, 0x39#8, 0x08#8, 0xda#8, 0xb8#8, 0xc1#8,
   0x24#8, 0xfc#8, 0x8f#8, 0x6e#8, 0xdc#8, 0xc5#8, 0xd9#8, 0xbb#8, 0xf8#8, 0xd1#8, 0xaa#8, 0x90#8,
   0x03#8, 0x97#8, 0x99#8, 0x73#8, 0xc3#8, 0x28#8, 0x19#8, 0x70#8]

private theorem encHmacFast_eq : encHmacFast = encHmacFast_val := by
  unfold encHmacFast; rw [akMkFast_eq, adFast_eq]; decide +kernel

def encMacFast_val : HwBytes :=
  [0xe9#8, 0x29#8, 0x26#8, 0xfb#8, 0xc7#8, 0xcf#8, 0xaa#8, 0x39#8]

private theorem encMacFast_eq : encMacFast = encMacFast_val := by
  unfold encMacFast; rw [encHmacFast_eq]; decide +kernel

def encOutFast_val : HwBytes :=
  [0x44#8, 0x0a#8, 0x21#8, 0x05#8, 0x5b#8, 0xfc#8, 0x85#8, 0xa3#8, 0xb0#8, 0x8f#8, 0x59#8, 0x13#8,
   0x72#8, 0x40#8, 0xd4#8, 0x2f#8, 0xa1#8, 0x30#8, 0x80#8, 0x96#8, 0xa3#8, 0x73#8, 0x10#8, 0xc8#8,
   0x6b#8, 0x3a#8, 0xe2#8, 0xbc#8, 0x82#8, 0x0d#8, 0x6f#8, 0x0a#8, 0x37#8, 0xbf#8, 0xd3#8, 0x3f#8,
   0x10#8, 0x00#8, 0x18#8, 0x00#8, 0x22#8, 0x10#8, 0xfc#8, 0xa4#8, 0xe8#8, 0x7c#8, 0x39#8, 0xd3#8,
   0x9d#8, 0x1f#8, 0x29#8, 0xf4#8, 0x10#8, 0x85#8, 0xec#8, 0x2a#8, 0x6c#8, 0x7c#8, 0x2a#8, 0x25#8,
   0x01#8, 0x01#8, 0x01#8, 0x01#8, 0x00#8, 0xa5#8, 0x18#8, 0x12#8, 0x8c#8, 0xbc#8, 0x63#8, 0xe0#8,
   0x38#8, 0x16#8, 0x4b#8, 0x14#8, 0x44#8, 0xfc#8, 0x00#8, 0xf0#8, 0x20#8, 0x30#8, 0xc1#8, 0xec#8,
   0xf9#8, 0x8b#8, 0x52#8, 0x80#8, 0xe7#8, 0x4c#8, 0x17#8, 0x97#8, 0xe9#8, 0x0f#8, 0xdd#8, 0x8c#8,
   0x0b#8, 0x32#8, 0x24#8, 0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8,
   0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8, 0x00#8, 0x5d#8, 0x3e#8,
   0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8, 0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8,
   0xe5#8, 0xf6#8, 0x01#8, 0xe9#8, 0x29#8, 0x26#8, 0xfb#8, 0xc7#8, 0xcf#8, 0xaa#8, 0x39#8]

private theorem encOutFast_eq : encOutFast = encOutFast_val := by
  unfold encOutFast; rw [sentWireInnerBytes_eq, encMacFast_eq]; decide +kernel

def zPrkFast_val : HwBytes :=
  [0x56#8, 0x89#8, 0xaa#8, 0xf4#8, 0xc7#8, 0x6d#8, 0xf7#8, 0x15#8, 0xdf#8, 0xfe#8, 0xf0#8, 0xb2#8,
   0x5e#8, 0x66#8, 0x39#8, 0xa8#8, 0x31#8, 0xa9#8, 0x01#8, 0x85#8, 0x83#8, 0xb2#8, 0xfd#8, 0xc4#8,
   0x17#8, 0xd9#8, 0x1d#8, 0xd5#8, 0x7b#8, 0x3a#8, 0xe5#8, 0xb5#8]

private theorem zPrkFast_eq : zPrkFast = zPrkFast_val := by
  unfold zPrkFast; rw [seed0Fast_eq]; decide +kernel

def zkCkFast_val : HwBytes :=
  [0x37#8, 0xd1#8, 0x2f#8, 0x87#8, 0x4e#8, 0x52#8, 0xcf#8, 0x3f#8, 0x7b#8, 0x8e#8, 0xb1#8, 0x49#8,
   0x7b#8, 0x6b#8, 0x41#8, 0x14#8, 0xba#8, 0x41#8, 0xc7#8, 0x89#8, 0xd8#8, 0x3f#8, 0x29#8, 0x6b#8,
   0x17#8, 0xf5#8, 0x30#8, 0xe3#8, 0x01#8, 0x17#8, 0x41#8, 0xbc#8]

private theorem zkCkFast_eq : zkCkFast = zkCkFast_val := by
  unfold zkCkFast; rw [zPrkFast_eq]; decide +kernel

def zkMkFast_val : HwBytes :=
  [0x28#8, 0x9a#8, 0xa7#8, 0x93#8, 0x2c#8, 0x60#8, 0xd1#8, 0x5e#8, 0x30#8, 0x6b#8, 0x81#8, 0x4e#8,
   0x31#8, 0x37#8, 0x1b#8, 0x25#8, 0x1d#8, 0xea#8, 0x27#8, 0x61#8, 0x80#8, 0xf8#8, 0x61#8, 0xad#8,
   0x27#8, 0x1d#8, 0x64#8, 0x24#8, 0xc2#8, 0xd3#8, 0xab#8, 0xc9#8]

private theorem zkMkFast_eq : zkMkFast = zkMkFast_val := by
  unfold zkMkFast hkdfBlock2Fast; rw [forceListBV8_eq]; change hmacSha256Fast zPrkFast (zkCkFast ++ (whisperMsgKeysBytes ++ [2#8])) = _; rw [zkCkFast_eq, zPrkFast_eq]; decide +kernel

def zkIvFast_val : HwBytes :=
  [0xf6#8, 0xf1#8, 0xad#8, 0xa5#8, 0x5e#8, 0x61#8, 0xfb#8, 0x0a#8, 0x45#8, 0xde#8, 0x8c#8, 0xed#8,
   0xcd#8, 0xa1#8, 0x3e#8, 0xec#8, 0x3c#8, 0x74#8, 0xb2#8, 0x1c#8, 0x3b#8, 0x9f#8, 0x62#8, 0x30#8,
   0x81#8, 0xe0#8, 0x47#8, 0xb8#8, 0xc3#8, 0x7b#8, 0x48#8, 0xbf#8]

private theorem zkIvFast_eq : zkIvFast = zkIvFast_val := by
  unfold zkIvFast hkdfBlock3Fast; rw [forceListBV8_eq]; change hmacSha256Fast zPrkFast (zkMkFast ++ (whisperMsgKeysBytes ++ [3#8])) = _; rw [zkMkFast_eq, zPrkFast_eq]; decide +kernel

def zHmacFast_val : HwBytes :=
  [0xb6#8, 0xc5#8, 0x9c#8, 0xb5#8, 0x6e#8, 0x12#8, 0xb1#8, 0x41#8, 0x6e#8, 0x67#8, 0x46#8, 0x40#8,
   0xb2#8, 0x80#8, 0x93#8, 0xb2#8, 0xec#8, 0x55#8, 0x10#8, 0xbc#8, 0xc3#8, 0xe9#8, 0xaf#8, 0xe6#8,
   0x9a#8, 0xf1#8, 0x10#8, 0x5a#8, 0x57#8, 0x8d#8, 0x9a#8, 0x6d#8]

private theorem zHmacFast_eq : zHmacFast = zHmacFast_val := by
  unfold zHmacFast; rw [zkMkFast_eq, adFast_eq]; decide +kernel

def zMacFast_val : HwBytes :=
  [0xb6#8, 0xc5#8, 0x9c#8, 0xb5#8, 0x6e#8, 0x12#8, 0xb1#8, 0x41#8]

private theorem zMacFast_eq : zMacFast = zMacFast_val := by
  unfold zMacFast; rw [zHmacFast_eq]; decide +kernel
private theorem encOutFast_drop8_ne_ones8 :
    encOutFast.drop (encOutFast.length - 8) ≠ ones8 := by
  rw [encOutFast_eq]
  decide +kernel

private def checkMsg38VmsReal (b : HwBytes) : Bool :=
  forceListBV8 pk0Fast fun pk0 =>
  forceListBV8 pkEkFast fun pkEk =>
  match parsePreKeyWire b with
  | some p =>
    decide (p.version = 4) &&
    decide (p.signedPreKeyId = Witnesses.Cheval26SmallSubgroupHighBitCli.setup.spkId) &&
    decide (p.kyberPreKeyId = some Witnesses.Cheval26SmallSubgroupHighBitCli.setup.kpkId) &&
    decide (p.identityKey.take 33 = ecKey pk0) &&
    decide (p.preKeyId = none) &&
    decide (p.baseKey.take 33 = ecKey pkEk) &&
    decide (p.kyberCiphertext = some (kyberKey compKyberCt0))
  | none => false

private theorem checkMsg38VmsReal_ok : checkMsg38VmsReal msg38VmsFast = true := by
  unfold checkMsg38VmsReal
  rw [pk0Fast_eq, pkEkFast_eq]
  decide +kernel

private theorem msg38_vms_real_fields {p : PreKeyFields}
    (hp : parsePreKeyWire msg38_vms = some p) :
    p.version = 4 ∧
    p.signedPreKeyId = Witnesses.Cheval26SmallSubgroupHighBitCli.setup.spkId ∧
    p.kyberPreKeyId = some Witnesses.Cheval26SmallSubgroupHighBitCli.setup.kpkId ∧
    p.identityKey.take 33 = ecKey pk0Fast ∧
    p.preKeyId = none ∧
    p.baseKey.take 33 = ecKey pkEkFast ∧
    p.kyberCiphertext = some (kyberKey compKyberCt0) := by
  have h := checkMsg38VmsReal_ok
  rw [msg38_vms_eq_fast] at hp
  unfold checkMsg38VmsReal at h
  simp only [forceListBV8_eq] at h
  rw [hp] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

def extraCsVms : List CandEntry :=
  [ { shapeTag := 0, ai := false, isPt := false, bytes := ones8 }
  , { shapeTag := 0, ai := false, isPt := false, bytes := sentWireInnerBytes ++ ones8 } ]

def coreSingleCands38Val : List CandEntry :=
  [ { shapeTag := 1, ai := true, isPt := false, bytes := hbAliceId_val }
  , { shapeTag := 2, ai := true, isPt := false, bytes := hbBobId_val }
  , { shapeTag := 3, ai := true, isPt := false, bytes := hbSpk_val }
  , { shapeTag := 4, ai := true, isPt := false, bytes := fresh16_64 }
  , { shapeTag := 5, ai := true, isPt := false, bytes := b0Bytes_val }
  , { shapeTag := 6, ai := true, isPt := false, bytes := compKyberE0 }
  , { shapeTag := 7, ai := true, isPt := false, bytes := dhsBytes_val }
  , { shapeTag := 8, ai := true, isPt := true, bytes := ptBytes_val }
  , { shapeTag := 9, ai := true, isPt := false, bytes := cBBytes_val }
  , { shapeTag := 10, ai := true, isPt := false, bytes := pk0Fast_val }
  , { shapeTag := 11, ai := true, isPt := false, bytes := pk5Fast_val }
  , { shapeTag := 12, ai := true, isPt := false, bytes := pk10Fast_val }
  , { shapeTag := 13, ai := true, isPt := false, bytes := pkEkFast_val }
  , { shapeTag := 14, ai := true, isPt := false, bytes := pkDhsFast_val }
  , { shapeTag := 15, ai := true, isPt := false, bytes := compKyberCt0 }
  , { shapeTag := 16, ai := true, isPt := false, bytes := compKyberSs0_val }
  , { shapeTag := 17, ai := true, isPt := false, bytes := dh1Fast_val }
  , { shapeTag := 18, ai := true, isPt := false, bytes := dh2Fast_val }
  , { shapeTag := 19, ai := true, isPt := false, bytes := dh3Fast_val }
  , { shapeTag := 20, ai := true, isPt := false, bytes := dh4Fast_val }
  , { shapeTag := 0, ai := false, isPt := false, bytes := ff32Bytes }
  , { shapeTag := 0, ai := false, isPt := false, bytes := ikm3Fast_val }
  , { shapeTag := 0, ai := false, isPt := false, bytes := ikm2Fast_val }
  , { shapeTag := 0, ai := false, isPt := false, bytes := ikm1Fast_val }
  , { shapeTag := 0, ai := false, isPt := false, bytes := ikmFast_val }
  , { shapeTag := 0, ai := false, isPt := false, bytes := zeroSaltBytes }
  , { shapeTag := 21, ai := true, isPt := false, bytes := pqPrkFast_val }
  , { shapeTag := 25, ai := true, isPt := false, bytes := chPrkFast_val }
  , { shapeTag := 28, ai := true, isPt := false, bytes := cks1Fast_val }
  , { shapeTag := 29, ai := true, isPt := false, bytes := seed0Fast_val }
  , { shapeTag := 0, ai := false, isPt := false, bytes := [0x05#8] }
  , { shapeTag := 0, ai := false, isPt := false, bytes := myIkFast_val }
  , { shapeTag := 0, ai := false, isPt := false, bytes := peerIkFast_val }
  , { shapeTag := 0, ai := false, isPt := false, bytes := sidFast_val }
  , { shapeTag := 0, ai := false, isPt := false, bytes := spqrA2BBytes }
  , { shapeTag := 0, ai := false, isPt := false, bytes := spqrIdx1Bytes }
  , { shapeTag := 30, ai := true, isPt := false, bytes := encPrkFast_val }
  , { shapeTag := 34, ai := true, isPt := false, bytes := encCipFast_val }
  , { shapeTag := 0, ai := false, isPt := false, bytes := sentWireInnerBytes_val }
  , { shapeTag := 0, ai := false, isPt := false, bytes := adTailFast_val }
  , { shapeTag := 0, ai := false, isPt := false, bytes := adFast_val }
  , { shapeTag := 35, ai := true, isPt := false, bytes := encHmacFast_val }
  , { shapeTag := 36, ai := true, isPt := false, bytes := encMacFast_val }
  , { shapeTag := 0, ai := false, isPt := false, bytes := encOutFast_val }
  , { shapeTag := 37, ai := true, isPt := false, bytes := zPrkFast_val }
  , { shapeTag := 41, ai := true, isPt := false, bytes := zHmacFast_val }
  , { shapeTag := 42, ai := true, isPt := false, bytes := zMacFast_val }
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

def tailDagCands38Val : List CandEntry :=
  hkdf123CandsOf 22 23 24 pqxdhLabelBytes rk0Fast_val ck0Fast_val pqr0Fast_val ++
  (hkdf12CandsOf 26 27 whisperRatchetBytes stARkFast_val cks0Fast_val ++
  (hkdf123CandsOf 31 32 33 whisperMsgKeysBytes akCkFast_val akMkFast_val akIvFast_val ++
  (hkdf123CandsOf 38 39 40 whisperMsgKeysBytes zkCkFast_val zkMkFast_val zkIvFast_val ++
  (recvTailCands38 ++
  (concatPrefixCands (pqxdhSecretPrefixes "alice" false false) hbAliceId_val ++
  (concatPrefixCands (pqxdhSecretPrefixes "bob" false false) hbBobId_val ++
  (concatPrefixCands (pqxdhSecretPrefixes "bob" false true) hbSpk_val ++
   concatPrefixCands (pqxdhSecretPrefixes "bob" true false) fresh16_64)))))))

def anchorSfxs38Val : List HwBytes :=
  anchorSfxs38Of ck0Fast_val

def extraCsVmsVal : List CandEntry :=
  [ { shapeTag := 0, ai := false, isPt := false, bytes := ones8 }
  , { shapeTag := 0, ai := false, isPt := false, bytes := sentWireInnerBytes_val ++ ones8 } ]

private theorem coreSingleCands38_eq : coreSingleCands38 = coreSingleCands38Val := by
  unfold coreSingleCands38 coreSingleCands38Val
  rw [hbAliceId_eq, hbBobId_eq, hbSpk_eq, b0Bytes_eq, dhsBytes_eq, ptBytes_eq, cBBytes_eq, pk0Fast_eq, pk5Fast_eq, pk10Fast_eq, pkEkFast_eq, pkDhsFast_eq, compKyberSs0_eq, dh1Fast_eq, dh2Fast_eq, dh3Fast_eq, dh4Fast_eq, ikm3Fast_eq, ikm2Fast_eq, ikm1Fast_eq, ikmFast_eq, pqPrkFast_eq, chPrkFast_eq, cks1Fast_eq, seed0Fast_eq, myIkFast_eq, peerIkFast_eq, sidFast_eq, encPrkFast_eq, encCipFast_eq, sentWireInnerBytes_eq, adTailFast_eq, adFast_eq, encHmacFast_eq, encMacFast_eq, encOutFast_eq, zPrkFast_eq, zHmacFast_eq, zMacFast_eq]

private theorem tailDagCands38_eq : tailDagCands38 = tailDagCands38Val := by
  unfold tailDagCands38 tailDagCands38Val
  rw [rk0Fast_eq, ck0Fast_eq, pqr0Fast_eq, stARkFast_eq, cks0Fast_eq, akCkFast_eq, akMkFast_eq, akIvFast_eq, zkCkFast_eq, zkMkFast_eq, zkIvFast_eq, hbAliceId_eq, hbBobId_eq, hbSpk_eq]

theorem allDagCands38_eq :
    allDagCands38 = coreSingleCands38Val ++ tailDagCands38Val := by
  unfold allDagCands38
  rw [coreSingleCands38_eq, tailDagCands38_eq]

theorem anchorSfxs38_eq : anchorSfxs38 = anchorSfxs38Val := by
  unfold anchorSfxs38 anchorSfxs38Val
  rw [ck0Fast_eq]

theorem extraCsVms_eq : extraCsVms = extraCsVmsVal := by
  unfold extraCsVms extraCsVmsVal
  rw [sentWireInnerBytes_eq]

private theorem noCandCollision38_val :
    noCandCollisionHsBool
      ((coreSingleCands38Val ++ tailDagCands38Val) ++ extraCsVmsVal)
      (coreSingleCands38Val ++ tailDagCands38Val)
      anchorSfxs38Val = true := by
  decide +kernel

theorem noCandCollisionHs38_vms :
    noCandCollisionHsBool (allDagCands38 ++ extraCsVms) allDagCands38 anchorSfxs38 = true := by
  rw [allDagCands38_eq, anchorSfxs38_eq, extraCsVms_eq]
  exact noCandCollision38_val

private theorem not_memoCollisionOn_ms'_of_candHsBool
    {w : Symbolic.BugInjection.PQXDHSpqrSetup}
    {iw : ExternInterpretation × CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles}
    {shown cl e c' : Nat}
    {extraCs : List CandEntry} {newTerms : List DY.Bytes}
    (hw : SameSetupAsHB w)
    (hfit : CliSetupMatchesRealPinned w iw r)
    (hSpqr : RealSpqrSemantics S)
    (hns₀ : ∀ m ∈ pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
      Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post,
      m.isSetup = false)
    (hreach₀ : (runTraceMoves r
      (pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
        Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
          ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post)).Reachable
      DY.Libsignal.Composed.reachability)
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect
      ((Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c'))).next
        (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1) post)
    (hm₀ : (Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1 =
      CompPrefixInvAlice.iniAliceStartTr (runMoves pre (setupTrace r)).1 r.alice r.bob
        (CompPrefixInvAlice.iniAliceOut (runMoves pre (setupTrace r)).1
          (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
    (hpins : RealCoins38 iw.1 S g (runMoves pre (setupTrace r)).1
      (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
        (runMoves pre (setupTrace r)).1)).1 cl)
    (hNew : ∀ t ∈ newTerms,
      ListCovers
        ([randTerm ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1).length 32])
        (shapeFn38 iw.1 S g (runMoves pre (setupTrace r)).1
          (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1 cl)
        (allDagCands38 ++ extraCs)
        (gamma' iw.1 S g t).memo)
    (hb' : noCandCollisionHsBool (allDagCands38 ++ extraCs) allDagCands38 anchorSfxs38 = true) :
    let tr₁ := (runMoves pre (setupTrace r)).1
    let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    let ms' := pre ++ m₀ :: mid ++
      .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4)) :: post
    ¬ MemoCollisionOn iw.1 r S g (fun u => u.AttackerKnows (runTraceMoves r ms'))
        (runTraceMoves r ms') (runVis r ms') newTerms [] := by
  intro tr₁ m₀ tr₂ ms'
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  have hA : r.alice = "alice" := hfit.2.2.1
  have hB : r.bob = "bob" := hfit.2.2.2
  have hopk : r.withOpk = false := by
    have h := hfit.1.1.2.1
    rw [hw.hopk] at h
    exact h
  have hpost' : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂) post :=
    CompC3RestFn38HB.encrypt_next_wrap_eq r.alice (tr₁.length + 8) cl (tr₂.length + 2)
      (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4)) tr₂ ▸ hpost
  have htr_eq := CompRVariantFree38.runTrace_split38_swap_eq r pre mid post m₀ r.alice
    (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4))
  have hns' : ∀ m ∈ ms', m.isSetup = false := by
    intro m hm
    simp only [ms', List.mem_append, List.mem_cons] at hm
    rcases hm with (hm_pre | rfl | hm_mid) | rfl | hm_post
    · exact hns₀ m (by simp [hm_pre])
    · exact hns₀ m₀ (by simp [m₀])
    · exact hns₀ m (by simp [hm_mid])
    · rfl
    · exact hns₀ m (by simp [hm_post])
  have hreach' : (runTraceMoves r ms').Reachable DY.Libsignal.Composed.reachability :=
    htr_eq ▸ hreach₀
  have ho_canon := canonicalOut_eq_iniAliceOut hNe tr₁
  have hstA_canon := canonicalStA_eq_iniAliceStartState hNe hB tr₁
  have hsts : ∀ ls ∈ storedStates r (runTraceMoves r ms'),
      ls ∈ ([⟨"alice", canonicalStA tr₁⟩,
             ⟨"alice", CompPrefixInvEnc.encSt tr₂ (canonicalStA tr₁) cl⟩] :
        List (DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) := by
    intro ls hls
    rcases CompRVariantFree38.storedStates_split38_cases rfl hpre hmid hpost' hm₀ hls with h1 | h2
    · rw [h1]
      exact (congrArg₂ DY.PersistentLocalState.LocalState.mk hA hstA_canon).symm ▸
        List.mem_cons_self
    · rw [h2]
      exact (congrArg₂ DY.PersistentLocalState.LocalState.mk hA
        (congrArg (fun s => CompPrefixInvEnc.encSt tr₂ s cl) hstA_canon)).symm ▸
        List.mem_cons_of_mem _ List.mem_cons_self
  have hsends : ∀ t ∈ ((runVis r ms').filter (·.kind == .send)).flatMap (·.terms),
      t ∈ proxyRoots38 tr₁ tr₂ cl := by
    intro t ht
    obtain ⟨v, hv_f, htv⟩ := List.mem_flatMap.mp ht
    obtain ⟨hv_mem, hv_k⟩ := List.mem_filter.mp hv_f
    rcases CompRVariantFree38.send_terms_split38_mem hNe rfl hpre hmid hpost' hm₀
        hv_mem (beq_iff_eq.mp hv_k) htv with rfl | rfl | rfl
    · rw [ho_canon]; dsimp only [proxyRoots38]; simp
    · rw [ho_canon]; dsimp only [proxyRoots38]; simp
    · have henc_eq : CompPrefixInvEnc.encOut tr₂
          (CompPrefixInvAlice.iniAliceStartState tr₁ r.bob
            (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
              (setupPublic r 4) (setupPublic r 6) none)) cl (tr₂.length + 2) =
        CompPrefixInvEnc.encOut tr₂ (canonicalStA tr₁) cl (tr₂.length + 2) :=
        congrArg (fun s => CompPrefixInvEnc.encOut tr₂ s cl (tr₂.length + 2)) hstA_canon
      rw [henc_eq]; dsimp only [proxyRoots38]; simp
  have hpts : plaintextTerms (runVis r ms') = [randTerm tr₂.length 32] := by
    unfold plaintextTerms
    have henc : (Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂ =
        CompPrefixInvEnc.encNextTr tr₂ r.alice (tr₁.length + 8)
          (CompPrefixInvAlice.iniAliceStartState tr₁ r.bob
            (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
              (setupPublic r 4) (setupPublic r 6) none)) cl (tr₂.length + 2) :=
      CompRVariantFree38.encrypt_next_split38_eq _ hm₀ hmid rfl
    rw [CompRVariantFree38.runVis_split38_eq hNe hpre hmid hpost',
        CompRVariantFree38.aliceStart_vis_eq, CompRVariantFree38.encrypt_vis_eq, henc,
        List.filter_append]
    have hf0 : ((aliceVis tr₁ (m₀.next tr₁) hb).take shown).filter (·.kind == .pt) = [] := by
      rw [List.filter_eq_nil_iff]
      intro v hv
      simp only [beq_iff_eq]
      rcases Symbolic.Swarm.CREF.xpl_aliceVis_kind (List.mem_of_mem_take hv) with hk | hk <;>
        (rw [hk]; decide)
    rw [hf0, List.nil_append]
    unfold encVis encSend
    rw [CompPrefixInvFresh.newRandoms_encNextTr, CompPrefixInvEnc.lastSent_encNextTr]
    have hcl_bne : (cl != 0) = true := bne_iff_ne.mpr hpins.hcl
    simp [encDraws, hcl_bne, rngEntry]; rfl
  exact not_memoCollisionOn_of_candHsBool_subset (newPts := [])
    hsts (fun _ hls => trStateProxyRoots_sub_proxyRoots38 tr₁ tr₂ cl hls) hsends
    (storedSecrets_sub_proxyRoots38 tr₁ tr₂ cl hNe hopk hA hB hns' hreach')
    hpts (by intro t ht; rcases List.mem_singleton.mp ht with rfl; dsimp only [proxyRoots38]; simp)
    (by simpa using listCovers_flatMap_of_forall hNew)
    (listCovers_proxyRoots38 (newPts := []) hfit.1.2.1 hfit.1.2.2 hSpqr hpins)
    (anchors_mem_anchorSfxs38 hfit.1.2.1 hfit.1.2.2 hSpqr hpins)
    hb'

/-! ## 2. Real-Primitive Direct-ELF `ImplHalf` -/

/-- Direct-ELF real-primitive `ImplHalf` for `VerifyMacSkipCli` from three concrete CLI runs on
`elfRel` (zero `RealHooksAgreeOnInput` obligations). -/
theorem impl_half_real_of_three_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs vmsInp0 = some (vmsOut0 files0))
    (hRun1 : cliRunElf H addrs (vmsInp1 files0) = some (vmsOut1 files1))
    (hRun2 : cliRunElf H addrs vmsInp2 = some (vmsOut2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup)
      H cliEventsVMS :=
  ss_impl_half_real_of_three_calls_elf
    (w := Witnesses.VerifyMacSkipCli.setup)
    (by decide +kernel) realPubKeysMatchTable_hb rfl rfl rfl hbBundle_blob_eq
    (c2Msg := vmsC2Msg) (c2Out := ssC2Out) (ev2 := evRecvVMS)
    (by decide +kernel) (by decide +kernel) vms_pqFromHonest vms_ev2_eq cliEventsVMS_runs.symm
    H addrs files0 files1 files2 hValid0 hRun0 hRun1 hRun2

/-! ## 3. `AllSentNet` Pinning for `hNoAccept` -/

section SentNetPin

private theorem allSentNet_nil (P : DY.Bytes → Prop) :
    MacGuardGen.AllSentNet 0 P (Trace.nil : ExecTrace) :=
  length_nil_eq ▸ MacGuardGen.allSentNet_self P Trace.nil

private theorem preserves_genRand_allSentNet {P : DY.Bytes → Prop} (n : Nat) :
    CompTrace.Preserves (MacGuardGen.AllSentNet 0 P) (DY.Random.genRand n) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.genRand tr n).2.symm ▸
    MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _) h
      (MacGuardGen.xnoSent_append_other _ (RndE n) rfl)

private theorem preserves_sendMessage_allSentNet {P : DY.Bytes → Prop} (msg : DY.Bytes) :
    CompTrace.Preserves (MacGuardGen.AllSentNet 0 P) (DY.Network.sendMessage msg) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.sendMessage tr msg).2.symm ▸
    MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _) h
      (MacGuardGen.xnoSent_append_other _ (NetE msg) rfl)

private theorem preserves_logEvent_pq_allSentNet {P : DY.Bytes → Prop}
    (ev : DY.Libsignal.PQXDH.PQXDHEvent) :
    CompTrace.Preserves (MacGuardGen.AllSentNet 0 P) (DY.ProtocolEvent.logEvent ev) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.logEvent tr ev).2.symm ▸
    MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _) h
      (MacGuardGen.xnoSent_append_other _ (PQEvE ev) rfl)

private theorem preserves_storeLocalState_pq_allSentNet {P : DY.Bytes → Prop}
    (me : Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :
    CompTrace.Preserves (MacGuardGen.AllSentNet 0 P)
      (DY.PersistentLocalState.storeLocalState me st) :=
  fun tr h => (Symbolic.Swarm.CREF.TR.Runs.storeLocalState tr me st).2.symm ▸
    MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _) h
      (MacGuardGen.xnoSent_append_other _ (PQStE me st) rfl)

private theorem preserves_getKey_allSentNet {P : DY.Bytes → Prop}
    (p : Participant) (stateIdx : Nat) (kind : DY.Libsignal.PQXDH.KeyKind) :
    CompTrace.Preserves (MacGuardGen.AllSentNet 0 P) (DY.Libsignal.PQXDH.getKey p stateIdx kind) :=
  CompTrace.Preserves.bind (CompTrace.Preserves.getLocalState_pq p stateIdx) fun _ =>
    CompTrace.Preserves.bind (CompTrace.Preserves.guardP _) fun _ => CompTrace.Preserves.pure _

private theorem preserves_registerIdentity_allSentNet {P : DY.Bytes → Prop} (p : Participant) :
    CompTrace.Preserves (MacGuardGen.AllSentNet 0 P) (DY.Libsignal.PQXDH.registerIdentity p) := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  refine CompTrace.Preserves.bind (CompTrace.Preserves.requireTracePredicate _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genRand_allSentNet 32) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_logEvent_pq_allSentNet _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_sendMessage_allSentNet _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_sendMessage_allSentNet _) fun _ => ?_
  exact preserves_storeLocalState_pq_allSentNet p _

private theorem preserves_genSignedPrekey_allSentNet {P : DY.Bytes → Prop}
    (b : Participant) (idStateIdx : Nat) :
    CompTrace.Preserves (MacGuardGen.AllSentNet 0 P)
      (DY.Libsignal.PQXDH.genSignedPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  refine CompTrace.Preserves.bind (preserves_getKey_allSentNet b idStateIdx .identity) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genRand_allSentNet 32) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genRand_allSentNet 64) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_logEvent_pq_allSentNet _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_storeLocalState_pq_allSentNet b _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_sendMessage_allSentNet _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_sendMessage_allSentNet _) fun _ => ?_
  exact CompTrace.Preserves.pure _

private theorem preserves_genPQPrekey_allSentNet {P : DY.Bytes → Prop}
    (b : Participant) (idStateIdx : Nat) :
    CompTrace.Preserves (MacGuardGen.AllSentNet 0 P)
      (DY.Libsignal.PQXDH.genPQPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  refine CompTrace.Preserves.bind (preserves_getKey_allSentNet b idStateIdx .identity) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genRand_allSentNet 64) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_genRand_allSentNet 64) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_logEvent_pq_allSentNet _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_storeLocalState_pq_allSentNet b _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_sendMessage_allSentNet _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_sendMessage_allSentNet _) fun _ => ?_
  exact CompTrace.Preserves.pure _

private theorem preserves_genOneTimePrekey_allSentNet {P : DY.Bytes → Prop} (b : Participant) :
    CompTrace.Preserves (MacGuardGen.AllSentNet 0 P)
      (DY.Libsignal.PQXDH.genOneTimePrekey b) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  refine CompTrace.Preserves.bind (preserves_genRand_allSentNet 32) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_logEvent_pq_allSentNet _) fun _ => ?_
  refine CompTrace.Preserves.bind (preserves_storeLocalState_pq_allSentNet b _) fun _ => ?_
  exact CompTrace.Preserves.bind (preserves_sendMessage_allSentNet _) fun _ =>
    CompTrace.Preserves.pure _

private theorem allSentNet_setupTrace (P : DY.Bytes → Prop) (r : ProtocolSetup) :
    MacGuardGen.AllSentNet 0 P (setupTrace r) := by
  have hp : CompTrace.Preserves (MacGuardGen.AllSentNet 0 P)
      (setupAct r.alice r.bob r.withOpk) := by
    unfold setupAct
    refine CompTrace.Preserves.bind (preserves_registerIdentity_allSentNet r.alice) fun _ => ?_
    refine CompTrace.Preserves.bind (preserves_registerIdentity_allSentNet r.bob) fun hB => ?_
    refine CompTrace.Preserves.bind (preserves_genSignedPrekey_allSentNet r.bob hB) fun _ => ?_
    refine CompTrace.Preserves.bind (preserves_genPQPrekey_allSentNet r.bob hB) fun _ => ?_
    cases r.withOpk
    · exact CompTrace.Preserves.pure ()
    · simp only [↓reduceIte]
      exact CompTrace.Preserves.bind (preserves_genOneTimePrekey_allSentNet r.bob) fun _ =>
        CompTrace.Preserves.pure ()
  exact hp Trace.nil (allSentNet_nil P)

private theorem allSentNet_iniAliceStartTr {P : DY.Bytes → Prop} {tr : ExecTrace}
    {a b : Participant} {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    (htr : MacGuardGen.AllSentNet 0 P tr) :
    MacGuardGen.AllSentNet 0 P (CompPrefixInvAlice.iniAliceStartTr tr a b o) := by
  unfold CompPrefixInvAlice.iniAliceStartTr
  dsimp only
  exact MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
    (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
      (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
        (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
          (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
            (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
              (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
                (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _)
                  (MacGuardGen.allSentNet_of_xnoSent (Trace.append_le _ _) htr
                    (MacGuardGen.xnoSent_append_other _ (RndE 32) rfl))
                  (MacGuardGen.xnoSent_append_other _ (RndE 32) rfl))
                (MacGuardGen.xnoSent_append_other _ (RndE 32) rfl))
              (MacGuardGen.xnoSent_append_other _ (NetE _) rfl))
            (MacGuardGen.xnoSent_append_other _ (NetE _) rfl))
          (MacGuardGen.xnoSent_append_other _ (PQEvE _) rfl))
        (MacGuardGen.xnoSent_append_tr _ _ rfl))
      (MacGuardGen.xnoSent_append_other _ (CEvE _) rfl))
    (MacGuardGen.xnoSent_append_other _ (TRStE a _) rfl)

end SentNetPin

/-! ## 4. Generic `FaithfulInner` and `bobTerms` Helpers for `hNoBsc` -/

private theorem faithfulInner_xVmsMsg_generic {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr₂ : ExecTrace}
    {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq : Nat} {q₀ p : PreKeyFields}
    (hfi₀ : FaithfulInner interp S g (CompPrefixInvEnc.encOut tr₂ stA cl pq) q₀)
    (hinner : InnerFieldsEq p.inner q₀.inner)
    (hpm : p.message = q₀.message.take (q₀.message.length - 8) ++ ones8) :
    FaithfulInner interp S g (xVmsMsg tr₂ stA cl pq) p ∧
      p.message = gamma interp S g (xVmsMsg tr₂ stA cl pq) := by
  obtain ⟨hct_eq, hrk_eq, hcnt_eq, hver_eq, hpq_eq⟩ := hinner
  obtain ⟨m₀, hp₀, hwire₀, _, _, hct₀, hrk₀, hpq₀, hcnt₀, hver₀⟩ := hfi₀
  change DY.Libsignal.TripleRatchet.parseTrSignalMsg (Census443Defs.encOut tr₂ stA cl pq) =
    some m₀ at hp₀
  rw [CompRFaithfulInner.parseTrSignalMsg_encOut] at hp₀
  injection hp₀ with hm₀_eq; subst hm₀_eq
  have htake : p.message.take (p.message.length - 8) = q₀.message.take (q₀.message.length - 8) := by
    rw [hpm, take_sub_eight_append ones8_len]
  have hdrop : p.message.drop (p.message.length - 8) = ones8 := by
    rw [hpm, drop_sub_eight_append ones8_len]
  have hγmsg : p.message = gamma interp S g (xVmsMsg tr₂ stA cl pq) := by
    rw [xVmsMsg, gamma_concat, gamma_litOf_eq, hpm]
    have hw : (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).wire =
        CompPrefixInvEnc.encWire tr₂ stA cl pq := rfl
    rw [← hw, hwire₀]
  refine ⟨⟨msgVms tr₂ stA cl pq, parseTrSignalMsg_xVmsMsg tr₂ stA cl pq, ?_⟩, hγmsg⟩
  refine ⟨?_, ?_, spqrHeaded_litOf ones8, ?_, ?_, ?_, ?_, ?_⟩
  · change gamma interp S g (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).wire = _
    rw [htake]; exact hwire₀
  · change gamma interp S g (litOf ones8) = _
    rw [gamma_litOf_eq, hdrop]
  · change gamma interp S g (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).ciphertext = _
    rw [hct_eq]; exact hct₀
  · change gamma interp S g (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).ratchetKey = _
    rw [hrk_eq]; exact hrk₀
  · change gamma interp S g (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).pqRatchet = _
    rw [hpq_eq]; exact hpq₀
  · change (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).counter.toNat = _
    rw [hcnt_eq]; exact hcnt₀
  · change (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).version.toNat = _
    rw [hver_eq]; exact hver₀

private theorem bobTerms_xVms_eq (r : ProtocolSetup) (salts : List DY.Bytes) (p : PreKeyFields)
    (tr₁ tr₂ : ExecTrace) (cl : Nat) :
    let o := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none
    let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
    let pq := tr₂.length + 2
    let x₀ : PreKeyRep := ⟨o.ek, o.ct, CompPrefixInvEnc.encOut tr₂ stA cl pq⟩
    bobTerms r salts p (xVms r tr₁ tr₂ cl) = bobTerms r salts p x₀ := by
  intro o stA pq x₀
  have hbk : bobKeys r p (xVms r tr₁ tr₂ cl) = bobKeys r p x₀ := rfl
  have hm1 : (xVms r tr₁ tr₂ cl).msg = xVmsMsg tr₂ stA cl pq := rfl
  have hm2 : x₀.msg = Census443Defs.encOut tr₂ stA cl pq := rfl
  unfold bobTerms
  rw [hbk, hm1, hm2, parseTrSignalMsg_xVmsMsg, CompRFaithfulInner.parseTrSignalMsg_encOut]
  cases bobKeys r p x₀ with
  | none => rfl
  | some keys => rfl

/-! ## 5. Real-Primitive `SpecHalf` and Top-Level Security Refutation -/

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
/-- Real-primitive specification half for `cliEventsVMS` under `CliSetupMatchesRealPinned`. -/
theorem spec_half_real :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup)
      cliEventsVMS := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp msg38_vms_props.2.1
  obtain ⟨hver, hspkId, hkpkId, hik, hopk_p, hbk_p, hkc_p⟩ := msg38_vms_real_fields hp
  change cliCompShapeRealSpec.SpecHalf
    (CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup)
    (cliEventsGen msg38_vms acceptMsg40)
  refine spec_half_real3Call_of_gen Witnesses.VerifyMacSkipCli.setup msg38_vms acceptMsg40
    sameSetupAsHB_vms msg38_vms_props.1 hp ?_ ?_
  · intro iw r S g pre mid post hb shown cl e c' hfit hSpqr
      tr₁ o m₀ tr₂ ms hpre hmid hpost hm₀ hns hreach hnb hnoleak_ms hpins
      b' a' kh regA mh pqIdx spqrMsgIdx wb _ _ _ _ hpm
    have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
    have hB : r.bob = "bob" := hfit.2.2.2
    let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
    let m₁ := Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))
    have henc : m₁.next tr₂ = CompPrefixInvEnc.encNextTr tr₂ r.alice (tr₁.length + 8) stA cl
        (tr₂.length + 2) :=
      CompRVariantFree38.encrypt_next_split38_eq (some (e, c')) hm₀ hmid rfl
    have hsn1 := MacGuardGen.allSentNet_runMoves_of_movesFrom hpre
      (allSentNet_setupTrace (· = CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)) r)
    have hsn_m0 : MacGuardGen.AllSentNet 0
        (· = CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)) (m₀.next tr₁) :=
      hm₀ ▸ allSentNet_iniAliceStartTr hsn1
    have hsn2 := MacGuardGen.allSentNet_runMoves_of_movesFrom hmid hsn_m0
    have hsn_m1 : MacGuardGen.AllSentNet 0
        (· = CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)) (m₁.next tr₂) :=
      MacGuardGen.allSentNet_encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))
        tr₂ hsn2 fun raw hls => by
          change lastSent tr₂ (m₁.next tr₂) = some raw at hls
          rw [henc, CompPrefixInvEnc.lastSent_encNextTr] at hls
          exact (Option.some.inj hls).symm
    have htr_ms : runTraceMoves r ms = (runMoves post (m₁.next tr₂)).1 := by
      rw [Symbolic.Swarm.CREF.xpl_runTrace_eq]
      change (runMoves ((pre ++ m₀ :: mid) ++ m₁ :: post) (setupTrace r)).1 = _
      rw [CompPrefixInvStruct.runMoves_append_fst, CompPrefixInvStruct.runMoves_append_fst,
          runMoves, runMoves]
    have hsn_ms : MacGuardGen.AllSentNet 0
        (· = CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)) (runTraceMoves r ms) :=
      htr_ms.symm ▸ MacGuardGen.allSentNet_runMoves_of_movesFrom hpost hsn_m1
    obtain ⟨t, me, peer, dhs, ns, m_pt, _, hsent_ev, hnet_wb, _⟩ :=
      MacGuardGen.BobStartOk.sentMac_of_no_leak hNe hns hreach hnb hnoleak_ms wb
    have hget_ev : (runTraceMoves r ms).getEventAt DY.Libsignal.TripleRatchet.TREvent (t + 3) =
        some (.Sent me peer dhs ns m_pt) := by
      rw [getEventAt_eq_at? (E := DY.Libsignal.TripleRatchet.TREvent)]
      have hat := (eventLoggedAt_iff_at? DY.Libsignal.TripleRatchet.TREvent (runTraceMoves r ms)
        (.Sent me peer dhs ns m_pt) (t + 3)).mp hsent_ev
      rw [hat]
    obtain ⟨raw, _, hnet_raw, hraw_eq⟩ :=
      hsn_ms (t + 3) (.Sent me peer dhs ns m_pt) (Nat.zero_le _) hget_ev rfl
    have h6 : (t + 3) + 3 = t + 6 := by omega
    rw [h6] at hnet_raw
    have hwb_raw : wb.raw = CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2) := by
      have heq : some (CompInv.NetE wb.raw) = some (CompInv.NetE raw) :=
        hnet_wb.symm.trans hnet_raw
      injection heq with heq'
      injection heq' with heq''
      exact heq''.trans hraw_eq
    have hdEncOut : gamma iw.1 S g (CompPrefixInvEnc.encOut tr₂ (canonicalStA tr₁) cl
        (tr₂.length + 2)) = encOutFast :=
      (inDag_core38 (newPts := []) hfit.1.2.1 hfit.1.2.2 hSpqr hpins).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    have hγ_wb : gamma iw.1 S g wb.raw = encOutFast := by
      rw [hwb_raw]
      have hstA : stA = canonicalStA tr₁ := canonicalStA_eq_iniAliceStartState hNe hB tr₁
      rw [hstA]
      exact hdEncOut
    obtain ⟨p', hp', _, _, hmsg_eq, _⟩ := hpm
    rw [hp] at hp'; injection hp' with hp_eq; subst hp_eq
    have hdrop_p : p.message.drop (p.message.length - 8) = ones8 := by
      have hm := msg38_vms_props.2.2.1
      rw [hp, Option.map_some, Option.some.injEq] at hm
      exact hm
    rw [hmsg_eq, hγ_wb] at hdrop_p
    exact encOutFast_drop8_ne_ones8 hdrop_p
  · intro iw r S g blk₁ pre mid post hb shown cl e c' hfit hSpqr
      tr₁ o m₀ tr₂ stA ms₀ ms' hpre hmid hpost hm₀ _ _ hekK hctK hencK hsm hex_mv hpins
    have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
    have hB : r.bob = "bob" := hfit.2.2.2
    let pq := tr₂.length + 2
    have ho_canon : o = canonicalOut tr₁ := canonicalOut_eq_iniAliceOut hNe tr₁
    have hstA_canon : stA = canonicalStA tr₁ := canonicalStA_eq_iniAliceStartState hNe hB tr₁
    obtain ⟨hγ_ek_c, hγ_ct_c⟩ := gamma_o_ek_ct_real hfit.1.2.2 hpins
    have hγ_ek : gamma iw.1 S g o.ek = pkEkFast := by rw [ho_canon]; exact hγ_ek_c
    have hγ_ct : gamma iw.1 S g o.ct = compKyberCt0 := by rw [ho_canon]; exact hγ_ct_c
    have hout := preKeyOuterMatches_of_sameSetupAsHB sameSetupAsHB_vms hfit hp
      hver hspkId hkpkId hik hopk_p
    obtain ⟨q₀, hq₀, hcan₀⟩ := CompRPlantWire.sentWireBytes_innerWireCanonical.1
    obtain ⟨_, _, _, _, _, hmsg₀⟩ := CompRX0Mem.sendMatches_append_inv hsm
      CompRX0SS38.sentWireBytes_len hq₀
    have hfi₀ := CompRFaithfulInner.faithfulInner_of_gamma_encOut_generic iw.1 S g tr₂ stA cl pq q₀
      rfl rfl hmsg₀.symm hcan₀
    obtain ⟨_, _, hinner_p, hpm_p, _, hidx_p⟩ := wirePairVms_spec hq₀ hp
    obtain ⟨hfi, hγ_msg⟩ := faithfulInner_xVmsMsg_generic hfi₀ hinner_p hpm_p
    have hx_mem : xVms r tr₁ tr₂ cl ∈ preKeyRepresentations iw.1 r S g ms' msg38_vms :=
      swap_and_mem_real38 (x := xVms r tr₁ tr₂ cl) rfl hp hout
        hekK hctK (attackerKnows_xVmsMsg hencK)
        (hbk_p.trans (congrArg ecKey hγ_ek.symm))
        (hkc_p.trans (congrArg (fun b => some (kyberKey b)) hγ_ct.symm))
        hγ_msg hfi
    refine ⟨xVms r tr₁ tr₂ cl, hx_mem, ?_⟩
    have hnkm : ¬ KyberMismatchOn iw.1 r S g p (xVms r tr₁ tr₂ cl) :=
      not_kyberMismatchOn_o_ct_real sameSetupAsHB_vms hfit hpins rfl
    have hkeys : bobKeys r p (xVms r tr₁ tr₂ cl) = some o.keys :=
      CompRNoBSC.bobKeys_x0_eq_some hNe hopk_p (x25519Key_dhPk_eq _) rfl
    have hpost' : MovesFrom InvisibleNoEffect
        ((Move.encrypt r.alice (tr₁.length + 8) cl pq
          (some (tr₁.length + 3, tr₁.length + 4))).next tr₂) post :=
      CompC3RestFn38HB.encrypt_next_wrap_eq r.alice (tr₁.length + 8) cl pq
        (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4)) tr₂ ▸ hpost
    have henc_step : (Move.encrypt r.alice (tr₁.length + 8) cl pq
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂ =
        CompPrefixInvEnc.encNextTr tr₂ r.alice (tr₁.length + 8) stA cl pq :=
      CompRVariantFree38.encrypt_next_split38_eq _ hm₀ hmid rfl
    have hsalt_mem : DY.Spqr.spqrChainKey o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B
        (DY.Spqr.spqrIdx 1) ∈ honestSalts r ms' :=
      CompRNoBSC.spqrChainKey_mem_honestSalts_of_split rfl rfl hpre hmid hpost' henc_step
    have hnbomg := CompRNoBSC.not_bobOwnKeyMacGuess_x0 (i := iw.1) (S := S) (g := g)
      (known := fun u => u.AttackerKnows (runTraceMoves r ms'))
      hkeys (Or.inr hidx_p) hsalt_mem
    refine CompExcuse.not_bobStartCollision_of_parts hnkm ?_ hnbomg
    let x₀ : PreKeyRep := ⟨o.ek, o.ct, CompPrefixInvEnc.encOut tr₂ stA cl pq⟩
    rw [bobTerms_xVms_eq r (honestSalts r ms') p tr₁ tr₂ cl]
    refine not_memoCollisionOn_ms'_of_candHsBool (extraCs := extraCsVms)
      sameSetupAsHB_vms hfit hSpqr hex_mv.1.2.1.2.1 hex_mv.1.2.1.2.2.1.1
      hpre hmid hpost hm₀ hpins (fun u hu => ?_) noCandCollisionHs38_vms
    have hcore := inDag_core38 (newPts := []) hfit.1.2.1 hfit.1.2.2 hSpqr hpins
    have dPkEk := hcore.2.2.2.2.2.2.2.2.2.2.1
    have dKct := hcore.2.2.2.2.2.2.2.2.2.2.2.2.1
    have dEncWire := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsub : allDagCands38 ⊆ allDagCands38 ++ extraCsVms := List.subset_append_left _ _
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hu
    rcases hu with rfl | rfl | rfl | hu_bt
    · change ListCovers _ _ _ (gamma' iw.1 S g o.ek).memo
      rw [ho_canon]
      exact listCovers_mono hsub dPkEk.2
    · change ListCovers _ _ _ (gamma' iw.1 S g o.ct).memo
      rw [ho_canon]
      exact listCovers_mono hsub dKct.2
    · change ListCovers _ _ _ (gamma' iw.1 S g (xVmsMsg tr₂ stA cl pq)).memo
      unfold xVmsMsg
      rw [hstA_canon]
      have dOnes := inDag_litOf (interp := iw.1) (S := S) (g := g)
        (pts := [randTerm tr₂.length 32]) (shapeFn := shapeFn38 iw.1 S g tr₁ tr₂ cl)
        (cs := allDagCands38 ++ extraCsVms) (bs := ones8)
        (List.mem_append_right _ List.mem_cons_self)
      have dMsg := inDag_concat (inDag_mono hsub dEncWire) dOnes rfl
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
      exact dMsg.2
    · have hsalts := CompRNoBSC.honestSalts_split_eq rfl rfl hpre hmid hpost' henc_step
      rw [hsalts] at hu_bt
      have hmem14 :
          let seed := (DY.Libsignal.TripleRatchet.kdfCk stA.cks).2
          let akeys := CompRNoBSC.encMsgKeys tr₂ stA cl pq
          let zkeys := DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey seed
          u ∈ [ o.keys.rk, o.keys.ck, o.keys.pqr, stA.cks, (CompPrefixInvEnc.encSt tr₂ stA cl).cks,
                akeys.cipherKey, akeys.macKey, akeys.iv, CompPrefixInvEnc.encMac tr₂ stA cl pq,
                randTerm tr₂.length 32,
                zkeys.cipherKey, zkeys.macKey, zkeys.iv,
                DY.Libsignal.TripleRatchet.computeMac zkeys.macKey stA.myIk stA.peerIk
                  (CompPrefixInvEnc.encWire tr₂ stA cl pq) ] :=
        CompRNoBSC.mem_bobTerms_x0_iff (x₀ := x₀) hNe hopk_p
          (x25519Key_dhPk_eq _) rfl rfl u hu_bt
      rw [hstA_canon, ho_canon] at hmem14
      exact listCovers_mono hsub
        (listCovers_bobTerms14 (newPts := []) hfit.1.2.1 hfit.1.2.2 hSpqr hpins hmem14)

/-- Coin freshness for `cliEventsVMS` under `CliSetupMatchesRealPinned`. -/
theorem coinsFresh_verifyMacSkipCli_real :
    ∀ iw r, CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup iw r →
      CoinsFresh r cliEventsVMS :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1.1 (by decide +kernel)

/-- Satisfiability of `CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    Witnesses.VerifyMacSkipCli.setup (by decide +kernel)

/-- Refutes `SignalSessionSecureLegacy bytes` from a real-primitive direct-ELF `ImplHalf` for
`VerifyMacSkipCli`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned Witnesses.VerifyMacSkipCli.setup)
        elf cliEventsVMS) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness
    spec_half_real hi coinsFresh_verifyMacSkipCli_real

end Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof
