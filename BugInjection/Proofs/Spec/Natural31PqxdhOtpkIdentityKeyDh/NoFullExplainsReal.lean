/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Natural31PqxdhOtpkIdentityKeyDh.ImplTraceReal
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.PtDead
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CliCoinSplit
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import BugInjection.Proofs.Spec.Common443.CompMemoInjGt
import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
import BugInjection.Proofs.Spec.Common443.CompPrefixInvBundle
import BugInjection.Proofs.Spec.Common443.CompPrefixInvStruct
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.NaturalRealCommon.InitSend23209Real
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.UA.ClassicalBridge
import Symbolic.Proofs.Swarm.UA.Defs

/-!
# Real-Primitive Refutation of Full 2-Call `Explains` for `natural-31-pqxdh-otpk-identity-key-dh-cli`

Proves `not_explains_n31_real` under `CliSetupMatchesRealPinned n31Setup` and `RealSpqrMatch`,
reusing `NaturalRealCommon.InitSend23209Real`'s parameterized OPK-aware Call-1 inner-message
evaluator `candMatchesInnerMsgGen` and split-trace `gamma` extractor.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.NoFullExplainsReal

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent MachineEvent)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost MovesAnchored OpaqueSymbolSemantics PreKeyBundleLayoutMatches ProtocolSetup Step
   VisEntry ecKey gamma parsePreKeyWire received runMoves setupPublic setupTrace spqrKeyBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch RealSpqrMatch)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplit
  (explainsCli_init_send_decomp matchedPrefix_ini_send_struct_split)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose
  (cliCoins0 cliCoins0_length initiateDrawsOfCoins_cliCoins0_eq)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge
  (breakFree_cons_run not_readCollisionCliClassical_of_no_recv xlate_inv_with_noBrk)
open Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt (setupSecret_0 setupSecret_1)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
  (aliceStart_inv_of_isAliceDone getMessageSentAt_of_netMsgAt)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvBundle
  (ecKey_inj eventLoggedAt_of_movesFrom_invisibleNoEffect pqxdhStoredAt_of_movesFrom_invisible
   setupTrace_eventLoggedAt_identityRegistered setupTrace_pqxdhStoredAt_identity)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct
  (matchedPrefix6_prefix_reachable runMoves_append_fst)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (b0Bytes rsT rsT_kind rsT_len)
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy (setupTrace_eventLoggedAt_cases)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberPk compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast
   x25519DhBytesFast x25519PubBytesFast x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (spqrChainKeyFast)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.InitSend23209Real
  (candCipherKeyGen candIvGen candMatchesInnerMsgGen candPrefix4Gen candPrk0Gen candPrkMsgGen
   candSaltGen candSeedGen canonicalPrefix4 extract_init_send_gamma_of_split
   gamma_encOut_candMatchesGen localWhisperMessageKeysBytes ofByteArray_toUTF8_eq pqxdhLabelBytes
   rngDhsFast rngEkFast setup_secret_gamma spqrA2BBytes spqrIdx1Bytes whisperRatchetBytes)
open Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.ImplTraceReal
  (n31BundleFast n31C0CoinsFast n31C1CoinsFast n31C1Out n31C1PtFast n31Ev0 n31Ev1
   n31Setup n31Trace n31Trace_eq)
open Symbolic.Proofs.Swarm.UA.ClassicalBridge (breakFree_nil explainsClassical_of)
open Symbolic.Proofs.Swarm.UA.Defs (SchedFits callsOf flatEvents)

private theorem n31_aliceId_len : n31Setup.aliceId.length = 32 := by decide +kernel
private theorem n31_bobId_len : n31Setup.bobId.length = 32 := by decide +kernel
private theorem n31_spk_len : n31Setup.spk.length = 32 := by decide +kernel
private theorem n31_kyberPk_eq_compKyberPk : n31Setup.kyberPk = compKyberPk := by decide +kernel
private theorem n31C0CoinsFast_eq_cliCoins0 : n31C0CoinsFast = cliCoins0 := by decide +kernel

private theorem n31Bundle_hasOpkByte :
    DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte n31BundleFast = some 1#8 := by
  decide +kernel

private theorem n31Bundle_opkPub_eq :
    DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub n31BundleFast =
      ecKey (x25519PubBytesFast n31Setup.opk) := by
  decide +kernel

private theorem n31C1Out_head_ne : n31C1Out.head? ≠ some wireWhisperTag := by decide +kernel
private theorem n31C1Out_lt : n31C1Out.length < 2 ^ 63 := by decide +kernel
private theorem n31C1Out_parse_isSome : (parsePreKeyWire n31C1Out).isSome = true := by decide +kernel

private def pqxdhLabelLit : HwBytes :=
  [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x54#8, 0x65#8, 0x78#8, 0x74#8,
   0x5f#8, 0x58#8, 0x32#8, 0x35#8, 0x35#8, 0x31#8, 0x39#8, 0x5f#8, 0x53#8, 0x48#8, 0x41#8,
   0x2d#8, 0x32#8, 0x35#8, 0x36#8, 0x5f#8, 0x43#8, 0x52#8, 0x59#8, 0x53#8, 0x54#8, 0x41#8,
   0x4c#8, 0x53#8, 0x2d#8, 0x4b#8, 0x59#8, 0x42#8, 0x45#8, 0x52#8, 0x2d#8, 0x31#8, 0x30#8,
   0x32#8, 0x34#8]

private def whisperRatchetLit : HwBytes :=
  [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x52#8, 0x61#8, 0x74#8, 0x63#8,
   0x68#8, 0x65#8, 0x74#8]

private def localWhisperMessageKeysLit : HwBytes :=
  [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8,
   0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8]

private theorem pqxdhLabelBytes_eq_lit : pqxdhLabelBytes = pqxdhLabelLit := by
  unfold pqxdhLabelBytes; rw [← ofByteArray_toUTF8_eq]; decide +kernel

private theorem whisperRatchetBytes_eq_lit : whisperRatchetBytes = whisperRatchetLit := by
  unfold whisperRatchetBytes; rw [← ofByteArray_toUTF8_eq]; decide +kernel

private theorem localWhisperMessageKeysBytes_eq_lit :
    localWhisperMessageKeysBytes = localWhisperMessageKeysLit := by
  unfold localWhisperMessageKeysBytes; rw [← ofByteArray_toUTF8_eq]; decide +kernel

private def lit_ikBPub : HwBytes :=
  [0xf7#8, 0x6d#8, 0x50#8, 0xf3#8, 0x76#8, 0x88#8, 0x2c#8, 0x6f#8,
   0xfb#8, 0xad#8, 0xce#8, 0x58#8, 0x4c#8, 0x24#8, 0x28#8, 0xaa#8,
   0x82#8, 0xe8#8, 0x85#8, 0xe5#8, 0x15#8, 0xb5#8, 0x32#8, 0xc0#8,
   0xb0#8, 0x48#8, 0x03#8, 0xff#8, 0x8b#8, 0xac#8, 0x7f#8, 0x62#8]

private def lit_spkBPub : HwBytes :=
  [0xb6#8, 0xb8#8, 0x88#8, 0x96#8, 0xbc#8, 0xe6#8, 0xc2#8, 0x72#8,
   0x05#8, 0x3a#8, 0xbf#8, 0x1c#8, 0x77#8, 0x17#8, 0xac#8, 0xa1#8,
   0x51#8, 0xd4#8, 0x72#8, 0x72#8, 0x83#8, 0x03#8, 0xff#8, 0x4c#8,
   0xea#8, 0x12#8, 0x49#8, 0x6c#8, 0x9f#8, 0xe3#8, 0x14#8, 0x18#8]

private def lit_opkPub : HwBytes :=
  [0x1a#8, 0x73#8, 0xa1#8, 0x74#8, 0x2d#8, 0xb3#8, 0xf4#8, 0x7d#8,
   0x84#8, 0xc5#8, 0x26#8, 0x1d#8, 0x85#8, 0x3b#8, 0xb7#8, 0xac#8,
   0x5a#8, 0x87#8, 0x60#8, 0xda#8, 0x90#8, 0x63#8, 0xc0#8, 0xeb#8,
   0x5b#8, 0xe0#8, 0xb2#8, 0x3e#8, 0x46#8, 0x89#8, 0xba#8, 0x6c#8]

private def lit_dhsAPub : HwBytes :=
  [0x5b#8, 0xfc#8, 0x85#8, 0xa3#8, 0xb0#8, 0x8f#8, 0x59#8, 0x13#8,
   0x72#8, 0x40#8, 0xd4#8, 0x2f#8, 0xa1#8, 0x30#8, 0x80#8, 0x96#8,
   0xa3#8, 0x73#8, 0x10#8, 0xc8#8, 0x6b#8, 0x3a#8, 0xe2#8, 0xbc#8,
   0x82#8, 0x0d#8, 0x6f#8, 0x0a#8, 0x37#8, 0xbf#8, 0xd3#8, 0x3f#8]

private def lit_dh1Alice : HwBytes :=
  [0x3b#8, 0x37#8, 0x3e#8, 0x68#8, 0x1e#8, 0xd0#8, 0xdf#8, 0x41#8,
   0x0c#8, 0x7e#8, 0xb2#8, 0x6a#8, 0x60#8, 0xb0#8, 0xe5#8, 0x7e#8,
   0xea#8, 0x67#8, 0x1b#8, 0x57#8, 0xd3#8, 0xa9#8, 0x3d#8, 0x8a#8,
   0xf3#8, 0xd4#8, 0xe8#8, 0xf1#8, 0xed#8, 0x07#8, 0x15#8, 0x2b#8]

private def lit_dh1Bob : HwBytes :=
  [0x40#8, 0xef#8, 0x8f#8, 0x36#8, 0xa9#8, 0x1a#8, 0x7a#8, 0x9e#8,
   0x99#8, 0x73#8, 0x4c#8, 0x82#8, 0xb0#8, 0x30#8, 0xea#8, 0xb8#8,
   0xee#8, 0xa3#8, 0x73#8, 0x4c#8, 0x33#8, 0xf8#8, 0x66#8, 0x5f#8,
   0x19#8, 0x9e#8, 0x2f#8, 0x6f#8, 0x52#8, 0xa6#8, 0x2b#8, 0x34#8]

private def lit_dh2 : HwBytes :=
  [0xf3#8, 0xcd#8, 0x36#8, 0x04#8, 0xff#8, 0x7c#8, 0x36#8, 0x10#8,
   0x6f#8, 0xb2#8, 0x67#8, 0x69#8, 0xfc#8, 0x64#8, 0x7e#8, 0xd1#8,
   0xba#8, 0x06#8, 0x6c#8, 0x9b#8, 0x25#8, 0x4f#8, 0x35#8, 0x8b#8,
   0xf7#8, 0xd6#8, 0x3d#8, 0xfa#8, 0x71#8, 0x12#8, 0x15#8, 0x54#8]

private def lit_dh3 : HwBytes :=
  [0xe3#8, 0x90#8, 0xf3#8, 0xf2#8, 0xa4#8, 0xef#8, 0x5b#8, 0x65#8,
   0xaf#8, 0x37#8, 0x8d#8, 0x08#8, 0x67#8, 0xe1#8, 0x7c#8, 0x01#8,
   0x9f#8, 0x5f#8, 0x13#8, 0xd8#8, 0x89#8, 0x37#8, 0xce#8, 0xb9#8,
   0x03#8, 0x66#8, 0x55#8, 0xb6#8, 0x65#8, 0xc7#8, 0x77#8, 0x6b#8]

private def lit_dh4Opk : HwBytes :=
  [0xc3#8, 0xf9#8, 0x94#8, 0x7a#8, 0x53#8, 0xcb#8, 0x2b#8, 0x3e#8,
   0xbc#8, 0xd0#8, 0x2c#8, 0x00#8, 0x00#8, 0xe7#8, 0x42#8, 0x8e#8,
   0x27#8, 0x14#8, 0xfe#8, 0xf4#8, 0x90#8, 0x7c#8, 0x81#8, 0xb7#8,
   0x2c#8, 0x90#8, 0x23#8, 0xe6#8, 0x62#8, 0x14#8, 0x95#8, 0x2c#8]

private def lit_dhRatchet : HwBytes :=
  [0xbf#8, 0x24#8, 0xd4#8, 0x24#8, 0x5a#8, 0x79#8, 0xb5#8, 0xb3#8,
   0xed#8, 0xee#8, 0x5a#8, 0x05#8, 0xc0#8, 0xdb#8, 0x9d#8, 0xd2#8,
   0xbc#8, 0xc0#8, 0x3b#8, 0xef#8, 0x77#8, 0xd4#8, 0x07#8, 0xa7#8,
   0xca#8, 0x38#8, 0xa5#8, 0x59#8, 0x7d#8, 0x17#8, 0x63#8, 0x08#8]

private def lit_prk0Alice : HwBytes :=
  [0x64#8, 0x92#8, 0xb6#8, 0xc0#8, 0x64#8, 0x8b#8, 0xa1#8, 0x14#8,
   0x75#8, 0xba#8, 0x3a#8, 0x57#8, 0xd6#8, 0x30#8, 0x1e#8, 0x97#8,
   0xd4#8, 0xfd#8, 0xcc#8, 0x5b#8, 0xff#8, 0xb1#8, 0xeb#8, 0x77#8,
   0x8c#8, 0xd8#8, 0x16#8, 0x8f#8, 0x6d#8, 0x22#8, 0x8c#8, 0x22#8]

private def lit_rk0Alice : HwBytes :=
  [0xa2#8, 0x73#8, 0x9a#8, 0x79#8, 0x6b#8, 0xc3#8, 0xe9#8, 0xc9#8,
   0x0f#8, 0x28#8, 0xce#8, 0x65#8, 0x84#8, 0x09#8, 0x3e#8, 0xde#8,
   0xec#8, 0xa6#8, 0x5d#8, 0x34#8, 0xdb#8, 0xa4#8, 0xd5#8, 0xc6#8,
   0xfc#8, 0xfe#8, 0xb3#8, 0xeb#8, 0x7f#8, 0x08#8, 0x81#8, 0x55#8]

private def lit_pqrAlice : HwBytes :=
  [0xef#8, 0x57#8, 0x66#8, 0x17#8, 0x36#8, 0x4a#8, 0x6d#8, 0xb4#8,
   0xc2#8, 0xa9#8, 0xc1#8, 0xbc#8, 0x10#8, 0x1a#8, 0xaf#8, 0x29#8,
   0x4e#8, 0xdc#8, 0xfe#8, 0xa9#8, 0x4a#8, 0x8d#8, 0xc0#8, 0x91#8,
   0xd8#8, 0xcb#8, 0x6a#8, 0xf2#8, 0x68#8, 0x24#8, 0xc8#8, 0x2c#8]

private def lit_cksAlice : HwBytes :=
  [0xc6#8, 0x74#8, 0xe1#8, 0x68#8, 0xc2#8, 0xae#8, 0x18#8, 0x0a#8,
   0x24#8, 0xd4#8, 0xeb#8, 0xf5#8, 0xf2#8, 0x51#8, 0x29#8, 0x1d#8,
   0xc9#8, 0x5d#8, 0x50#8, 0x52#8, 0x83#8, 0xf9#8, 0x7c#8, 0x5e#8,
   0x83#8, 0xe9#8, 0x9e#8, 0xc0#8, 0x8d#8, 0x92#8, 0xa4#8, 0x59#8]

private def lit_seedAlice : HwBytes :=
  [0x91#8, 0x3f#8, 0x0b#8, 0xcb#8, 0xa3#8, 0x14#8, 0xba#8, 0xbf#8,
   0x79#8, 0x28#8, 0x45#8, 0x1d#8, 0x4e#8, 0x4a#8, 0xee#8, 0xec#8,
   0xbb#8, 0x79#8, 0x3f#8, 0xfc#8, 0x23#8, 0x20#8, 0x9e#8, 0x15#8,
   0x29#8, 0xad#8, 0x0d#8, 0x83#8, 0x1c#8, 0x4a#8, 0x36#8, 0x82#8]

private def lit_prk0Bob : HwBytes :=
  [0xec#8, 0x95#8, 0xb0#8, 0xa7#8, 0x85#8, 0xdf#8, 0xf4#8, 0xdf#8,
   0x51#8, 0xb2#8, 0xf2#8, 0xa0#8, 0x5a#8, 0xb9#8, 0xc2#8, 0xab#8,
   0x3b#8, 0xad#8, 0xd2#8, 0x09#8, 0x22#8, 0x24#8, 0x9f#8, 0xab#8,
   0xfa#8, 0x29#8, 0x47#8, 0x68#8, 0x78#8, 0xe7#8, 0x0e#8, 0xd1#8]

private def lit_rk0Bob : HwBytes :=
  [0xdc#8, 0x85#8, 0x26#8, 0x4d#8, 0xdf#8, 0x6d#8, 0xb4#8, 0x2f#8,
   0xff#8, 0x1f#8, 0xc6#8, 0x31#8, 0x96#8, 0x29#8, 0x82#8, 0x71#8,
   0x65#8, 0x6c#8, 0xa2#8, 0xa4#8, 0x01#8, 0xa5#8, 0x06#8, 0x5e#8,
   0xbf#8, 0x32#8, 0x0d#8, 0xfc#8, 0xfe#8, 0xc0#8, 0xf6#8, 0x26#8]

private def lit_pqrBob : HwBytes :=
  [0x24#8, 0xe2#8, 0x72#8, 0x95#8, 0x2e#8, 0xa9#8, 0xd8#8, 0x75#8,
   0x2b#8, 0x82#8, 0x6c#8, 0x2e#8, 0xc2#8, 0x73#8, 0xd1#8, 0x76#8,
   0xe4#8, 0xb3#8, 0x14#8, 0xfd#8, 0x21#8, 0x4c#8, 0xf1#8, 0xfe#8,
   0x76#8, 0xfe#8, 0x3e#8, 0x0c#8, 0xdf#8, 0x08#8, 0x65#8, 0x91#8]

private def lit_cksBob : HwBytes :=
  [0x4c#8, 0xd3#8, 0xf1#8, 0x92#8, 0xc5#8, 0xaa#8, 0x5c#8, 0x0f#8,
   0xfe#8, 0x44#8, 0xe1#8, 0xea#8, 0xc9#8, 0x31#8, 0x45#8, 0x96#8,
   0x38#8, 0xfb#8, 0x0f#8, 0x65#8, 0x4d#8, 0xa6#8, 0x0b#8, 0x6f#8,
   0x9a#8, 0x53#8, 0x07#8, 0x0a#8, 0x67#8, 0x23#8, 0x29#8, 0x75#8]

private def lit_seedBob : HwBytes :=
  [0xab#8, 0x2f#8, 0x65#8, 0x05#8, 0xf8#8, 0xb3#8, 0x64#8, 0xd9#8,
   0x73#8, 0xc0#8, 0xb1#8, 0x2d#8, 0x44#8, 0x9a#8, 0x66#8, 0x80#8,
   0x7a#8, 0x79#8, 0x71#8, 0x9f#8, 0xd8#8, 0x9b#8, 0x99#8, 0x26#8,
   0xcb#8, 0x76#8, 0xbc#8, 0x68#8, 0xb1#8, 0x0b#8, 0x15#8, 0x70#8]

private theorem ikBPub_eq_lit : x25519PubBytesFast n31Setup.bobId = lit_ikBPub := by rfl_kernel
private theorem spkBPub_eq_lit : x25519PubBytesFast n31Setup.spk = lit_spkBPub := by rfl_kernel
private theorem opkPub_eq_lit : x25519PubBytesFast n31Setup.opk = lit_opkPub := by rfl_kernel
private theorem dhsAPub_eq_lit : x25519PubBytesFast rngDhsFast = lit_dhsAPub := by rfl_kernel
private theorem dh1Alice_eq_lit : x25519DhBytesFast n31Setup.aliceId lit_spkBPub = lit_dh1Alice := by
  rfl_kernel
private theorem dh1Bob_eq_lit : x25519DhBytesFast n31Setup.bobId lit_spkBPub = lit_dh1Bob := by
  rfl_kernel
private theorem dh2_eq_lit : x25519DhBytesFast rngEkFast lit_ikBPub = lit_dh2 := by rfl_kernel
private theorem dh3_eq_lit : x25519DhBytesFast rngEkFast lit_spkBPub = lit_dh3 := by rfl_kernel
private theorem dh4Opk_eq_lit : x25519DhBytesFast rngEkFast lit_opkPub = lit_dh4Opk := by rfl_kernel
private theorem dhRatchet_eq_lit : x25519DhBytesFast rngDhsFast lit_spkBPub = lit_dhRatchet := by
  rfl_kernel

private theorem prk0Alice_eq_lit :
    candPrk0Gen n31Setup.bobId n31Setup.spk (some lit_opkPub) n31Setup.aliceId = lit_prk0Alice := by
  unfold candPrk0Gen; dsimp only
  rw [ikBPub_eq_lit, spkBPub_eq_lit, dh1Alice_eq_lit, dh2_eq_lit, dh3_eq_lit, dh4Opk_eq_lit]
  rfl_kernel

private theorem rk0Alice_eq_lit :
    hkdfBlock1Fast lit_prk0Alice pqxdhLabelLit = lit_rk0Alice := by rfl_kernel

private theorem pqrAlice_eq_lit :
    hkdfBlock3Fast lit_prk0Alice pqxdhLabelLit = lit_pqrAlice := by rfl_kernel

private theorem cksAlice_eq_lit :
    hkdfBlock2Fast (hmacSha256Fast lit_rk0Alice lit_dhRatchet) whisperRatchetLit = lit_cksAlice := by
  rfl_kernel

private theorem seedAlice_eq_lit :
    candSeedGen n31Setup.bobId n31Setup.spk (some lit_opkPub) n31Setup.aliceId = lit_seedAlice := by
  unfold candSeedGen; dsimp only
  rw [spkBPub_eq_lit, prk0Alice_eq_lit, pqxdhLabelBytes_eq_lit, rk0Alice_eq_lit,
      dhRatchet_eq_lit, whisperRatchetBytes_eq_lit, cksAlice_eq_lit]; rfl_kernel

private theorem prk0Bob_eq_lit :
    candPrk0Gen n31Setup.bobId n31Setup.spk (some lit_opkPub) n31Setup.bobId = lit_prk0Bob := by
  unfold candPrk0Gen; dsimp only
  rw [ikBPub_eq_lit, spkBPub_eq_lit, dh1Bob_eq_lit, dh2_eq_lit, dh3_eq_lit, dh4Opk_eq_lit]
  rfl_kernel

private theorem rk0Bob_eq_lit :
    hkdfBlock1Fast lit_prk0Bob pqxdhLabelLit = lit_rk0Bob := by rfl_kernel

private theorem pqrBob_eq_lit :
    hkdfBlock3Fast lit_prk0Bob pqxdhLabelLit = lit_pqrBob := by rfl_kernel

private theorem cksBob_eq_lit :
    hkdfBlock2Fast (hmacSha256Fast lit_rk0Bob lit_dhRatchet) whisperRatchetLit = lit_cksBob := by
  rfl_kernel

private theorem seedBob_eq_lit :
    candSeedGen n31Setup.bobId n31Setup.spk (some lit_opkPub) n31Setup.bobId = lit_seedBob := by
  unfold candSeedGen; dsimp only
  rw [spkBPub_eq_lit, prk0Bob_eq_lit, pqxdhLabelBytes_eq_lit, rk0Bob_eq_lit,
      dhRatchet_eq_lit, whisperRatchetBytes_eq_lit, cksBob_eq_lit]; rfl_kernel

private theorem candMatches_n31_alice_false :
    candMatchesInnerMsgGen n31Setup.bobId n31Setup.spk n31C1PtFast
      (some (x25519PubBytesFast n31Setup.opk)) n31Setup.aliceId
      (((parsePreKeyWire n31C1Out).map (·.message)).getD []) = false := by
  rw [opkPub_eq_lit]
  unfold candMatchesInnerMsgGen
  rw [Bool.and_eq_false_iff]
  left
  have h :
      (forceListBV8 (((parsePreKeyWire n31C1Out).map (·.message)).getD []) fun innerMsg =>
        forceListBV8 (spqrKeyBytes (spqrChainKeyFast lit_pqrAlice spqrA2BBytes spqrIdx1Bytes)) fun salt =>
        forceListBV8 (hmacSha256Fast salt lit_seedAlice) fun prkMsg =>
        forceListBV8 (hkdfBlock1Fast prkMsg localWhisperMessageKeysLit) fun ck =>
        forceListBV8 (hkdfBlock3Fast prkMsg localWhisperMessageKeysLit) fun iv =>
        forceListBV8 (aesCbcEncryptFast ck iv n31C1PtFast) fun ct =>
        forceListBV8 (canonicalPrefix4 lit_dhsAPub ct) fun pfx =>
        innerMsg.take pfx.length == pfx) = false := by
    rfl_kernel
  simp only [forceListBV8_eq] at h
  unfold candPrefix4Gen candCipherKeyGen candIvGen candPrkMsgGen candSaltGen
  dsimp only
  rw [dhsAPub_eq_lit, prk0Alice_eq_lit, pqxdhLabelBytes_eq_lit, pqrAlice_eq_lit, seedAlice_eq_lit,
      localWhisperMessageKeysBytes_eq_lit]
  exact h

private theorem candMatches_n31_bob_false :
    candMatchesInnerMsgGen n31Setup.bobId n31Setup.spk n31C1PtFast
      (some (x25519PubBytesFast n31Setup.opk)) n31Setup.bobId
      (((parsePreKeyWire n31C1Out).map (·.message)).getD []) = false := by
  rw [opkPub_eq_lit]
  unfold candMatchesInnerMsgGen
  rw [Bool.and_eq_false_iff]
  left
  have h :
      (forceListBV8 (((parsePreKeyWire n31C1Out).map (·.message)).getD []) fun innerMsg =>
        forceListBV8 (spqrKeyBytes (spqrChainKeyFast lit_pqrBob spqrA2BBytes spqrIdx1Bytes)) fun salt =>
        forceListBV8 (hmacSha256Fast salt lit_seedBob) fun prkMsg =>
        forceListBV8 (hkdfBlock1Fast prkMsg localWhisperMessageKeysLit) fun ck =>
        forceListBV8 (hkdfBlock3Fast prkMsg localWhisperMessageKeysLit) fun iv =>
        forceListBV8 (aesCbcEncryptFast ck iv n31C1PtFast) fun ct =>
        forceListBV8 (canonicalPrefix4 lit_dhsAPub ct) fun pfx =>
        innerMsg.take pfx.length == pfx) = false := by
    rfl_kernel
  simp only [forceListBV8_eq] at h
  unfold candPrefix4Gen candCipherKeyGen candIvGen candPrkMsgGen candSaltGen
  dsimp only
  rw [dhsAPub_eq_lit, prk0Bob_eq_lit, pqxdhLabelBytes_eq_lit, pqrBob_eq_lit, seedBob_eq_lit,
      localWhisperMessageKeysBytes_eq_lit]
  exact h

private theorem movesAnchored_append_left :
    ∀ (ms₁ ms₂ : List DY.Libsignal.Composed.Refinement.Move) (tr : ExecTrace),
      MovesAnchored (ms₁ ++ ms₂) tr → MovesAnchored ms₁ tr
  | [], _, _, _ => trivial
  | m :: ms₁, ms₂, tr, ⟨hm, hrest⟩ => ⟨hm, movesAnchored_append_left ms₁ ms₂ (m.next tr) hrest⟩

/-- Refutes `Explains` on `n31Trace` under `CliSetupMatchesRealPinned n31Setup` and `RealSpqrMatch`. -/
theorem not_explains_n31_real
    {interp : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned n31Setup (interp, W) r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains interp r S g ss vis n31Trace) :
    False := by
  rw [n31Trace_eq] at hex
  have hc : ExternContractsHoldCli interp := hfit.1.2.1
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  obtain ⟨hwf, _hopk, _hregA, _hregB, _hspkId, _hkpkId,
    hsec0_eq, hsec1_eq, hsec2_eq, _hspkSig, hkyberPk_eq, _hkyberPkSig, _hkyberSec, _⟩ := hfit.1.1
  have hgs := hex.1
  obtain ⟨hγ0, hγ5, hγ10⟩ := setup_secret_gamma hwf hgs
  rw [hsec0_eq] at hγ0; rw [hsec1_eq] at hγ5; rw [hsec2_eq] at hγ10
  have hpqpk : gamma interp S g (setupPublic r 6) = compKyberPk :=
    (hgs.2.1 (setupPublic r 6) (by simp [ProtocolSetup.pqpkPubTerm])).trans
      (hkyberPk_eq.trans n31_kyberPk_eq_compKyberPk)
  have hbf := breakFree_cons_run n31Ev0 (breakFree_cons_run n31Ev1 breakFree_nil)
  have hex_cl := explainsClassical_of hex hbf
  have hnrc := not_readCollisionCliClassical_of_no_recv
    (interp := interp) (r := r) (S := S) (g := g) (ss := ss)
    (evs := [.run n31Ev0, .run n31Ev1]) (by
      intro ev' out' hev' ⟨p', hcmd'⟩ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev'
      rcases hev' with h1 | h2
      · injection h1 with h1'; subst h1'; cases hcmd'
      · injection h2 with h2'; subst h2'; cases hcmd')
  have hcalls : callsOf [.run n31Ev0, .run n31Ev1] = [("alice", true), ("alice", true)] := rfl
  have hsched : SchedFits (callsOf [.run n31Ev0, .run n31Ev1]) ["alice", "alice"] (fun _ => true) := by
    rw [hcalls]; refine ⟨by decide, fun k p b hget => ?_⟩
    rcases k with _ | _ | k <;> simp at hget <;> obtain ⟨rfl, rfl⟩ := hget <;> rfl
  have hflat : flatEvents [.run n31Ev0, .run n31Ev1] =
      [MachineEvent.recv n31BundleFast, MachineEvent.rng cliCoins0,
       MachineEvent.pt n31C1PtFast, MachineEvent.rng n31C1CoinsFast, MachineEvent.send n31C1Out] := by
    simp only [flatEvents, List.flatMap_cons, List.flatMap_nil]
    unfold Symbolic.Proofs.Swarm.UA.Defs.flatEvent Symbolic.Proofs.Swarm.UA.Defs.failedSend
      Symbolic.Proofs.Swarm.UA.Defs.runOk Symbolic.Proofs.Swarm.UA.Defs.flatEntry
      Symbolic.Proofs.Swarm.UA.Defs.flatExit n31Ev0 n31Ev1
    simp only [n31C0CoinsFast_eq_cliCoins0]; rfl
  obtain ⟨τ, ms, hex_cli, _, hnb, _, _, _, _⟩ := xlate_inv_with_noBrk hwf hsched hex_cl hnrc
  rw [hflat] at hex_cli
  obtain ⟨blk₂, hτ, hcs₂, hex_moves⟩ :=
    explainsCli_init_send_decomp (rfl : (fun _ : Nat => true) 0 = true) cliCoins0_length hex_cli
  rw [initiateDrawsOfCoins_cliCoins0_eq] at hτ
  have hmp' : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms
      ((.recv n31BundleFast :: .rng b0Bytes :: rsT) ++ blk₂) :=
    hτ ▸ Symbolic.Swarm.CREF.MatchedPrefix.of_composed hex_moves.1
  have hrs_len : (MachineEvent.rng b0Bytes :: rsT).length = 34 := by simp [rsT_len]
  obtain ⟨pre, a, b, idS, regB, hb, shown, mid, me, sIdx, cl, pq, wr, post,
    hms, hpre, hmid, hpost, _hshown, hdone, hls, hvis₀, hvis₁⟩ :=
    matchedPrefix_ini_send_struct_split hcs₂ hmp' hrs_len rsT_kind n31C1Out_head_ne
  rcases wr with ⟨e, c'⟩
  have hms_split : ms = pre ++ (.aliceStart a b idS regB hb shown :: mid ++
      .encrypt me sIdx cl pq (some (e, c')) :: post) := by simp [hms, List.append_assoc]
  have hreach₁ : (runMoves pre (setupTrace r)).1.Reachable DY.Libsignal.Composed.reachability := by
    rw [← Symbolic.Swarm.CREF.xpl_runTrace_eq]
    exact matchedPrefix6_prefix_reachable hmp' pre _ hms_split
  have hnb_pre : Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy.NoBrk r pre :=
    Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy.noBrk_of_le
      (by rw [hms_split, Symbolic.Swarm.CREF.xpl_runTrace_eq (ms := pre ++ _),
            runMoves_append_fst (ms₁ := pre), ← Symbolic.Swarm.CREF.xpl_runTrace_eq]
          exact Symbolic.Swarm.CREF.runMoves_le _ _) hnb
  have hs_pre : ∀ m ∈ pre, m.isSetup = false :=
    fun m hm => hmp'.2.1.2.1 m (by rw [hms_split]; exact List.mem_append_left _ hm)
  have ha_pre : MovesAnchored pre (setupTrace r) := by
    have ha_all := hmp'.2.1.2.2.1.2.1; rw [hms_split] at ha_all
    exact movesAnchored_append_left pre _ (setupTrace r) ha_all
  obtain ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqpkSig, opk, honest,
    hstA, hregB, hspk, hspkSig, hpq, hpqSig, hv1, hv2, hopk_cases, _, _, hnext_m₀⟩ :=
    aliceStart_inv_of_isAliceDone hdone
  have hinv_spqr := Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hreach₁
  have hpin : regB = 6 ∧ b = r.bob ∧ ikB = setupPublic r 2 ∧ vkB = setupPublic r 3 ∧
      honest = true ∧ spk = setupPublic r 4 ∧ pqpk = setupPublic r 6 := by
    rcases Symbolic.Swarm.COMPOSED.CompInv.bundleOK_of_verify hinv_spqr hregB
        hspkSig.attackerKnows hpqSig.attackerKnows hv1 hv2 (Nat.le_refl _) with
      ⟨_, _, _, _, _, ⟨_, _, _, _, hspk_ev⟩, rfl, ⟨_, _, _, _, hpq_ev⟩, rfl⟩ | ⟨j, hj, _⟩ | ⟨j, hj, _⟩
    · rcases setupTrace_eventLoggedAt_cases hwf.1 ((eventLoggedAt_of_movesFrom_invisibleNoEffect hpre).mp hspk_ev) with
        ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩ | ⟨_, hev⟩ | ⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩
      injection hev with hb_eq hspk_eq; subst hb_eq
      rcases setupTrace_eventLoggedAt_cases hwf.1 ((eventLoggedAt_of_movesFrom_invisibleNoEffect hpre).mp hpq_ev) with
        ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩ | ⟨_, hev2⟩ | ⟨_, _, ⟨⟩⟩
      injection hev2 with _ hpq_eq
      rcases setupTrace_eventLoggedAt_identityRegistered hwf.1 ((eventLoggedAt_of_movesFrom_invisibleNoEffect hpre).mp hregB) with
        ⟨_, hb_eq, _, _, _⟩ | ⟨rfl, _, hikB_eq, hvkB_eq, hhon_eq⟩
      · exact absurd hb_eq.symm hwf.1
      · exact ⟨rfl, rfl, hikB_eq, hvkB_eq, hhon_eq, hspk_eq, hpq_eq⟩
    · rcases setupTrace_eventLoggedAt_cases hwf.1 ((eventLoggedAt_of_movesFrom_invisibleNoEffect hpre).mp hj) with
        ⟨_, hev⟩ | ⟨_, hev⟩ | ⟨_, hev⟩ | ⟨_, hev⟩ | ⟨_, _, hev⟩ <;> cases hev
    · exact absurd ⟨j, by simpa only [Symbolic.Swarm.CREF.xpl_runTrace_eq] using hj⟩ hnb_pre.1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hpin
  have hdisj := setupTrace_pqxdhStoredAt_identity hwf.1
    ((pqxdhStoredAt_of_movesFrom_invisible hs_pre ha_pre hpre).mp hstA)
  let tr₁ := (runMoves pre (setupTrace r)).1
  have hbh_rec : received tr₁ ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList) =
      [setupPublic r 4, spkSig, setupPublic r 6, pqpkSig] ++ opk.toList := by
    have hs1 : tr₁.getMessageSentAt hb.spk = some (setupPublic r 4) := getMessageSentAt_of_netMsgAt hspk
    have hs2 : tr₁.getMessageSentAt hb.spkSig = some spkSig := getMessageSentAt_of_netMsgAt hspkSig
    have hs3 : tr₁.getMessageSentAt hb.pqpk = some (setupPublic r 6) := getMessageSentAt_of_netMsgAt hpq
    have hs4 : tr₁.getMessageSentAt hb.pqpkSig = some pqpkSig := getMessageSentAt_of_netMsgAt hpqSig
    rcases hopk_cases with ⟨hb_none, ho_none⟩ | ⟨idx, o_opk, hb_some, ho_some, ho_net⟩
    · subst ho_none; simp [received, hb_none, hs1, hs2, hs3, hs4]
    · subst ho_some
      have hs5 : tr₁.getMessageSentAt idx = some o_opk := getMessageSentAt_of_netMsgAt ho_net
      simp [received, hb_some, hs1, hs2, hs3, hs4, hs5]
  have ⟨u, hopk_some, hu_γ⟩ : ∃ u : DY.Bytes,
      opk = some u ∧ gamma interp S g u = x25519PubBytesFast n31Setup.opk := by
    cases hvis₀ with
    | cons hhead _ =>
      have hbm : PreKeyBundleLayoutMatches interp S g n31BundleFast
          (received tr₁ ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList)) := hhead.2
      rw [hbh_rec] at hbm
      cases opk with
      | none =>
        dsimp only [Option.toList, List.append_nil, PreKeyBundleLayoutMatches] at hbm
        exact nomatch (n31Bundle_hasOpkByte.symm.trans hbm.2)
      | some u =>
        dsimp only [Option.toList, List.cons_append, List.nil_append, PreKeyBundleLayoutMatches] at hbm
        exact ⟨u, rfl, ecKey_inj (hbm.2.2.symm.trans n31Bundle_opkPub_eq)⟩
  subst hopk_some
  obtain ⟨hek_γ, he0_γ, hdhs_γ, hpt_γ, hout_msg⟩ :=
    extract_init_send_gamma_of_split hcs₂ hms hpre hmid hpost hmp'.2.1.2.2.2.2.1 hnext_m₀ hls
      hvis₀ hvis₁ n31C1Out_lt n31C1Out_parse_isSome
  rcases hdisj with ⟨_, _, hikA_eq⟩ | ⟨_, _, hikA_eq⟩
  · have hikA_γ : gamma interp S g ikA = n31Setup.aliceId := by
      rw [hikA_eq, setupSecret_0 hwf.1, hγ0]
    have hmatch := gamma_encOut_candMatchesGen (opkTerm := some u)
      (opkPub := some (x25519PubBytesFast n31Setup.opk)) (cl := cl)
      hc hReal hSpqr hwf.1 hikA_γ n31_aliceId_len hγ5 n31_bobId_len hγ10 n31_spk_len
      ⟨hu_γ, x25519PubBytesFast_length _⟩ hpqpk hek_γ he0_γ hdhs_γ hpt_γ
    dsimp only at hmatch
    rw [← hout_msg] at hmatch
    exact Bool.noConfusion (hmatch.symm.trans candMatches_n31_alice_false)
  · have hikA_γ : gamma interp S g ikA = n31Setup.bobId := by
      rw [hikA_eq, setupSecret_1 hwf.1, hγ5]
    have hmatch := gamma_encOut_candMatchesGen (opkTerm := some u)
      (opkPub := some (x25519PubBytesFast n31Setup.opk)) (cl := cl)
      hc hReal hSpqr hwf.1 hikA_γ n31_bobId_len hγ5 n31_bobId_len hγ10 n31_spk_len
      ⟨hu_γ, x25519PubBytesFast_length _⟩ hpqpk hek_γ he0_γ hdhs_γ hpt_γ
    dsimp only at hmatch
    rw [← hout_msg] at hmatch
    exact Bool.noConfusion (hmatch.symm.trans candMatches_n31_bob_false)

end Symbolic.BugInjection.Proofs.Natural31PqxdhOtpkIdentityKeyDh.NoFullExplainsReal
