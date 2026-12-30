/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug25.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Natural25SignalMessageMacOmitsVersionByte.ImplTraceReal
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.NaturalRealCommon.InitSend23209Real
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.SpqrEval

/-!
# Real-Primitive `SpecHalf`, `CoinsFresh`, and `SignalSessionSecureLegacy` Disproof for `natural-25-signal-message-mac-omits-version-byte`

Proves `spec_half_real`, `coinsFresh_real`, `cliSetupMatchesRealPinned_satisfiable`, and
`not_signalSessionSecureReal_of_implHalf` for `N25SignalMessageMacOmitsVersionByteCli`
(`setup_seed = 23209`, `rng_seed = 41`, omitting the leading `0x44` version byte from the
`SignalMessage` MAC input).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural25SignalMessageMacOmitsVersionByte.Top

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (parsePreKeyWire spqrKeyBytes)
open DY.Libsignal.Composed.Refinement.Cli (CoinsFresh)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection
  (cliCompShapeReal cliCompShapeSpqr not_signalSessionSecureReal_of_spqr_witness)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N25SignalMessageMacOmitsVersionByteCli
  (setup trace)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberSs0)
open Symbolic.BugInjection.Proofs.Common.CoinsFresh (coinsFresh_of_compFits)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned ValidRealCall0Files)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.InitSend23209Real
  (c1PtFast candCipherKeyGen candIvGen candMatchesInnerMsg candMatchesInnerMsgGen candPrefix4Gen
   candPrk0Gen candPrkMsgGen candSaltGen candSeedGen canonicalPrefix4 discontinuityBytes hbSetup
   localWhisperMessageKeysBytes ofByteArray_toUTF8_eq pqxdhLabelBytes rngDhsFast rngEkFast
   spqrA2BBytes spqrIdx1Bytes spec_half_real_init_send_23209 whisperRatchetBytes zeroSaltBytes)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast
   x25519DhBytesFast x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (computeTrMacFast whisperMessageKeysBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (spqrChainKeyFast)
open Symbolic.BugInjection.Proofs.Natural25SignalMessageMacOmitsVersionByte.ImplTraceReal
  (fits_eq_hb impl_half_real_of_two_calls_validReal n25C1Out n25Ev0_eq_evInit n25Ev1_cmd
   n25Ev1_exit n25Ev1_input n25Ev1_party n25Inp0 n25Inp1 n25Out0 n25Out1 trace_eq_two)

/-- Non-vacuity of `CliSetupMatchesRealPinned setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned setup iw r := by
  rw [fits_eq_hb]
  exact Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    hbSetup (by decide +kernel)

/-- Coin freshness for `N25SignalMessageMacOmitsVersionByteCli` under `CliSetupMatchesRealPinned`. -/
theorem coinsFresh_real :
    ∀ iw r, CliSetupMatchesRealPinned setup iw r → CoinsFresh r trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1.1 (by decide +kernel)

private theorem n25C1Out_head_ne_whisper : n25C1Out.head? ≠ some wireWhisperTag := by
  decide +kernel

private theorem n25C1Out_lt_2pow63 : n25C1Out.length < 2 ^ 63 := by
  decide +kernel

private theorem n25C1Out_parse_isSome : (parsePreKeyWire n25C1Out).isSome = true := by
  rfl_kernel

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

private theorem whisperMessageKeysBytes_eq_lit :
    whisperMessageKeysBytes = localWhisperMessageKeysLit := by
  unfold whisperMessageKeysBytes; decide +kernel

private def lit_ikAPub : HwBytes :=
  [0x5a#8, 0xf7#8, 0x79#8, 0xb4#8, 0x98#8, 0xd5#8, 0x84#8, 0x31#8,
   0x51#8, 0xf4#8, 0x39#8, 0xcb#8, 0x89#8, 0xef#8, 0xff#8, 0x3e#8,
   0xbd#8, 0x63#8, 0xf3#8, 0x4c#8, 0xb8#8, 0xfd#8, 0x9e#8, 0xd7#8,
   0x56#8, 0x69#8, 0x9f#8, 0x65#8, 0x2d#8, 0x43#8, 0x01#8, 0x3c#8]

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

private def lit_dhRatchet : HwBytes :=
  [0xbf#8, 0x24#8, 0xd4#8, 0x24#8, 0x5a#8, 0x79#8, 0xb5#8, 0xb3#8,
   0xed#8, 0xee#8, 0x5a#8, 0x05#8, 0xc0#8, 0xdb#8, 0x9d#8, 0xd2#8,
   0xbc#8, 0xc0#8, 0x3b#8, 0xef#8, 0x77#8, 0xd4#8, 0x07#8, 0xa7#8,
   0xca#8, 0x38#8, 0xa5#8, 0x59#8, 0x7d#8, 0x17#8, 0x63#8, 0x08#8]

private theorem ikAPub_eq_lit : x25519PubBytesFast hbSetup.aliceId = lit_ikAPub := by rfl_kernel
private theorem ikBPub_eq_lit : x25519PubBytesFast hbSetup.bobId = lit_ikBPub := by rfl_kernel
private theorem spkBPub_eq_lit : x25519PubBytesFast hbSetup.spk = lit_spkBPub := by rfl_kernel
private theorem dhsAPub_eq_lit : x25519PubBytesFast rngDhsFast = lit_dhsAPub := by rfl_kernel
private theorem dh1Alice_eq_lit : x25519DhBytesFast hbSetup.aliceId lit_spkBPub = lit_dh1Alice := by
  rfl_kernel
private theorem dh1Bob_eq_lit : x25519DhBytesFast hbSetup.bobId lit_spkBPub = lit_dh1Bob := by
  rfl_kernel
private theorem dh2_eq_lit : x25519DhBytesFast rngEkFast lit_ikBPub = lit_dh2 := by rfl_kernel
private theorem dh3_eq_lit : x25519DhBytesFast rngEkFast lit_spkBPub = lit_dh3 := by rfl_kernel
private theorem dhRatchet_eq_lit : x25519DhBytesFast rngDhsFast lit_spkBPub = lit_dhRatchet := by
  rfl_kernel

private def lit_prk0Alice : HwBytes :=
  [0xdf#8, 0x22#8, 0xc6#8, 0xd9#8, 0x05#8, 0x79#8, 0xe0#8, 0xb6#8,
   0xf6#8, 0x43#8, 0x56#8, 0xe9#8, 0x2e#8, 0x9b#8, 0x97#8, 0xe6#8,
   0x15#8, 0xf4#8, 0xc7#8, 0x7c#8, 0x2d#8, 0xb2#8, 0x28#8, 0xa0#8,
   0x80#8, 0x86#8, 0xb0#8, 0x84#8, 0x73#8, 0x59#8, 0x19#8, 0xec#8]

private def lit_rk0Alice : HwBytes :=
  [0xc9#8, 0x86#8, 0x7e#8, 0x50#8, 0x35#8, 0x08#8, 0xb4#8, 0x31#8,
   0x7f#8, 0xaa#8, 0x25#8, 0x0a#8, 0xa3#8, 0x7c#8, 0x45#8, 0x9e#8,
   0x31#8, 0x3e#8, 0x49#8, 0x9c#8, 0x98#8, 0xc8#8, 0x5d#8, 0x1d#8,
   0x23#8, 0x18#8, 0x62#8, 0x7c#8, 0x4c#8, 0x11#8, 0xee#8, 0x61#8]

private def lit_pqrAlice : HwBytes :=
  [0x11#8, 0xfb#8, 0xe3#8, 0x77#8, 0x12#8, 0x1d#8, 0x34#8, 0x6c#8,
   0xa0#8, 0xaa#8, 0x42#8, 0x92#8, 0x17#8, 0x30#8, 0x66#8, 0x8a#8,
   0xd4#8, 0x39#8, 0xda#8, 0xb3#8, 0x71#8, 0x4f#8, 0x4c#8, 0xdd#8,
   0xf2#8, 0x0e#8, 0x3f#8, 0xcb#8, 0xd7#8, 0xc7#8, 0xb1#8, 0x4d#8]

private def lit_cksAlice : HwBytes :=
  [0x95#8, 0x20#8, 0xca#8, 0x1e#8, 0xd0#8, 0xf4#8, 0xbb#8, 0x30#8,
   0x0d#8, 0x42#8, 0xc4#8, 0xc4#8, 0xa0#8, 0xbf#8, 0x81#8, 0x32#8,
   0x21#8, 0x91#8, 0xcb#8, 0x06#8, 0x09#8, 0x85#8, 0xaa#8, 0x1e#8,
   0x59#8, 0x8d#8, 0x52#8, 0xa7#8, 0x3b#8, 0x06#8, 0xb7#8, 0xdc#8]

private def lit_seedAlice : HwBytes :=
  [0x64#8, 0x7c#8, 0xea#8, 0x47#8, 0xb1#8, 0xc8#8, 0x8e#8, 0x32#8,
   0xf2#8, 0x31#8, 0x8f#8, 0xb5#8, 0x44#8, 0x76#8, 0xbe#8, 0x41#8,
   0x0a#8, 0x87#8, 0x06#8, 0xb2#8, 0x8f#8, 0x5b#8, 0xd2#8, 0x83#8,
   0xc5#8, 0x6a#8, 0x3e#8, 0xad#8, 0x78#8, 0x4f#8, 0x06#8, 0x8f#8]

private def lit_prk0Bob : HwBytes :=
  [0x52#8, 0x77#8, 0x0b#8, 0xf6#8, 0xea#8, 0xc5#8, 0xc9#8, 0x26#8,
   0xf1#8, 0x9a#8, 0x61#8, 0xda#8, 0xc6#8, 0xe2#8, 0x1c#8, 0x0b#8,
   0xe1#8, 0x5f#8, 0x34#8, 0x16#8, 0x39#8, 0x9c#8, 0x53#8, 0x1b#8,
   0xde#8, 0xad#8, 0xb3#8, 0xb8#8, 0xd7#8, 0xd2#8, 0xe5#8, 0xaa#8]

private def lit_rk0Bob : HwBytes :=
  [0xfc#8, 0x7f#8, 0xc1#8, 0x71#8, 0x6c#8, 0xbb#8, 0xe0#8, 0xb4#8,
   0x37#8, 0x6f#8, 0x55#8, 0xd3#8, 0x38#8, 0x3c#8, 0xac#8, 0x90#8,
   0x70#8, 0x8d#8, 0x96#8, 0xb8#8, 0x64#8, 0x25#8, 0x84#8, 0x2f#8,
   0xa8#8, 0xb2#8, 0x8a#8, 0xa0#8, 0x66#8, 0xf1#8, 0x5d#8, 0x1c#8]

private def lit_pqrBob : HwBytes :=
  [0x4b#8, 0x28#8, 0x73#8, 0xa2#8, 0x96#8, 0xc3#8, 0xae#8, 0x67#8,
   0x31#8, 0x2f#8, 0x26#8, 0xc1#8, 0xf7#8, 0x58#8, 0x52#8, 0x3f#8,
   0xb3#8, 0xa5#8, 0x77#8, 0x90#8, 0x85#8, 0x6f#8, 0xaf#8, 0x8a#8,
   0x05#8, 0x16#8, 0x23#8, 0xf9#8, 0x39#8, 0xf6#8, 0xe9#8, 0xc0#8]

private def lit_cksBob : HwBytes :=
  [0x03#8, 0x7b#8, 0x53#8, 0x7d#8, 0xd2#8, 0xb8#8, 0xe0#8, 0xfe#8,
   0xd3#8, 0xed#8, 0xdb#8, 0x9b#8, 0x87#8, 0x48#8, 0x28#8, 0x16#8,
   0xb8#8, 0x86#8, 0xb5#8, 0x5f#8, 0x2e#8, 0x35#8, 0xe7#8, 0xfc#8,
   0xf7#8, 0xe2#8, 0x86#8, 0xc7#8, 0xc5#8, 0xf8#8, 0x97#8, 0xdf#8]

private def lit_seedBob : HwBytes :=
  [0x42#8, 0x80#8, 0xbf#8, 0xfe#8, 0x37#8, 0x1b#8, 0x8f#8, 0x7a#8,
   0xbd#8, 0xe3#8, 0x64#8, 0xe2#8, 0xc2#8, 0xf9#8, 0xfd#8, 0xa2#8,
   0x89#8, 0xfc#8, 0x5f#8, 0x56#8, 0x57#8, 0x0f#8, 0x40#8, 0x24#8,
   0x33#8, 0xc7#8, 0x13#8, 0xf3#8, 0xa0#8, 0xb1#8, 0x1c#8, 0xff#8]

private theorem prk0Alice_eq_lit :
    candPrk0Gen hbSetup.bobId hbSetup.spk none hbSetup.aliceId = lit_prk0Alice := by
  unfold candPrk0Gen; dsimp only
  rw [ikBPub_eq_lit, spkBPub_eq_lit, dh1Alice_eq_lit, dh2_eq_lit, dh3_eq_lit]; rfl_kernel

private theorem rk0Alice_eq_lit :
    hkdfBlock1Fast lit_prk0Alice pqxdhLabelLit = lit_rk0Alice := by rfl_kernel

private theorem pqrAlice_eq_lit :
    hkdfBlock3Fast lit_prk0Alice pqxdhLabelLit = lit_pqrAlice := by rfl_kernel

private theorem cksAlice_eq_lit :
    hkdfBlock2Fast (hmacSha256Fast lit_rk0Alice lit_dhRatchet) whisperRatchetLit = lit_cksAlice := by
  rfl_kernel

private theorem seedAlice_eq_lit :
    candSeedGen hbSetup.bobId hbSetup.spk none hbSetup.aliceId = lit_seedAlice := by
  unfold candSeedGen; dsimp only
  rw [spkBPub_eq_lit, prk0Alice_eq_lit, pqxdhLabelBytes_eq_lit, rk0Alice_eq_lit,
      dhRatchet_eq_lit, whisperRatchetBytes_eq_lit, cksAlice_eq_lit]; rfl_kernel

private theorem prk0Bob_eq_lit :
    candPrk0Gen hbSetup.bobId hbSetup.spk none hbSetup.bobId = lit_prk0Bob := by
  unfold candPrk0Gen; dsimp only
  rw [ikBPub_eq_lit, spkBPub_eq_lit, dh1Bob_eq_lit, dh2_eq_lit, dh3_eq_lit]; rfl_kernel

private theorem rk0Bob_eq_lit :
    hkdfBlock1Fast lit_prk0Bob pqxdhLabelLit = lit_rk0Bob := by rfl_kernel

private theorem pqrBob_eq_lit :
    hkdfBlock3Fast lit_prk0Bob pqxdhLabelLit = lit_pqrBob := by rfl_kernel

private theorem cksBob_eq_lit :
    hkdfBlock2Fast (hmacSha256Fast lit_rk0Bob lit_dhRatchet) whisperRatchetLit = lit_cksBob := by
  rfl_kernel

private theorem seedBob_eq_lit :
    candSeedGen hbSetup.bobId hbSetup.spk none hbSetup.bobId = lit_seedBob := by
  unfold candSeedGen; dsimp only
  rw [spkBPub_eq_lit, prk0Bob_eq_lit, pqxdhLabelBytes_eq_lit, rk0Bob_eq_lit,
      dhRatchet_eq_lit, whisperRatchetBytes_eq_lit, cksBob_eq_lit]; rfl_kernel

private theorem n25_candMatches_alice_false :
    candMatchesInnerMsg hbSetup.aliceId
      (((parsePreKeyWire n25C1Out).map (·.message)).getD []) = false := by
  unfold candMatchesInnerMsg candMatchesInnerMsgGen
  rw [Bool.and_eq_false_iff]
  right
  have h :
      (forceListBV8 (((parsePreKeyWire n25C1Out).map (·.message)).getD []) fun innerMsg =>
        forceListBV8 (spqrKeyBytes (spqrChainKeyFast lit_pqrAlice spqrA2BBytes spqrIdx1Bytes)) fun salt =>
        forceListBV8 (hmacSha256Fast salt lit_seedAlice) fun prkMsg =>
        forceListBV8 (hkdfBlock2Fast prkMsg localWhisperMessageKeysLit) fun macKey =>
        forceListBV8
          (hmacSha256Fast macKey
            ((0x05#8 :: lit_ikAPub) ++ ((0x05#8 :: lit_ikBPub) ++ innerMsg.take (innerMsg.length - 8))))
          fun tag =>
        innerMsg.drop (innerMsg.length - 8) == tag.take 8) = false := by
    rfl_kernel
  simp only [forceListBV8_eq] at h
  unfold candSaltGen computeTrMacFast
  dsimp only
  simp only [forceListBV8_eq]
  rw [ikAPub_eq_lit, ikBPub_eq_lit, prk0Alice_eq_lit, pqxdhLabelBytes_eq_lit, pqrAlice_eq_lit,
      seedAlice_eq_lit, whisperMessageKeysBytes_eq_lit]
  exact h

private theorem n25_candMatches_bob_false :
    candMatchesInnerMsg hbSetup.bobId
      (((parsePreKeyWire n25C1Out).map (·.message)).getD []) = false := by
  unfold candMatchesInnerMsg candMatchesInnerMsgGen
  rw [Bool.and_eq_false_iff]
  left
  have h :
      (forceListBV8 (((parsePreKeyWire n25C1Out).map (·.message)).getD []) fun innerMsg =>
        forceListBV8 (spqrKeyBytes (spqrChainKeyFast lit_pqrBob spqrA2BBytes spqrIdx1Bytes)) fun salt =>
        forceListBV8 (hmacSha256Fast salt lit_seedBob) fun prkMsg =>
        forceListBV8 (hkdfBlock1Fast prkMsg localWhisperMessageKeysLit) fun ck =>
        forceListBV8 (hkdfBlock3Fast prkMsg localWhisperMessageKeysLit) fun iv =>
        forceListBV8 (aesCbcEncryptFast ck iv c1PtFast) fun ct =>
        forceListBV8 (canonicalPrefix4 lit_dhsAPub ct) fun pfx =>
        innerMsg.take pfx.length == pfx) = false := by
    rfl_kernel
  simp only [forceListBV8_eq] at h
  unfold candPrefix4Gen candCipherKeyGen candIvGen candPrkMsgGen candSaltGen
  dsimp only
  rw [dhsAPub_eq_lit, prk0Bob_eq_lit, pqxdhLabelBytes_eq_lit, pqrBob_eq_lit, seedBob_eq_lit,
      localWhisperMessageKeysBytes_eq_lit]
  exact h

/-- Real-primitive `SpecHalf` (`cliCompShapeSpqr.SpecHalf`) for
`natural-25-signal-message-mac-omits-version-byte` at `CliSetupMatchesRealPinned setup`. -/
theorem spec_half_real :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinned setup) trace := by
  rw [fits_eq_hb]
  exact spec_half_real_init_send_23209 rfl trace_eq_two n25Ev0_eq_evInit
    n25Ev1_party n25Ev1_cmd n25Ev1_input n25Ev1_exit
    n25C1Out_head_ne_whisper n25C1Out_lt_2pow63 n25C1Out_parse_isSome
    n25_candMatches_alice_false n25_candMatches_bob_false

/-- Top-level `SignalSessionSecureLegacy` disproof bridge for
`natural-25-signal-message-mac-omits-version-byte`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) elf trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_spqr_witness spec_half_real hi coinsFresh_real

/-- Direct 2-call run wrapper refuting `SignalSessionSecureLegacy bytes` for
`natural-25-signal-message-mac-omits-version-byte`. -/
theorem not_signalSessionSecureReal_of_runs {bytes : List (BitVec 8)}
    (hRuns : ∀ (elf : ElfImage) (addrs : CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      ∃ files0 files1,
        ValidRealCall0Files files0 = true ∧
        cliRunElf elf addrs n25Inp0 = some (n25Out0 files0) ∧
        cliRunElf elf addrs (n25Inp1 files0) = some (n25Out1 files1)) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_implHalf fun elf addrs hp hr => by
    obtain ⟨files0, files1, hv0, hr0, hr1⟩ := hRuns elf addrs hp hr
    exact impl_half_real_of_two_calls_validReal elf addrs files0 files1 hv0 hr0 hr1

end Symbolic.BugInjection.Proofs.Natural25SignalMessageMacOmitsVersionByte.Top
