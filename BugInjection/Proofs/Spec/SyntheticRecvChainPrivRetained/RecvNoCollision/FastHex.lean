/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Parse
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase

/-!
# Lightweight Fast-Hex Input/Coin Certificates (`RecvNoCollision/FastHex.lean`)

Pre-elaborates the concrete `HwBytes` inputs and coins for Calls `1..4` and checks their
concrete wire/header equalities against `realDagBytes` in a minimal import environment.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex

open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (ecKey preKeyWire parsePreKeyWire preKeySpqrIndex)
open Symbolic.BugInjection (hexBytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprSetup rcprPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (hexDigit hexBytes_ofList ev)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDagBase
  (realDagBytes)

section HexDefs
attribute [local irreducible] Symbolic.BugInjection.hexBytes

def ev1InFast : HwBytes := hexBytes.go hexDigit (nfe_chars_of_hex (ev 1).input)
theorem ev1In_eq : (ev 1).input = ev1InFast := by
  rw [show (ev 1).input = hexBytes (nfe_str_of_hex (ev 1).input) from rfl,
      show (nfe_str_of_hex (ev 1).input) = String.ofList (nfe_chars_of_hex (ev 1).input) from rfl,
      hexBytes_ofList]; rfl

def ev1CoinsFast : HwBytes := hexBytes.go hexDigit (nfe_chars_of_hex (ev 1).coins)
theorem ev1Coins_eq : (ev 1).coins = ev1CoinsFast := by
  rw [show (ev 1).coins = hexBytes (nfe_str_of_hex (ev 1).coins) from rfl,
      show (nfe_str_of_hex (ev 1).coins) = String.ofList (nfe_chars_of_hex (ev 1).coins) from rfl,
      hexBytes_ofList]; rfl

def ev2InFast : HwBytes := hexBytes.go hexDigit (nfe_chars_of_hex (ev 2).input)
theorem ev2In_eq : (ev 2).input = ev2InFast := by
  rw [show (ev 2).input = hexBytes (nfe_str_of_hex (ev 2).input) from rfl,
      show (nfe_str_of_hex (ev 2).input) = String.ofList (nfe_chars_of_hex (ev 2).input) from rfl,
      hexBytes_ofList]; rfl

def ev3InFast : HwBytes := hexBytes.go hexDigit (nfe_chars_of_hex (ev 3).input)
theorem ev3In_eq : (ev 3).input = ev3InFast := by
  rw [show (ev 3).input = hexBytes (nfe_str_of_hex (ev 3).input) from rfl,
      show (nfe_str_of_hex (ev 3).input) = String.ofList (nfe_chars_of_hex (ev 3).input) from rfl,
      hexBytes_ofList]; rfl

def ev3CoinsFast : HwBytes := hexBytes.go hexDigit (nfe_chars_of_hex (ev 3).coins)
theorem ev3Coins_eq : (ev 3).coins = ev3CoinsFast := by
  rw [show (ev 3).coins = hexBytes (nfe_str_of_hex (ev 3).coins) from rfl,
      show (nfe_str_of_hex (ev 3).coins) = String.ofList (nfe_chars_of_hex (ev 3).coins) from rfl,
      hexBytes_ofList]; rfl

def ev4InFast : HwBytes := hexBytes.go hexDigit (nfe_chars_of_hex (ev 4).input)
theorem ev4In_eq : (ev 4).input = ev4InFast := by
  rw [show (ev 4).input = hexBytes (nfe_str_of_hex (ev 4).input) from rfl,
      show (nfe_str_of_hex (ev 4).input) = String.ofList (nfe_chars_of_hex (ev 4).input) from rfl,
      hexBytes_ofList]; rfl

end HexDefs

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev

theorem ev2InFast_eq_preKeyWire :
    ev2InFast = preKeyWire none 7#32 9#32 rcprSetup.regIdA
      (ecKey (rcprPubOfIdx ⟨0, by decide⟩))
      (realDagBytes 68) (realDagBytes 73) (realDagBytes 114) := by
  decide +kernel

theorem ev4InFast_eq_whisper :
    ev4InFast = wireWhisperTag :: realDagBytes 140 := by
  decide +kernel

theorem ev2InFast_ver_eq_4 :
    (parsePreKeyWire ev2InFast).map (·.version) = some 4 := by
  decide +kernel

theorem ev2InFast_spqrIdx_eq_1 :
    (parsePreKeyWire ev2InFast).map preKeySpqrIndex = some 1 := by
  decide +kernel

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
