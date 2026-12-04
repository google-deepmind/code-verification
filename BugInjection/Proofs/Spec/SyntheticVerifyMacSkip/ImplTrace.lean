/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.Defs
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace

/-!
# Direct-ELF 3-Call CLI Implementation Inputs, Outputs, and Call-2 Bridges for `VerifyMacSkipCli`

Defines the three CLI call inputs and outcomes (`vmsInp0`, `vmsInp1`, `vmsInp2` → `vmsOut0`,
`vmsOut1`, `vmsOut2`) and Call-2 `PqFromHonest` / `runEventOf` bridges for carrier trace
`cliEventsVMS` (`plaintext = "hello bob"`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.ImplTrace

open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (PqFromHonest parsePreKeyWire sentBody)
open DY.Libsignal.Composed.Refinement.Cli (runEventOf runInput)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace
  (sentWireBytes sentWireBytes_eq sentWireFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge (evRecv)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (acceptMsg40_eq_ssC2Out rngMsg39_eq_ssC2Coins ssC2Coins ssC2Out ssCall2 ssInp0 ssInp1 ssInp2
   ssOut0 ssOut1 ssOut2)
open Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.Defs
  (evRecvVMS msg38VmsFast msg38_vms_eq_fast)

def vmsC2Msg : HwBytes := msg38VmsFast

def vmsInp0 : Inputs := ssInp0 Witnesses.VerifyMacSkipCli.setup
def vmsInp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
def vmsInp2 : Inputs := ssInp2 Witnesses.VerifyMacSkipCli.setup vmsC2Msg ssC2Coins

def vmsOut0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
def vmsOut1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
def vmsOut2 (files2 : List (String × HwBytes)) : Outcome := ssOut2 ssC2Out files2

private def vmsPqRatchetMatches : Bool :=
  match sentBody sentWireFast, parsePreKeyWire vmsC2Msg with
  | some b0, some q =>
    match SignalMessage.tryFrom protoSignalCodec b0,
          SignalMessage.tryFrom protoSignalCodec q.message with
    | .ok m0, .ok m1 => decide (m0.pqRatchet = m1.pqRatchet)
    | _, _ => false
  | _, _ => false

private theorem vmsPqRatchetMatches_ok : vmsPqRatchetMatches = true := by
  decide +kernel

theorem vms_pqFromHonest :
    ∀ q, parsePreKeyWire vmsC2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message := by
  intro q hq
  have hok := vmsPqRatchetMatches_ok
  unfold vmsPqRatchetMatches at hok
  rw [hq] at hok
  cases hsb : sentBody sentWireFast with
  | none => rw [hsb] at hok; nomatch hok
  | some b0 =>
    rw [hsb] at hok
    dsimp only at hok
    cases hm0 : SignalMessage.tryFrom protoSignalCodec b0 with
    | error _ => rw [hm0] at hok; nomatch hok
    | ok m0 =>
      rw [hm0] at hok
      cases hm1 : SignalMessage.tryFrom protoSignalCodec q.message with
      | error _ => rw [hm1] at hok; nomatch hok
      | ok m1 =>
        rw [hm1] at hok
        have hpq : m0.pqRatchet = m1.pqRatchet := of_decide_eq_true hok
        intro m hm
        rw [hm1] at hm
        injection hm with hm_eq
        subst hm_eq
        refine ⟨b0, ?_, m0, hm0, hpq⟩
        rw [sentWireBytes_eq]
        change b0 ∈ (sentBody sentWireFast).toList
        rw [hsb]
        exact List.mem_singleton_self b0

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
theorem vms_ev2_eq :
    runEventOf (ssCall2 vmsC2Msg ssC2Coins) (some (0, ssC2Out)) = evRecvVMS := by
  unfold runEventOf runInput ssCall2 evRecvVMS evRecv vmsC2Msg
  rw [← msg38_vms_eq_fast, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]
  rfl

end Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.ImplTrace
