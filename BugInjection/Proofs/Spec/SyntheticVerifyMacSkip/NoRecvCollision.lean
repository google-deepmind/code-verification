/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.Defs
public import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.NoRecvCollision

open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open Symbolic.Swarm.CREF.TR.RecvRep (knows_litOf length_litOf)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.Defs
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED

theorem spqrHeaded_litOf (bs : HwBytes) : spqrHeaded (litOf bs) = false := by
  unfold spqrHeaded litOf
  simp (disch := decide) only [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none,
    Option.isSome_none, Bool.or_self]

def xVmsMsg (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) : DY.Bytes :=
  DY.Concat.concat (CompPrefixInvEnc.encWire tr₂ stA cl pq) (litOf ones8)

def msgVms (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) :
    DY.Libsignal.TripleRatchet.TRSignalMsg :=
  { CompRFaithfulInner.encParsedMsg tr₂ stA cl pq with mac := litOf ones8 }

def xVms (r : Records) (tr₁ tr₂ : ExecTrace) (cl : Nat) : PreKeyRep :=
  let o := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
  let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
  ⟨o.ek, o.ct, xVmsMsg tr₂ stA cl (tr₂.length + 2)⟩

theorem parseTrSignalMsg_xVmsMsg (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) :
    DY.Libsignal.TripleRatchet.parseTrSignalMsg (xVmsMsg tr₂ stA cl pq) =
      some (msgVms tr₂ stA cl pq) := by
  have hl :
      (DY.Concat.concat (CompPrefixInvEnc.encWire tr₂ stA cl pq) (litOf ones8)).length -
          DY.Trunc.trunc8Length =
        (CompPrefixInvEnc.encWire tr₂ stA cl pq).length := by
    rw [DY.Concat.length_concat, length_litOf, ones8_len,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.trunc8Length_eq_8,
      Nat.add_sub_cancel]
  simp only [DY.Libsignal.TripleRatchet.parseTrSignalMsg, xVmsMsg, hl, DY.Concat.split_concat]
  simp only [CompPrefixInvEnc.encWire, DY.Libsignal.TripleRatchet.trHonestWireMsg,
    bind, Option.bind, DY.TrWire.trWireMsgFields?_trWireMsg]
  rfl

theorem take_sub_eight_append {a b : HwBytes} (hb : b.length = 8) :
    (a ++ b).take ((a ++ b).length - 8) = a := by
  rw [List.length_append, hb, Nat.add_sub_cancel, List.take_left' rfl]

def InnerFieldsEq (a b : CryptoGames.LibsignalSession.SignalMessage) : Prop :=
  a.ciphertext = b.ciphertext ∧
  a.senderRatchetKey = b.senderRatchetKey ∧
  a.counter = b.counter ∧
  a.messageVersion = b.messageVersion ∧
  a.pqRatchet = b.pqRatchet

def checkWirePairVms (w₀ w₁ : HwBytes) : Bool :=
  match parsePreKeyWire w₀, parsePreKeyWire w₁ with
  | some q₀, some p =>
    decide (p.baseKey = q₀.baseKey) &&
    decide (p.kyberCiphertext = q₀.kyberCiphertext) &&
    decide (p.inner.ciphertext = q₀.inner.ciphertext) &&
    decide (p.inner.senderRatchetKey = q₀.inner.senderRatchetKey) &&
    decide (p.inner.counter = q₀.inner.counter) &&
    decide (p.inner.messageVersion = q₀.inner.messageVersion) &&
    decide (p.inner.pqRatchet = q₀.inner.pqRatchet) &&
    decide (p.message = q₀.message.take (q₀.message.length - 8) ++ ones8) &&
    decide (p.preKeyId = none) &&
    decide (preKeySpqrIndex p = 1)
  | _, _ => false

private theorem checkWirePairVms_fast :
    checkWirePairVms CompRPlantWire.sentWireFast msg38VmsFast = true := by
  decide +kernel

theorem wirePairVms_spec {q₀ p : PreKeyFields}
    (hq₀ : parsePreKeyWire CompRPlantWire.sentWireBytes = some q₀)
    (hp : parsePreKeyWire msg38_vms = some p) :
    p.baseKey = q₀.baseKey ∧
    p.kyberCiphertext = q₀.kyberCiphertext ∧
    InnerFieldsEq p.inner q₀.inner ∧
    p.message = q₀.message.take (q₀.message.length - 8) ++ ones8 ∧
    p.preKeyId = none ∧
    preKeySpqrIndex p = 1 := by
  have h := checkWirePairVms_fast
  rw [CompRPlantWire.sentWireBytes_eq] at hq₀
  change parsePreKeyWire CompRPlantWire.sentWireFast = some q₀ at hq₀
  rw [msg38_vms_eq_fast] at hp
  unfold checkWirePairVms at h
  rw [hq₀, hp] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact ⟨h1, h2, ⟨h3, h4, h5, h6, h7⟩, h8, h9, h10⟩

theorem attackerKnows_xVmsMsg {tr tr₂ : ExecTrace} {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq : Nat}
    (hk : (CompPrefixInvEnc.encOut tr₂ stA cl pq).AttackerKnows tr) :
    (xVmsMsg tr₂ stA cl pq).AttackerKnows tr := by
  have hsp := DY.Concat.attacker_knows_split (CompPrefixInvEnc.encOut tr₂ stA cl pq)
    (CompPrefixInvEnc.encWire tr₂ stA cl pq).length tr hk
  rw [CompPrefixInvEnc.encOut, DY.Concat.split_concat] at hsp
  exact DY.Concat.attacker_knows_concat _ _ tr hsp.1 (knows_litOf ones8 tr)

end Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.NoRecvCollision
