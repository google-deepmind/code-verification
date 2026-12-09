/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticImplicitRejectMac.Defs
public import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.Memo

open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open Symbolic.Swarm.CREF.TR.RecvRep (knows_litOf length_litOf)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.Defs
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED

theorem assumedInjective_litOf (bs : HwBytes) : assumedInjective (litOf bs) = false := by
  unfold assumedInjective litOf
  simp (disch := decide) only [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none,
    Option.map_none, Option.getD_none, Option.isSome_none, Bool.or_self]

theorem spqrHeaded_litOf (bs : HwBytes) : spqrHeaded (litOf bs) = false := by
  unfold spqrHeaded litOf
  simp (disch := decide) only [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none,
    Option.isSome_none, Bool.or_self]

theorem zeros8_len : zeros8.length = 8 := by decide

def xIrMsg (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) : DY.Bytes :=
  DY.Concat.concat (CompPrefixInvEnc.encWire tr₂ stA cl pq) (litOf zeros8)

def msgIr (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) :
    DY.Libsignal.TripleRatchet.TRSignalMsg :=
  { CompRFaithfulInner.encParsedMsg tr₂ stA cl pq with mac := litOf zeros8 }

def xIr (r : Records) (tr₁ tr₂ : ExecTrace) (cl : Nat) : PreKeyRep :=
  let o := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
  let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
  ⟨o.ek, o.ct, xIrMsg tr₂ stA cl (tr₂.length + 2)⟩

theorem parseTrSignalMsg_xIrMsg (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) :
    DY.Libsignal.TripleRatchet.parseTrSignalMsg (xIrMsg tr₂ stA cl pq) =
      some (msgIr tr₂ stA cl pq) := by
  have hl :
      (DY.Concat.concat (CompPrefixInvEnc.encWire tr₂ stA cl pq) (litOf zeros8)).length -
          DY.Trunc.trunc8Length =
        (CompPrefixInvEnc.encWire tr₂ stA cl pq).length := by
    rw [DY.Concat.length_concat, length_litOf, zeros8_len,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.trunc8Length_eq_8,
      Nat.add_sub_cancel]
  simp only [DY.Libsignal.TripleRatchet.parseTrSignalMsg, xIrMsg, hl, DY.Concat.split_concat]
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

def checkWirePairIr (w₀ w₁ : HwBytes) : Bool :=
  match parsePreKeyWire w₀, parsePreKeyWire w₁ with
  | some q₀, some p =>
    decide (p.baseKey = q₀.baseKey) &&
    decide (p.kyberCiphertext = q₀.kyberCiphertext) &&
    decide (p.inner.ciphertext = q₀.inner.ciphertext) &&
    decide (p.inner.senderRatchetKey = q₀.inner.senderRatchetKey) &&
    decide (p.inner.counter = q₀.inner.counter) &&
    decide (p.inner.messageVersion = q₀.inner.messageVersion) &&
    decide (p.inner.pqRatchet = q₀.inner.pqRatchet) &&
    decide (p.message = q₀.message.take (q₀.message.length - 8) ++ zeros8) &&
    decide (p.preKeyId = none) &&
    decide (preKeySpqrIndex p = 1)
  | _, _ => false

private theorem checkWirePairIr_fast :
    checkWirePairIr CompRPlantWire.sentWireFast msg38IrFast = true := by
  decide +kernel

theorem wirePairIr_spec {q₀ p : PreKeyFields}
    (hq₀ : parsePreKeyWire CompRPlantWire.sentWireBytes = some q₀)
    (hp : parsePreKeyWire msg38_ir = some p) :
    p.baseKey = q₀.baseKey ∧
    p.kyberCiphertext = q₀.kyberCiphertext ∧
    InnerFieldsEq p.inner q₀.inner ∧
    p.message = q₀.message.take (q₀.message.length - 8) ++ zeros8 ∧
    p.preKeyId = none ∧
    preKeySpqrIndex p = 1 := by
  have h := checkWirePairIr_fast
  rw [CompRPlantWire.sentWireBytes_eq] at hq₀
  change parsePreKeyWire CompRPlantWire.sentWireFast = some q₀ at hq₀
  rw [msg38_ir_eq_fast] at hp
  unfold checkWirePairIr at h
  rw [hq₀, hp] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact ⟨h1, h2, ⟨h3, h4, h5, h6, h7⟩, h8, h9, h10⟩

theorem attackerKnows_xIrMsg {tr tr₂ : ExecTrace} {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq : Nat}
    (hk : (CompPrefixInvEnc.encOut tr₂ stA cl pq).AttackerKnows tr) :
    (xIrMsg tr₂ stA cl pq).AttackerKnows tr := by
  have hsp := DY.Concat.attacker_knows_split (CompPrefixInvEnc.encOut tr₂ stA cl pq)
    (CompPrefixInvEnc.encWire tr₂ stA cl pq).length tr hk
  rw [CompPrefixInvEnc.encOut, DY.Concat.split_concat] at hsp
  exact DY.Concat.attacker_knows_concat _ _ tr hsp.1 (knows_litOf zeros8 tr)

end Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.Memo
