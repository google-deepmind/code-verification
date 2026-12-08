/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Defs
public import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
public import BugInjection.Proofs.Spec.Common443.CompRI0Census
public import BugInjection.Proofs.Spec.Common443.CompRNoBSC
public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Memo

open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (WireFields)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open Symbolic.Swarm.CREF.TR.RecvRep (knows_litOf length_litOf)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Defs
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED

theorem spqrHeaded_litOf (bs : HwBytes) : spqrHeaded (litOf bs) = false := by
  unfold spqrHeaded litOf
  simp (disch := decide) only [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none,
    Option.isSome_none, Bool.or_self]

theorem macZbk8_len : macZbk8.length = 8 := by decide

def zbkVariation : DY.TrWire.EncodingVariation :=
  ⟨4, [], 0, 0,
    [.known 1 0 0, .known 2 0 0, .known 3 0 0, .known 4 0 0,
     .known 5 0 0, .extra 6 (.bytes addrZbk36) 0 0]⟩

def wireZbkBytesOf (rk pq : HwBytes) : HwBytes :=
  trWireBytes [] zbkVariation ⟨4, rk, 0, 0, ctZbk16⟩ pq

theorem trWireBytes_zbkVariation (addr : HwBytes) (f : WireFields) (pq : HwBytes) :
    trWireBytes addr zbkVariation f pq = trWireBytes [] zbkVariation f pq := rfl

def wireZbkBytes : HwBytes :=
  match parsePreKeyWire msg38ZbkFast with
  | some p => p.message.take (p.message.length - 8)
  | none => []

def zbkMsgBytes : HwBytes := wireZbkBytes ++ macZbk8

def wireZbk (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl : Nat) : DY.Bytes :=
  DY.TrWire.trWireMsg 4 (DY.DiffieHellman.dhPk stA.dhs) 0 0 (litOf ctZbk16)
    (CompRNoBSC.encPqMsg tr₂ stA cl) zbkVariation

def xZbkMsg (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl : Nat) : DY.Bytes :=
  DY.Concat.concat (wireZbk tr₂ stA cl) (litOf macZbk8)

def msgZbk (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl : Nat) :
    DY.Libsignal.TripleRatchet.TRSignalMsg :=
  { wire := wireZbk tr₂ stA cl, mac := litOf macZbk8, version := 4,
    ratchetKey := DY.DiffieHellman.dhPk stA.dhs, counter := 0,
    ciphertext := litOf ctZbk16, pqRatchet := CompRNoBSC.encPqMsg tr₂ stA cl }

def xZbk (r : Records) (tr₁ tr₂ : ExecTrace) (cl : Nat) : PreKeyRep :=
  let o := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
  let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o
  ⟨litOf CompRI0Census.zeroDh, o.ct, xZbkMsg tr₂ stA cl⟩

theorem parseTrSignalMsg_xZbkMsg (tr₂ : ExecTrace) (stA : DY.Libsignal.TripleRatchet.TRState) (cl : Nat) :
    DY.Libsignal.TripleRatchet.parseTrSignalMsg (xZbkMsg tr₂ stA cl) = some (msgZbk tr₂ stA cl) := by
  have hl : (DY.Concat.concat (wireZbk tr₂ stA cl) (litOf macZbk8)).length - DY.Trunc.trunc8Length =
      (wireZbk tr₂ stA cl).length := by
    rw [DY.Concat.length_concat, length_litOf, macZbk8_len,
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.trunc8Length_eq_8, Nat.add_sub_cancel]
  simp only [DY.Libsignal.TripleRatchet.parseTrSignalMsg, xZbkMsg, hl, DY.Concat.split_concat]
  simp only [wireZbk, bind, Option.bind, DY.TrWire.trWireMsgFields?_trWireMsg]; rfl

theorem take_sub_eight_append {a b : HwBytes} (hb : b.length = 8) :
    (a ++ b).take ((a ++ b).length - 8) = a := by
  rw [List.length_append, hb, Nat.add_sub_cancel, List.take_left' rfl]

def checkWirePairZbk (w₀ w₁ : HwBytes) : Bool :=
  match parsePreKeyWire w₀, parsePreKeyWire w₁ with
  | some q₀, some p =>
    decide (p.baseKey = 0x05#8 :: CompRI0Census.zeroDh) &&
    decide (p.kyberCiphertext = q₀.kyberCiphertext) &&
    decide (p.inner.ciphertext = ctZbk16) &&
    decide (p.inner.senderRatchetKey = q₀.inner.senderRatchetKey) &&
    decide (p.inner.counter = 0) &&
    decide (p.inner.messageVersion = 4) &&
    decide (p.inner.pqRatchet = q₀.inner.pqRatchet) &&
    decide (wireZbkBytesOf q₀.inner.senderRatchetKey.bytes.toList q₀.inner.pqRatchet = wireZbkBytes) &&
    decide (p.message = wireZbkBytes ++ macZbk8) &&
    decide (p.preKeyId = none)
  | _, _ => false

private theorem checkWirePairZbk_fast :
    checkWirePairZbk CompRPlantWire.sentWireFast msg38ZbkFast = true := by
  decide +kernel

theorem wirePairZbk_spec {q₀ p : PreKeyFields}
    (hq₀ : parsePreKeyWire CompRPlantWire.sentWireBytes = some q₀)
    (hp : parsePreKeyWire msg38_zbk = some p) :
    p.baseKey = 0x05#8 :: CompRI0Census.zeroDh ∧
    p.kyberCiphertext = q₀.kyberCiphertext ∧
    p.inner.ciphertext = ctZbk16 ∧
    p.inner.senderRatchetKey = q₀.inner.senderRatchetKey ∧
    p.inner.counter = 0 ∧
    p.inner.messageVersion = 4 ∧
    p.inner.pqRatchet = q₀.inner.pqRatchet ∧
    wireZbkBytesOf q₀.inner.senderRatchetKey.bytes.toList q₀.inner.pqRatchet = wireZbkBytes ∧
    p.message = wireZbkBytes ++ macZbk8 ∧
    p.preKeyId = none := by
  have h := checkWirePairZbk_fast
  rw [CompRPlantWire.sentWireBytes_eq] at hq₀
  change parsePreKeyWire CompRPlantWire.sentWireFast = some q₀ at hq₀
  rw [msg38_zbk_eq_fast] at hp
  unfold checkWirePairZbk at h
  rw [hq₀, hp] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem attackerKnows_xZbkMsg {tr tr₂ : ExecTrace} {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq : Nat}
    (hk : (CompPrefixInvEnc.encOut tr₂ stA cl pq).AttackerKnows tr) :
    (xZbkMsg tr₂ stA cl).AttackerKnows tr := by
  have hsp := DY.Concat.attacker_knows_split (CompPrefixInvEnc.encOut tr₂ stA cl pq)
    (CompPrefixInvEnc.encWire tr₂ stA cl pq).length tr hk
  rw [CompPrefixInvEnc.encOut, DY.Concat.split_concat] at hsp
  have hsp1 := hsp.1
  dsimp only [CompPrefixInvEnc.encWire, DY.Libsignal.TripleRatchet.trHonestWireMsg] at hsp1
  have hargs := DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ tr hsp1
  have hw : (wireZbk tr₂ stA cl).AttackerKnows tr :=
    DY.TrWire.attacker_knows_trWireMsg 4 (DY.DiffieHellman.dhPk stA.dhs) 0 0
      (litOf ctZbk16) (CompRNoBSC.encPqMsg tr₂ stA cl) zbkVariation tr
      hargs.1 (knows_litOf ctZbk16 tr) hargs.2.2
  exact DY.Concat.attacker_knows_concat _ _ tr hw (knows_litOf macZbk8 tr)

private theorem isLowOrderKey_zeroDh_baseKey :
    DY.X25519.isLowOrderKey ((((0x05#8 :: CompRI0Census.zeroDh).take 33).drop 1).map BitVec.toNat) =
      true := by
  decide

theorem bobTrials_zeroDh_nil (r : ProtocolSetup) (tr : ExecTrace) (p : PreKeyFields)
    (x : PreKeyRep) (msg : DY.Libsignal.TripleRatchet.TRSignalMsg)
    (hopk : p.preKeyId = none) (hbk : p.baseKey = 0x05#8 :: CompRI0Census.zeroDh) :
    bobTrials r tr p x msg = [] := by
  unfold bobTrials; rw [hopk, hbk]; dsimp only; rw [isLowOrderKey_zeroDh_baseKey]; simp

end Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Memo
