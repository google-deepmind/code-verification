/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.DagCertData

/-!
# MAC Forgery/Seed-Collision Refuters, Comparse Roundtrips, and Setup Equivalence
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open Symbolic.Swarm.CREF
open Symbolic.BugInjection
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0 compTag4 compSha256Rows)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (cliSetupMatchesPinned_satisfiable_of_plausible compHooks0 compRecordsI0)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_kyberCorrectOn)
open ByteSpecs
open Symbolic.BugInjection.Proofs.Common443.CompRTag
open Symbolic.BugInjection.Proofs.Common443.CompRI0ShaInj
open Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire
open Symbolic.Swarm.COMPOSED

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

open DY.Libsignal.Refinement (sha256CompressFunction)
open DY.Libsignal.TripleRatchet
  (TRSignalMsg hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 trMsgKeys computeMac)
open DY.Libsignal.Composed.Refinement
  (TrialCtx UnknownSeedMacGuess TruncatedMacSeedCollision MacTagForgeryOrCollision)
open ByteSpecs (hmacWith sha256With)
open _root_.Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compTag4)
open _root_.Symbolic.BugInjection.Proofs.Common443.CompRTag (sha256With_length)
open _root_.Symbolic.BugInjection.Proofs.Common443.CompRI0ShaInj (sha256With_inj_of_untagged)
open _root_.Symbolic.BugInjection.Proofs.Common443.CompRBobInit
  (F0 Tagged hmacWith_F0_of_inner hmacKey_length_le padKey_length gamma_concat0 gamma_hmac0)
open _root_.Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey
  (msgPrk gamma_hmac_compI0 gamma_macKey_length keyOfTake8_computeMac keyOfTake8_macKey)

section Step2ComparseAndStateSafe

theorem bool_serialize_singleton (b : Bool) :
    ∃ ba : ByteArray, ba.size = 1 ∧
      (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b =
        [DY.Literal.literalToBytes ba] :=
  Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton b

theorem bool_serialize_singleton_head (b : Bool) :
    ∃ ba : ByteArray, ba.size = 1 ∧
      ba = (if b then ⟨#[1]⟩ else ⟨#[0]⟩) ∧
      (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b =
        [DY.Literal.literalToBytes ba] :=
  Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue.bool_serialize_singleton_head b

theorem slowNat_serialize_zero :
    (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize 0 =
      (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize false :=
  Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero

theorem slowNat_serialize_succ (n : Nat) :
    (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize (n + 1) =
      (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize true ++
        (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n :=
  Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ n

theorem slowString_serialize_eq (s : String) :
    (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize s =
      (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize s.utf8ByteSize ++
        [DY.Literal.literalToBytes s.toUTF8] :=
  Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq s

theorem uint32_serialize_singleton (x : UInt32) :
    ∃ b : ByteArray, b.size = 4 ∧
      (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x =
        [DY.Literal.literalToBytes b] :=
  Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.uint32_serialize_singleton x

theorem toUTF8_eq_utf8Encode (s : String) : s.toUTF8 = s.toList.utf8Encode := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]

theorem alice_utf8_size : "alice".toUTF8.size = 5 := by
  rw [toUTF8_eq_utf8Encode]; decide +kernel
theorem bob_utf8_size : "bob".toUTF8.size = 3 := by
  rw [toUTF8_eq_utf8Encode]; decide +kernel

theorem concatPrefixes_nil (s : DY.Bytes) :
    _root_.Comparse.concatPrefixes [] s = s := by
  rw [Comparse.concatPrefixes_eq_1]; rfl

theorem concatPrefixes_cons (p : DY.Bytes) (ps : List DY.Bytes) (s : DY.Bytes) :
    _root_.Comparse.concatPrefixes (p :: ps) s =
      DY.Concat.concat p (_root_.Comparse.concatPrefixes ps s) := by
  rw [Comparse.concatPrefixes_eq_1, Comparse.concatPrefixes_eq_1]
  rfl

theorem concatPrefixes_append_eq :
    ∀ (xs ys : List DY.Bytes) (s : DY.Bytes),
      _root_.Comparse.concatPrefixes (xs ++ ys) s =
        _root_.Comparse.concatPrefixes xs (_root_.Comparse.concatPrefixes ys s)
  | [], ys, s => by rw [List.nil_append, concatPrefixes_nil]
  | x :: xs, ys, s => by
    rw [List.cons_append, concatPrefixes_cons, concatPrefixes_cons, concatPrefixes_append_eq xs ys s]

theorem ai_concat_eq (a b : DY.Bytes) :
    DY.Libsignal.Composed.Refinement.assumedInjective (DY.Concat.concat a b) = false := by
  let x : DY.Concat.Concat.SubF DY.Bytes := { lhs := a, rhs := b }
  change DY.Libsignal.Composed.Refinement.assumedInjective x.pack = false
  unfold DY.Libsignal.Composed.Refinement.assumedInjective DY.Concat.Concat.SubF.pack
  rw [DY.BytesView.view?_pack_eq_none DY.Random.Random x,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.DhPk.SubF x,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.Dh.SubF x,
      DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF x,
      DY.BytesView.view?_pack_eq_none DY.SymEnc.Enc.SubF x,
      DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF x,
      DY.BytesView.view?_pack_eq_none DY.PQKem.Encap.SubF x,
      DY.BytesView.view?_pack_eq_none DY.PQKem.SharedSecret.SubF x]
  rfl

theorem bool_ser_false :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize false =
      [DY.Libsignal.TripleRatchet.litByte 0] := by
  obtain ⟨ba, _, rfl, heq⟩ := bool_serialize_singleton_head false
  exact heq

theorem bool_ser_true :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize true =
      [DY.Libsignal.TripleRatchet.litByte 1] := by
  obtain ⟨ba, _, rfl, heq⟩ := bool_serialize_singleton_head true
  exact heq

theorem slowNat_pos_split :
    ∀ (r : Nat),
      ∃ mid : List DY.Bytes,
        (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize (r + 1) =
          mid ++ [DY.Libsignal.TripleRatchet.litByte 1, DY.Libsignal.TripleRatchet.litByte 0]
  | 0 =>
    ⟨[], by rw [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_true, bool_ser_false]; rfl⟩
  | r + 1 => by
    obtain ⟨mid, ih⟩ := slowNat_pos_split r
    exact ⟨(_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize true ++ mid,
      by rw [slowNat_serialize_succ, ih, List.append_assoc]⟩

theorem mem_of_getLast? {α : Type} : ∀ {l : List α} {a : α}, l.getLast? = some a → a ∈ l
  | [], _, h => by simp at h
  | [_], a, h => by simp at h; subst h; exact List.mem_cons_self
  | x :: _ :: _, a, h => List.mem_cons_of_mem x (mem_of_getLast? h)

-- r0 := compRecordsI0 setup normalization
noncomputable abbrev r0 : ProtocolSetup := compRecordsI0 setup

theorem setupTrace_eq_of_parties {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupTrace r = setupTrace r0 := by
  unfold setupTrace r0 compRecordsI0
  dsimp only
  rw [ha, hb, hopk]

theorem storedStates_eq_of_parties {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (tr : ExecTrace) :
    storedStates r tr = storedStates r0 tr := by
  unfold storedStates
  rw [setupTrace_eq_of_parties ha hb hopk]

theorem availableStates_eq_of_parties {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (tr : ExecTrace) :
    availableStates r tr = availableStates r0 tr := by
  unfold availableStates
  rw [storedStates_eq_of_parties ha hb hopk]

theorem ownKeys_eq_of_parties {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (tr : ExecTrace) (st : DY.Libsignal.TripleRatchet.TRState)
    (msg : DY.Libsignal.TripleRatchet.TRSignalMsg) :
    ownKeys r tr st msg = ownKeys r0 tr st msg := by
  unfold ownKeys
  rw [availableStates_eq_of_parties ha hb hopk]

theorem storedRatchetKeys_eq_of_parties {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (tr : ExecTrace) (msg : DY.Libsignal.TripleRatchet.TRSignalMsg) :
    storedRatchetKeys r tr msg = storedRatchetKeys r0 tr msg := by
  unfold storedRatchetKeys
  rw [availableStates_eq_of_parties ha hb hopk]

theorem bobTrials_eq_of_parties {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (tr : ExecTrace) (p : PreKeyFields) (x : PreKeyRep) (msg : DY.Libsignal.TripleRatchet.TRSignalMsg)
    (hp_opk : p.preKeyId = none) :
    bobTrials r tr p x msg = bobTrials r0 tr p x msg := by
  unfold bobTrials ProtocolSetup.ikAPubTerm ProtocolSetup.ikBPubTerm ProtocolSetup.ikBSecTerm
    ProtocolSetup.spkSecTerm ProtocolSetup.pqskSecTerm setupPublic setupSecret setupSent setupRandoms
  rw [hp_opk]
  dsimp only
  rw [hb, setupTrace_eq_of_parties ha hb hopk]
  rfl

end Step2ComparseAndStateSafe

theorem local_symDec_eq_some (key iv ct msg : DY.Bytes)
    (h : DY.SymEnc.symDec key iv ct = some msg) : ct = DY.SymEnc.symEnc key iv msg := by
  simp only [DY.SymEnc.symEnc, DY.SymEnc.symDec] at h ⊢
  split at h
  · rename_i key' iv' msg' heq
    have hp := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
    simp only [heq] at hp
    split at h <;> grind
  · cases h

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
