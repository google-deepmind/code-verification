/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step1Ev2
public import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy
import BugInjection.Proofs.Spec.Common443.CompMemoInjGt
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
# Call-0, Call-1, and Call-2 Collision Discharge for `PromotedPrekeyHeadersCli`

Discharges `¬ NextEventCollides` at `ev0` (`.init`), `ev1` (`"first"`, 5-byte `.send`), and `ev2`
(`"second"`, 6-byte `.send`) under arbitrary `(interp, S)` satisfying `ExternContractsHoldCli interp`
and `RealPrimsMatch interp`. Every `assumedInjective` non-plaintext memo entry across `[.run ev0]`
and `[.run ev0, .run ev1]` has byte length strictly greater than `7`, contradicting `5 ≤ 7` and
`6 ≤ 7`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders

open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcEncryptSymbol)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt
  (MemoInjGt memoInjGt_concat memoInjGt_hkdfBlock1 memoInjGt_hkdfBlock2
   memoInjGt_hmac memoInjGt_kemPk memoInjGt_lit memoInjGt_of_dhPk memoInjGt_pqxdhKdf_none
   memoInjGt_randTerm memoInjGt_serialize_local_pqxdh memoInjGt_serialize_local_tr
   memoInjGt_serializedIk memoInjGt_spqrInit)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (memoInjGt_dh_of_laws memoInjGt_dhPk_of_laws memoInjGt_kemEncap_snd_of_hooks)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

@[expose] public section

/-- Split 0 (`ev0`, `.init`): `NextEventCollides` on `.init` is `False`. -/
theorem not_nextEventCollides_ev0_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} :
    ¬ NextEventCollides interp r S g ss vis [] ev0 := by
  intro hcol
  have hcmd : ev0.cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" := rfl
  unfold NextEventCollides at hcol
  rw [hcmd] at hcol
  exact hcol

/-- Every `assumedInjective` memo entry of `t` whose subterm is not in `excl` has byte length `> 7`. -/
def MemoInjGt7Excl (interp : ExternInterpretation) (excl : List DY.Bytes)
    (S : OpaqueSymbolSemantics) (g : Ghost) (t : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' interp S g t).memo, assumedInjective x.1 = true → x.1 ∉ excl → 7 < x.2.2.length

theorem memoInjGt7Excl_of_gt {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {t : DY.Bytes}
    (h : MemoInjGt interp S g 7 t) : MemoInjGt7Excl interp excl S g t :=
  fun x hx hinj _ => h x hx hinj

theorem memoInjGt_normalizeX25519Key_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat} {pk : DY.Bytes}
    (hpk : MemoInjGt interp S g k pk) :
    MemoInjGt interp S g k (DY.X25519.normalizeX25519Key pk) := by
  have hv := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk
  unfold DY.X25519.normalizeX25519Key
  split
  · rename_i v heq
    rw [heq] at hv; simp only at hv; subst hv
    intro x hx hinj
    apply hpk x _ hinj
    rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_variant_pack]
    exact List.mem_cons_of_mem _ (by simpa [node] using hx)
  · exact hpk

theorem memoInjGt_agree_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat} {pk sk : DY.Bytes}
    (hlaws : ExternCryptoLawsHold interp) (hk : k < 32)
    (hpk : MemoInjGt interp S g k pk) (hsk : MemoInjGt interp S g k sk) :
    MemoInjGt interp S g k (DY.X25519.agree pk sk) :=
  memoInjGt_dh_of_laws hlaws hk (memoInjGt_normalizeX25519Key_real hpk) hsk

theorem memoInjGt_createChain_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat} {rk pk sk : DY.Bytes}
    (hlaws : ExternCryptoLawsHold interp) (hk : k < 32)
    (hrk : MemoInjGt interp S g k rk) (hpk : MemoInjGt interp S g k pk)
    (hsk : MemoInjGt interp S g k sk) :
    MemoInjGt interp S g k (DY.Libsignal.TripleRatchet.createChain rk pk sk).1 ∧
    MemoInjGt interp S g k (DY.Libsignal.TripleRatchet.createChain rk pk sk).2 := by
  have hprk := memoInjGt_hmac hk hrk (memoInjGt_agree_real hlaws hk hpk hsk)
  have hinfo : MemoInjGt interp S g k (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") :=
    memoInjGt_lit interp S g k _
  exact ⟨memoInjGt_hkdfBlock1 hk hprk hinfo, memoInjGt_hkdfBlock2 hk hprk hinfo⟩

theorem memoInjGt_localAliceStartState_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat}
    (tr : ExecTrace) (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    (hlaws : ExternCryptoLawsHold interp) (hk : k < 32)
    (hikA : MemoInjGt interp S g k o.ikA) (hikB : MemoInjGt interp S g k o.ikB)
    (hspk : MemoInjGt interp S g k o.spk)
    (hrk : MemoInjGt interp S g k o.keys.rk) (hck : MemoInjGt interp S g k o.keys.ck)
    (hpqr : MemoInjGt interp S g k o.keys.pqr)
    (hdhsA : MemoInjGt interp S g k (randTerm (tr.length + 2) 32)) :
    MemoInjGt interp S g k
      (DY.Comparse.serialize
        (⟨a, localAliceStartState tr b o⟩ :
          DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) := by
  have hcc := memoInjGt_createChain_real hlaws hk hrk hspk hdhsA
  refine memoInjGt_serialize_local_tr (memoInjGt_serializedIk hikA) (memoInjGt_serializedIk hikB)
    hcc.1 hdhsA hcc.2 (memoInjGt_concat (memoInjGt_dhPk_of_laws hlaws hk hdhsA) hrk)
    (memoInjGt_spqrInit hpqr (memoInjGt_lit interp S g k _)) (fun d hd => ?_)
  simp only [localAliceStartState, List.mem_singleton] at hd
  subst hd
  exact ⟨hspk, hck⟩

theorem memoInjGt7_setupRandAt_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hwf : ProtocolSetupWF r) (hcompat : GhostAndSemMatchSetup interp r S g)
    {idx sz : Nat} (hsz : sz = 32 ∨ sz = 64)
    (hrand : Symbolic.Swarm.COMPOSED.CompInv.RandAt (setupTrace r) idx sz) :
    MemoInjGt interp S g 7 (randTerm idx sz) := by
  have hlt : idx < (setupTrace r).length :=
    Nat.lt_of_not_ge fun hge => by
      unfold Symbolic.Swarm.COMPOSED.CompInv.RandAt at hrand
      rw [Symbolic.Swarm.CREF.at?_ge_length (setupTrace r) hge] at hrand
      cases hrand
  have hni : idx ∈ newIndices DY.Trace.nil (setupTrace r) := by
    unfold newIndices
    have h0 : (DY.Trace.nil : ExecTrace).length = 0 := by
      simp [DY.Trace.length_eq_1]
    rw [h0, Nat.sub_zero]
    exact List.mem_range'.mpr ⟨idx, hlt, by omega⟩
  have hmem_sr : (idx, sz) ∈ setupRandomsAt r := by
    unfold setupRandomsAt
    refine List.mem_filterMap.mpr ⟨idx, hni, ?_⟩
    unfold Symbolic.Swarm.COMPOSED.CompInv.RandAt at hrand
    simp [hrand]
  have hσ_eq := hcompat.1 (idx, sz) hmem_sr
  have hfr_len := hwf.2.1 (idx, sz) hmem_sr
  have hgt7 : 7 < (g.σ idx sz).length := by
    rw [hσ_eq, hfr_len]
    rcases hsz with rfl | rfl <;> omega
  exact memoInjGt_randTerm (.inr hgt7)

theorem memoInjGt_kemEncap_fst_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat} {pk e : DY.Bytes}
    (hhooks : HooksMatchInterpretation interp W)
    (hk : k < 1568) (hpk_len : (gamma interp S g pk).length = 1568)
    (hpk : MemoInjGt interp S g k pk) (he : MemoInjGt interp S g k e) :
    MemoInjGt interp S g k (DY.PQKem.kemEncap pk e).1 := by
  intro x hx hinj
  unfold gamma' at hx
  rw [show (DY.PQKem.kemEncap pk e).1 =
      ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeKemEncap interp) (concretizeAll interp S g)] at hx
  dsimp only [concretizeKemEncap] at hx
  split_ifs at hx with helen
  · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.mem_append, bytes_rec_gAll] at hx
    rcases hx with rfl | hxpk | hxe
    · let pkV : List.Vector (BitVec 8) 1568 := ⟨(pk.rec (concretizeAll interp S g)).bytes, hpk_len⟩
      let eV : List.Vector (BitVec 8) 32 := ⟨(e.rec (concretizeAll interp S g)).bytes, helen⟩
      change k < (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [pkV.toList, eV.toList]).getD []).take 1568).length
      have h1 : (W.Q.encaps pkV eV).1.toList.length = 1568 := (W.Q.encaps pkV eV).1.2
      rw [hhooks.2.2.2.2.2.1 pkV eV, Option.getD_some, List.length_take]
      simp only [List.length_append, h1]
      omega
    · exact hpk x hxpk hinj
    · exact he x hxe hinj
  · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, bytes_rec_gAll] at hx
    exact hx.elim (fun h => hpk x h hinj) (fun h => he x h hinj)

theorem pqEv_on_setupTrace_of_localAliceStartTr_pph
    {tr₀ tr₁ : ExecTrace} {pre : List Step}
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre tr₀)
    (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    {ev : DY.Libsignal.PQXDH.PQXDHEvent} {k : Nat}
    (hev : (localAliceStartTr tr₁ a b o).EventLoggedAt ev k)
    (hne : ∀ a' b' ikA' ikB' spk' pq' opk' ek' ct' keys',
      ev ≠ .AliceDone a' b' ikA' ikB' spk' pq' opk' ek' ct' keys') :
    tr₀.EventLoggedAt ev k := by
  have ⟨_, hk₁⟩ := pqEv_before_localAliceStartTr hpre_inv htr₁ a b o hev hne
  rw [DY.Trace.EventLoggedAt_eq_1] at hev ⊢
  dsimp only [localAliceStartTr] at hev
  rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
    Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ hk₁,
    htr₁, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv k] at hev
  exact hev

theorem pqAt_kemPk_eq_setupPublic_6_pph
    {r : ProtocolSetup} {tr₁ : ExecTrace} {pre : List Step}
    (hwf : ProtocolSetupWF r)
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre (setupTrace r))
    (a : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    {sQ : DY.Bytes}
    (hsQ : Symbolic.Swarm.COMPOSED.CompInv.PQAt (localAliceStartTr tr₁ a r.bob o) r.bob sQ) :
    DY.PQKem.kemPk sQ = setupPublic r 6 := by
  obtain ⟨idx, rfl, _, _, hev⟩ := hsQ
  have hat₀ := pqEv_on_setupTrace_of_localAliceStartTr_pph hpre_inv htr₁ a r.bob o hev
    (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)
  rcases Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy.setupTrace_eventLoggedAt_cases
      hwf.1 hat₀ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
  · cases h
  · cases h
  · cases h
  · injection h with _ hpk
  · cases h

theorem memoInjGt7Excl_lit {excl : List DY.Bytes} (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (b : ByteArray) :
    MemoInjGt7Excl interp excl S g (({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack) :=
  memoInjGt7Excl_of_gt (excl := excl) (memoInjGt_lit interp S g 7 b)

theorem memoInjGt7Excl_randTerm {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {idx sz : Nat}
    (h : sz = 0 ∨ randTerm idx sz ∈ excl ∨ 7 < (g.σ idx sz).length) :
    MemoInjGt7Excl interp excl S g (randTerm idx sz) := by
  intro x hx _ hnot
  unfold gamma' randTerm at hx
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)] at hx
  dsimp only [concretizeRandom] at hx
  split_ifs at hx with hsz
  · cases hx
  · rcases List.mem_singleton.mp hx with rfl
    rcases h with h0 | hmem | hgt
    · exact absurd h0 hsz
    · exact absurd hmem hnot
    · exact hgt

theorem memoInjGt7Excl_concat {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {a b : DY.Bytes}
    (ha : MemoInjGt7Excl interp excl S g a) (hb : MemoInjGt7Excl interp excl S g b) :
    MemoInjGt7Excl interp excl S g (DY.Concat.concat a b) := by
  intro x hx hinj hnot
  unfold gamma' at hx
  rw [show DY.Concat.concat a b = ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g)] at hx
  simp only [concretizeConcat, node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with rfl | hxa | hxb
  · rw [assumedInjective_concat] at hinj; cases hinj
  · exact ha x hxa hinj hnot
  · exact hb x hxb hinj hnot

theorem memoInjGt7Excl_of_concat {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {a b : DY.Bytes}
    (h : MemoInjGt7Excl interp excl S g (DY.Concat.concat a b)) :
    MemoInjGt7Excl interp excl S g a ∧ MemoInjGt7Excl interp excl S g b := by
  have hp : gamma' interp S g (DY.Concat.concat a b) =
      concretizeConcat { lhs := a, rhs := b } (fun y _ => gamma' interp S g y) := by
    unfold gamma'
    rw [show DY.Concat.concat a b = ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq concretizeConcat (concretizeAll interp S g)]
  simp only [concretizeConcat, node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at hp
  refine ⟨fun x hx hinj hnot => h x ?_ hinj hnot, fun x hx hinj hnot => h x ?_ hinj hnot⟩
  · rw [hp]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  · rw [hp]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)

instance instBytesCompatiblePredMemoInjGt7Excl (interp : ExternInterpretation)
    (excl : List DY.Bytes) (S : OpaqueSymbolSemantics) (g : Ghost) :
    Comparse.BytesCompatiblePred (MemoInjGt7Excl interp excl S g) where
  pred_empty := memoInjGt7Excl_lit interp S g .empty
  pred_concat _ _ hl hr := memoInjGt7Excl_concat hl hr
  pred_split buf n hbuf := by
    cases hsp : Comparse.BytesLike.split buf n with
    | none => trivial
    | some p =>
      rw [← DY.Concat.concat_split buf n p.1 p.2 hsp] at hbuf
      exact memoInjGt7Excl_of_concat hbuf
  pred_fromByteArray b := memoInjGt7Excl_lit interp S g b

theorem memoInjGt7Excl_serialize_local_tr {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ls : DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState}
    (hmyIk : MemoInjGt7Excl interp excl S g ls.state.myIk)
    (hpeerIk : MemoInjGt7Excl interp excl S g ls.state.peerIk)
    (hrk : MemoInjGt7Excl interp excl S g ls.state.rk)
    (hdhs : MemoInjGt7Excl interp excl S g ls.state.dhs)
    (hcks : MemoInjGt7Excl interp excl S g ls.state.cks)
    (hsid : MemoInjGt7Excl interp excl S g ls.state.sid)
    (hspqr : MemoInjGt7Excl interp excl S g ls.state.spqr)
    (hrecv : ∀ d ∈ ls.state.recv,
      MemoInjGt7Excl interp excl S g d.ratchetKey ∧ MemoInjGt7Excl interp excl S g d.chainKey) :
    MemoInjGt7Excl interp excl S g (DY.Comparse.serialize ls) := by
  rw [DY.Comparse.serialize_eq_1,
    ← Comparse.ExtensibleMessageFormat.wf_eq _ (MemoInjGt7Excl interp excl S g) ls]
  simpa [DY.Comparse.ParseableSerializeable.mf, DY.Comparse.ParseableSerializeableNE.mf,
    hmyIk, hpeerIk, hrk, hdhs, hcks, hsid, hspqr] using hrecv

theorem memoInjGt7Excl_hmac {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {a b : DY.Bytes}
    (ha : MemoInjGt7Excl interp excl S g a) (hb : MemoInjGt7Excl interp excl S g b) :
    MemoInjGt7Excl interp excl S g (DY.Libsignal.TripleRatchet.hmac a b) := by
  intro x hx hinj hnot
  unfold gamma' DY.Libsignal.TripleRatchet.hmac at hx
  rw [show DY.KdfExtract.kdfExtract a b = ({ salt := a, ikm := b } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeKdf interp) (concretizeAll interp S g)] at hx
  simp only [concretizeKdf, node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with rfl | hxa | hxb
  · dsimp only; rw [length_byteSpecs_hmacWith]; decide
  · exact ha x hxa hinj hnot
  · exact hb x hxb hinj hnot

theorem memoInjGt7Excl_hkdfBlock1 {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {prk info : DY.Bytes}
    (hprk : MemoInjGt7Excl interp excl S g prk) (hinfo : MemoInjGt7Excl interp excl S g info) :
    MemoInjGt7Excl interp excl S g (DY.Libsignal.TripleRatchet.hkdfBlock1 prk info) :=
  memoInjGt7Excl_hmac hprk (memoInjGt7Excl_concat hinfo (memoInjGt7Excl_lit interp S g _))

theorem memoInjGt7Excl_hkdfBlock2 {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {prk info : DY.Bytes}
    (hprk : MemoInjGt7Excl interp excl S g prk) (hinfo : MemoInjGt7Excl interp excl S g info) :
    MemoInjGt7Excl interp excl S g (DY.Libsignal.TripleRatchet.hkdfBlock2 prk info) :=
  memoInjGt7Excl_hmac hprk (memoInjGt7Excl_concat (memoInjGt7Excl_hkdfBlock1 hprk hinfo)
    (memoInjGt7Excl_concat hinfo (memoInjGt7Excl_lit interp S g _)))

theorem memoInjGt7Excl_hkdfBlock3 {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {prk info : DY.Bytes}
    (hprk : MemoInjGt7Excl interp excl S g prk) (hinfo : MemoInjGt7Excl interp excl S g info) :
    MemoInjGt7Excl interp excl S g (DY.Libsignal.TripleRatchet.hkdfBlock3 prk info) :=
  memoInjGt7Excl_hmac hprk (memoInjGt7Excl_concat (memoInjGt7Excl_hkdfBlock2 hprk hinfo)
    (memoInjGt7Excl_concat hinfo (memoInjGt7Excl_lit interp S g _)))

theorem memoInjGt7Excl_of_spqrInit {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {a p : DY.Bytes}
    (h : MemoInjGt7Excl interp excl S g (DY.Spqr.spqrInit a p)) :
    MemoInjGt7Excl interp excl S g a ∧ MemoInjGt7Excl interp excl S g p := by
  have hp : gamma' interp S g (DY.Spqr.spqrInit a p) =
      concretizeSpqrInit S { authKey := a, params := p } (fun y _ => gamma' interp S g y) := by
    unfold gamma' DY.Spqr.spqrInit
    rw [DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S g)]
  simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at hp
  refine ⟨fun x hx hinj hnot => h x ?_ hinj hnot, fun x hx hinj hnot => h x ?_ hinj hnot⟩
  · rw [hp]; exact List.mem_append_left _ hx
  · rw [hp]; exact List.mem_append_right _ hx

theorem memoInjGt7Excl_spqrSend {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {st coins : DY.Bytes}
    (hst : MemoInjGt7Excl interp excl S g st) (hcoins : MemoInjGt7Excl interp excl S g coins) :
    MemoInjGt7Excl interp excl S g (DY.Spqr.spqrSend st coins).1 ∧
    MemoInjGt7Excl interp excl S g (DY.Spqr.spqrSend st coins).2.1 ∧
    MemoInjGt7Excl interp excl S g (DY.Spqr.spqrSend st coins).2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hinj hnot
    unfold gamma' DY.Spqr.spqrSend at hx
    dsimp only at hx
    rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g)] at hx
    simp only [concretizeSpqrSendState, opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append, bytes_rec_gAll] at hx
    exact hx.elim (fun h => hst x h hinj hnot) (fun h => hcoins x h hinj hnot)
  · have hv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    unfold DY.Spqr.spqrSend
    dsimp only
    split
    · rename_i a p heq
      rw [heq] at hv; simp only at hv
      have hst' : MemoInjGt7Excl interp excl S g (DY.Spqr.spqrInit a p) := by
        unfold DY.Spqr.spqrInit DY.Spqr.InitState.SubF.pack
        rwa [hv]
      have ⟨ha, hp⟩ := memoInjGt7Excl_of_spqrInit hst'
      intro x hx hinj hnot
      unfold gamma' DY.Spqr.spqrChainKey at hx
      rw [DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll interp S g)] at hx
      simp only [concretizeSpqrChainKey, spqrKeyNode, opaqueNode, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.mem_append, bytes_rec_gAll] at hx
      rcases hx with hxa | hxp | hxi
      · exact ha x hxa hinj hnot
      · exact hp x hxp hinj hnot
      · exact memoInjGt7Excl_lit interp S g _ x hxi hinj hnot
    · intro x hx hinj hnot
      unfold gamma' at hx
      rw [DY.Bytes.rec_eq (concretizeSpqrSendKey S) (concretizeAll interp S g)] at hx
      simp only [concretizeSpqrSendKey, spqrKeyNode, opaqueNode, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.mem_append, bytes_rec_gAll] at hx
      exact hx.elim (fun h => hst x h hinj hnot) (fun h => hcoins x h hinj hnot)
  · intro x hx hinj hnot
    unfold gamma' DY.Spqr.spqrSend at hx
    dsimp only at hx
    rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)] at hx
    simp only [concretizeSpqrSendMsg, opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append, bytes_rec_gAll] at hx
    exact hx.elim (fun h => hst x h hinj hnot) (fun h => hcoins x h hinj hnot)

theorem matchesEventsAt_run_of_not_rejected_pph
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis : List VisEntry}
    (hNotRej : ¬ RunRejected ev)
    (hM : MatchesEventsAt interp r S g initIds tr ss (.run ev :: evs) vis) :
    ∃ pre s ss' v vs,
      ss = pre ++ s :: ss' ∧
      vis = v ++ vs ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds ev) (s.next (runSteps pre tr)) ss' evs vs := by
  cases hM with
  | run1 hInv hRun hRest => exact ⟨_, _, _, _, _, rfl, rfl, hInv, hRun, hRest⟩
  | run0 _ hRej _ => exact False.elim (hNotRej hRej)

theorem matchesEvents_singleton_run_pph
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {ss : List Step} {ev : RunEvent} {vis : List VisEntry}
    (hNotRej : ¬ RunRejected ev)
    (hM : MatchesEvents interp r S g tr ss [.run ev] vis) :
    ∃ pre s post,
      ss = pre ++ s :: post ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      (∀ x ∈ post, x.cls = .invisible) ∧
      RunMatches interp r S g (runSteps pre tr) s ev vis none := by
  obtain ⟨pre, s, post, v, vs, hss, hvis, hpre, hrun, hnil⟩ :=
    matchesEventsAt_run_of_not_rejected_pph hNotRej hM
  cases hnil with
  | nil hpost =>
    rw [List.append_nil] at hvis
    subst hvis
    exact ⟨pre, s, post, hss, hpre, hpost, hrun⟩

theorem aesCbcEncrypt_length_ge_16
    (E : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block)
    (k : CryptoGames.CBC.AesKey) (iv : CryptoGames.CBC.Block) (pt : HwBytes) :
    16 ≤ (CryptoGames.LibsignalSession.aesCbcEncrypt E k iv pt).length := by
  unfold CryptoGames.LibsignalSession.aesCbcEncrypt
  rcases h : ((CryptoGames.CBC.cbcPkcs7EncryptOnly E pt.length).enc (k, iv) ⟨pt, rfl⟩).toList
    with _ | ⟨b0, rest⟩
  · have hlen := List.Vector.toList_length
      ((CryptoGames.CBC.cbcPkcs7EncryptOnly E pt.length).enc (k, iv) ⟨pt, rfl⟩)
    rw [h] at hlen
    simp only [List.length_nil, CryptoGames.CBC.nBlocks] at hlen
    omega
  · simp only [List.flatMap_cons, List.length_append]
    have hb0 : (CryptoGames.CBC.blockToBytesLE b0).length = 16 := rfl
    omega

theorem memoInjGt7Excl_symEnc_real {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k iv m : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hk_len : (gamma interp S g k).length = 32)
    (hiv_len : 16 ≤ (gamma interp S g iv).length)
    (hk : MemoInjGt7Excl interp excl S g k)
    (hiv : MemoInjGt7Excl interp excl S g iv)
    (hm : MemoInjGt7Excl interp excl S g m) :
    MemoInjGt7Excl interp excl S g (DY.SymEnc.symEnc k iv m) := by
  intro x hx hinj hnot
  unfold gamma' at hx
  rw [show DY.SymEnc.symEnc k iv m = ({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeSym interp) (concretizeAll interp S g)] at hx
  simp only [concretizeSym, node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with rfl | hxk | hxiv | hxm
  · have hiv16 : ((gamma interp S g iv).take 16).length = 16 := by
      simp [Nat.min_eq_left hiv_len]
    have henc := hReal.2.1 (gamma interp S g m) (gamma interp S g k)
      ((gamma interp S g iv).take 16) hk_len hiv16
    change 7 < ((interp aesCbcEncryptSymbol
      [gamma interp S g m, gamma interp S g k, (gamma interp S g iv).take 16]).getD []).length
    rw [henc, Option.getD_some]
    have hge := aesCbcEncrypt_length_ge_16 realCliHooks.C.E
      (CryptoGames.HKDF.bytesToKey32 (gamma interp S g k))
      (CryptoGames.CBC.bytesToBlock ((gamma interp S g iv).take 16))
      (gamma interp S g m)
    omega
  · exact hk x hxk hinj hnot
  · exact hiv x hxiv hinj hnot
  · exact hm x hxm hinj hnot

theorem memoInjGt7Excl_trHonestWireMsg {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {rk ct pq : DY.Bytes} {ns pn : UInt32}
    (hrk : MemoInjGt7Excl interp excl S g rk)
    (hct : MemoInjGt7Excl interp excl S g ct)
    (hpq : MemoInjGt7Excl interp excl S g pq) :
    MemoInjGt7Excl interp excl S g (DY.Libsignal.TripleRatchet.trHonestWireMsg rk ns pn ct pq) := by
  intro x hx hinj hnot
  unfold gamma' at hx
  rw [show DY.Libsignal.TripleRatchet.trHonestWireMsg rk ns pn ct pq =
      ({ version := DY.Libsignal.TripleRatchet.messageVersion, senderRatchetKey := rk,
         counter := ns, previousCounter := pn, ciphertext := ct, pqRatchet := pq,
         encodingVariation := DY.TrWire.canonicalVariation } : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll interp S g)] at hx
  simp only [concretizeTrWire, node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with rfl | hxrk | hxct | hxpq
  · rw [assumedInjective_trWire] at hinj; cases hinj
  · exact hrk x hxrk hinj hnot
  · exact hct x hxct hinj hnot
  · exact hpq x hxpq hinj hnot

theorem gamma'_hmac_bytes_len_real (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (a b : DY.Bytes) :
    (gamma' interp S g (DY.Libsignal.TripleRatchet.hmac a b)).bytes.length = 32 := by
  unfold gamma' DY.Libsignal.TripleRatchet.hmac
  rw [show DY.KdfExtract.kdfExtract a b = ({ salt := a, ikm := b } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeKdf interp) (concretizeAll interp S g)]
  dsimp only [concretizeKdf, node]
  exact length_byteSpecs_hmacWith _ _ _

theorem gamma_hmac_bytes_len_real (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (a b : DY.Bytes) :
    (gamma interp S g (DY.Libsignal.TripleRatchet.hmac a b)).length = 32 :=
  gamma'_hmac_bytes_len_real interp S g a b

theorem memoInjGt7Excl_computeMac {interp : ExternInterpretation} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {mk sIk rIk wire : DY.Bytes}
    (hmk : MemoInjGt7Excl interp excl S g mk)
    (hsIk : MemoInjGt7Excl interp excl S g sIk)
    (hrIk : MemoInjGt7Excl interp excl S g rIk)
    (hwire : MemoInjGt7Excl interp excl S g wire) :
    MemoInjGt7Excl interp excl S g (DY.Libsignal.TripleRatchet.computeMac mk sIk rIk wire) := by
  set inner := DY.Libsignal.TripleRatchet.hmac mk (DY.Concat.concat sIk (DY.Concat.concat rIk wire))
  have hinner : MemoInjGt7Excl interp excl S g inner :=
    memoInjGt7Excl_hmac hmk (memoInjGt7Excl_concat hsIk (memoInjGt7Excl_concat hrIk hwire))
  intro x hx hinj hnot
  unfold gamma' DY.Libsignal.TripleRatchet.computeMac at hx
  rw [show DY.Trunc.trunc8 inner = ({ input := inner } : DY.Trunc.Trunc8.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq concretizeTrunc (concretizeAll interp S g)] at hx
  simp only [concretizeTrunc, node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, bytes_rec_gAll] at hx
  rcases hx with rfl | hx_in
  · dsimp only
    rw [List.length_take, gamma'_hmac_bytes_len_real]; decide
  · exact hinner x hx_in hinj hnot

theorem pendingPreKey_tr2_memoInjGt7Excl
    {interp : ExternInterpretation} {r : ProtocolSetup} {excl : List DY.Bytes}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr₁ tr₂ : ExecTrace} {pre mid : List Step}
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (hmid_inv : ∀ x ∈ mid, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre (setupTrace r))
    (a : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    (htr₂ : tr₂ = runSteps mid (localAliceStartTr tr₁ a r.bob o))
    (hek : MemoInjGt7Excl interp excl S g o.ek)
    (hct : MemoInjGt7Excl interp excl S g o.ct)
    {stIdx : Nat} {ek ct : DY.Bytes}
    (hpp : pendingPreKey tr₂ stIdx = some (ek, ct)) :
    MemoInjGt7Excl interp excl S g ek ∧ MemoInjGt7Excl interp excl S g ct := by
  unfold pendingPreKey at hpp
  rcases hls : tr₂.getLocalStateAt DY.Libsignal.TripleRatchet.TRState stIdx with _ | ls
  · simp [hls] at hpp
  · simp only [hls] at hpp
    split_ifs at hpp with hdec
    obtain ⟨ev, hev_mem, hev_some⟩ := List.exists_of_findSome?_eq_some hpp
    unfold sessionHandshakeEvents at hev_mem
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hev_mem
    rcases hce : tr₂.getEventAt DY.Libsignal.Composed.ComposedEvent i with _ | ce
    · simp [hce] at hi
    · cases ce with
      | HandshakeSession s d =>
        simp only [hce] at hi
        split_ifs at hi with hs
        cases ev <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hev_some
        obtain ⟨hek_s, hct_s⟩ := hev_some
        obtain ⟨hek_eq, hct_eq⟩ := aliceDone_on_tr2_eq hpre_inv hmid_inv htr₁ a o htr₂ hi
        exact ⟨(hek_s.symm.trans hek_eq) ▸ hek, (hct_s.symm.trans hct_eq) ▸ hct⟩

/-- Every `prefixTerms` term after `[.run ev0]` has `MemoInjGt interp S g 7`. -/
theorem prefixTerms_memoInjGt7_ev0_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0]) :
    ∀ t ∈ prefixTerms r (runTrace r ss) vis, MemoInjGt interp S g 7 t := by
  have hlaws : ExternCryptoLawsHold interp := hc.1
  have hk7 : 7 < 32 := by decide
  obtain ⟨hcompat, hgwf, ⟨_, hreach₀, hswf, _⟩, hme⟩ := hex
  set tr₀ := setupTrace r
  obtain ⟨pre, s, post, rfl, hpre_inv, hpost_inv, hRun⟩ :=
    matchesEvents_singleton_run_pph no_runRejected_ev0 hme
  set v := vis
  set tr₁ := runSteps pre tr₀ with htr₁_def
  obtain ⟨hswf_pre, hs_pre, _, _⟩ := stepsWF_split pre (s :: post) tr₀ hswf
  have hreach₁ : tr₁.Reachable reachability := reachable_of_stepsWF pre hreach₀ hswf_pre
  have hreach₂ : (s.next tr₁).Reachable reachability :=
    DY.Trace.Reachable.Step s.toInput hs_pre hreach₁
  obtain ⟨_, _, hfits, hpeer, hok, _, hv_eq, inp, drs, outs, hv_split, hinp, _⟩ := hRun
  have ⟨addr₀, pth₀, hcmd₀⟩ : ∃ addr pth, ev0.cmd = .init addr pth := ⟨_, _, rfl⟩
  rw [hcmd₀] at hfits
  cases hs_eq : s with
  | aliceStart a b idS regB hb =>
    rw [hs_eq] at hpeer hok hv_eq hreach₂
    have hb_eq : b = r.bob := hpeer
    subst hb_eq
    obtain ⟨ikA, ikB, spk, spkSig, pqpk, pqpkSig, opk,
      hspk, hspkSig, hpq, hpqSig, hopk, hnext⟩ := aliceStart_ok_eq_localAliceStartTr hok
    set o₀ := CompTrace.aliceOut tr₁ ikA ikB spk pqpk opk
    have hreach_la : (localAliceStartTr tr₁ a r.bob o₀).Reachable reachability := by
      rwa [← hnext]
    dsimp only [stepView] at hv_eq
    rw [ite_eq_left_iff.mpr (fun h => absurd hok h), hnext,
      exposures_localAliceStartTr, List.append_nil] at hv_eq
    have hopk_none : opk = none := by
      rcases hopk with ⟨_, hopk_n⟩ | ⟨idx, u, hhb_s, _, hu⟩
      · exact hopk_n
      · exfalso
        have hv_al := hv_eq.trans (aliceVis_localAliceStartTr tr₁ a r.bob o₀ hb)
        rw [hv_split] at hv_al
        injection hv_al with hinp_eq _
        have hkind₀ : inputKind ev0 = .recv := rfl
        rw [hkind₀, hinp_eq] at hinp
        have hrec5 : received tr₁ ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList) =
            [spk, spkSig, pqpk, pqpkSig, u] := by
          rw [hhb_s]
          change received tr₁ [hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig, idx] = [spk, spkSig, pqpk, pqpkSig, u]
          simp only [received, List.filterMap_cons, List.filterMap_nil,
            getMessageSentAt_of_netMsgAt hspk, getMessageSentAt_of_netMsgAt hspkSig,
            getMessageSentAt_of_netMsgAt hpq, getMessageSentAt_of_netMsgAt hpqSig,
            getMessageSentAt_of_netMsgAt hu]
        have hbm := hinp.2
        dsimp only at hbm
        rw [hrec5] at hbm
        exact ev0_input_getElem4_ne_one hbm.2.1
    subst hopk_none
    set o := CompTrace.aliceOut tr₁ ikA ikB spk pqpk none
    have hv_al : v =
        { kind := .recv, terms := received tr₁ ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList),
          layout := .bundle, anchor := none } ::
        rngEntry (randTerm tr₁.length 32) ::
        (kyberCoinEntries (randTerm (tr₁.length + 1) 32) ++
          [{ rngEntry (randTerm (tr₁.length + 2) 32) with anchor := some (tr₁.length + 5) }]) :=
      hv_eq.trans (aliceVis_localAliceStartTr tr₁ a r.bob o hb)
    have hmem_ek : rngEntry (randTerm tr₁.length 32) ∈ v := by
      rw [hv_al]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hek_gt7 : MemoInjGt interp S g 7 (randTerm tr₁.length 32) := by
      have hlen := hgwf.1 _ hmem_ek rfl tr₁.length 32 (by decide) (List.mem_singleton.mpr rfl)
      exact memoInjGt_randTerm (.inr (by omega))
    have hmem_ent : (⟨.rng, [randTerm (tr₁.length + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈ v := by
      rw [hv_al]
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
      unfold kyberCoinEntries
      exact List.mem_map.mpr ⟨0, by decide, rfl⟩
    have hent_gt7 : MemoInjGt interp S g 7 (randTerm (tr₁.length + 1) 32) := by
      have hlen := hgwf.1 _ hmem_ent rfl (tr₁.length + 1) 32 (by decide) (List.mem_singleton.mpr rfl)
      exact memoInjGt_randTerm (.inr (by omega))
    have hmem_dhs : ({ rngEntry (randTerm (tr₁.length + 2) 32) with anchor := some (tr₁.length + 5) } : VisEntry) ∈ v := by
      rw [hv_al]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
    have hdhs_gt7 : MemoInjGt interp S g 7 (randTerm (tr₁.length + 2) 32) := by
      have hlen := hgwf.1 _ hmem_dhs rfl (tr₁.length + 2) 32 (by decide) (List.mem_singleton.mpr rfl)
      exact memoInjGt_randTerm (.inr (by omega))
    have hncb₁ : NoCompOrBreak tr₁ := by
      intro j ev hat
      rw [htr₁_def, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv j] at hat
      exact noCompOrBreak_setupTrace r j ev hat
    have hncb₂ : NoCompOrBreak (localAliceStartTr tr₁ a r.bob o) := by
      dsimp only [localAliceStartTr]
      refine noCompOrBreak_append_other ?_ _ rfl
      refine noCompOrBreak_append_other ?_ _ rfl
      refine noCompOrBreak_append_other ?_ _ rfl
      refine noCompOrBreak_append_pqEv ?_ _ ⟨(fun _ _ h => nomatch h), (fun h => nomatch h)⟩
      refine noCompOrBreak_append_other ?_ _ rfl
      refine noCompOrBreak_append_other ?_ _ rfl
      refine noCompOrBreak_append_other ?_ _ rfl
      refine noCompOrBreak_append_other ?_ _ rfl
      exact noCompOrBreak_append_other hncb₁ _ rfl
    have hik_gt7 : ∀ p s_ik,
        Symbolic.Swarm.COMPOSED.CompInv.IKAt (localAliceStartTr tr₁ a r.bob o) p s_ik →
        MemoInjGt interp S g 7 s_ik := by
      rintro p _ ⟨idx, rfl, hr, hev⟩
      have ⟨_, hk₁⟩ := pqEv_before_localAliceStartTr hpre_inv htr₁_def a r.bob o hev
        (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)
      exact memoInjGt7_setupRandAt_real hwf hcompat (.inl rfl)
        (randAt_before_localAliceStartTr hpre_inv htr₁_def a r.bob o (by omega) hr)
    have hspk_gt7 : ∀ p s_spk,
        Symbolic.Swarm.COMPOSED.CompInv.SPKAt (localAliceStartTr tr₁ a r.bob o) p s_spk →
        MemoInjGt interp S g 7 s_spk := by
      rintro p _ ⟨idx, rfl, hr, _, hev⟩
      have ⟨_, hk₁⟩ := pqEv_before_localAliceStartTr hpre_inv htr₁_def a r.bob o hev
        (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)
      exact memoInjGt7_setupRandAt_real hwf hcompat (.inl rfl)
        (randAt_before_localAliceStartTr hpre_inv htr₁_def a r.bob o (by omega) hr)
    have hpq_gt7 : ∀ p s_pq,
        Symbolic.Swarm.COMPOSED.CompInv.PQAt (localAliceStartTr tr₁ a r.bob o) p s_pq →
        MemoInjGt interp S g 7 s_pq := by
      rintro p _ ⟨idx, rfl, hr, _, hev⟩
      have ⟨_, hk₁⟩ := pqEv_before_localAliceStartTr hpre_inv htr₁_def a r.bob o hev
        (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)
      exact memoInjGt7_setupRandAt_real hwf hcompat (.inr rfl)
        (randAt_before_localAliceStartTr hpre_inv htr₁_def a r.bob o (by omega) hr)
    have had_ev : (localAliceStartTr tr₁ a r.bob o).EventLoggedAt
        (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a r.bob o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) (tr₁.length + 5) := by
      have hp5 := (getEventAt_pq_localAliceStartTr tr₁ a r.bob o).2.2.2.2.2.1
      rw [DY.Trace.getEventAt_eq_1] at hp5
      rw [DY.Trace.EventLoggedAt_eq_1]
      cases hp : ((localAliceStartTr tr₁ a r.bob o).at? (tr₁.length + 5) : Option CompTrace.PQXDHEntry) with
      | none => rw [hp] at hp5; cases hp5
      | some e =>
        rcases e with ⟨ev'⟩
        rw [hp] at hp5; injection hp5 with hev'; subst hev'; rfl
    obtain ⟨_, sA, _, _, hsA_at, hikA_eq, _, _, hbun_ok⟩ :=
      (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hreach_la).aliceDone
        a r.bob o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys (tr₁.length + 5) had_ev
    have hsA_gt7 : MemoInjGt interp S g 7 sA := hik_gt7 a sA hsA_at
    have ho_ikA_gt7 : MemoInjGt interp S g 7 o.ikA := hikA_eq ▸ memoInjGt_dhPk_of_laws hlaws hk7 hsA_gt7
    have hikA_sk_gt7 : MemoInjGt interp S g 7 ikA := memoInjGt_of_dhPk ho_ikA_gt7
    have ⟨ho_ikB_gt7, ho_spk_gt7, ho_pqpk_gt7, ho_pqpk_len⟩ :
        MemoInjGt interp S g 7 o.ikB ∧ MemoInjGt interp S g 7 o.spk ∧
        MemoInjGt interp S g 7 o.pqpk ∧ (gamma interp S g o.pqpk).length = 1568 := by
      rcases hbun_ok with ⟨sB, sS, sQ, hsB, hikB_eq, hsS, hspk_eq, hsQ, hpq_eq⟩ |
          ⟨j, hj, _⟩ | ⟨j, hj, _⟩
      · refine ⟨hikB_eq ▸ memoInjGt_dhPk_of_laws hlaws hk7 (hik_gt7 r.bob sB hsB),
          hspk_eq ▸ memoInjGt_dhPk_of_laws hlaws hk7 (hspk_gt7 r.bob sS hsS),
          hpq_eq ▸ memoInjGt_kemPk (hpq_gt7 r.bob sQ hsQ), ?_⟩
        rw [hpq_eq, pqAt_kemPk_eq_setupPublic_6_pph hwf hpre_inv htr₁_def a o hsQ]
        change (gamma interp S g r.pqpkPubTerm).length = 1568
        rw [hcompat.2.1 r.pqpkPubTerm (by simp)]
        exact hwf.2.2.2.2.1
      · rw [DY.Trace.EventLoggedAt_eq_1] at hj
        exact False.elim ((hncb₂ j _ hj).1 r.bob o.ikB rfl)
      · rw [DY.Trace.EventLoggedAt_eq_1] at hj
        exact False.elim ((hncb₂ j _ hj).2 rfl)
    have hkeys_gt7 :
        MemoInjGt interp S g 7 o.keys.rk ∧
        MemoInjGt interp S g 7 o.keys.ck ∧
        MemoInjGt interp S g 7 o.keys.pqr :=
      memoInjGt_pqxdhKdf_none hk7
        (memoInjGt_agree_real hlaws hk7 ho_spk_gt7 hikA_sk_gt7)
        (memoInjGt_agree_real hlaws hk7 ho_ikB_gt7 hek_gt7)
        (memoInjGt_agree_real hlaws hk7 ho_spk_gt7 hek_gt7)
        (memoInjGt_kemEncap_snd_of_hooks hReal hk7 ho_pqpk_len ho_pqpk_gt7 hent_gt7)
    have htr₃_eq : runTrace r (pre ++ Step.aliceStart a r.bob idS regB hb :: post) =
        runSteps post (localAliceStartTr tr₁ a r.bob o) := by
      unfold runTrace
      rw [runSteps_append_local]
      change runSteps (Step.aliceStart a r.bob idS regB hb :: post) tr₁ = _
      dsimp only [runSteps]
      rw [hnext]
    rw [htr₃_eq]
    set tr₃ := runSteps post (localAliceStartTr tr₁ a r.bob o) with htr₃_def
    have hv_not_send_pt : ∀ w ∈ v, w.kind ≠ .send ∧ w.kind ≠ .pt := by
      intro w hw
      rw [hv_al] at hw
      rcases List.mem_cons.mp hw with rfl | hw1
      · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
      · rcases List.mem_cons.mp hw1 with rfl | hw2
        · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
        · rcases List.mem_append.mp hw2 with hkc | hdhs_w
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkc
            exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
          · rw [List.mem_singleton] at hdhs_w; subst hdhs_w
            exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    intro t ht
    unfold prefixTerms principalTerms at ht
    rcases List.mem_append.mp ht with hprin | hpt
    · rcases List.mem_append.mp hprin with h12 | hsec
      · rcases List.mem_append.mp h12 with hsend | hst
        · obtain ⟨w, hw_f, _⟩ := List.mem_flatMap.mp hsend
          obtain ⟨hw_v, hw_k⟩ := List.mem_filter.mp hw_f
          simp only [beq_iff_eq] at hw_k
          exact False.elim ((hv_not_send_pt w hw_v).1 hw_k)
        · obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst
          unfold storedStates at hls_mem
          obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hls_mem
          unfold ExecTrace.getLocalStateAt at hj
          have hnoTR₁ : NoTRState tr₁ := fun k => by
            rw [htr₁_def, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv k]
            exact noTRState_setupTrace r k
          have hat_tr : (tr₃.at? j : Option CompTrace.TRStEntry) =
              if j = tr₁.length + 8 then some (CompTrace.TRStE a (localAliceStartState tr₁ r.bob o)) else none := by
            rw [htr₃_def, at?_runSteps_invisible (fun _ => rfl) _ hpost_inv j,
              at?_trSt_localAliceStartTr_of_noTRState hnoTR₁ a r.bob o j]
          change ((tr₃.at? j : Option CompTrace.TRStEntry).map (·.st)) = some ls at hj
          rw [hat_tr] at hj
          by_cases hj8 : j = tr₁.length + 8
          · simp only [hj8, ↓reduceIte, Option.map_some, Option.some.injEq] at hj
            subst hj
            exact memoInjGt_localAliceStartState_real tr₁ a r.bob o hlaws hk7
              ho_ikA_gt7 ho_ikB_gt7 ho_spk_gt7 hkeys_gt7.1 hkeys_gt7.2.1 hkeys_gt7.2.2 hdhs_gt7
          · simp only [hj8, ↓reduceIte, Option.map_none] at hj; cases hj
      · unfold storedSecrets at hsec
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hsec
        unfold ExecTrace.getLocalStateAt at hi
        have hat_pq : (tr₃.at? i : Option CompTrace.PQXDHStEntry) = (tr₀.at? i : Option CompTrace.PQXDHStEntry) := by
          rw [htr₃_def, at?_runSteps_invisible (fun _ => rfl) _ hpost_inv i,
            (at?_pqSt_localAliceStartTr tr₁ a r.bob o i).2,
            htr₁_def, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv i]
        change (((tr₃.at? i : Option CompTrace.PQXDHStEntry).map (·.st)).map DY.Comparse.serialize) = some t at hi
        rw [hat_pq] at hi
        rcases hat₀ : (tr₀.at? i : Option CompTrace.PQXDHStEntry) with _ | ⟨⟨p, st⟩⟩
        · simp [hat₀] at hi
        · simp only [hat₀, Option.map_some, Option.some.injEq] at hi
          subst hi
          have hkind := (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable tr₀ hreach₀).stOK
            p st i hat₀
          apply memoInjGt_serialize_local_pqxdh
          rcases st with ⟨kind, sk⟩
          cases kind
          · obtain ⟨idx, rfl, hr, _⟩ := hkind
            exact memoInjGt7_setupRandAt_real hwf hcompat (.inl rfl) hr
          · obtain ⟨idx, rfl, hr, _⟩ := hkind
            exact memoInjGt7_setupRandAt_real hwf hcompat (.inl rfl) hr
          · obtain ⟨idx, rfl, hr, _⟩ := hkind
            exact memoInjGt7_setupRandAt_real hwf hcompat (.inr rfl) hr
          · obtain ⟨idx, rfl, hr, _⟩ := hkind
            exact memoInjGt7_setupRandAt_real hwf hcompat (.inl rfl) hr
    · unfold plaintextTerms at hpt
      obtain ⟨w, hw_f, _⟩ := List.mem_flatMap.mp hpt
      obtain ⟨hw_v, hw_k⟩ := List.mem_filter.mp hw_f
      simp only [beq_iff_eq] at hw_k
      exact False.elim ((hv_not_send_pt w hw_v).2 hw_k)
  | _ => rw [hs_eq] at hfits; cases hfits

/-- Split 1 (`ev1`, `"first"`, 5B `.send`): refuted under `ExternContractsHoldCli` and
`RealPrimsMatch`. -/
theorem not_nextEventCollides_ev1_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0] ev1 := by
  intro hcol
  have hcmd : ev1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
  unfold NextEventCollides at hcol
  rw [hcmd] at hcol
  dsimp only at hcol
  set tr := runTrace r ss
  have hrand : gamma' interp S g (randTerm tr.length 32) =
      { bytes := g.σ tr.length 32, shape := randTerm tr.length 32,
        memo := [(randTerm tr.length 32, randTerm tr.length 32, g.σ tr.length 32)] } :=
    gamma'_randTerm interp S g tr.length 32 (by decide)
  have hσ_ev1 : g.σ tr.length 32 = ev1.input := by
    have hbme := hcol.1.2
    dsimp only [ptEntryAt, List.map_cons, List.map_nil] at hbme
    change [(gamma' interp S g (randTerm tr.length 32)).bytes] = [ev1.input] at hbme
    rw [hrand] at hbme
    injection hbme with hhead _
  have hmc := hcol.2 g ⟨rfl, vis, hex⟩
  dsimp only [ptEntryAt] at hmc
  obtain ⟨x₁, hx₁, x₂, hx₂, hsh_ne, _, hpts₁, _, hbytes_eq⟩ := hmc
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand, List.mem_singleton] at hx₁
  subst hx₁
  have hx₁_pts : randTerm tr.length 32 ∈ plaintextTerms vis ++ [randTerm tr.length 32] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨_, hinj₂, _⟩ := hpts₁ hx₁_pts
  rcases List.mem_append.mp hx₂ with hx₂_pfx | hx₂_new
  · obtain ⟨t, ht_mem, hx₂_mem⟩ := List.mem_flatMap.mp hx₂_pfx
    have hgt : 7 < x₂.2.2.length :=
      prefixTerms_memoInjGt7_ev0_real hc hReal hwf hex t ht_mem x₂ hx₂_mem hinj₂
    have hlen5 : x₂.2.2.length = 5 := by
      rw [← hbytes_eq, hσ_ev1, ev1_input_len]
    omega
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand, List.mem_singleton] at hx₂_new
    subst hx₂_new
    exact hsh_ne rfl

/-- Every `prefixTerms` term after `[.run ev0, .run ev1]` satisfies
`MemoInjGt7Excl interp (plaintextTerms vis) S g`. -/
theorem prefixTerms_memoInjGt7Excl_ev0_ev1_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1]) :
    ∀ t ∈ prefixTerms r (runTrace r ss) vis,
      MemoInjGt7Excl interp (plaintextTerms vis) S g t := by
  have hlaws : ExternCryptoLawsHold interp := hc.1
  have hk7 : 7 < 32 := by decide
  obtain ⟨hcompat, hgwf, ⟨_, hreach₀, hswf, _⟩, hme⟩ := hex
  set tr₀ := setupTrace r
  obtain ⟨pre, s₀, ss₁, v₀, vs₁, hss_eq₀, hvis_eq₀, hpre_inv, hRun₀, hM₁⟩ :=
    matchesEventsAt_run_of_not_rejected_pph no_runRejected_ev0 hme
  obtain ⟨mid, s₁, post, v₁, vs₂, hss₁_eq, hvs₁_eq, hmid_inv, hRun₁, hM₂⟩ :=
    matchesEventsAt_run_of_not_rejected_pph no_runRejected_ev1 hM₁
  have ⟨hpost_inv, hvs₂_nil⟩ : (∀ x ∈ post, x.cls = .invisible) ∧ vs₂ = [] := by
    cases hM₂ with
    | nil hp => exact ⟨hp, rfl⟩
  subst hvs₂_nil
  rw [List.append_nil] at hvs₁_eq
  subst hvs₁_eq hss₁_eq hss_eq₀ hvis_eq₀
  set tr₁ := runSteps pre tr₀ with htr₁_def
  obtain ⟨hswf_pre, hs₀_pre, _, hswf_after₀⟩ := stepsWF_split pre (s₀ :: mid ++ s₁ :: post) tr₀ hswf
  obtain ⟨hswf_mid, hs₁_pre, hs₁_lok, _⟩ := stepsWF_split mid (s₁ :: post) (s₀.next tr₁) hswf_after₀
  have hreach₁ : tr₁.Reachable reachability := reachable_of_stepsWF pre hreach₀ hswf_pre
  have hreach_s₀ : (s₀.next tr₁).Reachable reachability :=
    DY.Trace.Reachable.Step s₀.toInput hs₀_pre hreach₁
  obtain ⟨_, _, hfits₀, hpeer₀, hok₀, _, hv₀_eq, inp₀, drs₀, outs₀, hv₀_split, hinp₀, _⟩ := hRun₀
  have ⟨addr₀, pth₀, hcmd₀⟩ : ∃ addr pth, ev0.cmd = .init addr pth := ⟨_, _, rfl⟩
  rw [hcmd₀] at hfits₀
  cases hs₀_eq : s₀ with
  | aliceStart a b idS regB hb =>
    rw [hs₀_eq] at hpeer₀ hok₀ hv₀_eq hreach_s₀ hswf_mid hs₁_pre hs₁_lok hRun₁
    have hb_eq : b = r.bob := hpeer₀
    subst hb_eq
    obtain ⟨ikA, ikB, spk, spkSig, pqpk, pqpkSig, opk,
      hspk, hspkSig, hpq, hpqSig, hopk, hnext₀⟩ := aliceStart_ok_eq_localAliceStartTr hok₀
    set o₀ := CompTrace.aliceOut tr₁ ikA ikB spk pqpk opk
    have hreach_la : (localAliceStartTr tr₁ a r.bob o₀).Reachable reachability := by
      rwa [← hnext₀]
    dsimp only [stepView] at hv₀_eq
    rw [ite_eq_left_iff.mpr (fun h => absurd hok₀ h), hnext₀,
      exposures_localAliceStartTr, List.append_nil] at hv₀_eq
    have hopk_none : opk = none := by
      rcases hopk with ⟨_, hopk_n⟩ | ⟨idx, u, hhb_s, _, hu⟩
      · exact hopk_n
      · exfalso
        have hv_al := hv₀_eq.trans (aliceVis_localAliceStartTr tr₁ a r.bob o₀ hb)
        rw [hv₀_split] at hv_al
        injection hv_al with hinp_eq _
        have hkind₀ : inputKind ev0 = .recv := rfl
        rw [hkind₀, hinp_eq] at hinp₀
        have hrec5 : received tr₁ ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList) =
            [spk, spkSig, pqpk, pqpkSig, u] := by
          rw [hhb_s]
          change received tr₁ [hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig, idx] = [spk, spkSig, pqpk, pqpkSig, u]
          simp only [received, List.filterMap_cons, List.filterMap_nil,
            getMessageSentAt_of_netMsgAt hspk, getMessageSentAt_of_netMsgAt hspkSig,
            getMessageSentAt_of_netMsgAt hpq, getMessageSentAt_of_netMsgAt hpqSig,
            getMessageSentAt_of_netMsgAt hu]
        have hbm := hinp₀.2
        dsimp only at hbm
        rw [hrec5] at hbm
        exact ev0_input_getElem4_ne_one hbm.2.1
    subst hopk_none
    set o := CompTrace.aliceOut tr₁ ikA ikB spk pqpk none
    have hv₀_al : v₀ =
        { kind := .recv, terms := received tr₁ ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList),
          layout := .bundle, anchor := none } ::
        rngEntry (randTerm tr₁.length 32) ::
        (kyberCoinEntries (randTerm (tr₁.length + 1) 32) ++
          [{ rngEntry (randTerm (tr₁.length + 2) 32) with anchor := some (tr₁.length + 5) }]) :=
      hv₀_eq.trans (aliceVis_localAliceStartTr tr₁ a r.bob o hb)
    have hmem_ek : rngEntry (randTerm tr₁.length 32) ∈ v₀ ++ vs₁ := by
      apply List.mem_append_left; rw [hv₀_al]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hek_gt7 : MemoInjGt interp S g 7 (randTerm tr₁.length 32) := by
      have hlen := hgwf.1 _ hmem_ek rfl tr₁.length 32 (by decide) (List.mem_singleton.mpr rfl)
      exact memoInjGt_randTerm (.inr (by omega))
    have hmem_ent : (⟨.rng, [randTerm (tr₁.length + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈ v₀ ++ vs₁ := by
      apply List.mem_append_left; rw [hv₀_al]
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
      unfold kyberCoinEntries
      exact List.mem_map.mpr ⟨0, by decide, rfl⟩
    have hent_gt7 : MemoInjGt interp S g 7 (randTerm (tr₁.length + 1) 32) := by
      have hlen := hgwf.1 _ hmem_ent rfl (tr₁.length + 1) 32 (by decide) (List.mem_singleton.mpr rfl)
      exact memoInjGt_randTerm (.inr (by omega))
    have hmem_dhs : ({ rngEntry (randTerm (tr₁.length + 2) 32) with anchor := some (tr₁.length + 5) } : VisEntry) ∈ v₀ ++ vs₁ := by
      apply List.mem_append_left; rw [hv₀_al]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
    have hdhs_gt7 : MemoInjGt interp S g 7 (randTerm (tr₁.length + 2) 32) := by
      have hlen := hgwf.1 _ hmem_dhs rfl (tr₁.length + 2) 32 (by decide) (List.mem_singleton.mpr rfl)
      exact memoInjGt_randTerm (.inr (by omega))
    have hncb₁ : NoCompOrBreak tr₁ := by
      intro j ev hat
      rw [htr₁_def, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv j] at hat
      exact noCompOrBreak_setupTrace r j ev hat
    have hncb₂ : NoCompOrBreak (localAliceStartTr tr₁ a r.bob o) := by
      dsimp only [localAliceStartTr]
      refine noCompOrBreak_append_other ?_ _ rfl
      refine noCompOrBreak_append_other ?_ _ rfl
      refine noCompOrBreak_append_other ?_ _ rfl
      refine noCompOrBreak_append_pqEv ?_ _ ⟨(fun _ _ h => nomatch h), (fun h => nomatch h)⟩
      refine noCompOrBreak_append_other ?_ _ rfl
      refine noCompOrBreak_append_other ?_ _ rfl
      refine noCompOrBreak_append_other ?_ _ rfl
      refine noCompOrBreak_append_other ?_ _ rfl
      exact noCompOrBreak_append_other hncb₁ _ rfl
    have hik_gt7 : ∀ p s_ik,
        Symbolic.Swarm.COMPOSED.CompInv.IKAt (localAliceStartTr tr₁ a r.bob o) p s_ik →
        MemoInjGt interp S g 7 s_ik := by
      rintro p _ ⟨idx, rfl, hr, hev⟩
      have ⟨_, hk₁⟩ := pqEv_before_localAliceStartTr hpre_inv htr₁_def a r.bob o hev
        (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)
      exact memoInjGt7_setupRandAt_real hwf hcompat (.inl rfl)
        (randAt_before_localAliceStartTr hpre_inv htr₁_def a r.bob o (by omega) hr)
    have hspk_gt7 : ∀ p s_spk,
        Symbolic.Swarm.COMPOSED.CompInv.SPKAt (localAliceStartTr tr₁ a r.bob o) p s_spk →
        MemoInjGt interp S g 7 s_spk := by
      rintro p _ ⟨idx, rfl, hr, _, hev⟩
      have ⟨_, hk₁⟩ := pqEv_before_localAliceStartTr hpre_inv htr₁_def a r.bob o hev
        (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)
      exact memoInjGt7_setupRandAt_real hwf hcompat (.inl rfl)
        (randAt_before_localAliceStartTr hpre_inv htr₁_def a r.bob o (by omega) hr)
    have hpq_gt7 : ∀ p s_pq,
        Symbolic.Swarm.COMPOSED.CompInv.PQAt (localAliceStartTr tr₁ a r.bob o) p s_pq →
        MemoInjGt interp S g 7 s_pq := by
      rintro p _ ⟨idx, rfl, hr, _, hev⟩
      have ⟨_, hk₁⟩ := pqEv_before_localAliceStartTr hpre_inv htr₁_def a r.bob o hev
        (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)
      exact memoInjGt7_setupRandAt_real hwf hcompat (.inr rfl)
        (randAt_before_localAliceStartTr hpre_inv htr₁_def a r.bob o (by omega) hr)
    have had_ev : (localAliceStartTr tr₁ a r.bob o).EventLoggedAt
        (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a r.bob o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) (tr₁.length + 5) := by
      have hp5 := (getEventAt_pq_localAliceStartTr tr₁ a r.bob o).2.2.2.2.2.1
      rw [DY.Trace.getEventAt_eq_1] at hp5
      rw [DY.Trace.EventLoggedAt_eq_1]
      cases hp : ((localAliceStartTr tr₁ a r.bob o).at? (tr₁.length + 5) : Option CompTrace.PQXDHEntry) with
      | none => rw [hp] at hp5; cases hp5
      | some e =>
        rcases e with ⟨ev'⟩
        rw [hp] at hp5; injection hp5 with hev'; subst hev'; rfl
    obtain ⟨_, sA, _, _, hsA_at, hikA_eq, _, _, hbun_ok⟩ :=
      (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hreach_la).aliceDone
        a r.bob o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys (tr₁.length + 5) had_ev
    have hsA_gt7 : MemoInjGt interp S g 7 sA := hik_gt7 a sA hsA_at
    have ho_ikA_gt7 : MemoInjGt interp S g 7 o.ikA := hikA_eq ▸ memoInjGt_dhPk_of_laws hlaws hk7 hsA_gt7
    have hikA_sk_gt7 : MemoInjGt interp S g 7 ikA := memoInjGt_of_dhPk ho_ikA_gt7
    have ⟨ho_ikB_gt7, ho_spk_gt7, ho_pqpk_gt7, ho_pqpk_len⟩ :
        MemoInjGt interp S g 7 o.ikB ∧ MemoInjGt interp S g 7 o.spk ∧
        MemoInjGt interp S g 7 o.pqpk ∧ (gamma interp S g o.pqpk).length = 1568 := by
      rcases hbun_ok with ⟨sB, sS, sQ, hsB, hikB_eq, hsS, hspk_eq, hsQ, hpq_eq⟩ |
          ⟨j, hj, _⟩ | ⟨j, hj, _⟩
      · refine ⟨hikB_eq ▸ memoInjGt_dhPk_of_laws hlaws hk7 (hik_gt7 r.bob sB hsB),
          hspk_eq ▸ memoInjGt_dhPk_of_laws hlaws hk7 (hspk_gt7 r.bob sS hsS),
          hpq_eq ▸ memoInjGt_kemPk (hpq_gt7 r.bob sQ hsQ), ?_⟩
        rw [hpq_eq, pqAt_kemPk_eq_setupPublic_6_pph hwf hpre_inv htr₁_def a o hsQ]
        change (gamma interp S g r.pqpkPubTerm).length = 1568
        rw [hcompat.2.1 r.pqpkPubTerm (by simp)]
        exact hwf.2.2.2.2.1
      · rw [DY.Trace.EventLoggedAt_eq_1] at hj
        exact False.elim ((hncb₂ j _ hj).1 r.bob o.ikB rfl)
      · rw [DY.Trace.EventLoggedAt_eq_1] at hj
        exact False.elim ((hncb₂ j _ hj).2 rfl)
    have hkeys_gt7 :
        MemoInjGt interp S g 7 o.keys.rk ∧
        MemoInjGt interp S g 7 o.keys.ck ∧
        MemoInjGt interp S g 7 o.keys.pqr :=
      memoInjGt_pqxdhKdf_none hk7
        (memoInjGt_agree_real hlaws hk7 ho_spk_gt7 hikA_sk_gt7)
        (memoInjGt_agree_real hlaws hk7 ho_ikB_gt7 hek_gt7)
        (memoInjGt_agree_real hlaws hk7 ho_spk_gt7 hek_gt7)
        (memoInjGt_kemEncap_snd_of_hooks hReal hk7 ho_pqpk_len ho_pqpk_gt7 hent_gt7)
    rw [hnext₀] at hs₁_pre hs₁_lok hRun₁
    set tr₂ := runSteps mid (localAliceStartTr tr₁ a r.bob o) with htr₂_def
    obtain ⟨_, _, hfits₁, _, hok₁, _, hv₁_eq, inp₁, drs₁, outs₁, hv₁_split, hinp₁, _⟩ := hRun₁
    have ⟨addr₁, hcmd₁⟩ : ∃ addr, ev1.cmd = .send addr := ⟨_, rfl⟩
    rw [hcmd₁] at hfits₁
    cases hs₁_eq : s₁ with
    | messageEncryptAbort me₁ stIdx₁ =>
      rw [hs₁_eq] at hok₁
      have habort_eq : (Step.messageEncryptAbort me₁ stIdx₁).ok tr₂ =
          ((DY.Libsignal.TripleRatchet.messageEncryptAbort me₁ stIdx₁).run tr₂).1.isSome :=
        stepIn_ok DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me₁, stIdx₁) tr₂
      rw [habort_eq] at hok₁
      unfold DY.Libsignal.TripleRatchet.messageEncryptAbort at hok₁
      obtain ⟨_, _, h1, _⟩ := run_bind_isSome hok₁
      obtain ⟨_, _, h2, _⟩ := run_bind_isSome h1
      rw [DY.Traceful.run_failure] at h2; cases h2
    | messageEncrypt me₁ stIdx₁ cl₀ pqIdx₁ =>
      rw [hs₁_eq] at hok₁ hs₁_lok hv₁_eq
      obtain ⟨st₁, hst₁_at, hcl₀, hnext₁⟩ := messageEncrypt_ok_eq_localEncTr hok₁ hs₁_lok
      have hnoTR₁ : NoTRState tr₁ := fun k => by
        rw [htr₁_def, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv k]
        exact noTRState_setupTrace r k
      have hat_tr₂ : ∀ j, (tr₂.at? j : Option CompTrace.TRStEntry) =
          if j = tr₁.length + 8 then some (CompTrace.TRStE a (localAliceStartState tr₁ r.bob o)) else none := by
        intro j
        rw [htr₂_def, at?_runSteps_invisible (fun _ => rfl) _ hmid_inv j,
          at?_trSt_localAliceStartTr_of_noTRState hnoTR₁ a r.bob o j]
      rw [hat_tr₂ stIdx₁] at hst₁_at
      have hstIdx₁_eq : stIdx₁ = tr₁.length + 8 := by
        by_contra hne; simp [hne] at hst₁_at
      rw [hstIdx₁_eq] at hst₁_at
      simp only [↓reduceIte, Option.some.injEq] at hst₁_at
      cases hst₁_at
      set stA₀ := localAliceStartState tr₁ r.bob o
      set m₁ := randTerm tr₂.length 32
      set coins₁ := randTerm (tr₂.length + 1) cl₀
      set pqSalt₁ := (DY.Spqr.spqrSend stA₀.spqr coins₁).2.1
      dsimp only [stepView] at hv₁_eq
      rw [ite_eq_left_iff.mpr (fun h => absurd hok₁ h), hnext₁,
        exposures_localEncTr, List.append_nil, newRandoms_localEncTr] at hv₁_eq
      let excl : List DY.Bytes := plaintextTerms (v₀ ++ vs₁)
      have ho_ct_ex : MemoInjGt7Excl interp excl S g o.ct :=
        memoInjGt7Excl_of_gt
          (memoInjGt_kemEncap_fst_real hReal (by decide : 7 < 1568) ho_pqpk_len ho_pqpk_gt7 hent_gt7)
      have ho_ek_ex : MemoInjGt7Excl interp excl S g o.ek :=
        memoInjGt7Excl_of_gt (memoInjGt_dhPk_of_laws hlaws hk7 hek_gt7)
      have hm₁_ex : MemoInjGt7Excl interp excl S g m₁ := by
        refine memoInjGt7Excl_randTerm (.inr (.inl ?_))
        unfold excl plaintextTerms
        refine List.mem_flatMap.mpr ⟨⟨.pt, [m₁], .single, none⟩, ?_, List.mem_singleton.mpr rfl⟩
        refine List.mem_filter.mpr ⟨?_, rfl⟩
        apply List.mem_append_right
        rw [hv₁_eq]
        exact List.mem_append_left _ List.mem_cons_self
      have hcoins₁_ex : MemoInjGt7Excl interp excl S g coins₁ := by
        change MemoInjGt7Excl interp excl S g (randTerm (tr₂.length + 1) cl₀)
        rcases hcl₀ with rfl | rfl | rfl
        · exact memoInjGt7Excl_randTerm (.inl rfl)
        · have hmem_c : rngEntry (randTerm (tr₂.length + 1) 32) ∈ v₀ ++ vs₁ := by
            apply List.mem_append_right; rw [hv₁_eq]
            dsimp only [encDraws, List.filter_cons, List.filter_nil]
            exact List.mem_append_left _ (List.mem_cons_of_mem _ (by simp))
          have hlen := hgwf.1 (rngEntry (randTerm (tr₂.length + 1) 32)) hmem_c rfl (tr₂.length + 1) 32 (by decide) (by simp [rngEntry])
          exact memoInjGt7Excl_randTerm (.inr (.inr (by omega)))
        · have hmem_c : rngEntry (randTerm (tr₂.length + 1) 64) ∈ v₀ ++ vs₁ := by
            apply List.mem_append_right; rw [hv₁_eq]
            dsimp only [encDraws, List.filter_cons, List.filter_nil]
            exact List.mem_append_left _ (List.mem_cons_of_mem _ (by simp))
          have hlen := hgwf.1 (rngEntry (randTerm (tr₂.length + 1) 64)) hmem_c rfl (tr₂.length + 1) 64 (by decide) (by simp [rngEntry])
          exact memoInjGt7Excl_randTerm (.inr (.inr (by omega)))
      have hcc := memoInjGt_createChain_real hlaws hk7 hkeys_gt7.1 ho_spk_gt7 hdhs_gt7
      have hmyIk_ex : MemoInjGt7Excl interp excl S g stA₀.myIk :=
        memoInjGt7Excl_of_gt (memoInjGt_serializedIk ho_ikA_gt7)
      have hpeerIk_ex : MemoInjGt7Excl interp excl S g stA₀.peerIk :=
        memoInjGt7Excl_of_gt (memoInjGt_serializedIk ho_ikB_gt7)
      have hrk_ex : MemoInjGt7Excl interp excl S g stA₀.rk := memoInjGt7Excl_of_gt hcc.1
      have hdhs_ex : MemoInjGt7Excl interp excl S g stA₀.dhs := memoInjGt7Excl_of_gt hdhs_gt7
      have hdhs_pk_ex : MemoInjGt7Excl interp excl S g (DY.DiffieHellman.dhPk stA₀.dhs) :=
        memoInjGt7Excl_of_gt (memoInjGt_dhPk_of_laws hlaws hk7 hdhs_gt7)
      have hcks_ex : MemoInjGt7Excl interp excl S g stA₀.cks := memoInjGt7Excl_of_gt hcc.2
      have hsid_ex : MemoInjGt7Excl interp excl S g stA₀.sid :=
        memoInjGt7Excl_of_gt (memoInjGt_concat (memoInjGt_dhPk_of_laws hlaws hk7 hdhs_gt7) hkeys_gt7.1)
      have hspqr₀_ex : MemoInjGt7Excl interp excl S g stA₀.spqr :=
        memoInjGt7Excl_of_gt (memoInjGt_spqrInit hkeys_gt7.2.2 (memoInjGt_lit interp S g 7 _))
      have hspqr₁ := memoInjGt7Excl_spqrSend hspqr₀_ex hcoins₁_ex
      have hck1_ex : MemoInjGt7Excl interp excl S g (DY.Libsignal.TripleRatchet.kdfCk stA₀.cks).1 :=
        memoInjGt7Excl_hmac hcks_ex (memoInjGt7Excl_lit interp S g _)
      have hseed1_ex : MemoInjGt7Excl interp excl S g (DY.Libsignal.TripleRatchet.kdfCk stA₀.cks).2 :=
        memoInjGt7Excl_hmac hcks_ex (memoInjGt7Excl_lit interp S g _)
      have hstA₁_ser_ex : MemoInjGt7Excl interp excl S g (DY.Comparse.serialize
          (⟨a, localEncState stA₀ coins₁⟩ : DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) := by
        refine memoInjGt7Excl_serialize_local_tr hmyIk_ex hpeerIk_ex hrk_ex hdhs_ex
          hck1_ex hsid_ex hspqr₁.1 (fun d hd => ?_)
        simp only [localEncState] at hd
        rcases List.mem_singleton.mp hd with rfl
        exact ⟨memoInjGt7Excl_of_gt ho_spk_gt7, memoInjGt7Excl_of_gt hkeys_gt7.2.1⟩
      have hmsg₁_ex : MemoInjGt7Excl interp excl S g (localEncMsg stA₀ coins₁ pqSalt₁ m₁) := by
        unfold localEncMsg
        dsimp only
        have hprk := memoInjGt7Excl_hmac hspqr₁.2.1 hseed1_ex
        have hinfo : MemoInjGt7Excl interp excl S g (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") :=
          memoInjGt7Excl_lit interp S g _
        have hck_len : (gamma interp S g
            (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt₁ (DY.Libsignal.TripleRatchet.kdfCk stA₀.cks).2).cipherKey).length = 32 :=
          gamma_hmac_bytes_len_real interp S g _ _
        have hiv_len : 16 ≤ (gamma interp S g
            (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt₁ (DY.Libsignal.TripleRatchet.kdfCk stA₀.cks).2).iv).length := by
          have h32 : (gamma interp S g
              (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt₁ (DY.Libsignal.TripleRatchet.kdfCk stA₀.cks).2).iv).length = 32 :=
            gamma_hmac_bytes_len_real interp S g _ _
          omega
        have hwire := memoInjGt7Excl_trHonestWireMsg (ns := stA₀.ns) (pn := stA₀.pn) hdhs_pk_ex
          (memoInjGt7Excl_symEnc_real hReal hck_len hiv_len
            (memoInjGt7Excl_hkdfBlock1 hprk hinfo)
            (memoInjGt7Excl_hkdfBlock3 hprk hinfo) hm₁_ex)
          hspqr₁.2.2
        exact memoInjGt7Excl_concat hwire
          (memoInjGt7Excl_computeMac (memoInjGt7Excl_hkdfBlock2 hprk hinfo) hmyIk_ex hpeerIk_ex hwire)
      have htr₄_eq : runTrace r (pre ++ Step.aliceStart a r.bob idS regB hb ::
          (mid ++ Step.messageEncrypt a stIdx₁ cl₀ pqIdx₁ :: post)) =
          runSteps post (localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁) := by
        unfold runTrace
        rw [runSteps_append_local]
        change runSteps (Step.aliceStart a r.bob idS regB hb ::
          (mid ++ Step.messageEncrypt a stIdx₁ cl₀ pqIdx₁ :: post)) tr₁ = _
        dsimp only [runSteps]
        rw [hnext₀, runSteps_append_local]
        change runSteps (Step.messageEncrypt a stIdx₁ cl₀ pqIdx₁ :: post) tr₂ = _
        dsimp only [runSteps]
        rw [hnext₁]
      rw [htr₄_eq]
      set tr₄ := runSteps post (localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁) with htr₄_def
      have hv₀_not_send_pt : ∀ w ∈ v₀, w.kind ≠ .send ∧ w.kind ≠ .pt := by
        intro w hw
        rw [hv₀_al] at hw
        rcases List.mem_cons.mp hw with rfl | hw1
        · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
        · rcases List.mem_cons.mp hw1 with rfl | hw2
          · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
          · rcases List.mem_append.mp hw2 with hkc | hdhs_w
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkc
              exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
            · rw [List.mem_singleton] at hdhs_w; subst hdhs_w
              exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
      intro t ht
      unfold prefixTerms principalTerms at ht
      rcases List.mem_append.mp ht with hprin | hpt
      · rcases List.mem_append.mp hprin with h12 | hsec
        · rcases List.mem_append.mp h12 with hsend | hst
          · obtain ⟨w, hw_f, ht_w⟩ := List.mem_flatMap.mp hsend
            obtain ⟨hw_v, hw_k⟩ := List.mem_filter.mp hw_f
            simp only [beq_iff_eq] at hw_k
            rcases List.mem_append.mp hw_v with hw₀ | hw₁
            · exact False.elim ((hv₀_not_send_pt w hw₀).1 hw_k)
            · rw [hv₁_eq] at hw₁
              rcases List.mem_append.mp hw₁ with hw_dr | hw_se
              · dsimp only [encDraws] at hw_dr
                rcases List.mem_cons.mp hw_dr with rfl | hw_rng
                · cases hw_k
                · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw_rng
                  cases hw_k
              · unfold encSendEntry at hw_se
                rw [lastSent_localEncTr] at hw_se
                rw [runWrapped_ev1_fast] at hw_se
                dsimp only at hw_se
                rcases hpp : pendingPreKey tr₂ stIdx₁ with _ | ⟨ek_p, ct_p⟩ <;>
                  simp only [hpp] at hw_se
                · cases hw_se
                · rcases List.mem_singleton.mp hw_se with rfl
                  have ⟨hek_p, hct_p⟩ := pendingPreKey_tr2_memoInjGt7Excl hpre_inv hmid_inv
                    htr₁_def a o htr₂_def ho_ek_ex ho_ct_ex hpp
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_w
                  rcases ht_w with rfl | rfl | rfl
                  · exact hek_p
                  · exact hct_p
                  · exact hmsg₁_ex
          · obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst
            unfold storedStates at hls_mem
            obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hls_mem
            unfold ExecTrace.getLocalStateAt at hj
            change ((tr₄.at? j : Option CompTrace.TRStEntry).map (·.st)) = some ls at hj
            rw [htr₄_def, at?_runSteps_invisible (fun _ => rfl) _ hpost_inv j] at hj
            by_cases hj_lt : j < tr₂.length
            · have hat_lt : ((localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).at? j : Option CompTrace.TRStEntry) =
                  (tr₂.at? j : Option CompTrace.TRStEntry) := by
                dsimp only [localEncTr]
                rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
                  Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
                  Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
                  Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
                  Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
                  Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
                  Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ hj_lt]
              rw [hat_lt, hat_tr₂ j] at hj
              by_cases hj8 : j = tr₁.length + 8
              · simp only [hj8, ↓reduceIte, Option.map_some, Option.some.injEq] at hj
                subst hj
                exact memoInjGt7Excl_of_gt (memoInjGt_localAliceStartState_real tr₁ a r.bob o hlaws hk7
                  ho_ikA_gt7 ho_ikB_gt7 ho_spk_gt7 hkeys_gt7.1 hkeys_gt7.2.1 hkeys_gt7.2.2 hdhs_gt7)
              · simp only [hj8, ↓reduceIte, Option.map_none] at hj; cases hj
            · by_cases hj5 : j = tr₂.length + 5
              · subst hj5
                have hat5 : ((localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).at? (tr₂.length + 5) : Option CompTrace.TRStEntry) =
                    some (CompTrace.TRStE a (localEncState stA₀ coins₁)) := by
                  dsimp only [localEncTr]
                  rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega),
                    at?_append_eq_of_eq _ _ (by simp only [length_append_entry])]
                  rfl
                rw [hat5] at hj
                simp only [Option.map_some, Option.some.injEq] at hj
                subst hj
                exact hstA₁_ser_ex
              · have hlen_enc : (localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).length = tr₂.length + 7 := by
                  dsimp only [localEncTr]; simp only [length_append_entry]
                by_cases hj_ge7 : tr₂.length + 7 ≤ j
                · rw [Symbolic.Swarm.CREF.at?_ge_length _ (by omega)] at hj; simp at hj
                · have hcases : j = tr₂.length ∨ j = tr₂.length + 1 ∨ j = tr₂.length + 2 ∨
                      j = tr₂.length + 3 ∨ j = tr₂.length + 4 ∨ j = tr₂.length + 6 := by omega
                  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
                  · have h0 : ((localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).at? tr₂.length : Option CompTrace.TRStEntry) = none := by
                      dsimp only [localEncTr]
                      repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
                      rw [at?_append_eq_of_eq _ _ rfl]
                      rfl
                    rw [h0] at hj; simp at hj
                  · have h1 : ((localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).at? (tr₂.length + 1) : Option CompTrace.TRStEntry) = none := by
                      dsimp only [localEncTr]
                      repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
                      rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry])]
                      rfl
                    rw [h1] at hj; simp at hj
                  · have h2 : ((localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).at? (tr₂.length + 2) : Option CompTrace.TRStEntry) = none := by
                      dsimp only [localEncTr]
                      repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
                      rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry])]
                      rfl
                    rw [h2] at hj; simp at hj
                  · have h3 : ((localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).at? (tr₂.length + 3) : Option CompTrace.TRStEntry) = none := by
                      dsimp only [localEncTr]
                      repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
                      rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry])]
                      rfl
                    rw [h3] at hj; simp at hj
                  · have h4 : ((localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).at? (tr₂.length + 4) : Option CompTrace.TRStEntry) = none := by
                      dsimp only [localEncTr]
                      repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
                      rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry])]
                      rfl
                    rw [h4] at hj; simp at hj
                  · have h6 : ((localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).at? (tr₂.length + 6) : Option CompTrace.TRStEntry) = none := by
                      dsimp only [localEncTr]
                      rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry])]
                      rfl
                    rw [h6] at hj; simp at hj
        · unfold storedSecrets at hsec
          obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hsec
          unfold ExecTrace.getLocalStateAt at hi
          have hat_pq_enc : ((localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).at? i : Option CompTrace.PQXDHStEntry) =
              (tr₂.at? i : Option CompTrace.PQXDHStEntry) := by
            dsimp only [localEncTr]
            rw [at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl,
              at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl, at?_append_other_eq _ _ rfl,
              at?_append_other_eq _ _ rfl]
          have hat_pq : (tr₄.at? i : Option CompTrace.PQXDHStEntry) = (tr₀.at? i : Option CompTrace.PQXDHStEntry) := by
            rw [htr₄_def, at?_runSteps_invisible (fun _ => rfl) _ hpost_inv i, hat_pq_enc,
              htr₂_def, at?_runSteps_invisible (fun _ => rfl) _ hmid_inv i,
              (at?_pqSt_localAliceStartTr tr₁ a r.bob o i).2,
              htr₁_def, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv i]
          change (((tr₄.at? i : Option CompTrace.PQXDHStEntry).map (·.st)).map DY.Comparse.serialize) = some t at hi
          rw [hat_pq] at hi
          rcases hat₀ : (tr₀.at? i : Option CompTrace.PQXDHStEntry) with _ | ⟨⟨p, st⟩⟩
          · simp [hat₀] at hi
          · simp only [hat₀, Option.map_some, Option.some.injEq] at hi
            subst hi
            have hkind := (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable tr₀ hreach₀).stOK
              p st i hat₀
            apply memoInjGt7Excl_of_gt
            apply memoInjGt_serialize_local_pqxdh
            rcases st with ⟨kind, sk⟩
            cases kind
            · obtain ⟨idx, rfl, hr, _⟩ := hkind
              exact memoInjGt7_setupRandAt_real hwf hcompat (.inl rfl) hr
            · obtain ⟨idx, rfl, hr, _⟩ := hkind
              exact memoInjGt7_setupRandAt_real hwf hcompat (.inl rfl) hr
            · obtain ⟨idx, rfl, hr, _⟩ := hkind
              exact memoInjGt7_setupRandAt_real hwf hcompat (.inr rfl) hr
            · obtain ⟨idx, rfl, hr, _⟩ := hkind
              exact memoInjGt7_setupRandAt_real hwf hcompat (.inl rfl) hr
      · unfold plaintextTerms at hpt
        obtain ⟨w, hw_f, ht_w⟩ := List.mem_flatMap.mp hpt
        obtain ⟨hw_v, hw_k⟩ := List.mem_filter.mp hw_f
        simp only [beq_iff_eq] at hw_k
        rcases List.mem_append.mp hw_v with hw₀ | hw₁
        · exact False.elim ((hv₀_not_send_pt w hw₀).2 hw_k)
        · rw [hv₁_eq] at hw₁
          rcases List.mem_append.mp hw₁ with hw_dr | hw_se
          · dsimp only [encDraws] at hw_dr
            rcases List.mem_cons.mp hw_dr with rfl | hw_rng
            · rcases List.mem_singleton.mp ht_w with rfl
              exact hm₁_ex
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw_rng
              cases hw_k
          · unfold encSendEntry at hw_se
            rw [lastSent_localEncTr] at hw_se
            rw [runWrapped_ev1_fast] at hw_se
            dsimp only at hw_se
            rcases hpp : pendingPreKey tr₂ stIdx₁ with _ | ⟨_, _⟩ <;>
              simp only [hpp] at hw_se
            · cases hw_se
            · rcases List.mem_singleton.mp hw_se with rfl; cases hw_k
    | _ => rw [hs₁_eq] at hfits₁; cases hfits₁
  | _ => rw [hs₀_eq] at hfits₀; cases hfits₀

/-- Split 2 (`ev2`, `"second"`, 6B `.send`): refuted under `ExternContractsHoldCli` and
`RealPrimsMatch`. -/
theorem not_nextEventCollides_ev2_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0, .run ev1] ev2 := by
  intro hcol
  have hcmd : ev2.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
  unfold NextEventCollides at hcol
  rw [hcmd] at hcol
  dsimp only at hcol
  set tr := runTrace r ss
  have hrand : gamma' interp S g (randTerm tr.length 32) =
      { bytes := g.σ tr.length 32, shape := randTerm tr.length 32,
        memo := [(randTerm tr.length 32, randTerm tr.length 32, g.σ tr.length 32)] } :=
    gamma'_randTerm interp S g tr.length 32 (by decide)
  have hσ_ev2 : g.σ tr.length 32 = ev2.input := by
    have hbme := hcol.1.2
    dsimp only [ptEntryAt, List.map_cons, List.map_nil] at hbme
    change [(gamma' interp S g (randTerm tr.length 32)).bytes] = [ev2.input] at hbme
    rw [hrand] at hbme
    injection hbme with hhead _
  have hmc := hcol.2 g ⟨rfl, vis, hex⟩
  dsimp only [ptEntryAt] at hmc
  obtain ⟨x₁, hx₁, x₂, hx₂, hsh_ne, _, hpts₁, _, hbytes_eq⟩ := hmc
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand, List.mem_singleton] at hx₁
  subst hx₁
  have hx₁_pts : randTerm tr.length 32 ∈ plaintextTerms vis ++ [randTerm tr.length 32] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨hnot_pts₂, hinj₂, _⟩ := hpts₁ hx₁_pts
  have hnot_vis₂ : x₂.1 ∉ plaintextTerms vis :=
    fun hm => hnot_pts₂ (List.mem_append_left _ hm)
  rcases List.mem_append.mp hx₂ with hx₂_pfx | hx₂_new
  · obtain ⟨t, ht_mem, hx₂_mem⟩ := List.mem_flatMap.mp hx₂_pfx
    have hgt : 7 < x₂.2.2.length :=
      prefixTerms_memoInjGt7Excl_ev0_ev1_real hc hReal hwf hex t ht_mem x₂ hx₂_mem hinj₂ hnot_vis₂
    have hlen6 : x₂.2.2.length = 6 := by
      rw [← hbytes_eq, hσ_ev2, ev2_input_len]
    omega
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand, List.mem_singleton] at hx₂_new
    subst hx₂_new
    exact hsh_ne rfl

end

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
