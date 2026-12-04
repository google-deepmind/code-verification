/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2Part2DSetup
import BugInjection.Proofs.Spec.Common443.CompMemoInjGt
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network

/-!
# Interpretation-Generic `¬ Explains` and Prefix `KnownBaseKeyOn` for `SkippedKeyReplayCli`

Generalizes `NoFullExplains` (`not_explains_trace`) and prefix `BobDone` tracking
(`noBobBefore3_of_explains_ev012`, `knownBaseKeyOn_of_explains_ev0123`,
`knownBaseKeyOn_of_explains_ev01234`) from `compI0` to any `interp : ExternInterpretation` and any
`r : ProtocolSetup` with `r.alice = "alice"` and `r.bob = "bob"`.

Instead of table-inverting SHA-256 at `compI0` in `not_decryptInMemory_c1`, we use the syntactic
MAC guard equality from `verifyMacAndDecrypt_some_mac` together with `TR.FreshSigma.StampsLt`:
Bob's session start at `tr3` samples `stB.dhs = randTerm tr3.length 32`, while every network
message on the trace before and during Calls 3–5 has random timestamps strictly below `tr3.length`.
Hence no network message `msg` can satisfy `msg.mac = computeMac ...` on a DH ratchet step with
`stB.dhs = randTerm tr3.length 32`.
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
open Symbolic.Swarm.COMPOSED

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## 1. `StampsLt` Subterm Inversions for `not_decryptInMemory_c1_real` -/

private theorem not_stampsLt_randTerm_32 {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} (ts : Nat) :
    ¬ TR.FreshSigma.StampsLt i S g ts (randTerm ts 32) := by
  intro h
  unfold TR.FreshSigma.StampsLt gamma' randTerm at h
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g)] at h
  dsimp only [concretizeRandom, node, TR.FreshSigma.MemoStampsLt] at h
  have hlt := h (randTerm ts 32) (randTerm ts 32) (g.σ ts 32) ⟨ts, 32⟩
    (List.mem_singleton.mpr rfl)
    (DY.BytesView.view_pack ({ timestamp := ts, size := 32 } : DY.Random.Random DY.Bytes))
  exact Nat.lt_irrefl ts hlt

private theorem stampsLt_inv_trunc8 {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {a : DY.Bytes}
    (h : TR.FreshSigma.StampsLt i S g ts (DY.Trunc.trunc8 a)) :
    TR.FreshSigma.StampsLt i S g ts a := by
  intro t sh v r hmem hview
  unfold TR.FreshSigma.StampsLt gamma' at h
  rw [show DY.Trunc.trunc8 a = ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq concretizeTrunc (concretizeAll i S g)] at h
  refine h t sh v r ?_ hview
  dsimp only [concretizeTrunc, node]
  refine List.mem_cons_of_mem _ ?_
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.bytes_rec_gAll]
  exact hmem

private theorem stampsLt_inv_kdfExtract {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {a b : DY.Bytes}
    (h : TR.FreshSigma.StampsLt i S g ts (DY.KdfExtract.kdfExtract a b)) :
    TR.FreshSigma.StampsLt i S g ts a ∧ TR.FreshSigma.StampsLt i S g ts b := by
  unfold TR.FreshSigma.StampsLt gamma' at h
  rw [show DY.KdfExtract.kdfExtract a b =
      ({ salt := a, ikm := b } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeKdf i) (concretizeAll i S g)] at h
  dsimp only [concretizeKdf, node] at h
  refine ⟨fun t sh v r hmem hview => h t sh v r ?_ hview,
    fun t sh v r hmem hview => h t sh v r ?_ hview⟩
  · refine List.mem_cons_of_mem _ ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.bytes_rec_gAll]
    exact List.mem_append_left _ hmem
  · refine List.mem_cons_of_mem _ ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.bytes_rec_gAll]
    exact List.mem_append_right _ hmem

private theorem stampsLt_inv_dhPk {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {sk : DY.Bytes}
    (h : TR.FreshSigma.StampsLt i S g ts (DY.DiffieHellman.dhPk sk)) :
    TR.FreshSigma.StampsLt i S g ts sk := by
  intro t sh v r hmem hview
  unfold TR.FreshSigma.StampsLt gamma' at h
  rw [show DY.DiffieHellman.dhPk sk =
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeDhPk i) (concretizeAll i S g)] at h
  refine h t sh v r ?_ hview
  dsimp only [concretizeDhPk, node]
  refine List.mem_cons_of_mem _ ?_
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.bytes_rec_gAll]
  exact hmem

private theorem stampsLt_inv_dh_pack {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {pk sk : DY.Bytes}
    (h : TR.FreshSigma.StampsLt i S g ts
      (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)) :
    TR.FreshSigma.StampsLt i S g ts pk ∧ TR.FreshSigma.StampsLt i S g ts sk := by
  unfold TR.FreshSigma.StampsLt gamma' at h
  rw [DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g)] at h
  dsimp only [concretizeDh, node] at h
  refine ⟨fun t sh v r hmem hview => h t sh v r ?_ hview,
    fun t sh v r hmem hview => h t sh v r ?_ hview⟩
  · refine List.mem_cons_of_mem _ ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.bytes_rec_gAll]
    exact List.mem_append_left _ hmem
  · refine List.mem_cons_of_mem _ ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.bytes_rec_gAll]
    exact List.mem_append_right _ hmem

private theorem stampsLt_inv_dh_sk {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {pk sk : DY.Bytes}
    (h : TR.FreshSigma.StampsLt i S g ts (DY.DiffieHellman.dh pk sk)) :
    TR.FreshSigma.StampsLt i S g ts sk := by
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh] at h
  split at h
  · split at h
    · exact (stampsLt_inv_dh_pack h).2
    · exact stampsLt_inv_dhPk (stampsLt_inv_dh_pack h).1
  · exact (stampsLt_inv_dh_pack h).2

/-! ## 2. `StepsWF` Helpers -/

private theorem stepsWF_split_real :
    ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace),
      StepsWF (ss₁ ++ ss₂) tr → StepsWF ss₁ tr ∧ StepsWF ss₂ (runSteps ss₁ tr)
  | [], _, _, h => ⟨trivial, h⟩
  | s :: ss₁, ss₂, tr, ⟨hp, hl, hw⟩ =>
    let ⟨h1, h2⟩ := stepsWF_split_real ss₁ ss₂ (s.next tr) hw
    ⟨⟨hp, hl, h1⟩, h2⟩

private theorem reachable_of_stepsWF_real :
    ∀ (ss : List Step) (tr : ExecTrace),
      tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, hr, _ => hr
  | s :: ss, tr, hr, ⟨hp, _, hw⟩ =>
    reachable_of_stepsWF_real ss (s.next tr) (DY.Trace.Reachable.Step s.toInput hp hr) hw

/-! ## 3. `BobStateShapeReal`, `BobPostReal`, and `not_decryptInMemory_c1_real` -/

def BobStateShapeReal (ts₀ : Nat) (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (stB : DY.Libsignal.TripleRatchet.TRState) : Prop :=
  (∃ c' : DY.Libsignal.TripleRatchet.RecvChain, stB.recv = [c'] ∧ c'.index = 2) ∧
  stB.dhs = randTerm ts₀ 32 ∧
  TR.FreshSigma.StampsLt interp S g ts₀ stB.spqr

theorem not_decryptInMemory_c1_real {ts₀ : Nat} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {stB : DY.Libsignal.TripleRatchet.TRState} {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} {tr : ExecTrace}
    (hShape : BobStateShapeReal ts₀ interp S g stB)
    (hcnt : msg.counter = 0)
    (hmacLt : TR.FreshSigma.StampsLt interp S g ts₀ msg.mac)
    (hok : ((DY.Libsignal.TripleRatchet.decryptInMemory stB msg pqIdx spqrMsgIdx).run tr).1.isSome = true) :
    False := by
  obtain ⟨⟨c', hrecv, hcIdx⟩, hdhs, _⟩ := hShape
  unfold DY.Libsignal.TripleRatchet.decryptInMemory at hok
  obtain ⟨⟨st1, c, ratcheted⟩, hens, hrest1, _⟩ := run_bind_isSome hok
  unfold DY.Libsignal.TripleRatchet.ensureReceiverChain at hens
  rcases hfind : DY.Libsignal.TripleRatchet.findRecvChain stB.recv msg.ratchetKey with _ | c_found
  · rw [hfind] at hens
    obtain ⟨⟨st1', c_new⟩, hdhr, _, _⟩ := run_bind_isSome (Option.isSome_iff_exists.mpr ⟨_, hens⟩)
    rw [CompTrace.run_bind_fst, hdhr] at hens
    dsimp only at hens
    rw [Traceful.run_pure] at hens
    injection hens with hens
    cases hens
    unfold DY.Libsignal.TripleRatchet.dhRatchetStep at hdhr
    rcases hrhs : DY.Libsignal.TripleRatchet.recvHalfStep stB.toDRState msg.ratchetKey with _ | ⟨rk1, cr⟩
    · rw [hrhs, Traceful.run_failure] at hdhr; cases hdhr
    · rw [hrhs] at hdhr
      obtain ⟨dhs, hdhs_gen, _, _⟩ := run_bind_isSome (Option.isSome_iff_exists.mpr ⟨_, hdhr⟩)
      rw [CompTrace.run_bind_fst, hdhs_gen] at hdhr
      dsimp only at hdhr
      rw [Traceful.run_pure] at hdhr
      injection hdhr with hdhr
      cases hdhr
      unfold DY.Libsignal.TripleRatchet.recvHalfStep at hrhs
      split at hrhs
      · cases hrhs
      · injection hrhs with hrhs
        have hcr : c =
            ({ ratchetKey := msg.ratchetKey
               chainKey := (DY.Libsignal.TripleRatchet.createChain stB.rk msg.ratchetKey stB.dhs).2
               index := 0
               rIdx := stB.rIdx + 2 } : DY.Libsignal.TripleRatchet.RecvChain) :=
          (Prod.mk.inj hrhs).2.symm
        have hcons : DY.Libsignal.TripleRatchet.consumeMessageKey c msg.counter =
            some ((DY.Libsignal.TripleRatchet.kdfCk c.chainKey).2,
              { c with chainKey := (DY.Libsignal.TripleRatchet.kdfCk c.chainKey).1, index := 1 }) := by
          rw [hcnt, hcr]; rfl
        dsimp only at hrest1
        rw [hcons] at hrest1
        dsimp only at hrest1
        rcases hspqr : DY.Spqr.spqrRecv stB.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
        · simp [hspqr, Traceful.run_failure] at hrest1
        · rw [hspqr] at hrest1
          dsimp only at hrest1
          obtain ⟨_, _, hrest2, _⟩ := run_bind_isSome hrest1
          obtain ⟨pqSalt, _, hrest3, _⟩ := run_bind_isSome hrest2
          obtain ⟨pt, hvm, _, _⟩ := run_bind_isSome hrest3
          have hmacEq := verifyMacAndDecrypt_some_mac (Option.isSome_iff_exists.mpr ⟨pt, hvm⟩)
          rw [hmacEq, hcr, hdhs] at hmacLt
          dsimp only [DY.Libsignal.TripleRatchet.computeMac, DY.Libsignal.TripleRatchet.trMsgKeys,
            DY.Libsignal.TripleRatchet.hkdfBlock2, DY.Libsignal.TripleRatchet.kdfCk,
            DY.Libsignal.TripleRatchet.createChain, DY.Libsignal.TripleRatchet.kdfRk,
            DY.Libsignal.TripleRatchet.hmac, DY.Libsignal.PQXDH.agree, DY.X25519.agree] at hmacLt
          have h1 := (stampsLt_inv_kdfExtract (stampsLt_inv_trunc8 hmacLt)).1
          have h2 := (stampsLt_inv_kdfExtract h1).1
          have h3 := (stampsLt_inv_kdfExtract h2).2
          have h4 := (stampsLt_inv_kdfExtract h3).1
          have h5 := (stampsLt_inv_kdfExtract h4).1
          have h6 := (stampsLt_inv_kdfExtract h5).2
          have h7 := stampsLt_inv_dh_sk h6
          exact not_stampsLt_randTerm_32 ts₀ h7
  · rw [hfind, Traceful.run_pure] at hens
    injection hens with hens
    cases hens
    rw [hrecv] at hfind
    unfold DY.Libsignal.TripleRatchet.findRecvChain at hfind
    simp only [List.find?_cons, List.find?_nil] at hfind
    split at hfind
    · injection hfind with hcf; subst hcf
      have hcons : DY.Libsignal.TripleRatchet.consumeMessageKey c' msg.counter = none := by
        unfold DY.Libsignal.TripleRatchet.consumeMessageKey
        rw [hcnt, hcIdx]; rfl
      dsimp only at hrest1
      rw [hcons, Traceful.run_failure] at hrest1
      cases hrest1
    · cases hfind

theorem msg_c1_counter_of_decVis_runMatches
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {s : Step} {ev : RunEvent} {v : List VisEntry}
    {initIds : Option BundlePreKeyIds} {stateIdx msgIdx : Nat} {raw : DY.Bytes}
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (hRun : RunMatches interp r S g tr s ev v initIds)
    (heqEv : ev.input = ev4.input)
    (hWrap : runWrapped ev = true)
    (hView : stepView s tr true = decVis tr (s.next tr) stateIdx msgIdx true ++ exposures tr (s.next tr))
    (hat : (tr.at? msgIdx : Option CompTrace.NetEntry) = some ⟨raw⟩)
    (hp : DY.Libsignal.TripleRatchet.parseTrSignalMsg raw = some msg) :
    msg.counter = 0 := by
  rcases hRun with ⟨_, _, _, _, _, _, hvEq, inp, drs, outs, hvCons, _, _, _, hRead, _⟩
  rw [hWrap, hView] at hvEq
  unfold decVis at hvEq
  rw [getMessageSentAt_eq_of_at? hat] at hvEq
  dsimp only [Option.map, Option.toList, List.cons_append] at hvEq
  rw [hvCons] at hvEq
  injection hvEq with hinp _
  subst hinp
  unfold ReadsFaithfully at hRead
  have hpWire : parsePreKeyWire ev.input = some p_c1 := by rw [heqEv]; exact parsePreKeyWire_ev4
  have hRep := hRead p_c1 hpWire
  rcases hRep with ⟨_, _, _, hFields⟩
  obtain ⟨_, _, _, hDecF⟩ := hFields msg hp
  obtain ⟨m, htry, hm0⟩ := p_c1_message_tryFrom_counter_zero
  have hDec := hDecF m htry
  have hcntNat : msg.counter.toNat = 0 := by rw [hDec.2.2.2.1, hm0]; rfl
  exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hcntNat)

structure BobPostReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts₀ skIdx0 : Nat) (used : Bool) (tr : ExecTrace) : Prop where
  bobStates : ∀ idx st, CompTrace.TRStateStoredAt "bob" st idx tr →
    BobStateShapeReal ts₀ interp S g st
  netStamps : ∀ b, tr.BaseAttackerKnows b → TR.FreshSigma.StampsLt interp S g ts₀ b
  onlySk0 : ∀ idx s pk n seed rIdx src,
    tr.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk n seed rIdx src) idx →
      idx = skIdx0
  hasBobDone : ∃ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i ∧
    ecKey (gamma interp S g ek) = p_c1.baseKey.take 33
  skUsed : used = true → ∃ s i,
    tr.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyUsed s skIdx0) i

theorem bobPostReal_append_net {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts₀ skIdx0 : Nat} {used : Bool} {tr : ExecTrace} {t : DY.Bytes}
    (ht : TR.FreshSigma.StampsLt interp S g ts₀ t)
    (h : BobPostReal interp S g ts₀ skIdx0 used tr) :
    BobPostReal interp S g ts₀ skIdx0 used (tr.append (CompTrace.NetE t)) where
  bobStates idx st hs := h.bobStates idx st (CompTrace.trStateStoredAt_append_other rfl hs)
  netStamps b hb := by
    rcases (CompTrace.baseAttackerKnows_append_net tr t b).mp hb with rfl | hb'
    · exact ht
    · exact h.netStamps b hb'
  onlySk0 idx _ _ _ _ _ _ he := h.onlySk0 idx _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he)
  hasBobDone :=
    let ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, keys, i, hi, hek⟩ := h.hasBobDone
    ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, keys, i,
      CompTrace.eventLoggedAt_mono (Trace.append_le tr _) hi, hek⟩
  skUsed hu :=
    let ⟨s, i, hi⟩ := h.skUsed hu
    ⟨s, i, CompTrace.eventLoggedAt_mono (Trace.append_le tr _) hi⟩

theorem bobPostReal_runSteps_invisible {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts₀ skIdx0 : Nat} {used : Bool} {ss : List Step} {tr : ExecTrace}
    (hInv : ∀ x ∈ ss, x.cls = .invisible)
    (hswf : StepsWF ss tr)
    (h : BobPostReal interp S g ts₀ skIdx0 used tr) :
    BobPostReal interp S g ts₀ skIdx0 used (runSteps ss tr) := by
  induction ss generalizing tr with
  | nil => exact h
  | cons s ss ih =>
    obtain ⟨hp, _, hw⟩ := hswf
    obtain ⟨t, rfl⟩ := invisible_step_eq_network (hInv s List.mem_cons_self)
    have hkn : t.AttackerKnows tr := hp
    have htLt : TR.FreshSigma.StampsLt interp S g ts₀ t :=
      TR.FreshSigma.attackerKnows_stampsLt h.netStamps hkn
    apply ih (fun x hx => hInv x (List.mem_cons_of_mem _ hx)) hw
    rw [show (Step.network t).next tr = ((DY.Network.sendMessage t).run tr).2.val from
      stepIn_next DY.Network.reachability t tr, (sendMessage_run t tr).2]
    exact bobPostReal_append_net htLt h

theorem bobStart_ev3_establishes_bobPostReal
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr3 : ExecTrace} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regIdxA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx3 : Nat} {spqrIdx3 : UInt32}
    {v3 : List VisEntry} {initIds3 : Option BundlePreKeyIds}
    (hReach3 : tr3.Reachable reachability)
    (hNoBob : NoBobBefore3 tr3)
    (hRun : RunMatches interp r S g tr3
      (.bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3) ev3 v3 initIds3) :
    ∃ skIdx0, BobPostReal interp S g tr3.length skIdx0 false
      ((Step.bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).next tr3) := by
  have htrLt3 : TR.FreshSigma.TraceEntriesLt interp S g tr3.length tr3 :=
    TR.FreshSigma.traceEntriesLt_of_reachable interp S g tr3.length hReach3 (Nat.le_refl _)
  have hokStep := hRun.2.2.2.2.1
  have hok : ((bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).run tr3).1.isSome = true := by
    rwa [show (Step.bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).ok tr3 =
      ((bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).run tr3).1.isSome from
      stepIn_ok bobStart.reachability ("bob", "alice", kh, regIdxA, mh, pqIdx3, spqrIdx3) tr3] at hokStep
  have hnext : (Step.bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).next tr3 =
      ((bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).run tr3).2.val :=
    stepIn_next bobStart.reachability ("bob", "alice", kh, regIdxA, mh, pqIdx3, spqrIdx3) tr3
  unfold bobStart at hok hnext
  obtain ⟨o, ho, h1, htr1⟩ := run_bind_isSome hok
  have hoOk : TR.FreshSigma.BobHandshakeOk interp S g tr3.length o :=
    (TR.FreshSigma.TracefulLt.bobHandshake "bob" "alice" kh regIdxA mh.ek mh.ct tr3
      (by rw [bobHandshake_trace]) htrLt3).2 o ho
  rw [bobHandshake_trace] at h1 htr1
  obtain ⟨hekAt, hctAt⟩ := bobHandshake_ek_at? ho
  have hctLt : TR.FreshSigma.StampsLt interp S g tr3.length o.ct :=
    htrLt3.1 o.ct (CompTrace.NetMsgAt.baseAttackerKnows hctAt)
  obtain ⟨msg3, hmsg3, h2, htr2⟩ := run_bind_isSome h1
  obtain ⟨raw3, hrawAt, hpMsg3, hmsgTr⟩ := receiveSignalMsg_some hmsg3
  have hmsg3Lt : TR.FreshSigma.TRSignalMsgStampsLt interp S g tr3.length msg3 :=
    TR.FreshSigma.stampsLt_parseTrSignalMsg (htrLt3.1 raw3 (CompTrace.NetMsgAt.baseAttackerKnows hrawAt)) hpMsg3
  rw [hmsgTr] at h2 htr2
  rcases hRun with ⟨_, _, _, _, hokS, _, hvEq, inp, drs, outs, hvCons, _, _, _, hRead, _⟩
  unfold stepView at hvEq
  simp only [hokS, ↓reduceIte] at hvEq
  unfold bobVis received at hvEq
  simp only [List.filterMap_cons, List.filterMap_nil,
    getMessageSentAt_eq_of_at? hekAt, getMessageSentAt_eq_of_at? hctAt,
    getMessageSentAt_eq_of_at? hrawAt, List.cons_append] at hvEq
  rw [hvCons] at hvEq
  injection hvEq with hinp _
  subst hinp
  unfold ReadsFaithfully at hRead
  rcases hRead with ⟨_, _, _, hPkr, p3, hp3, msg3', hpMsg3', hFaith3⟩
  rw [parsePreKeyWire_ev3] at hp3
  injection hp3 with hp3; subst hp3
  rw [hpMsg3] at hpMsg3'
  injection hpMsg3' with hpMsg3'; subst hpMsg3'
  have hcnt3Nat : msg3.counter.toNat = 1 := by
    rw [hFaith3.2.2.2.2.2.2.1, p_c2_counter_eq]; rfl
  have hcnt3 : msg3.counter = 1 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hcnt3Nat)
  rcases hPkr with ⟨p3', hp3', hbk3, _⟩
  rw [parsePreKeyWire_ev3] at hp3'
  injection hp3' with hp3'; subst hp3'
  have hekEq : ecKey (gamma interp S g o.ek) = p_c1.baseKey.take 33 := by
    rw [p_c1_baseKey_eq_p_c2_baseKey, hbk3]
  set st0 := DY.Libsignal.TripleRatchet.initBobState "alice"
    (DY.Libsignal.PQXDH.serializedIk o.ikB) (DY.Libsignal.PQXDH.serializedIk o.ikA)
    o.spkSk msg3.ratchetKey o.keys.rk o.keys.ck o.keys.pqr
  obtain ⟨pending, hpend, h3, htr3_out⟩ := run_bind_isSome h2
  unfold DY.Libsignal.TripleRatchet.decryptInMemory at hpend
  obtain ⟨⟨st1, c, ratcheted⟩, hens, hp1, ht_ens⟩ :=
    run_bind_isSome (Option.isSome_iff_exists.mpr ⟨pending, hpend⟩)
  have hfind0 : DY.Libsignal.TripleRatchet.findRecvChain st0.recv msg3.ratchetKey = none := rfl
  unfold DY.Libsignal.TripleRatchet.ensureReceiverChain at hens ht_ens
  rw [hfind0] at hens
  obtain ⟨⟨st1', c_new⟩, hdhr, _, _⟩ := run_bind_isSome (Option.isSome_iff_exists.mpr ⟨_, hens⟩)
  rw [CompTrace.run_bind_fst, hdhr] at hens
  dsimp only at hens
  rw [Traceful.run_pure] at hens
  injection hens with hens; cases hens
  have ht_ens_eq : ((match DY.Libsignal.TripleRatchet.findRecvChain st0.recv msg3.ratchetKey with
      | some c => Pure.pure (st0, c, false)
      | none => do
        let p ← DY.Libsignal.TripleRatchet.dhRatchetStep st0 msg3.ratchetKey
        Pure.pure (p.1, p.2, true)).run tr3).2.val =
      ((DY.Libsignal.TripleRatchet.dhRatchetStep st0 msg3.ratchetKey).run tr3).2.val := by
    rw [hfind0, CompTrace.run_bind_snd, hdhr]; dsimp only; rw [Traceful.run_pure]
  unfold DY.Libsignal.TripleRatchet.dhRatchetStep at hdhr
  rcases hrhs : DY.Libsignal.TripleRatchet.recvHalfStep st0.toDRState msg3.ratchetKey with _ | ⟨rk1, cr⟩
  · rw [hrhs, Traceful.run_failure] at hdhr; cases hdhr
  rw [hrhs] at hdhr
  obtain ⟨dhs, hdhs, _, _⟩ := run_bind_isSome (Option.isSome_iff_exists.mpr ⟨_, hdhr⟩)
  rw [CompTrace.run_bind_fst, hdhs] at hdhr
  dsimp only at hdhr
  rw [Traceful.run_pure] at hdhr
  injection hdhr with hdhr; cases hdhr
  have hdhr_tr : ((DY.Libsignal.TripleRatchet.dhRatchetStep st0 msg3.ratchetKey).run tr3).2.val =
      tr3.append (CompTrace.RndE 32) := by
    unfold DY.Libsignal.TripleRatchet.dhRatchetStep
    rw [hrhs, CompTrace.run_bind_snd, (genRand_run 32 tr3).1, (genRand_run 32 tr3).2]
    dsimp only; rw [Traceful.run_pure]
  have hrhsOrig := hrhs
  unfold DY.Libsignal.TripleRatchet.recvHalfStep at hrhs
  split at hrhs
  · cases hrhs
  injection hrhs with hrhs
  have hcr : c =
      ({ ratchetKey := msg3.ratchetKey
         chainKey := (DY.Libsignal.TripleRatchet.createChain st0.rk msg3.ratchetKey st0.dhs).2
         index := 0
         rIdx := st0.rIdx + 2 } : DY.Libsignal.TripleRatchet.RecvChain) :=
    (Prod.mk.inj hrhs).2.symm
  have hcons3 : DY.Libsignal.TripleRatchet.consumeMessageKey c msg3.counter =
      some ((DY.Libsignal.TripleRatchet.kdfCk (DY.Libsignal.TripleRatchet.chainKeyAt c.chainKey 1)).2,
        { c with chainKey := (DY.Libsignal.TripleRatchet.kdfCk
            (DY.Libsignal.TripleRatchet.chainKeyAt c.chainKey 1)).1, index := 2 }) := by
    rw [hcnt3, hcr]; rfl
  dsimp only at hp1
  rw [hcons3] at hp1
  dsimp only at hp1
  rcases hspqr : DY.Spqr.spqrRecv st0.spqr msg3.pqRatchet spqrIdx3 with _ | ⟨spqr', key⟩
  · simp [hspqr, Traceful.run_failure] at hp1
  have hst0_spqrLt : TR.FreshSigma.StampsLt interp S g tr3.length st0.spqr :=
    TR.FreshSigma.stampsLt_spqrInit hoOk.2.2.2.2.2.1
      (TR.FreshSigma.stampsLt_spqrParams interp S g tr3.length .b2a)
  obtain ⟨hspqr'Lt, hkeyLt⟩ :=
    TR.FreshSigma.stampsLt_spqrRecv hst0_spqrLt hmsg3Lt.2.2.2.2 hspqr
  set trR := tr3.append (CompTrace.RndE 32)
  set trN := trR.append (CompTrace.NetE key)
  have hensSome : ((DY.Libsignal.TripleRatchet.ensureReceiverChain st0 msg3.ratchetKey).run tr3).1 =
      some ({ st0 with
              rk := (DY.Libsignal.TripleRatchet.createChain rk1 msg3.ratchetKey (CompTrace.mkRand tr3.length 32)).1,
              dhs := CompTrace.mkRand tr3.length 32,
              cks := (DY.Libsignal.TripleRatchet.createChain rk1 msg3.ratchetKey (CompTrace.mkRand tr3.length 32)).2,
              ns := 0, pn := 0, rIdx := st0.rIdx + 2,
              recv := DY.Libsignal.TripleRatchet.pushRecvChain st0.recv c }, c, true) := by
    unfold DY.Libsignal.TripleRatchet.ensureReceiverChain
    rw [hfind0, CompTrace.run_bind_fst]
    unfold DY.Libsignal.TripleRatchet.dhRatchetStep
    rw [hrhsOrig]
    dsimp only [st0, DY.Libsignal.TripleRatchet.initBobState]
    rw [CompTrace.run_bind_fst, (genRand_run 32 tr3).1, (genRand_run 32 tr3).2]
    dsimp only
    rw [Traceful.run_pure]
    dsimp only
    simp only [Traceful.run_pure, ↓reduceIte]
  have hensSnd : ((DY.Libsignal.TripleRatchet.ensureReceiverChain st0 msg3.ratchetKey).run tr3).2.val = trR := by
    unfold DY.Libsignal.TripleRatchet.ensureReceiverChain
    exact ht_ens_eq.trans hdhr_tr
  rw [CompTrace.run_bind_fst, hensSome, hensSnd] at hpend
  dsimp only [st0] at hpend ⊢
  rw [hcons3] at hpend
  dsimp only at hpend
  have hspqr' : DY.Spqr.spqrRecv
      (DY.Libsignal.TripleRatchet.initBobState "alice"
        (DY.Libsignal.PQXDH.serializedIk o.ikB) (DY.Libsignal.PQXDH.serializedIk o.ikA)
        o.spkSk msg3.ratchetKey o.keys.rk o.keys.ck o.keys.pqr).spqr
      msg3.pqRatchet spqrIdx3 = some (spqr', key) := hspqr
  rw [hspqr'] at hpend
  dsimp only at hpend
  rw [CompTrace.run_bind_fst, (sendMessage_run key trR).1,
      (sendMessage_run key trR).2] at hpend
  dsimp only at hpend
  rw [CompTrace.run_bind_fst, CompTrace.receiveMessage_snd] at hpend
  rcases hpq : ((DY.Network.receiveMessage pqIdx3 : Traceful DY.Bytes).run trN).1 with _ | pqSalt
  · rw [hpq] at hpend; cases hpend
  rw [hpq] at hpend; dsimp only at hpend
  rw [CompTrace.run_bind_fst] at hpend
  rcases hvm : ((DY.Libsignal.TripleRatchet.verifyMacAndDecrypt _ msg3 pqSalt _).run trN).1 with _ | m_dec
  · rw [hvm] at hpend; cases hpend
  rw [hvm] at hpend; dsimp only at hpend; rw [Traceful.run_pure] at hpend
  injection hpend with hpend
  have htrDec_eq : ((DY.Libsignal.TripleRatchet.decryptInMemory st0 msg3 pqIdx3 spqrIdx3).run tr3).2.val = trN := by
    unfold DY.Libsignal.TripleRatchet.decryptInMemory
    rw [CompTrace.run_bind_snd, hensSome, hensSnd]
    dsimp only [st0]
    rw [hcons3]; dsimp only
    rw [hspqr']; dsimp only
    rw [CompTrace.run_bind_snd, (sendMessage_run key trR).1, (sendMessage_run key trR).2]
    dsimp only
    rw [CompTrace.run_bind_snd, hpq, CompTrace.receiveMessage_snd]
    dsimp only
    rw [CompTrace.run_bind_snd, hvm]
    dsimp only
    rw [CompTrace.verifyMacAndDecrypt_trace, Traceful.run_pure]
  have hNoBobN : NoBobBefore3 trN :=
    noBobBefore3_append_net key (noBobBefore3_append_rnd 32 hNoBob)
  have hNetN : ∀ b, trN.BaseAttackerKnows b → TR.FreshSigma.StampsLt interp S g tr3.length b := by
    intro b hb
    simp only [trN, trR, CompTrace.baseAttackerKnows_append_net,
      CompTrace.baseAttackerKnows_append_rnd] at hb
    rcases hb with rfl | hb3
    · exact hkeyLt
    · exact htrLt3.1 b hb3
  rw [htrDec_eq] at h3 htr3_out
  have ⟨trOpk, hNoBobOpk, hNetOpk, htr4⟩ :
      ∃ trOpk : ExecTrace, NoBobBefore3 trOpk ∧
        (∀ b, trOpk.BaseAttackerKnows b → TR.FreshSigma.StampsLt interp S g tr3.length b) ∧
        ((Step.bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).next tr3) =
          ((do
              let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
              DY.ProtocolEvent.logEvent
                (DY.Libsignal.PQXDH.PQXDHEvent.BobDone "bob" "alice" o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
              pending.logRatchet "bob"
              DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo "bob") doneIdx)
              pending.commit "bob").run trOpk).2.val := by
    rw [hnext, htr1, htr2, htr3_out]
    cases hopk : o.opk with
    | none =>
      exact ⟨trN, hNoBobN, hNetN, rfl⟩
    | some opk =>
      rw [hopk] at h3
      have h3' : ((do
          DY.Libsignal.TripleRatchet.guardTrace fun tr => !DY.Libsignal.PQXDH.opkUsedB tr "bob" opk
          let _ ← DY.ProtocolEvent.logEvent (DY.Libsignal.PQXDH.PQXDHEvent.OPKUsed "bob" opk)
          let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
          DY.ProtocolEvent.logEvent
            (DY.Libsignal.PQXDH.PQXDHEvent.BobDone "bob" "alice" o.ikB o.ikA o.spk o.pqpk (some opk) o.ek o.ct o.keys)
          pending.logRatchet "bob"
          DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo "bob") doneIdx)
          pending.commit "bob").run trN).1.isSome = true := h3
      obtain ⟨_, hgO, _, htr3a⟩ := run_bind_isSome h3'
      have hgOTr := (guardTrace_tr_some (Option.isSome_iff_exists.mpr ⟨_, hgO⟩)).2
      rw [hgOTr] at htr3a
      conv_rhs at htr3a =>
        rw [CompTrace.run_bind_snd, (logEvent_pq_run _ trN).1, (logEvent_pq_run _ trN).2]
        dsimp only
      exact ⟨trN.append (CompTrace.PQEvE (DY.Libsignal.PQXDH.PQXDHEvent.OPKUsed "bob" opk)),
        noBobBefore3_append_pqEv _ (fun _ _ _ _ _ _ _ _ _ _ hc => by cases hc) hNoBobN,
        fun b hb => hNetN b ((CompTrace.baseAttackerKnows_append_pqEv _ _ _).mp hb),
        htr3a⟩
  subst hpend
  have htl : (DY.Libsignal.TripleRatchet.traceLength.run trOpk).1 = some trOpk.length ∧
      (DY.Libsignal.TripleRatchet.traceLength.run trOpk).2.val = trOpk := by
    unfold DY.Libsignal.TripleRatchet.traceLength; rw [Traceful.run_mk]; exact ⟨rfl, rfl⟩
  rw [CompTrace.run_bind_snd, htl.1, htl.2] at htr4
  dsimp only at htr4
  rw [CompTrace.run_bind_snd, (logEvent_pq_run _ trOpk).1, (logEvent_pq_run _ trOpk).2] at htr4
  dsimp only at htr4
  set trBD := trOpk.append (CompTrace.PQEvE
    (DY.Libsignal.PQXDH.PQXDHEvent.BobDone "bob" "alice" o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys))
  have hBDLogged : trBD.EventLoggedAt
      (DY.Libsignal.PQXDH.PQXDHEvent.BobDone "bob" "alice" o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
      trOpk.length := CompTrace.eventLoggedAt_here trOpk _
  have hNoStBD : ∀ idx st, ¬ CompTrace.TRStateStoredAt "bob" st idx trBD :=
    fun i st hs => hNoBobOpk.1 i st (CompTrace.trStateStoredAt_append_other rfl hs)
  have hNoSkBD : ∀ idx s pk n seed rIdx src,
      ¬ trBD.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk n seed rIdx src) idx :=
    fun i _ _ _ _ _ _ he => hNoBobOpk.2.1 i _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he)
  unfold DY.Libsignal.TripleRatchet.PendingDecrypt.logRatchet at htr4
  simp only [↓reduceIte] at htr4
  rw [CompTrace.run_bind_assoc_snd] at htr4
  rw [CompTrace.run_bind_snd, (logEvent_tr_run _ trBD).1, (logEvent_tr_run _ trBD).2] at htr4
  dsimp only at htr4
  set trR1 := trBD.append (CompTrace.TREvE _)
  rw [CompTrace.run_bind_snd, (logEvent_tr_run _ trR1).1, (logEvent_tr_run _ trR1).2] at htr4
  dsimp only at htr4
  set trR2 := trR1.append (CompTrace.TREvE _)
  rw [CompTrace.run_bind_snd, (logEvent_c_run _ trR2).1, (logEvent_c_run _ trR2).2] at htr4
  dsimp only at htr4
  set trHS := trR2.append (CompTrace.CEvE _)
  unfold DY.Libsignal.TripleRatchet.PendingDecrypt.commit at htr4
  dsimp only at htr4
  have hskipEq : msg3.counter.toNat - c.index.toNat = 1 := by
    rw [hcnt3, hcr]; rfl
  rw [hskipEq] at htr4
  have htlHS : (DY.Libsignal.TripleRatchet.traceLength.run trHS).1 = some trHS.length ∧
      (DY.Libsignal.TripleRatchet.traceLength.run trHS).2.val = trHS := by
    unfold DY.Libsignal.TripleRatchet.traceLength; rw [Traceful.run_mk]; exact ⟨rfl, rfl⟩
  rw [CompTrace.run_bind_snd, htlHS.1, htlHS.2] at htr4
  dsimp only [DY.Libsignal.TripleRatchet.logSkippedKeys,
    DY.Libsignal.TripleRatchet.logMessageKeyAndStore] at htr4
  rw [CompTrace.run_bind_assoc_snd] at htr4
  rw [CompTrace.run_bind_snd, (logEvent_tr_run _ trHS).1, (logEvent_tr_run _ trHS).2] at htr4
  dsimp only at htr4
  rw [CompTrace.run_pure_bind_snd] at htr4
  set trSk := trHS.append (CompTrace.TREvE _)
  rw [CompTrace.run_bind_snd, (logEvent_tr_run _ trSk).1, (logEvent_tr_run _ trSk).2] at htr4
  dsimp only at htr4
  set trRcv := trSk.append (CompTrace.TREvE _)
  rw [CompTrace.run_bind_snd, (logEvent_tr_run _ trRcv).1, (logEvent_tr_run _ trRcv).2] at htr4
  dsimp only at htr4
  set trMk := trRcv.append (CompTrace.TREvE _)
  rw [(storeLocalState_tr_run "bob" _ trMk).2] at htr4
  set stB :=
    ({ peer := "alice"
       myIk := DY.Libsignal.PQXDH.serializedIk o.ikB
       peerIk := DY.Libsignal.PQXDH.serializedIk o.ikA
       rk := (DY.Libsignal.TripleRatchet.createChain rk1 msg3.ratchetKey (CompTrace.mkRand tr3.length 32)).1
       dhs := CompTrace.mkRand tr3.length 32
       cks := (DY.Libsignal.TripleRatchet.createChain rk1 msg3.ratchetKey (CompTrace.mkRand tr3.length 32)).2
       ns := 0
       pn := 0
       sid := DY.Concat.concat (DY.X25519.normalizeX25519Key msg3.ratchetKey) o.keys.rk
       initiator := false
       rIdx := 2
       recv := DY.Libsignal.TripleRatchet.setRecvChain
         (DY.Libsignal.TripleRatchet.pushRecvChain [] c)
         { c with chainKey := (DY.Libsignal.TripleRatchet.kdfCk
             (DY.Libsignal.TripleRatchet.chainKeyAt c.chainKey 1)).1, index := 2 }
       spqr := spqr' } : DY.Libsignal.TripleRatchet.TRState)
  have hEnd : (Step.bobStart "bob" "alice" kh regIdxA mh pqIdx3 spqrIdx3).next tr3 =
      trMk.append (CompTrace.TRStE "bob" stB) := by
    rw [htr4]; rfl
  have hShapeB : BobStateShapeReal tr3.length interp S g stB := by
    refine ⟨⟨{ c with chainKey := (DY.Libsignal.TripleRatchet.kdfCk
        (DY.Libsignal.TripleRatchet.chainKeyAt c.chainKey 1)).1, index := 2 }, ?_, rfl⟩,
      rfl, hspqr'Lt⟩
    simp [stB, DY.Libsignal.TripleRatchet.pushRecvChain, DY.Libsignal.TripleRatchet.maxReceiverChains,
      DY.Libsignal.TripleRatchet.setRecvChain]
  refine ⟨trHS.length, ?_⟩
  rw [hEnd]
  refine ⟨?_, ?_, ?_, ?_, fun hu => nomatch hu⟩
  · intro idx st hs
    rcases CompTrace.trStateStoredAt_append_same hs with ⟨_, hs⟩ | ⟨_, _, rfl⟩
    · exfalso
      have hs1 := CompTrace.trStateStoredAt_append_other rfl hs
      have hs2 := CompTrace.trStateStoredAt_append_other rfl hs1
      have hs3 := CompTrace.trStateStoredAt_append_other rfl hs2
      have hs4 := CompTrace.trStateStoredAt_append_other rfl hs3
      have hs5 := CompTrace.trStateStoredAt_append_other rfl hs4
      have hs6 := CompTrace.trStateStoredAt_append_other rfl hs5
      exact hNoStBD idx st hs6
    · exact hShapeB
  · intro b hb
    simp only [trMk, trRcv, trSk, trHS, trR2, trR1, trBD,
      CompTrace.baseAttackerKnows_append_trSt, CompTrace.baseAttackerKnows_append_trEv,
      CompTrace.baseAttackerKnows_append_cEv, CompTrace.baseAttackerKnows_append_pqEv] at hb
    exact hNetOpk b hb
  · intro idx s pk n seed rIdx src he
    have he1 := CompTrace.eventLoggedAt_append_other rfl he
    rcases CompTrace.eventLoggedAt_append_same he1 with ⟨_, he2⟩ | ⟨_, hEq⟩
    · rcases CompTrace.eventLoggedAt_append_same he2 with ⟨_, he3⟩ | ⟨_, hEq⟩
      · rcases CompTrace.eventLoggedAt_append_same he3 with ⟨_, he4⟩ | ⟨rfl, _⟩
        · exfalso
          have he5 := CompTrace.eventLoggedAt_append_other rfl he4
          rcases CompTrace.eventLoggedAt_append_same he5 with ⟨_, he6⟩ | ⟨_, hEq⟩
          · rcases CompTrace.eventLoggedAt_append_same he6 with ⟨_, he7⟩ | ⟨_, hEq⟩
            · exact hNoSkBD idx s pk n seed rIdx src he7
            · cases hEq
          · cases hEq
        · rfl
      · cases hEq
    · cases hEq
  · refine ⟨"bob", "alice", o.ikB, o.ikA, o.spk, o.pqpk, o.opk, o.ek, o.ct, o.keys,
      trOpk.length, ?_, hekEq⟩
    have hle : trBD ≤ trMk.append (CompTrace.TRStE "bob" stB) :=
      DY.Trace.le_trans _ _ _ (Trace.append_le _ _) <| DY.Trace.le_trans _ _ _ (Trace.append_le _ _) <|
      DY.Trace.le_trans _ _ _ (Trace.append_le _ _) <| DY.Trace.le_trans _ _ _ (Trace.append_le _ _) <|
      DY.Trace.le_trans _ _ _ (Trace.append_le _ _) <| DY.Trace.le_trans _ _ _ (Trace.append_le _ _) <|
      Trace.append_le _ _
    exact CompTrace.eventLoggedAt_mono hle hBDLogged

theorem bobStep_c1_contradiction_or_advances_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ts₀ skIdx0 : Nat} {used : Bool} {tr : ExecTrace} {s : Step} {ev : RunEvent}
    {v : List VisEntry} {initIds : Option BundlePreKeyIds}
    (ha : r.alice = "alice")
    (hEvParty : ev.party = "bob")
    (hEvCmd : ev.cmd = ev3.cmd)
    (hEvInp : ev.input = ev4.input)
    (hWrap : runWrapped ev = true)
    (hPost : BobPostReal interp S g ts₀ skIdx0 used tr)
    (hRun : RunMatches interp r S g tr s ev v initIds) :
    used = false ∧ BobPostReal interp S g ts₀ skIdx0 true (s.next tr) := by
  have ⟨_, hParty, hCmd, hPeer, hokStep, _, _, _, _, _, _, _, _, _, _, hPath⟩ := hRun
  rw [hEvParty] at hParty
  rw [hEvCmd] at hCmd
  have hpWire : parsePreKeyWire ev.input = some p_c1 := by rw [hEvInp]; exact parsePreKeyWire_ev4
  rcases step_of_recv_bob ha hParty hCmd hPeer with
    ⟨kh, regIdxA, mh, pqIdx, spqrIdx, rfl⟩ |
    ⟨stIdx, msgIdx, pqIdx, spqrIdx, rfl⟩ |
    ⟨stIdx, msgIdx, skIdx, pqIdx, spqrIdx, rfl⟩
  · exfalso
    have hNotKnown := hPath p_c1 hpWire
    obtain ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, keys, i, hi, hek⟩ := hPost.hasBobDone
    exact hNotKnown ⟨ek, mem_bobDoneBaseKeys_of_loggedAt hi, hek⟩
  · exfalso
    have hok : ((DY.Libsignal.TripleRatchet.messageDecrypt "bob" stIdx msgIdx pqIdx spqrIdx).run tr).1.isSome = true := by
      rwa [show (Step.messageDecrypt "bob" stIdx msgIdx pqIdx spqrIdx).ok tr =
        ((DY.Libsignal.TripleRatchet.messageDecrypt "bob" stIdx msgIdx pqIdx spqrIdx).run tr).1.isSome from
        stepIn_ok DY.Libsignal.TripleRatchet.messageDecrypt.reachability
          ("bob", stIdx, msgIdx, pqIdx, spqrIdx) tr] at hokStep
    have hView : stepView (.messageDecrypt "bob" stIdx msgIdx pqIdx spqrIdx) tr true =
        decVis tr ((Step.messageDecrypt "bob" stIdx msgIdx pqIdx spqrIdx).next tr) stIdx msgIdx true ++
          exposures tr ((Step.messageDecrypt "bob" stIdx msgIdx pqIdx spqrIdx).next tr) := by
      unfold stepView; simp only [hokStep, ↓reduceIte]
    unfold DY.Libsignal.TripleRatchet.messageDecrypt at hok
    obtain ⟨st, hst, h1, _⟩ := run_bind_isSome hok
    rw [CompTrace.getLocalState_tr_snd] at h1
    have hShape := hPost.bobStates stIdx st (getLocalState_tr_some hst)
    obtain ⟨msg, hmsg, h2, _⟩ := run_bind_isSome h1
    obtain ⟨raw, hat, hp, hmsgTr⟩ := receiveSignalMsg_some hmsg
    rw [hmsgTr] at h2
    obtain ⟨pend, hdec, _, _⟩ := run_bind_isSome h2
    have hcnt := msg_c1_counter_of_decVis_runMatches hRun hEvInp hWrap hView hat hp
    have hmacLt := (TR.FreshSigma.stampsLt_parseTrSignalMsg
      (hPost.netStamps raw (CompTrace.NetMsgAt.baseAttackerKnows hat)) hp).2.1
    exact not_decryptInMemory_c1_real hShape hcnt hmacLt (Option.isSome_iff_exists.mpr ⟨pend, hdec⟩)
  · have hok : ((DY.Libsignal.TripleRatchet.messageDecryptSkipped
        "bob" stIdx msgIdx skIdx pqIdx spqrIdx).run tr).1.isSome = true := by
      rwa [show (Step.messageDecryptSkipped "bob" stIdx msgIdx skIdx pqIdx spqrIdx).ok tr =
        ((DY.Libsignal.TripleRatchet.messageDecryptSkipped
          "bob" stIdx msgIdx skIdx pqIdx spqrIdx).run tr).1.isSome from
        stepIn_ok DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
          ("bob", stIdx, msgIdx, skIdx, pqIdx, spqrIdx) tr] at hokStep
    have hnext : (Step.messageDecryptSkipped "bob" stIdx msgIdx skIdx pqIdx spqrIdx).next tr =
        ((DY.Libsignal.TripleRatchet.messageDecryptSkipped
          "bob" stIdx msgIdx skIdx pqIdx spqrIdx).run tr).2.val :=
      stepIn_next DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
        ("bob", stIdx, msgIdx, skIdx, pqIdx, spqrIdx) tr
    unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped at hok hnext
    obtain ⟨st, hst, h1, htr1⟩ := run_bind_isSome hok
    rw [CompTrace.getLocalState_tr_snd] at h1 htr1
    have hShape := hPost.bobStates stIdx st (getLocalState_tr_some hst)
    obtain ⟨msg, hmsg, h2, htr2⟩ := run_bind_isSome h1
    obtain ⟨raw, hat, hp, hmsgTr⟩ := receiveSignalMsg_some hmsg
    have hmsgLt := TR.FreshSigma.stampsLt_parseTrSignalMsg
      (hPost.netStamps raw (CompTrace.NetMsgAt.baseAttackerKnows hat)) hp
    rw [hmsgTr] at h2 htr2
    obtain ⟨e, he, h3, htr3⟩ := run_bind_isSome h2
    obtain ⟨heLog, heTr⟩ := getEntry_trEv_some he
    rw [heTr] at h3 htr3
    rcases hev : e.ev with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨s, pk, n, seed, rIdx, src⟩ | _
    all_goals try (rw [hev, Traceful.run_failure] at h3; cases h3)
    rw [hev] at heLog h3 htr3
    dsimp only at h3 htr3
    have hskEq : skIdx = skIdx0 := hPost.onlySk0 skIdx s pk n seed rIdx src heLog
    subst skIdx
    obtain ⟨_, hg1, h4, htr4⟩ := run_bind_isSome h3
    rw [(guard_some (Option.isSome_iff_exists.mpr ⟨_, hg1⟩)).2] at h4 htr4
    obtain ⟨_, hg2, h5, htr5⟩ := run_bind_isSome h4
    obtain ⟨hNotUsed, hg2Tr⟩ := guardTrace_tr_some (Option.isSome_iff_exists.mpr ⟨_, hg2⟩)
    rw [hg2Tr] at h5 htr5
    have hUsedFalse : used = false := by
      cases used with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨s', ui, hui⟩ := hPost.skUsed rfl
        have hTrue := skippedKeyUsedB_true_of_loggedAt hui
        rw [hTrue] at hNotUsed; cases hNotUsed
    rcases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrIdx with _ | ⟨spqr', key⟩
    · simp [hspqr, Traceful.run_failure] at h5
    obtain ⟨hspqr'Lt, hkeyLt⟩ :=
      TR.FreshSigma.stampsLt_spqrRecv hShape.2.2 hmsgLt.2.2.2.2 hspqr
    rw [hspqr] at h5
    dsimp only at h5
    obtain ⟨_, _, h6, htr6⟩ := run_bind_isSome h5
    rw [(sendMessage_run key tr).2] at h6 htr6
    set trN : ExecTrace := tr.append (CompTrace.NetE key)
    obtain ⟨pqSalt, _, h7, htr7⟩ := run_bind_isSome h6
    rw [CompTrace.receiveMessage_snd] at h7 htr7
    obtain ⟨m, _, _, htr8⟩ := run_bind_isSome h7
    rw [CompTrace.verifyMacAndDecrypt_trace] at htr8
    set trU : ExecTrace := trN.append (CompTrace.TREvE (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyUsed s skIdx0))
    have hULogged : trU.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyUsed s skIdx0) trN.length :=
      CompTrace.eventLoggedAt_here trN _
    set trR : ExecTrace := trU.append (CompTrace.TREvE (DY.Libsignal.TripleRatchet.TREvent.Received "bob" st.peer pk n m))
    set trM : ExecTrace := trR.append (CompTrace.TREvE
      (DY.Libsignal.TripleRatchet.TREvent.MessageKey s DY.Libsignal.TripleRatchet.KeyDir.receiver seed pqSalt n rIdx stIdx))
    conv_rhs at htr8 =>
      dsimp only [DY.Libsignal.TripleRatchet.logMessageKeyAndStore]
      rw [CompTrace.run_bind_snd, (logEvent_tr_run _ trN).1, (logEvent_tr_run _ trN).2]
      dsimp only
      rw [CompTrace.run_bind_snd, (logEvent_tr_run _ trU).1, (logEvent_tr_run _ trU).2]
      dsimp only
      rw [CompTrace.run_bind_snd, (logEvent_tr_run _ trR).1, (logEvent_tr_run _ trR).2]
      dsimp only
      rw [(storeLocalState_tr_run "bob" _ trM).2]
    have hEnd : (Step.messageDecryptSkipped "bob" stIdx msgIdx skIdx0 pqIdx spqrIdx).next tr =
        trM.append (CompTrace.TRStE "bob" { st with spqr := spqr' }) := by
      rw [hnext, htr1, htr2, htr3, htr4, htr5, hspqr]
      dsimp only
      rw [htr6, htr7, htr8]
    refine ⟨hUsedFalse, ?_⟩
    rw [hEnd]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro idx st' hs
      rcases CompTrace.trStateStoredAt_append_same hs with ⟨_, hs⟩ | ⟨_, _, rfl⟩
      · have hs1 := CompTrace.trStateStoredAt_append_other rfl hs
        have hs2 := CompTrace.trStateStoredAt_append_other rfl hs1
        have hs3 := CompTrace.trStateStoredAt_append_other rfl hs2
        have hs4 := CompTrace.trStateStoredAt_append_other rfl hs3
        exact hPost.bobStates idx st' hs4
      · exact ⟨hShape.1, hShape.2.1, hspqr'Lt⟩
    · intro b hb
      simp only [trM, trR, trU, trN,
        CompTrace.baseAttackerKnows_append_trSt, CompTrace.baseAttackerKnows_append_trEv,
        CompTrace.baseAttackerKnows_append_net] at hb
      rcases hb with rfl | hb5
      · exact hkeyLt
      · exact hPost.netStamps b hb5
    · intro idx s' pk' n' seed' rIdx' src' he'
      have he1 := CompTrace.eventLoggedAt_append_other rfl he'
      rcases CompTrace.eventLoggedAt_append_same he1 with ⟨_, he2⟩ | ⟨_, hEq⟩
      · rcases CompTrace.eventLoggedAt_append_same he2 with ⟨_, he3⟩ | ⟨_, hEq⟩
        · rcases CompTrace.eventLoggedAt_append_same he3 with ⟨_, he4⟩ | ⟨_, hEq⟩
          · exact hPost.onlySk0 idx s' pk' n' seed' rIdx' src'
              (CompTrace.eventLoggedAt_append_other rfl he4)
          · cases hEq
        · cases hEq
      · cases hEq
    · obtain ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, keys, i, hi, hek⟩ := hPost.hasBobDone
      have hle : tr ≤ (trM.append (CompTrace.TRStE "bob" { st with spqr := spqr' }) : ExecTrace) :=
        DY.Trace.le_trans _ _ _ (Trace.append_le tr _) <| DY.Trace.le_trans _ _ _ (Trace.append_le trN _) <|
        DY.Trace.le_trans _ _ _ (Trace.append_le trU _) <| DY.Trace.le_trans _ _ _ (Trace.append_le trR _) <|
        Trace.append_le trM _
      exact ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, keys, i, CompTrace.eventLoggedAt_mono hle hi, hek⟩
    · intro _
      have hle : trU ≤ (trM.append (CompTrace.TRStE "bob" { st with spqr := spqr' }) : ExecTrace) :=
        DY.Trace.le_trans _ _ _ (Trace.append_le trU _) <| DY.Trace.le_trans _ _ _ (Trace.append_le trR _) <|
        Trace.append_le trM _
      exact ⟨s, trN.length, CompTrace.eventLoggedAt_mono hle hULogged⟩

/-! ## 4. Prefix `KnownBaseKeyOn` and Whole-Trace `not_explains_trace_real` -/

theorem noBobBefore3_of_explains_ev012_real {interp : ExternInterpretation} {r : ProtocolSetup}
    (hb : r.bob = "bob")
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    NoBobBefore3 (runTrace r ss) ∧
      ¬ KnownBaseKeyOn interp S g (runTrace r ss) p_c2 := by
  rcases hex with ⟨_, _, _, hM⟩
  obtain ⟨pre0, s0, ss1, _, _, rfl, _, hInv0, hRun0, hM1⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev0 hM
  have hNoBob0' := noBobBefore3_alice_step
    (.inl (step_of_init_alice hb hRun0.2.1 (fun _ _ h => h ▸ hRun0.2.2.1) hRun0.2.2.2.1))
    (noBobBefore3_runSteps_invisible hInv0 (noBobBefore3_setupTrace r))
  obtain ⟨pre1, s1, ss2, _, _, rfl, _, hInv1, hRun1, hM2⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev1 hM1
  have hNoBob1' := noBobBefore3_alice_step (.inr (step_of_send_alice hRun1.2.1 hRun1.2.2.1))
    (noBobBefore3_runSteps_invisible hInv1 hNoBob0')
  obtain ⟨pre2, s2, ss3, _, _, rfl, _, hInv2, hRun2, hM3⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev2 hM2
  have hNoBob2' := noBobBefore3_alice_step (.inr (step_of_send_alice hRun2.2.1 hRun2.2.2.1))
    (noBobBefore3_runSteps_invisible hInv2 hNoBob1')
  have hInv3 : ∀ x ∈ ss3, x.cls = .invisible := by
    cases hM3 with
    | nil hp => exact hp
  have hRunTrace :
      runTrace r (pre0 ++ s0 :: (pre1 ++ s1 :: (pre2 ++ s2 :: ss3))) =
        runSteps ss3 (s2.next (runSteps pre2 (s1.next (runSteps pre1 (s0.next (runSteps pre0 (setupTrace r))))))) := by
    unfold runTrace
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; rfl
  have hNB : NoBobBefore3 (runTrace r (pre0 ++ s0 :: (pre1 ++ s1 :: (pre2 ++ s2 :: ss3)))) := by
    rw [hRunTrace]
    exact noBobBefore3_runSteps_invisible hInv3 hNoBob2'
  refine ⟨hNB, ?_⟩
  rintro ⟨ek, hek, _⟩
  rw [bobDoneBaseKeys_nil_of_noBobBefore3 hNB] at hek
  exact List.not_mem_nil hek

theorem knownBaseKeyOn_of_bobPostReal {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts₀ skIdx0 : Nat} {used : Bool} {tr : ExecTrace}
    (hPost : BobPostReal interp S g ts₀ skIdx0 used tr) :
    KnownBaseKeyOn interp S g tr p_c1 := by
  obtain ⟨_, _, _, _, _, _, _, ek, _, _, _, hi, hek⟩ := hPost.hasBobDone
  exact ⟨ek, mem_bobDoneBaseKeys_of_loggedAt hi, hek.symm⟩

private theorem reach_and_bobPostReal_after_ev3 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {pre0 pre1 pre2 pre3 ss4 : List Step} {s0 s1 s2 s3 : Step}
    {v0 v1 v2 v3 : List VisEntry}
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    (hreach0 : (setupTrace r).Reachable reachability)
    (hswf : StepsWF (pre0 ++ s0 :: (pre1 ++ s1 :: (pre2 ++ s2 :: (pre3 ++ s3 :: ss4)))) (setupTrace r))
    (hInv0 : ∀ x ∈ pre0, x.cls = .invisible)
    (hRun0 : RunMatches interp r S g (runSteps pre0 (setupTrace r)) s0 ev0 v0 none)
    (hInv1 : ∀ x ∈ pre1, x.cls = .invisible)
    (hRun1 : RunMatches interp r S g (runSteps pre1 (s0.next (runSteps pre0 (setupTrace r))))
      s1 ev1 v1 (nextBundleIds none ev0))
    (hInv2 : ∀ x ∈ pre2, x.cls = .invisible)
    (hRun2 : RunMatches interp r S g
      (runSteps pre2 (s1.next (runSteps pre1 (s0.next (runSteps pre0 (setupTrace r))))))
      s2 ev2 v2 (nextBundleIds (nextBundleIds none ev0) ev1))
    (hInv3 : ∀ x ∈ pre3, x.cls = .invisible)
    (hRun3 : RunMatches interp r S g
      (runSteps pre3 (s2.next (runSteps pre2 (s1.next (runSteps pre1 (s0.next (runSteps pre0 (setupTrace r))))))))
      s3 ev3 v3 (nextBundleIds (nextBundleIds (nextBundleIds none ev0) ev1) ev2)) :
    let tr3 := runSteps pre3 (s2.next (runSteps pre2 (s1.next (runSteps pre1 (s0.next (runSteps pre0 (setupTrace r)))))))
    StepsWF ss4 (s3.next tr3) ∧
      ∃ skIdx0, BobPostReal interp S g tr3.length skIdx0 false (s3.next tr3) := by
  intro tr3
  obtain ⟨hw_pre0, hp0, _, hw_rest0⟩ := stepsWF_split_real pre0 _ (setupTrace r) hswf
  obtain ⟨hw_pre1, hp1, _, hw_rest1⟩ := stepsWF_split_real pre1 _ _ hw_rest0
  obtain ⟨hw_pre2, hp2, _, hw_rest2⟩ := stepsWF_split_real pre2 _ _ hw_rest1
  obtain ⟨hw_pre3, hp3, _, hw_ss4⟩ := stepsWF_split_real pre3 _ _ hw_rest2
  have hReach_p0 := reachable_of_stepsWF_real pre0 (setupTrace r) hreach0 hw_pre0
  have hReach_s0 := DY.Trace.Reachable.Step s0.toInput hp0 hReach_p0
  have hReach_p1 := reachable_of_stepsWF_real pre1 _ hReach_s0 hw_pre1
  have hReach_s1 := DY.Trace.Reachable.Step s1.toInput hp1 hReach_p1
  have hReach_p2 := reachable_of_stepsWF_real pre2 _ hReach_s1 hw_pre2
  have hReach_s2 := DY.Trace.Reachable.Step s2.toInput hp2 hReach_p2
  have hReach3 : tr3.Reachable reachability := reachable_of_stepsWF_real pre3 _ hReach_s2 hw_pre3
  have hNoBob0' := noBobBefore3_alice_step
    (.inl (step_of_init_alice hb hRun0.2.1 (fun _ _ h => h ▸ hRun0.2.2.1) hRun0.2.2.2.1))
    (noBobBefore3_runSteps_invisible hInv0 (noBobBefore3_setupTrace r))
  have hNoBob1' := noBobBefore3_alice_step (.inr (step_of_send_alice hRun1.2.1 hRun1.2.2.1))
    (noBobBefore3_runSteps_invisible hInv1 hNoBob0')
  have hNoBob2' := noBobBefore3_alice_step (.inr (step_of_send_alice hRun2.2.1 hRun2.2.2.1))
    (noBobBefore3_runSteps_invisible hInv2 hNoBob1')
  have hNoBob3 : NoBobBefore3 tr3 := noBobBefore3_runSteps_invisible hInv3 hNoBob2'
  refine ⟨hw_ss4, ?_⟩
  rcases step_of_recv_bob ha hRun3.2.1 hRun3.2.2.1 hRun3.2.2.2.1 with
    ⟨kh, regIdxA, mh, pqIdx3, spqrIdx3, rfl⟩ |
    ⟨stIdx, msgIdx, pqIdx3, spqrIdx3, rfl⟩ |
    ⟨stIdx, msgIdx, skIdx, pqIdx3, spqrIdx3, rfl⟩
  · exact bobStart_ev3_establishes_bobPostReal hReach3 hNoBob3 hRun3
  · exfalso
    have hok3 := hRun3.2.2.2.2.1
    rw [show (Step.messageDecrypt "bob" stIdx msgIdx pqIdx3 spqrIdx3).ok tr3 =
      ((DY.Libsignal.TripleRatchet.messageDecrypt "bob" stIdx msgIdx pqIdx3 spqrIdx3).run tr3).1.isSome from
      stepIn_ok DY.Libsignal.TripleRatchet.messageDecrypt.reachability
        ("bob", stIdx, msgIdx, pqIdx3, spqrIdx3) tr3] at hok3
    unfold DY.Libsignal.TripleRatchet.messageDecrypt at hok3
    obtain ⟨st, hst, _, _⟩ := run_bind_isSome hok3
    exact hNoBob3.1 stIdx st (getLocalState_tr_some hst)
  · exfalso
    have hok3 := hRun3.2.2.2.2.1
    rw [show (Step.messageDecryptSkipped "bob" stIdx msgIdx skIdx pqIdx3 spqrIdx3).ok tr3 =
      ((DY.Libsignal.TripleRatchet.messageDecryptSkipped
        "bob" stIdx msgIdx skIdx pqIdx3 spqrIdx3).run tr3).1.isSome from
      stepIn_ok DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
        ("bob", stIdx, msgIdx, skIdx, pqIdx3, spqrIdx3) tr3] at hok3
    unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped at hok3
    obtain ⟨st, hst, _, _⟩ := run_bind_isSome hok3
    exact hNoBob3.1 stIdx st (getLocalState_tr_some hst)

theorem knownBaseKeyOn_of_explains_ev0123_real {interp : ExternInterpretation} {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3]) :
    KnownBaseKeyOn interp S g (runTrace r ss) p_c1 := by
  rcases hex with ⟨_, _, ⟨_, hreach0, hswf, _⟩, hM⟩
  obtain ⟨pre0, s0, ss1, v0, _, rfl, _, hInv0, hRun0, hM1⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev0 hM
  obtain ⟨pre1, s1, ss2, v1, _, rfl, _, hInv1, hRun1, hM2⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev1 hM1
  obtain ⟨pre2, s2, ss3, v2, _, rfl, _, hInv2, hRun2, hM3⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev2 hM2
  obtain ⟨pre3, s3, ss4, v3, _, rfl, _, hInv3, hRun3, hM4⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev3 hM3
  obtain ⟨hw_ss4, skIdx0, hPost3⟩ := reach_and_bobPostReal_after_ev3 ha hb hreach0 hswf
    hInv0 hRun0 hInv1 hRun1 hInv2 hRun2 hInv3 hRun3
  have hInv4 : ∀ x ∈ ss4, x.cls = .invisible := by
    cases hM4 with
    | nil hp => exact hp
  have hRunTrace :
      runTrace r (pre0 ++ s0 :: (pre1 ++ s1 :: (pre2 ++ s2 :: (pre3 ++ s3 :: ss4)))) =
        runSteps ss4 (s3.next (runSteps pre3 (s2.next (runSteps pre2
          (s1.next (runSteps pre1 (s0.next (runSteps pre0 (setupTrace r))))))))) := by
    unfold runTrace
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; rfl
  rw [hRunTrace]
  exact knownBaseKeyOn_of_bobPostReal (bobPostReal_runSteps_invisible hInv4 hw_ss4 hPost3)

theorem knownBaseKeyOn_of_explains_ev01234_real {interp : ExternInterpretation} {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob")
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4]) :
    KnownBaseKeyOn interp S g (runTrace r ss) p_c1 := by
  rcases hex with ⟨_, _, ⟨_, hreach0, hswf, _⟩, hM⟩
  obtain ⟨pre0, s0, ss1, v0, _, rfl, _, hInv0, hRun0, hM1⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev0 hM
  obtain ⟨pre1, s1, ss2, v1, _, rfl, _, hInv1, hRun1, hM2⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev1 hM1
  obtain ⟨pre2, s2, ss3, v2, _, rfl, _, hInv2, hRun2, hM3⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev2 hM2
  obtain ⟨pre3, s3, ss4, v3, _, rfl, _, hInv3, hRun3, hM4⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev3 hM3
  obtain ⟨pre4, s4, ss5, _, _, rfl, _, hInv4, hRun4, hM5⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev4 hM4
  obtain ⟨hw_rest4, skIdx0, hPost3⟩ := reach_and_bobPostReal_after_ev3 ha hb hreach0 hswf
    hInv0 hRun0 hInv1 hRun1 hInv2 hRun2 hInv3 hRun3
  obtain ⟨hw_pre4, _, _, hw_ss5⟩ := stepsWF_split_real pre4 _ _ hw_rest4
  have hPost4 := bobPostReal_runSteps_invisible hInv4 hw_pre4 hPost3
  have ⟨_, hPost4'⟩ := bobStep_c1_contradiction_or_advances_real
    (ev := ev4) ha rfl rfl rfl runWrapped_ev4 hPost4 hRun4
  have hInv5 : ∀ x ∈ ss5, x.cls = .invisible := by
    cases hM5 with
    | nil hp => exact hp
  have hRunTrace :
      runTrace r (pre0 ++ s0 :: (pre1 ++ s1 :: (pre2 ++ s2 :: (pre3 ++ s3 :: (pre4 ++ s4 :: ss5))))) =
        runSteps ss5 (s4.next (runSteps pre4 (s3.next (runSteps pre3 (s2.next (runSteps pre2
          (s1.next (runSteps pre1 (s0.next (runSteps pre0 (setupTrace r))))))))))) := by
    unfold runTrace
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; dsimp only [runSteps]
    rw [runSteps_append_local]; rfl
  rw [hRunTrace]
  exact knownBaseKeyOn_of_bobPostReal (bobPostReal_runSteps_invisible hInv5 hw_ss5 hPost4')

theorem not_explains_trace_real {interp : ExternInterpretation} {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") :
    ∀ S g ss vis, ¬ Explains interp r S g ss vis trace := by
  intro S g ss vis hex
  rcases hex with ⟨_, _, ⟨_, hreach0, hswf, _⟩, hM⟩
  rw [trace_eq] at hM
  obtain ⟨pre0, s0, ss1, v0, _, rfl, _, hInv0, hRun0, hM1⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev0 hM
  obtain ⟨pre1, s1, ss2, v1, _, rfl, _, hInv1, hRun1, hM2⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev1 hM1
  obtain ⟨pre2, s2, ss3, v2, _, rfl, _, hInv2, hRun2, hM3⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev2 hM2
  obtain ⟨pre3, s3, ss4, v3, _, rfl, _, hInv3, hRun3, hM4⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev3 hM3
  obtain ⟨pre4, s4, ss5, _, _, rfl, _, hInv4, hRun4, hM5⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev4 hM4
  obtain ⟨pre5, s5, ss6, _, _, rfl, _, hInv5, hRun5, _⟩ :=
    matchesEventsAt_run_of_not_rejected no_runRejected_ev5 hM5
  obtain ⟨hw_rest4, skIdx0, hPost3⟩ := reach_and_bobPostReal_after_ev3 ha hb hreach0 hswf
    hInv0 hRun0 hInv1 hRun1 hInv2 hRun2 hInv3 hRun3
  obtain ⟨hw_pre4, _, _, hw_rest5⟩ := stepsWF_split_real pre4 _ _ hw_rest4
  obtain ⟨hw_pre5, _, _, _⟩ := stepsWF_split_real pre5 _ _ hw_rest5
  have hPost4 := bobPostReal_runSteps_invisible hInv4 hw_pre4 hPost3
  have ⟨_, hPost4'⟩ := bobStep_c1_contradiction_or_advances_real
    (ev := ev4) ha rfl rfl rfl runWrapped_ev4 hPost4 hRun4
  have hPost5 := bobPostReal_runSteps_invisible hInv5 hw_pre5 hPost4'
  have ⟨hTrueEqFalse, _⟩ := bobStep_c1_contradiction_or_advances_real
    (ev := ev5) ha rfl rfl ev4_input_eq_ev5_input.symm runWrapped_ev5 hPost5 hRun5
  cases hTrueEqFalse

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
