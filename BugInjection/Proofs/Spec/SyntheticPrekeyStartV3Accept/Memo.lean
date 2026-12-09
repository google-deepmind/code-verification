/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.Defs

/-!
# Handshake Memo Length Bounds for `synthetic-prekey-start-v3-accept`

Establishes `MemoInjGt9` subterm length bounds (`> 9` bytes on `assumedInjective` subterms)
across `aliceStart` for `Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.Top`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (sha256CompressFunction)
open scoped DY.Libsignal.Composed
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0
  (compI0 compLookupPub compLookupDh compKyberEncaps)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable (CliSetupMatchesPinned)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws
open Symbolic.Swarm.COMPOSED.CompTrace

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ### 4a. Self-contained `MemoInjGt` (> 9 bytes) invariant on `[.run ev0]` -/

theorem bytes_rec_gAll (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (u : DY.Bytes) : u.rec (concretizeAll i S g) = gamma' i S g u := rfl

theorem gamma'_randTerm (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts sz : Nat) (hsz : sz ≠ 0) :
    gamma' i S g (randTerm ts sz) =
      { bytes := g.σ ts sz, shape := randTerm ts sz, memo := [(randTerm ts sz, randTerm ts sz, g.σ ts sz)] } := by
  unfold gamma' randTerm
  show ((({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes).pack).rec (concretizeAll i S g)) = _
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g)]
  simp only [concretizeRandom, node, List.flatMap_nil, hsz, ↓reduceIte]

theorem assumedInjective_lit (x : DY.Literal.Literal.SubF DY.Bytes) :
    assumedInjective x.pack = false := by
  unfold assumedInjective DY.Literal.Literal.SubF.pack
  rw [DY.BytesView.view?_pack_eq_none DY.Random.Random x,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.DhPk.SubF x,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.Dh.SubF x,
      DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF x,
      DY.BytesView.view?_pack_eq_none DY.SymEnc.Enc.SubF x,
      DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF x,
      DY.BytesView.view?_pack_eq_none DY.PQKem.Encap.SubF x,
      DY.BytesView.view?_pack_eq_none DY.PQKem.SharedSecret.SubF x]
  rfl

theorem assumedInjective_concat (x : DY.Concat.Concat.SubF DY.Bytes) :
    assumedInjective x.pack = false := by
  unfold assumedInjective DY.Concat.Concat.SubF.pack
  rw [DY.BytesView.view?_pack_eq_none DY.Random.Random x,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.DhPk.SubF x,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.Dh.SubF x,
      DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF x,
      DY.BytesView.view?_pack_eq_none DY.SymEnc.Enc.SubF x,
      DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF x,
      DY.BytesView.view?_pack_eq_none DY.PQKem.Encap.SubF x,
      DY.BytesView.view?_pack_eq_none DY.PQKem.SharedSecret.SubF x]
  rfl

theorem length_flatMap_toBEBytes4 :
    ∀ l : List (BitVec 32), (l.flatMap (ByteSpecs.toBEBytes 4)).length = 4 * l.length
  | [] => rfl
  | _ :: ws => by
    simp only [List.flatMap_cons, List.length_append, ByteSpecs.toBEBytes, List.length_ofFn,
      length_flatMap_toBEBytes4 ws, List.length_cons]
    omega

theorem length_byteSpecs_hmacWith
    (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState) (k m : HwBytes) :
    (ByteSpecs.hmacWith F k m).length = 32 := by
  unfold ByteSpecs.hmacWith ByteSpecs.sha256With
  rw [length_flatMap_toBEBytes4, List.Vector.toList_length]

def localAliceStartState (tr : ExecTrace) (b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) : DY.Libsignal.TripleRatchet.TRState :=
  let dhsA := randTerm (tr.length + 2) 32
  let (rkA, cksA) := DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk dhsA
  { peer := b
    myIk := DY.Libsignal.PQXDH.serializedIk o.ikA
    peerIk := DY.Libsignal.PQXDH.serializedIk o.ikB
    rk := rkA
    dhs := dhsA
    cks := cksA
    ns := 0
    pn := 0
    sid := DY.Concat.concat (DY.DiffieHellman.dhPk dhsA) o.keys.rk
    initiator := true
    rIdx := 1
    recv := [{ ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }]
    spqr := DY.Spqr.spqrInit o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B }

def localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) : ExecTrace :=
  let dhsA := randTerm (tr.length + 2) 32
  let stA := localAliceStartState tr b o
  ((((((((tr.append (RndE 32)).append (RndE 32)).append (RndE 32)).append (NetE o.ek)).append
    (NetE o.ct)).append
    (PQEvE (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))).append
    (TREvE (.InitSession a b (DY.DiffieHellman.dhPk dhsA) o.spk))).append
    (CEvE (.HandshakeSession (stA.sessionInfo a) (tr.length + 5)))).append (TRStE a stA)

theorem length_append_entry {T : Type} [DY.ExecTraceTypes.Has T] (tr : ExecTrace) (x : T) :
    (tr.append x).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem at?_append_eq_of_eq {T S : Type} [DY.ExecTraceTypes.Has T] [DY.ExecTraceTypes.Has S]
    (tr : ExecTrace) (x : S) {i : Nat} (hi : i = tr.length) :
    ((tr.append x).at? i : Option T) = DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) := by
  subst hi; exact Symbolic.Swarm.CREF.at?_append_length tr x

local macro "at?_localAliceStartTr_tac" : tactic =>
  `(tactic| (dsimp only [localAliceStartTr]
             repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
             rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry]; try omega)]
             rfl))

theorem newIndices_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    newIndices tr (localAliceStartTr tr a b o) =
      [tr.length, tr.length + 1, tr.length + 2, tr.length + 3, tr.length + 4,
       tr.length + 5, tr.length + 6, tr.length + 7, tr.length + 8] := by
  unfold newIndices
  have hlen : (localAliceStartTr tr a b o).length = tr.length + 9 := by
    dsimp only [localAliceStartTr]; simp only [length_append_entry]
  rw [hlen, Nat.add_sub_cancel_left]; simp [List.range', Nat.add_assoc]

theorem newRandoms_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    newRandoms tr (localAliceStartTr tr a b o) =
      [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) 32, 32), (randTerm (tr.length + 2) 32, 32)] := by
  unfold newRandoms; rw [newIndices_localAliceStartTr]
  have h0 : ((localAliceStartTr tr a b o).at? tr.length : Option DY.Random.ExecEntryT) = some (RndE 32) := by at?_localAliceStartTr_tac
  have h1 : ((localAliceStartTr tr a b o).at? (tr.length + 1) : Option DY.Random.ExecEntryT) = some (RndE 32) := by at?_localAliceStartTr_tac
  have h2 : ((localAliceStartTr tr a b o).at? (tr.length + 2) : Option DY.Random.ExecEntryT) = some (RndE 32) := by at?_localAliceStartTr_tac
  have h3 : ((localAliceStartTr tr a b o).at? (tr.length + 3) : Option DY.Random.ExecEntryT) = none := by at?_localAliceStartTr_tac
  have h4 : ((localAliceStartTr tr a b o).at? (tr.length + 4) : Option DY.Random.ExecEntryT) = none := by at?_localAliceStartTr_tac
  have h5 : ((localAliceStartTr tr a b o).at? (tr.length + 5) : Option DY.Random.ExecEntryT) = none := by at?_localAliceStartTr_tac
  have h6 : ((localAliceStartTr tr a b o).at? (tr.length + 6) : Option DY.Random.ExecEntryT) = none := by at?_localAliceStartTr_tac
  have h7 : ((localAliceStartTr tr a b o).at? (tr.length + 7) : Option DY.Random.ExecEntryT) = none := by at?_localAliceStartTr_tac
  have h8 : ((localAliceStartTr tr a b o).at? (tr.length + 8) : Option DY.Random.ExecEntryT) = none := by at?_localAliceStartTr_tac
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, RndE]

theorem getEventAt_pq_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    let tr' := localAliceStartTr tr a b o
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent tr.length = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 1) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 2) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 3) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 4) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 5) =
      some (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 6) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 7) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 8) = none := by
  dsimp only
  have h0 : ((localAliceStartTr tr a b o).at? tr.length : Option PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h1 : ((localAliceStartTr tr a b o).at? (tr.length + 1) : Option PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h2 : ((localAliceStartTr tr a b o).at? (tr.length + 2) : Option PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h3 : ((localAliceStartTr tr a b o).at? (tr.length + 3) : Option PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h4 : ((localAliceStartTr tr a b o).at? (tr.length + 4) : Option PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h5 : ((localAliceStartTr tr a b o).at? (tr.length + 5) : Option PQXDHEntry) =
      some (PQEvE (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys)) := by at?_localAliceStartTr_tac
  have h6 : ((localAliceStartTr tr a b o).at? (tr.length + 6) : Option PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h7 : ((localAliceStartTr tr a b o).at? (tr.length + 7) : Option PQXDHEntry) = none := by at?_localAliceStartTr_tac
  have h8 : ((localAliceStartTr tr a b o).at? (tr.length + 8) : Option PQXDHEntry) = none := by at?_localAliceStartTr_tac
  simp [DY.Trace.getEventAt_eq_1, h0, h1, h2, h3, h4, h5, h6, h7, h8, PQEvE]

theorem getEventAt_tr_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    let tr' := localAliceStartTr tr a b o
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent tr.length = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 1) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 2) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 3) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 4) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 5) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 6) =
      some (.InitSession a b (DY.DiffieHellman.dhPk (randTerm (tr.length + 2) 32)) o.spk) ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 7) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 8) = none := by
  dsimp only
  have h0 : ((localAliceStartTr tr a b o).at? tr.length : Option TREntry) = none := by at?_localAliceStartTr_tac
  have h1 : ((localAliceStartTr tr a b o).at? (tr.length + 1) : Option TREntry) = none := by at?_localAliceStartTr_tac
  have h2 : ((localAliceStartTr tr a b o).at? (tr.length + 2) : Option TREntry) = none := by at?_localAliceStartTr_tac
  have h3 : ((localAliceStartTr tr a b o).at? (tr.length + 3) : Option TREntry) = none := by at?_localAliceStartTr_tac
  have h4 : ((localAliceStartTr tr a b o).at? (tr.length + 4) : Option TREntry) = none := by at?_localAliceStartTr_tac
  have h5 : ((localAliceStartTr tr a b o).at? (tr.length + 5) : Option TREntry) = none := by at?_localAliceStartTr_tac
  have h6 : ((localAliceStartTr tr a b o).at? (tr.length + 6) : Option TREntry) =
      some (TREvE (.InitSession a b (DY.DiffieHellman.dhPk (randTerm (tr.length + 2) 32)) o.spk)) := by at?_localAliceStartTr_tac
  have h7 : ((localAliceStartTr tr a b o).at? (tr.length + 7) : Option TREntry) = none := by at?_localAliceStartTr_tac
  have h8 : ((localAliceStartTr tr a b o).at? (tr.length + 8) : Option TREntry) = none := by at?_localAliceStartTr_tac
  simp [DY.Trace.getEventAt_eq_1, h0, h1, h2, h3, h4, h5, h6, h7, h8, TREvE]

theorem eventIdx_isAliceDone_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    eventIdx isAliceDone tr (localAliceStartTr tr a b o) = some (tr.length + 5) := by
  unfold eventIdx; rw [newIndices_localAliceStartTr]
  obtain ⟨h0, h1, h2, h3, h4, h5, _, _, _⟩ := getEventAt_pq_localAliceStartTr tr a b o
  simp [h0, h1, h2, h3, h4, h5, isAliceDone]

theorem aliceVis_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (hb : DY.Libsignal.PQXDH.BundleHandles) :
    aliceVis tr (localAliceStartTr tr a b o) hb =
      { kind := .recv, terms := received tr ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList),
        layout := .bundle, anchor := none } ::
      rngEntry (randTerm tr.length 32) ::
      (kyberCoinEntries (randTerm (tr.length + 1) 32) ++
        [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]) := by
  simp [aliceVis, aliceDraws, newRandoms_localAliceStartTr, eventIdx_isAliceDone_localAliceStartTr]

theorem exposures_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    exposures tr (localAliceStartTr tr a b o) = [] := by
  unfold exposures
  rw [newIndices_localAliceStartTr]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := getEventAt_pq_localAliceStartTr tr a b o
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩ := getEventAt_tr_localAliceStartTr tr a b o
  simp [pqExposureAt, trExposureAt, p0, p1, p2, p3, p4, p5, p6, p7, p8,
    t0, t1, t2, t3, t4, t5, t6, t7, t8]

theorem isSome_bind_local {α β : Type} {x : DY.Traceful α} {f : α → DY.Traceful β}
    {tr : ExecTrace} (h : ((x >>= f).run tr).1.isSome = true) :
    ∃ a, (x.run tr).1 = some a ∧ ((f a).run (x.run tr).2.val).1.isSome = true := by
  rw [run_bind_fst] at h
  rcases hx : (x.run tr).1 with _ | a
  · rw [hx] at h; cases h
  · rw [hx] at h; exact ⟨a, rfl, h⟩

theorem bind_aliceHandshake_at_local {Inv : ExecTrace → Prop} {α : Type}
    (a b : DY.Participant) (idStateIdx regIdxB : Nat) (bh : DY.Libsignal.PQXDH.BundleHandles)
    {f : DY.Libsignal.PQXDH.AliceHandshakeOut → DY.Traceful α}
    (tr : ExecTrace) (hInv : Inv tr) (habort : Inv (tr.append (RndE 32)))
    (hf : ∀ (ikA ikB _vkB spk spkSig pqpk pqpkSig : DY.Bytes) (opk : Option DY.Bytes) (_honest : Bool),
      NetMsgAt spk bh.spk tr → NetMsgAt spkSig bh.spkSig tr →
      NetMsgAt pqpk bh.pqpk tr → NetMsgAt pqpkSig bh.pqpkSig tr →
      ((bh.opk = none ∧ opk = none) ∨ (∃ idx o, bh.opk = some idx ∧ opk = some o ∧ NetMsgAt o idx tr)) →
      Inv ((f (aliceOut tr ikA ikB spk pqpk opk)).run ((tr.append (RndE 32)).append (RndE 32))).2.val) :
    Inv (((DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh >>= f).run tr).2.val) := by
  unfold DY.Libsignal.PQXDH.aliceHandshake
  rw [run_bind_assoc_snd]; apply bind_getKey_at a idStateIdx .identity tr hInv; intro ikA _
  rw [run_bind_assoc_snd]; apply bind_lookupIdentity_at b regIdxB tr hInv; intro ikB vkB honest _
  rw [run_bind_assoc_snd]; apply bind_receiveMessage_at bh.spk tr hInv; intro spk hspk _
  rw [run_bind_assoc_snd]; apply bind_receiveMessage_at bh.spkSig tr hInv; intro spkSig hspkSig _
  rw [run_bind_assoc_snd]; apply bind_receiveMessage_at bh.pqpk tr hInv; intro pqpk hpq _
  rw [run_bind_assoc_snd]; apply bind_receiveMessage_at bh.pqpkSig tr hInv; intro pqpkSig hpqSig _
  rw [run_bind_assoc_snd]; apply bind_guardP_at _ tr hInv; intro _
  rw [run_bind_assoc_snd]; apply bind_guardP_at _ tr hInv; intro _
  rcases hbh : bh.opk with _ | opkIdx
  · change Inv ((((Pure.pure none : DY.Traceful (Option DY.Bytes)) >>=
      aliceHandshakeJp ikA ikB spk pqpk >>= f).run tr).2.val)
    rw [run_bind_assoc_snd, run_pure_bind_snd]
    exact bind_aliceHandshakeJp_at ikA ikB spk pqpk none tr habort fun _ _ =>
      hf ikA ikB vkB spk spkSig pqpk pqpkSig none honest hspk hspkSig hpq hpqSig (.inl ⟨hbh, rfl⟩)
  · change Inv ((((DY.Network.receiveMessage opkIdx >>= fun o =>
        (Pure.pure (some o) : DY.Traceful (Option DY.Bytes)) >>=
          aliceHandshakeJp ikA ikB spk pqpk) >>= f).run tr).2.val)
    rw [run_bind_assoc_snd]; apply bind_receiveMessage_at opkIdx tr hInv; intro o hopk _
    rw [run_bind_assoc_snd, run_pure_bind_snd]
    exact bind_aliceHandshakeJp_at ikA ikB spk pqpk (some o) tr habort fun _ _ =>
      hf ikA ikB vkB spk spkSig pqpk pqpkSig (some o) honest hspk hspkSig hpq hpqSig
        (.inr ⟨opkIdx, o, hbh, rfl, hopk⟩)

theorem aliceStart_ok_eq_localAliceStartTr {tr : ExecTrace} {a b : DY.Participant}
    {idStateIdx regIdxB : Nat} {bh : DY.Libsignal.PQXDH.BundleHandles}
    (hok : (Step.aliceStart a b idStateIdx regIdxB bh).ok tr = true) :
    ∃ ikA ikB spk spkSig pqpk pqpkSig opk,
      NetMsgAt spk bh.spk tr ∧ NetMsgAt spkSig bh.spkSig tr ∧
      NetMsgAt pqpk bh.pqpk tr ∧ NetMsgAt pqpkSig bh.pqpkSig tr ∧
      ((bh.opk = none ∧ opk = none) ∨ (∃ idx o, bh.opk = some idx ∧ opk = some o ∧ NetMsgAt o idx tr)) ∧
      (Step.aliceStart a b idStateIdx regIdxB bh).next tr =
        localAliceStartTr tr a b (aliceOut tr ikA ikB spk pqpk opk) := by
  have hnext_eq : (Step.aliceStart a b idStateIdx regIdxB bh).next tr =
      ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).2.val :=
    Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_next
      DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, bh) tr
  have hok_eq : ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).1.isSome = true :=
    (Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_ok
      DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, bh) tr).symm.trans hok
  rw [hnext_eq]
  have hP : tr.length + 7 ≤ ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).2.val.length →
      ∃ ikA ikB spk spkSig pqpk pqpkSig opk,
        NetMsgAt spk bh.spk tr ∧ NetMsgAt spkSig bh.spkSig tr ∧
        NetMsgAt pqpk bh.pqpk tr ∧ NetMsgAt pqpkSig bh.pqpkSig tr ∧
        ((bh.opk = none ∧ opk = none) ∨ (∃ idx o, bh.opk = some idx ∧ opk = some o ∧ NetMsgAt o idx tr)) ∧
        ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).2.val =
          localAliceStartTr tr a b (aliceOut tr ikA ikB spk pqpk opk) := by
    simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
      only [DY.Libsignal.Composed.aliceStart_eq_inline]
    refine bind_aliceHandshake_at_local
      (Inv := fun t => tr.length + 7 ≤ t.length →
        ∃ ikA ikB spk spkSig pqpk pqpkSig opk,
          NetMsgAt spk bh.spk tr ∧ NetMsgAt spkSig bh.spkSig tr ∧
          NetMsgAt pqpk bh.pqpk tr ∧ NetMsgAt pqpkSig bh.pqpkSig tr ∧
          ((bh.opk = none ∧ opk = none) ∨ (∃ idx o, bh.opk = some idx ∧ opk = some o ∧ NetMsgAt o idx tr)) ∧
          t = localAliceStartTr tr a b (aliceOut tr ikA ikB spk pqpk opk))
      a b idStateIdx regIdxB bh tr (fun h => by omega)
      (fun h => by simp only [length_append_entry] at h; omega) ?_
    intro ikA ikB _ spk spkSig pqpk pqpkSig opk _ hspk hspkSig hpq hpqSig hopk _
    refine ⟨ikA, ikB, spk, spkSig, pqpk, pqpkSig, opk, hspk, hspkSig, hpq, hpqSig, hopk, ?_⟩
    simp only [DY.Libsignal.TripleRatchet.traceLength,
      DY.Random.genRand_eq_1,
      DY.Network.sendMessage_eq_1,
      DY.ProtocolEvent.logEvent_eq_1,
      DY.PersistentLocalState.storeLocalState_eq_1,
      DY.PersistentGlobalState.storeGlobalState_eq_1,
      DY.appendEntry_eq_1,
      run_bind_fst, run_bind_snd, DY.Traceful.run_mk, DY.Traceful.run_pure,
      length_append_entry, Nat.add_assoc]
    rfl
  refine hP ?_
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
    only [DY.Libsignal.Composed.aliceStart_eq_inline] at hok_eq ⊢
  obtain ⟨w, hhs, _⟩ := isSome_bind_local hok_eq
  rw [run_bind_snd, hhs]
  set t_hs := ((DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh).run tr).2.val
  have hle : tr.length ≤ t_hs.length :=
    DY.Trace.length_le _ _ ((DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh).run tr).2.property
  dsimp only
  simp only [DY.Libsignal.TripleRatchet.traceLength,
    DY.Random.genRand_eq_1,
    DY.Network.sendMessage_eq_1,
    DY.ProtocolEvent.logEvent_eq_1,
    DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1,
    run_bind_fst, run_bind_snd, DY.Traceful.run_mk, DY.Traceful.run_pure, length_append_entry]
  omega

end
end Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept
