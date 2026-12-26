/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SpqrV1Sync.TopLog
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain
import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly

/-!
# Early-Round Tape Independence for Alice's SPQR V1 Sends

**Checked by Lean.** Proves that once Alice (the SPQR V1 `a2b` initiator) has completed her first
send (leaving `.keysUnsampled`), her braid state remains in `{.keysSampled, .headerSent}` for the
first 29 received messages because `CIPHERTEXT1_SIZE / 2 = 480` requires `30` points on lane 0
(`necessaryPoints 0 = 30`) while each `PolyDecoder.addChunk` pushes at most one point into lane 0.
On both `.keysSampled` and `.headerSent`, `States.send` ignores the RNG tape, so
`(spqrV1SessionUniformCoins F K).send` is deterministic (independent of its 512-bit send coins).

Used by `SessionAttack` to deterministically advance Alice's SPQR state across epoch 13 after
corrupting Alice at epoch 11 (`corr .A`).
-/

public section

set_option autoImplicit false

namespace CryptoVerification.Tests.NonVacuity.UnboundedWins.SpqrEarlyTape

open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1Sync.InSync (St Msg)
open CryptoVerification.SpqrV1Sync.TopLog (TopInv Ghost authOf)
open CryptoVerification.SpqrV1Sync.TopSync (topBytes topPb)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSM.Corr (SpqrGameState)

/-! ## Lane-0 point count bounds on `PolyDecoder` -/

private theorem sortedSetPt_replace_len_le (s : SortedSetPt) (pt : Pt) :
    (s.replace pt).1.len ≤ s.len + 1 := by
  unfold SortedSetPt.replace SortedSetPt.len
  cases h : s.binarySearch pt with
  | ok idx => simp
  | error idx =>
    simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega

private theorem sortedSetPt_push_len_le (s : SortedSetPt) (pt : Pt) :
    (s.push pt).1.len ≤ s.len + 1 := by
  unfold SortedSetPt.push SortedSetPt.len
  cases h : s.vec.getLast? with
  | none =>
    simp only [List.length_singleton]
    omega
  | some last =>
    dsimp only
    cases hcmp : Pt.cmp pt last with
    | gt => simp
    | eq => simp only [List.length_append, List.length_dropLast, List.length_singleton]; omega
    | lt => exact sortedSetPt_replace_len_le s pt

private theorem addChunkLoop_pts0_of_pos (chunk : Chunk) :
    ∀ (rem i : Nat) (self self' : PolyDecoder),
      1 ≤ i → i + rem ≤ 16 → self.pts.length = 16 →
      PolyDecoder.addChunkLoop chunk i rem self = .ok self' →
      self'.ptsNeeded = self.ptsNeeded ∧
      self'.isComplete = self.isComplete ∧
      self'.pts.length = 16 ∧
      self'.pts[0]? = self.pts[0]?
  | 0, _, self, self', _, _, hlen, hok => by
    simp only [PolyDecoder.addChunkLoop, Except.ok.injEq] at hok
    subst hok; exact ⟨rfl, rfl, hlen, rfl⟩
  | rem + 1, i, self, self', hi1, hle, hlen, hok => by
    unfold PolyDecoder.addChunkLoop at hok
    dsimp only at hok
    have hpoly : (chunk.index.toNat * 16 + i) % 16 = i := by omega
    have hpoly_ne : i ≠ 0 := by omega
    rw [hpoly] at hok
    cases hget : self.pts[i]? with
    | none => simp [hget] at hok
    | some polyPts =>
      simp only [hget] at hok
      let self₁ : PolyDecoder :=
        if (chunk.index.toNat * 16 + i) / 16 < self.necessaryPoints i ||
            polyPts.len < self.necessaryPoints i then
          let (polyPts', _, _) := polyPts.push
            { x := GF16.new (BitVec.ofNat 16 ((chunk.index.toNat * 16 + i) / 16)),
              y := GF16.new
                (((chunk.data.get ⟨(i * 2) % 32, Nat.mod_lt _ (by decide)⟩).zeroExtend 16 <<< 8) +
                 (chunk.data.get ⟨(i * 2 + 1) % 32, Nat.mod_lt _ (by decide)⟩).zeroExtend 16) }
          { self with pts := self.pts.set i polyPts' }
        else self
      have h1 : self₁.ptsNeeded = self.ptsNeeded ∧ self₁.isComplete = self.isComplete ∧
          self₁.pts.length = 16 ∧ self₁.pts[0]? = self.pts[0]? := by
        dsimp only [self₁]
        split_ifs
        · refine ⟨rfl, rfl, by simp [hlen], ?_⟩
          exact List.getElem?_set_ne hpoly_ne
        · exact ⟨rfl, rfl, hlen, rfl⟩
      have ih := addChunkLoop_pts0_of_pos chunk rem (i + 1) self₁ self' (by omega) (by omega)
        h1.2.2.1 hok
      exact ⟨ih.1.trans h1.1, ih.2.1.trans h1.2.1, ih.2.2.1, ih.2.2.2.trans h1.2.2.2⟩

private theorem addChunk_pts0_le (self self' : PolyDecoder) (chunk : Chunk) (s0 : SortedSetPt)
    (hlen : self.pts.length = 16) (hs0 : self.pts[0]? = some s0)
    (hok : self.addChunk chunk = .ok self') :
    self'.ptsNeeded = self.ptsNeeded ∧
    self'.isComplete = self.isComplete ∧
    self'.pts.length = 16 ∧
    ∃ s0', self'.pts[0]? = some s0' ∧ s0'.len ≤ s0.len + 1 := by
  unfold PolyDecoder.addChunk PolyDecoder.addChunkLoop at hok
  have hpoly0 : (chunk.index.toNat * 16 + 0) % 16 = 0 := by omega
  simp only [hpoly0, hs0] at hok
  let pt0 : Pt :=
    { x := GF16.new (BitVec.ofNat 16 ((chunk.index.toNat * 16 + 0) / 16)),
      y := GF16.new
        (((chunk.data.get ⟨(0 * 2) % 32, Nat.mod_lt _ (by decide)⟩).zeroExtend 16 <<< 8) +
         (chunk.data.get ⟨(0 * 2 + 1) % 32, Nat.mod_lt _ (by decide)⟩).zeroExtend 16) }
  let self₁ : PolyDecoder :=
    if (chunk.index.toNat * 16 + 0) / 16 < self.necessaryPoints 0 ||
        s0.len < self.necessaryPoints 0 then
      { self with pts := self.pts.set 0 (s0.push pt0).1 }
    else self
  have h1 : self₁.ptsNeeded = self.ptsNeeded ∧ self₁.isComplete = self.isComplete ∧
      self₁.pts.length = 16 ∧ ∃ s0', self₁.pts[0]? = some s0' ∧ s0'.len ≤ s0.len + 1 := by
    dsimp only [self₁]
    split_ifs
    · refine ⟨rfl, rfl, by simp [hlen], (s0.push pt0).1, ?_, sortedSetPt_push_len_le s0 pt0⟩
      rw [List.getElem?_set_self (by omega)]
    · exact ⟨rfl, rfl, hlen, s0, hs0, Nat.le_succ _⟩
  obtain ⟨hn1, hc1, hl1, s0', hs0', hle'⟩ := h1
  have hrest := addChunkLoop_pts0_of_pos chunk 15 1 self₁ self' (by omega) (by omega) hl1 hok
  exact ⟨hrest.1.trans hn1, hrest.2.1.trans hc1, hrest.2.2.1, s0', hrest.2.2.2.trans hs0', hle'⟩

private theorem collectPointsVecs_retNone_true (self : PolyDecoder) :
    ∀ (rem i : Nat) (acc : List (List Pt)) (retNone : Bool) (vecs : List (List Pt)),
      PolyDecoder.collectPointsVecs self i rem true acc = .ok (retNone, vecs) →
      retNone = true
  | 0, _, _, _, _, h => by simp [PolyDecoder.collectPointsVecs] at h; exact h.1
  | rem + 1, i, acc, retNone, vecs, h => by
    unfold PolyDecoder.collectPointsVecs at h
    cases hget : self.pts[i]? with
    | none => simp [hget] at h
    | some pts =>
      simp only [hget] at h
      split_ifs at h
      · exact collectPointsVecs_retNone_true self rem (i + 1) acc retNone vecs h
      · exact collectPointsVecs_retNone_true self rem (i + 1) _ retNone vecs h

private theorem mapError_ok_iff {ε₁ ε₂ α : Type} (f : ε₁ → ε₂) (x : Except ε₁ α) (a : α) :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

private theorem decodedMessage_eq_none_of_pts0_lt (self : PolyDecoder) (s0 : SortedSetPt)
    (hlen : self.pts.length = 16) (hs0 : self.pts[0]? = some s0)
    (hlt : s0.len < self.necessaryPoints 0)
    (res : Option (List (BitVec 8))) (hok : self.decodedMessage = .ok res) :
    res = none := by
  unfold PolyDecoder.decodedMessage at hok
  by_cases hcomp : self.isComplete = true
  · simp only [hcomp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hok; exact hok.symm
  · simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at hok
    rw [hlen] at hok
    unfold PolyDecoder.collectPointsVecs at hok
    simp only [hs0, hlt, ↓reduceIte] at hok
    cases hc : PolyDecoder.collectPointsVecs self 1 15 true [] with
    | error e => simp [hc, bind, Except.bind] at hok
    | ok p =>
      rcases p with ⟨retNone, vecs⟩
      have hrt : retNone = true := collectPointsVecs_retNone_true self 15 1 [] retNone vecs hc
      simp only [hc, hrt, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hok
      exact hok.symm

/-! ## Early-round Alice braid invariant (`AliceEarly`) -/

/-- Alice's SPQR V1 braid state after her first send and at most `k` received messages: she is in
`.keysSampled` or `.headerSent` with at most `k` points on lane 0 of `receiving_ct1` (which needs
`30` points to decode the 960-byte ML-KEM `ct1`). -/
def AliceEarly (F : ShaCompress) (k : ℕ) : St F → Prop
  | .keysSampled _ => True
  | .headerSent s =>
    s.receiving_ct1.ptsNeeded = 480 ∧
    s.receiving_ct1.pts.length = 16 ∧
    ∃ s0, s.receiving_ct1.pts[0]? = some s0 ∧ s0.len ≤ k
  | _ => False

/-- Sending from `.keysUnsampled` moves Alice into `.keysSampled` (`AliceEarly F 0`). -/
theorem aliceEarly_of_keysUnsampled_send (F : ShaCompress) (K : MlKem)
    (s : Chunked.SendEk.KeysUnsampled (spqrAuthApi F)) (tape tape' : Bytes)
    (out : V1Send spqrPolyApi (spqrAuthApi F))
    (h : (States.keysUnsampled (P := spqrPolyApi) s).send K tape = .ok (out, tape')) :
    AliceEarly F 0 out.state := by
  unfold States.send at h
  dsimp only at h
  cases hs : StatesResult.ofPanic (s.send_hdr_chunk K spqrPolyApi tape) with
  | error e => simp [hs, bind, Except.bind] at h
  | ok v =>
    rcases v with ⟨s', chunk, t'⟩
    simp only [hs, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    trivial

/-- On any `AliceEarly F k` state, `States.send` produces the exact same `V1Send` regardless of
the RNG tape, and preserves `AliceEarly F k`. -/
theorem aliceEarly_send_tape_indep (F : ShaCompress) (K : MlKem) (k : ℕ) (st : St F)
    (hEarly : AliceEarly F k st) (tape₁ tape₂ : Bytes) :
    (st.send K tape₁).map Prod.fst = (st.send K tape₂).map Prod.fst ∧
    ∀ out tape', st.send K tape₁ = .ok (out, tape') → AliceEarly F k out.state := by
  cases st with
  | keysSampled s =>
    unfold States.send
    dsimp only
    cases h : StatesResult.ofPanic s.send_hdr_chunk with
    | error e =>
      simp only [bind, Except.bind, Except.map, true_and]
      intro out tape' hEq; cases hEq
    | ok v =>
      rcases v with ⟨s', chunk⟩
      simp only [bind, Except.bind, Except.map, Except.ok.injEq, Prod.mk.injEq, true_and]
      intro out tape' hEq
      rcases hEq with ⟨rfl, _⟩
      trivial
  | headerSent s =>
    rcases hEarly with ⟨hpts, hlen, s0, hs0, hle⟩
    unfold States.send
    dsimp only
    cases h : StatesResult.ofPanic s.send_ek_chunk with
    | error e =>
      simp only [bind, Except.bind, Except.map, true_and]
      intro out tape' hEq; cases hEq
    | ok v =>
      rcases v with ⟨s', chunk⟩
      have hrec : s'.receiving_ct1 = s.receiving_ct1 := by
        unfold StatesResult.ofPanic Chunked.SendEk.HeaderSent.send_ek_chunk at h
        cases hn : spqrPolyApi.next_chunk s.sending_ek with
        | error e =>
          simp only [hn, liftM, monadLift, MonadLift.monadLift, bind, Except.bind] at h
          cases h
        | ok p =>
          simp only [hn, liftM, monadLift, MonadLift.monadLift, bind, Except.bind] at h
          cases h; rfl
      simp only [bind, Except.bind, Except.map, Except.ok.injEq, Prod.mk.injEq, true_and]
      intro out tape' hEq
      rcases hEq with ⟨rfl, _⟩
      exact ⟨hrec ▸ hpts, hrec ▸ hlen, s0, hrec ▸ hs0, hle⟩
  | _ => cases hEarly

/-- While `k < 29`, receiving any SPQR V1 message on an `AliceEarly F k` state preserves
`AliceEarly F (k + 1)`. -/
theorem aliceEarly_recv (F : ShaCompress) (K : MlKem) (k : ℕ) (hk : k < 29) (st : St F)
    (hEarly : AliceEarly F k st) (m : Msg) (out : V1Recv spqrPolyApi (spqrAuthApi F))
    (h : st.recv K m = .ok out) :
    AliceEarly F (k + 1) out.state := by
  cases st with
  | keysSampled s =>
    unfold States.recv at h
    dsimp only at h
    split_ifs at h
    · cases h; trivial
    · cases hm : m.payload with
      | ct1 chunk =>
        simp only [hm] at h
        cases hr : StatesResult.ofPanic (s.recv_ct1_chunk m.epoch chunk) with
        | error e => simp [hr, bind, Except.bind] at h
        | ok hs' =>
          simp only [hr, bind, Except.bind, Except.ok.injEq] at h
          subst h
          unfold StatesResult.ofPanic Chunked.SendEk.KeysSampled.recv_ct1_chunk at hr
          split_ifs at hr
          have hdecNew : expectDecoderNew spqrPolyApi "v1/chunked/send_ek.rs:88"
              CIPHERTEXT1_SIZE = .ok
              { ptsNeeded := 480, pts := List.replicate 16 SortedSetPt.new, isComplete := false } := by
            unfold expectDecoderNew spqrPolyApi PolyDecoder.new PolyDecoder.newWithPolyCount
              CIPHERTEXT1_SIZE
            rfl
          simp only [hdecNew, bind, Except.bind] at hr
          cases ha : spqrPolyApi.add_chunk
              { ptsNeeded := 480, pts := List.replicate 16 SortedSetPt.new, isComplete := false }
              chunk with
          | error e =>
            simp only [ha, liftM, monadLift, MonadLift.monadLift, liftSpqrPanic] at hr
            cases hr
          | ok dec1 =>
            have ha' : PolyDecoder.addChunk
                { ptsNeeded := 480, pts := List.replicate 16 SortedSetPt.new, isComplete := false }
                chunk = .ok dec1 := (mapError_ok_iff _ _ _).mp ha
            simp only [ha, liftM, monadLift, MonadLift.monadLift, liftSpqrPanic] at hr
            cases hek : expectEncodeBytes spqrPolyApi "v1/chunked/send_ek.rs:92"
                (s.uc.send_ek).2 with
            | error e => simp only [hek] at hr; cases hr
            | ok enc =>
              simp only [hek] at hr
              cases hr
              obtain ⟨hpts, _, hlen, s0', hs0', hle'⟩ := addChunk_pts0_le
                { ptsNeeded := 480, pts := List.replicate 16 SortedSetPt.new, isComplete := false }
                dec1 chunk SortedSetPt.new (by simp) (by simp) ha'
              have hnew : SortedSetPt.new.len = 0 := rfl
              exact ⟨hpts, hlen, s0', hs0', by omega⟩
      | _ => simp [hm] at h; subst h; trivial
  | headerSent s =>
    rcases hEarly with ⟨hpts, hlen, s0, hs0, hle⟩
    unfold States.recv at h
    dsimp only at h
    split_ifs at h
    · cases h; exact ⟨hpts, hlen, s0, hs0, Nat.le_succ_of_le hle⟩
    · cases hm : m.payload with
      | ct1 chunk =>
        simp only [hm] at h
        cases hr : StatesResult.ofPanic (s.recv_ct1_chunk m.epoch chunk) with
        | error e => simp [hr, bind, Except.bind] at h
        | ok res =>
          simp only [hr, bind, Except.bind] at h
          unfold StatesResult.ofPanic Chunked.SendEk.HeaderSent.recv_ct1_chunk at hr
          split_ifs at hr
          cases ha : spqrPolyApi.add_chunk s.receiving_ct1 chunk with
          | error e =>
            simp only [ha, liftM, monadLift, MonadLift.monadLift, liftSpqrPanic, bind,
              Except.bind] at hr
            cases hr
          | ok dec1 =>
            have ha' : PolyDecoder.addChunk s.receiving_ct1 chunk = .ok dec1 :=
              (mapError_ok_iff _ _ _).mp ha
            obtain ⟨hpts1, _, hlen1, s0', hs0', hle'⟩ :=
              addChunk_pts0_le s.receiving_ct1 dec1 chunk s0 hlen hs0 ha'
            simp only [ha, liftM, monadLift, MonadLift.monadLift, liftSpqrPanic, bind,
              Except.bind] at hr
            cases hdm : spqrPolyApi.decoded_message dec1 with
            | error e =>
              simp only [hdm] at hr
              cases hr
            | ok d? =>
              have hdm' : dec1.decodedMessage = .ok d? := (mapError_ok_iff _ _ _).mp hdm
              have hnec : dec1.necessaryPoints 0 = 30 := by
                unfold PolyDecoder.necessaryPoints
                rw [hpts1, hpts]; decide
              have hdnone : d? = none :=
                decodedMessage_eq_none_of_pts0_lt dec1 s0' hlen1 hs0' (by omega) d? hdm'
              subst hdnone
              simp only [hdm] at hr
              cases hr
              cases h
              exact ⟨hpts1.trans hpts, hlen1, s0', hs0', by omega⟩
      | _ =>
        simp only [hm, Except.ok.injEq] at h; subst h
        exact ⟨hpts, hlen, s0, hs0, Nat.le_succ_of_le hle⟩
  | _ => cases hEarly

/-- Top-level tape independence: under `TopInv` and `AliceEarly F k (g.st .A)`, Alice's
`(spqrV1SessionUniformCoins F K).send` output is completely independent of the 512-bit send coins. -/
theorem spqrV1SessionUniformCoins_send_tape_indep (F : ShaCompress) (K : MlKem)
    (pqr0 : BitVec 256)
    (spqrS : SpqrGameState Bytes) (g : Ghost F) (hTop : TopInv F K pqr0 spqrS g)
    (k : ℕ) (hEarly : AliceEarly F k (g.st .A))
    (r₁ r₂ : BitVec 512) :
    (spqrV1SessionUniformCoins F K).send (spqrS.st .A).1 r₁ =
      (spqrV1SessionUniformCoins F K).send (spqrS.st .A).1 r₂ := by
  obtain ⟨_, ⟨vn?, ch?, chE, hw⟩, _⟩ := hTop.hparty .A
  have hsync := LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.runT_inSync F K (authOf pqr0) hTop.hrun
  have hcodec : States.from_pb spqrPolyApi (spqrAuthApi F) (g.st .A).into_pb = .ok (g.st .A) :=
    (LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.inSync_codec F K g.e g.auth g.c (g.st .A)
      (g.st .B) (g.toP .A) (g.toP .B) hsync).1
  have hsize : (topBytes F K (g.st .A) vn? ch?).length < 2 ^ 64 := by
    have hlt := hTop.hsize .A
    rwa [hw.hbytes] at hlt
  have hind := (aliceEarly_send_tape_indep F K k (g.st .A) hEarly (coinBytes r₁) (coinBytes r₂)).1
  have hdec := LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.decodeState_topBytes F K (g.st .A)
    vn? ch? hsize
  have hfrom : (spqrDeps F K).statesFromPb (g.st .A).into_pb = .ok (g.st .A) := by
    show liftStatesResult (States.from_pb spqrPolyApi (spqrAuthApi F) (g.st .A).into_pb) = _
    rw [hcodec]; rfl
  have hsend : ((spqrDeps F K).statesSend (g.st .A) (coinBytes r₁)).1 =
      ((spqrDeps F K).statesSend (g.st .A) (coinBytes r₂)).1 := by
    dsimp only [spqrDeps]
    cases h1 : (g.st .A).send K (coinBytes r₁) with
    | error e₁ =>
      cases h2 : (g.st .A).send K (coinBytes r₂) with
      | error e₂ =>
        simp only [h1, h2, Except.map, Except.error.injEq] at hind
        subst hind; cases e₁ <;> rfl
      | ok v₂ => simp [h1, h2, Except.map] at hind
    | ok v₁ =>
      rcases v₁ with ⟨out₁, t₁⟩
      cases h2 : (g.st .A).send K (coinBytes r₂) with
      | error e₂ => simp [h1, h2, Except.map] at hind
      | ok v₂ =>
        rcases v₂ with ⟨out₂, t₂⟩
        simp only [h1, h2, Except.map, Except.ok.injEq] at hind
        subst hind; rfl
  have htopSend :
      (CryptoVerification.LibsignalSpqrV1.send (spqrDeps F K) (spqrHkdfWith F)
        (topBytes F K (g.st .A) vn? ch?) (coinBytes r₁)).1 =
      (CryptoVerification.LibsignalSpqrV1.send (spqrDeps F K) (spqrHkdfWith F)
        (topBytes F K (g.st .A) vn? ch?) (coinBytes r₂)).1 := by
    unfold CryptoVerification.LibsignalSpqrV1.send
    rw [hdec]
    dsimp only [topPb]
    rw [hfrom]
    dsimp only
    cases hs1 : ((spqrDeps F K).statesSend (g.st .A) (coinBytes r₁)).1 with
    | error e => rw [← hsend, hs1]
    | ok v => rw [← hsend, hs1]
  rw [hw.hbytes]
  simp only [spqrV1SessionUniformCoins, spqrV1_eq, toSpqrModel, htopSend]

/-- `AliceEarly` is monotone in the lane-0 point bound `k`. -/
theorem aliceEarly_mono (F : ShaCompress) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (st : St F)
    (h : AliceEarly F k₁ st) : AliceEarly F k₂ st := by
  cases st with
  | keysSampled _ => trivial
  | headerSent s =>
    rcases h with ⟨h1, h2, s0, hs0, hle0⟩
    exact ⟨h1, h2, s0, hs0, hle0.trans hle⟩
  | _ => cases h

/-- Delivering any message index `j` to Alice in `ghostDeliver` advances `AliceEarly F k` to
`AliceEarly F (k + 1)` whenever `k < 29`. -/
theorem aliceEarly_ghostDeliver_A (F : ShaCompress) (K : MlKem) (g : Ghost F) (j : ℕ)
    (k : ℕ) (hk : k < 29) (hEarly : AliceEarly F k (g.st .A)) :
    AliceEarly F (k + 1) ((CryptoVerification.SpqrV1Sync.TopLog.ghostDeliver F K g .A j).st .A) := by
  unfold CryptoVerification.SpqrV1Sync.TopLog.ghostDeliver
  cases hgb : g.sentB[j]? with
  | none =>
    exact aliceEarly_mono F (Nat.le_succ k) (g.st .A) hEarly
  | some mi =>
    dsimp only
    cases hgr : (g.st .A).recv K mi.1 with
    | error _ =>
      dsimp only
      exact aliceEarly_mono F (Nat.le_succ k) (g.st .A) hEarly
    | ok out =>
      dsimp only
      split_ifs
      · cases g.c <;>
        · dsimp only
          rw [Function.update_self]
          exact aliceEarly_recv F K k hk (g.st .A) hEarly mi.1 out hgr
      · dsimp only
        rw [Function.update_self]
        exact aliceEarly_recv F K k hk (g.st .A) hEarly mi.1 out hgr

end CryptoVerification.Tests.NonVacuity.UnboundedWins.SpqrEarlyTape
