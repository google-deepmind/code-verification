/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.HeadlineClean
public import Computational.Specifications.Session.ReadableHeadline
import Computational.Tests.NonVacuity.UnboundedWins.ProbHelpers
import Computational.Tests.NonVacuity.UnboundedWins.SpqrEarlyTape
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RoundTrip
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.HeadlineV1.SendShortC
import Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import Computational.Proofs.SpqrV1Sync.TopLog
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain

/-!
# Unbounded-Adversary Non-Vacuity for Single-Session Double Ratchet + SPQR (Lemma 2)

**Checked by Lean.** Proves an unbounded-adversary attack against the live single-session `SM.gameR`
game used by Lemma 2 (`SessionSecureReadable`, `SessionScenario.advantage`):

- **Adversary (`sessionUnboundedAdv`):** Makes 28 queries, all with `r = none` (`SMHonestSendCoins`):
  1. Runs 11 alternating honest transmit+deliver epochs (`ep 1..11`, 22 queries) so Alice reaches
     epoch 11 (`≥ 10`, clearing `noAliceCorrWhileAliceBelowEpoch10` and `noBobCorrWhileAliceBelowEpoch10`
     in `configRefuseEarlyBobCorr`) and leaves the R1 window (`Party.A.sendsIn 11 = true`).
  2. Corrupts Alice at epoch 11 (`corr .A`, query #23), recovering `stA11` (root key, sender
     private key, and SPQR state) and latching `tL = some 11`.
  3. Runs epoch 12 (`transmit .B` → `c12`, `deliver .A c12`, queries #24–#25) and deterministically
     tracks Alice's intermediate root key `rk12` and SPQR state `pqrA12` from `stA11` + `c12`.
  4. Runs epoch 13 (`transmit .A` → `c13`, `deliver .B c13`, queries #26–#27), recovers Alice's
     fresh ratchet scalar `skA13'` from `c13`'s header via `Classical.epsilon` (the sole unbounded
     step), derives `rk13`, and advances Alice's SPQR state to `pqrA13` using `SpqrEarlyTape`
     (Alice's epoch-13 SPQR send is tape-independent).
  5. Issues a healed challenge `chall .B m0 m1 none` at epoch 14 (`11 + 3 ≤ 14`, query #28),
     computes Bob's epoch-14 chain key via DH commutativity and Bob's epoch-14 SPQR salt via
     `spqr.recv pqrA13`, and decrypts the challenge ciphertext.

- **Noteworthy finding (`- 120 * δ_dh`):** `RatchetState.ensureReceiverChain` only executes
  `dhRatchetStep` (and advances `epoch`) when the incoming ratchet public key does not collide with
  any of the recipient's `≤ 5` stored `receiverChains`. For a degenerate group (`δ_dh = 1`), epochs
  cannot advance to 10 and corruption is permanently blocked; across the 13 honest receives
  (`ep 1..13`, of which the first 12 draw keys subject to a subsequent `receiverChains` collision
  check), collisions occur with probability at most `60 * δ_dh` (contributing `120 * δ_dh` to
  `boolBias`), alongside `56 * δ_spqr = 2 * 28 * δ_spqr` from `HonestCoinsKemFailBound`.

- **Pointwise-in-initial-key export (`session_fixedKey_false_le`):** Holds for *every* fixed
  `k : SampledSessionKey` (`rootKey, chainKey, aliceRatchetCoins, pqrKey`), allowing
  `ComposedAttack` to lift this attack directly to arbitrary `CompositionBaseScenario` instances
  with zero link between `P` and `(C, K)`.
-/

public section

set_option autoImplicit false

namespace CryptoVerification.Tests.NonVacuity.UnboundedWins.SessionAttack

open scoped ENNReal
open OracleComp OracleSpec MeasureTheory
open CryptoGames CryptoGames.LibsignalSM Ratchet.LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM CKA
open CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E CryptoVerification.E2E.Abstract
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins spqrV1_eq toSpqrModel
  sendPanicsPureB recvPanicsB spqrDeps spqrHkdfWith coinBytes States Authenticator
  spqrPolyApi spqrAuthApi PolyDecoder)
open CryptoVerification.SpqrV1Sync.InSync (St Msg)
open CryptoVerification.SpqrV1Sync.TopLog (TopInv Ghost FifoAll authOf initGhost ghostSend
  ghostDeliver fifoAll_init fifoAll_send fifoAll_deliver fifo_window deliver_inWindow
  send_step_shape spqrSendStep_succ spqrDeliverStep_accept withLog_recv_ok fifoNext sendIdx
  posList)
open CryptoGames.LibsignalSM.Corr (SpqrGameState spqrDir spqrSendStep spqrDeliverStep)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailTrackState
  KemFailSessionTrack initKemFailTrack stepKemFailSend stepKemFailDeliver transmitRTrackHalted
  challRTrackHalted deliverRTrackHalted oracleImplRTrackHalted gameRTrackHalted
  trackHalted_good_le_gameR kemBraidParty)
open Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound (prEvent_gameRTrackHalted_cand_le
  prEvent_bind_eq_expVal expVal expVal_mono expVal_const)
open CryptoGames.LibsignalSM.Proofs.Correctness (encT_injective KeyPair_generate_publicKey
  KeyPair_generate_privateKey dh_base_ne_zero rootCreateChain_encT aesCbcDecrypt_aesCbcEncrypt
  tryFrom_new verifyMacWithAddresses_new)
open CryptoGames.LibsignalSM.Proofs.RoundTrip (RtHyp SentPq SentAddrs sentAddrs_send
  length_aesCbcEncrypt)
open CryptoVerification.Tests.NonVacuity.UnboundedWins.ProbHelpers
open CryptoVerification.Tests.NonVacuity.UnboundedWins.SpqrEarlyTape

/-! ## Plaintexts, unbounded DH inversion, and 28-query adversary -/

/-- All-zero plaintext of length `ℓ`. -/
@[expose] def plain0 (ℓ : ℕ) : Plain ℓ := ⟨List.replicate ℓ 0#8, List.length_replicate⟩

/-- All-one plaintext of length `ℓ` (distinct from `plain0 ℓ` whenever `0 < ℓ`). -/
@[expose] def plain1 (ℓ : ℕ) : Plain ℓ := ⟨List.replicate ℓ 1#8, List.length_replicate⟩

/-- `plain0 ℓ` and `plain1 ℓ` have distinct byte lists whenever `0 < ℓ`. -/
theorem plain0_ne_plain1 {ℓ : ℕ} (hℓ : 0 < ℓ) : (plain0 ℓ).toList ≠ (plain1 ℓ).toList := by
  intro h
  have h0 : (plain0 ℓ).toList[0]? = (plain1 ℓ).toList[0]? := congrArg (·[0]?) h
  simp [plain0, plain1, List.Vector.toList, hℓ] at h0

/-- Unbounded DH discrete logarithm: picks some 256-bit scalar whose encoded public key equals `pk`. -/
@[expose] noncomputable def dhDlog {Pt : Type} (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (pk : PublicKey) : BitVec 256 :=
  Classical.epsilon (fun x : BitVec 256 => encT (Dh.dh x Dh.base) = pk)

/-- Deterministic challenge-bit recovery from Alice's corrupted epoch-11 state `stA11?` and the
epoch 12, 13, 14 wire ciphertexts `(c12?, c13?, c14?)`. -/
noncomputable def recoverSessionBit {Pt : Type} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ)
    (stA11? : Option (GhostState Bytes)) (c12? c13? c14? : Option Bytes) : Bool :=
  match stA11?, c12?, c13?, c14? with
  | some stA11, some c12, some c13, some c14 =>
    match stA11.session.senderChain,
          SignalMessage.tryFrom protoSignalCodec c12,
          SignalMessage.tryFrom protoSignalCodec c13,
          SignalMessage.tryFrom protoSignalCodec c14 with
    | some sc11, .ok msg12, .ok msg13, .ok msg14 =>
      match rootCreateChain C stA11.session.rootKey msg12.senderRatchetKey sc11.ratchetKey.privateKey,
            (spqrV1SessionUniformCoins C.F K).recv stA11.session.pqRatchetState msg12.pqRatchet with
      | .ok (rk12, _), .ok (pqrA12, _) =>
        let skA13' : PrivateKey :=
          ⟨Ratchet.keyToBytesVec32 (clamp256 (dhDlog Dh encT msg13.senderRatchetKey))⟩
        match rootCreateChain C rk12 msg12.senderRatchetKey skA13',
              (spqrV1SessionUniformCoins C.F K).send pqrA12 0#512 with
        | .ok (rk13, _), some (pqrA13, _, _) =>
          match rootCreateChain C rk13 msg14.senderRatchetKey skA13',
                (spqrV1SessionUniformCoins C.F K).recv pqrA13 msg14.pqRatchet with
          | .ok (_, ck14), .ok (_, salt14) =>
            let mk14 := (ck14.messageKeys C.F).generateKeys C.F salt14
            match aesCbcDecrypt C.D mk14.cipherKey mk14.iv msg14.ciphertext with
            | some pt => pt == (plain1 ℓ).toList
            | none => false
          | _, _ => false
        | _, _ => false
      | _, _ => false
    | _, _, _, _ => false
  | _, _, _, _ => false

/-- One honest transmit+deliver round: party `P` transmits `m` with honest coins `none`, and
`P.other` receives the resulting ciphertext (returning the wire ciphertext). -/
@[expose] def runRound {ℓ : ℕ} (P : Party) (m : Plain ℓ) :
    SM.AdversaryComp (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes (Option Bytes) := do
  let c? ← SM.transmitQuery P m none
  let _ ← SM.deliverQuery P.other (c?.getD [])
  pure c?

/-- `n` alternating honest transmit+deliver rounds starting with sender `P`. -/
@[expose] def runRounds {ℓ : ℕ} : ℕ → Party → Plain ℓ →
    SM.AdversaryComp (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes Unit
  | 0, _, _ => pure ()
  | n + 1, P, m => do
    let _ ← runRound P m
    runRounds n P.other m

/-- 6-query post-epoch-11 tail of `sessionUnboundedAdv`: `corr .A`, ep 12 (`B → A`), ep 13 (`A → B`),
and ep 14 `chall .B`, returning the recovered challenge bit. -/
@[expose] noncomputable def sessionUnboundedTail {Pt : Type} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ) : SessAdvA ℓ :=
  show OracleComp (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool from do
    let stA11? ← SM.corrQuery .A
    let c12? ← runRound .B (plain0 ℓ)
    let c13? ← runRound .A (plain0 ℓ)
    let c14? ← SM.challQuery .B (plain0 ℓ) (plain1 ℓ) none
    pure (recoverSessionBit C K Dh encT ℓ stA11? c12? c13? c14?)

/-- 28-query unbounded SM adversary (all sends use `r = none`, satisfying `SMHonestSendCoins`):
11 alternating rounds (`ep 1..11`), `corr .A`, ep 12 (`B → A`), ep 13 (`A → B`), ep 14 `chall .B`. -/
@[expose] noncomputable def sessionUnboundedAdv {Pt : Type} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ) : SessAdvA ℓ :=
  show OracleComp (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool from
    runRounds 11 .A (plain0 ℓ) >>= fun _ => sessionUnboundedTail C K Dh encT ℓ

/-- Each `runRound` call makes at most 2 SM oracle queries (`transmit` and `deliver`). -/
theorem runRound_qb {ℓ : ℕ} (P : Party) (m : Plain ℓ) :
    IsQueryBoundP (runRound P m) (fun x => x matches .inr _) 2 := by
  unfold runRound SM.transmitQuery SM.deliverQuery
  simp [isQueryBoundP_query_bind_iff]

/-- `runRounds n` makes at most `2 * n` SM oracle queries. -/
theorem runRounds_qb {ℓ : ℕ} : ∀ (n : ℕ) (P : Party) (m : Plain ℓ),
    IsQueryBoundP (runRounds n P m) (fun x => x matches .inr _) (2 * n)
  | 0, _, _ => by simp [runRounds]
  | n + 1, P, m => by
    unfold runRounds
    refine (isQueryBoundP_bind (runRound_qb P m) fun _ _ => runRounds_qb n P.other m).mono ?_
    omega

/-- `sessionUnboundedAdv` makes at most 28 SM oracle queries in total. -/
theorem sessionUnboundedAdv_makesAtMostQueries {Pt : Type} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ) :
    SM.MakesAtMostQueries (sessionUnboundedAdv C K Dh encT ℓ) 28 := by
  unfold SM.MakesAtMostQueries
  have h : IsQueryBoundP (sessionUnboundedAdv C K Dh encT ℓ) (fun x => x matches .inr _) 28 := by
    unfold sessionUnboundedAdv sessionUnboundedTail
    refine (isQueryBoundP_bind (n := 22) (m := 6) (runRounds_qb 11 .A (plain0 ℓ))
      fun _ _ => ?_).mono (by omega)
    refine (isQueryBoundP_bind (n := 1) (m := 5) (by simp [SM.corrQuery])
      fun _ _ => ?_).mono (by omega)
    refine (isQueryBoundP_bind (n := 2) (m := 3) (runRound_qb .B (plain0 ℓ))
      fun _ _ => ?_).mono (by omega)
    refine (isQueryBoundP_bind (n := 2) (m := 1) (runRound_qb .A (plain0 ℓ))
      fun _ _ => ?_).mono (by omega)
    simp [SM.challQuery]
  convert h using 2
  rename_i x; cases x <;> rfl

/-- `runRound` never supplies adversary-chosen send coins (`r = none`). -/
theorem runRound_honest {ℓ : ℕ} (P : Party) (m : Plain ℓ) :
    IsQueryBoundP (runRound P m)
      (fun x => smChoosesCoins (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) x = true) 0 := by
  unfold runRound SM.transmitQuery SM.deliverQuery
  simp [isQueryBoundP_query_bind_iff, smChoosesCoins, smSpecChoosesCoins]

/-- `runRounds n` never supplies adversary-chosen send coins (`r = none`). -/
theorem runRounds_honest {ℓ : ℕ} : ∀ (n : ℕ) (P : Party) (m : Plain ℓ),
    IsQueryBoundP (runRounds n P m)
      (fun x => smChoosesCoins (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) x = true) 0
  | 0, _, _ => by simp [runRounds]
  | n + 1, P, m => by
    unfold runRounds
    simpa using isQueryBoundP_bind (runRound_honest P m) fun _ _ => runRounds_honest n P.other m

/-- `sessionUnboundedAdv` satisfies `SMHonestSendCoins` (every `transmit`/`chall` uses `r = none`). -/
theorem sessionUnboundedAdv_honestSendCoins {Pt : Type} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (ℓ : ℕ) :
    SMHonestSendCoins (sessionUnboundedAdv C K Dh encT ℓ) := by
  unfold SMHonestSendCoins sessionUnboundedAdv sessionUnboundedTail
  refine (isQueryBoundP_bind (n := 0) (m := 0) (runRounds_honest 11 .A (plain0 ℓ))
    fun _ _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (n := 0) (m := 0)
    (by
      rw [← bind_pure (SM.corrQuery .A)]
      simp [SM.corrQuery, smChoosesCoins, smSpecChoosesCoins])
    fun _ _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (n := 0) (m := 0) (runRound_honest .B (plain0 ℓ))
    fun _ _ => ?_).mono (by omega)
  refine (isQueryBoundP_bind (n := 0) (m := 0) (runRound_honest .A (plain0 ℓ))
    fun _ _ => ?_).mono (by omega)
  simp [SM.challQuery, smChoosesCoins, smSpecChoosesCoins]

/-! ## DH collision bound and latched-`cand` preservation -/

private theorem evalDist_dh_mem_list_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {δ_dh : ℝ≥0∞}
    (hX : X25519RealizesDh C Dh encPt encT)
    (hColl : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ_dh) :
    ∀ L : List PublicKey,
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
          pure (L.any (fun k => k == encT (Dh.dh x Dh.base)))] {true} ≤
        (L.length : ℝ≥0∞) * δ_dh
  | [] => by simp
  | k :: ks => by
    have hstep :
        (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
          pure ((k :: ks).any (fun y => y == encT (Dh.dh x Dh.base)))) =
        (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
          pure ((k == encT (Dh.dh x Dh.base)) || ks.any (fun y => y == encT (Dh.dh x Dh.base)))) := rfl
    rw [hstep]
    refine (evalDist_or_le ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _ _).trans ?_
    have hhead :
        𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
            pure (k == encT (Dh.dh x Dh.base))] {true} ≤ δ_dh := by
      by_cases hex : ∃ Q : Pt, encT Q = k
      · obtain ⟨Q, rfl⟩ := hex
        have hpred : ∀ x : BitVec 256,
            (encT Q == encT (Dh.dh x Dh.base)) = decide (Dh.dh x Dh.base = Q) := by
          intro x
          by_cases hq : Dh.dh x Dh.base = Q
          · simp [hq]
          · have hne : encT Q ≠ encT (Dh.dh x Dh.base) :=
              fun he => hq (encT_injective hX he).symm
            simp [hq, hne]
        have hEq :
            𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
                pure (encT Q == encT (Dh.dh x Dh.base))] {true} =
              𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} := by
          simp_rw [hpred]
          rw [show (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
                pure (decide (Dh.dh x Dh.base = Q))) =
              (fun x => decide (Dh.dh x Dh.base = Q)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))
              by simp [bind_pure_comp],
            evalDist_map_of_discrete,
            Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton true)]
          congr 1; ext x; simp
        rw [hEq]; exact hColl Q
      · have hfalse : ∀ x : BitVec 256, (k == encT (Dh.dh x Dh.base)) = false := by
          intro x
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro he; exact hex ⟨Dh.dh x Dh.base, he.symm⟩
        simp [hfalse]
    calc _ ≤ δ_dh + (ks.length : ℝ≥0∞) * δ_dh := add_le_add hhead (evalDist_dh_mem_list_le hX hColl ks)
      _ = ((k :: ks).length : ℝ≥0∞) * δ_dh := by simp [add_mul, one_mul, add_comm]

private theorem stepKemFailSend_cand_isSome (F : ShaCompress) (K : MlKem)
    (tr : KemFailTrackState F) (Q : Party) (r : BitVec 512) (h : tr.cand.isSome = true) :
    (stepKemFailSend F K tr Q r).cand.isSome = true := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  unfold stepKemFailSend
  cases (tr.st Q).send K (coinBytes r) <;> simp [hp]

private theorem stepKemFailDeliver_cand_isSome (F : ShaCompress) (K : MlKem)
    (tr : KemFailTrackState F) (Q : Party) (j : ℕ) (h : tr.cand.isSome = true) :
    (stepKemFailDeliver F K tr Q j).cand.isSome = true := by
  unfold stepKemFailDeliver
  cases h1 : tr.sentB[j]? with
  | none => exact h
  | some p =>
    dsimp only
    cases h2 : (tr.st Q).recv K p.1 with
    | error _ => exact h
    | ok out =>
      dsimp only
      split_ifs
      · cases tr.c <;> exact h
      · exact h

private theorem liftStateT_run_state {σ τ α : Type} (x : StateT σ ProbComp α) (s : σ) (t : τ) :
    ((CryptoVerification.E2E.liftStateT (m := ProbComp) (n := StateT τ ProbComp) x).run s).run t =
      (x.run s) >>= fun p => pure (p, t) := by
  unfold CryptoVerification.E2E.liftStateT
  simp [StateT.run, StateT.lift, liftM, monadLift, MonadLift.monadLift, bind_pure_comp]

private theorem simulateQ_direct_query {ι : Type} {spec : OracleSpec ι} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (query (spec := spec) q) = impl q := by
  simp

private theorem cand_isSome_preserved {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) {α : Type}
    (oa : SM.AdversaryComp St Msg (BitVec 512) C α)
    (gs : GameState St Msg C) (stTrack : KemFailSessionTrack F C)
    (hcand : stTrack.1.cand.isSome = true) :
    ∀ z ∈ support (((simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
        oracleImplRTrackHalted F K sm Δ qep cfg) oa).run gs).run stTrack),
      z.2.1.cand.isSome = true := by
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
    oracleImplRTrackHalted F K sm Δ qep cfg
  induction oa using OracleComp.inductionOn generalizing gs stTrack with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hcand
  | query_bind t c ih =>
    intro z hz
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_bind] at hz
    simp only [MonadAttach.mem_support_bind] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hyc : y.2.1.cand.isSome = true := by
      cases t with
      | inl u =>
        have hrun : (((impl (.inl u)).run gs).run stTrack) =
            ((OracleSpec.query (spec := unifSpec) u : ProbComp (Fin (u + 1))) >>=
              fun v => pure ((v, gs), stTrack)) := rfl
        rw [hrun] at hy
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
        obtain ⟨_, _, rfl⟩ := hy; exact hcand
      | inr sq =>
        rcases sq with (((tq | chq) | dq) | iq) | cq
        · -- transmit
          rcases tq with ⟨P, m, r⟩
          change y ∈ support (((transmitRTrackHalted F K sm Δ qep cfg (P, m, r)).run gs).run stTrack) at hy
          unfold transmitRTrackHalted at hy
          simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
          by_cases h1 : (!cfg.sendOK gs P) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
            subst hy; exact hcand
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hy
            by_cases h2 : gs.win = true
            · simp only [h2, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
              subst hy; exact hcand
            · simp only [h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
                MonadAttach.mem_support_bind] at hy
              obtain ⟨⟨coins, bad⟩, _, hy⟩ := hy
              cases hmg : gs.epMgmt Δ qep P bad with
              | none =>
                simp only [hmg, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                subst hy; exact hcand
              | some s₁ =>
                simp only [hmg, StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind] at hy
                have hsc := stepKemFailSend_cand_isSome F K stTrack.1 P coins hcand
                simp only [pure_bind, hsc, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                  StateT.run_set, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                subst hy; exact hsc
        · -- chall
          rcases chq with ⟨P, m₀, m₁, r⟩
          change y ∈ support (((challRTrackHalted F K sm Δ qep cfg (P, m₀, m₁, r)).run gs).run stTrack) at hy
          unfold challRTrackHalted at hy
          simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
          by_cases h1 : (!cfg.sendOK gs P) = true
          · simp only [h1, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
            subst hy; exact hcand
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hy
            by_cases h2 : gs.win = true
            · simp only [h2, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
              subst hy; exact hcand
            · simp only [h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
                MonadAttach.mem_support_bind] at hy
              obtain ⟨⟨coins, bad⟩, _, hy⟩ := hy
              cases hmg : gs.epMgmt Δ qep P bad with
              | none =>
                simp only [hmg, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                subst hy; exact hcand
              | some s₁ =>
                simp only [hmg] at hy
                by_cases h3 : (!s₁.safeCh Δ P || !cfg.base.challAllowedIn (s₁.epoch P)) = true
                · simp only [h3, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                  subst hy; exact hcand
                · simp only [h3, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                    StateT.run_get, pure_bind] at hy
                  have hsc := stepKemFailSend_cand_isSome F K stTrack.1 P coins hcand
                  simp only [pure_bind, hsc, ↓reduceIte, StateT.run_bind, StateT.run_lift,
                    StateT.run_set, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                  subst hy; exact hsc
        · -- deliver
          rcases dq with ⟨Q, w⟩
          change y ∈ support (((deliverRTrackHalted F K sm cfg (Q, w)).run gs).run stTrack) at hy
          unfold deliverRTrackHalted at hy
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind,
            liftStateT_run_state, bind_assoc, MonadAttach.mem_support_bind] at hy
          obtain ⟨⟨res, gs'⟩, _, hy⟩ := hy
          cases res with
          | none =>
            simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
            subst hy; exact hcand
          | some rr =>
            cases rr with
            | rejected =>
              simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
              subst hy; exact hcand
            | accepted t i m =>
              cases hfi : stTrack.2.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) with
              | none =>
                simp only [hfi, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
                subst hy; exact hcand
              | some j =>
                simp only [hfi, StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
                  pure_bind, support_pure, Set.mem_singleton_iff] at hy
                subst hy; exact stepKemFailDeliver_cand_isSome F K stTrack.1 Q j hcand
        · -- inject
          change y ∈ support (((CryptoVerification.E2E.liftStateT
            (m := ProbComp) (n := StateT (KemFailSessionTrack F C) ProbComp)
            (injectR sm Δ qep cfg iq)).run gs).run stTrack) at hy
          rw [liftStateT_run_state] at hy
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
          obtain ⟨_, _, rfl⟩ := hy; exact hcand
        · -- corr
          change y ∈ support (((CryptoVerification.E2E.liftStateT
            (m := ProbComp) (n := StateT (KemFailSessionTrack F C) ProbComp)
            (corrR cfg cq)).run gs).run stTrack) at hy
          rw [liftStateT_run_state] at hy
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
          obtain ⟨_, _, rfl⟩ := hy; exact hcand
    exact ih y.1.1 y.1.2 y.2 hyc z hz

/-! ## Synchronized honest-roundtrip invariant and one-step lemma -/

private def badOut {F : ShaCompress} {ℓ : ℕ} (b : Bool)
    (z : (Bool × GameState (GhostState Bytes) (Plain ℓ) Bytes) × KemFailSessionTrack F Bytes) :
    Bool :=
  !(b == z.1.1 || z.1.2.win) && z.2.1.cand.isNone

private theorem evalDist_badOut_zero_of_cand_isSome {Key RCoins : Type} [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) {ℓ : ℕ}
    (sm : SMSchemeR Key (GhostState Bytes) (Plain ℓ) (BitVec 512) RCoins Bytes)
    (Δ qep : ℕ) (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes) (b : Bool)
    (oa : SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (stTrack : KemFailSessionTrack F Bytes)
    (hcand : stTrack.1.cand.isSome = true) :
    𝒟[(((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
              (StateT (KemFailSessionTrack F Bytes) ProbComp)) +
          oracleImplRTrackHalted F K sm Δ qep cfg) oa).run gs).run stTrack) >>=
        fun z => pure (badOut b z)] {true} ≤ 0 := by
  refine evalDist_bind_le_of_support _ _ _ fun z hz => ?_
  have hc := cand_isSome_preserved F K sm Δ qep cfg oa gs stTrack hcand z hz
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hc
  simp [badOut, hp]

/-- Exact match between `KemFailTrackState` and `TopLog.Ghost`. -/
private structure TrackMatchesGhost (F : ShaCompress) (tr : KemFailTrackState F) (g : Ghost F) :
    Prop where
  hcand : tr.cand = none
  he : tr.e = g.e
  hauth : tr.auth = g.auth
  hc : tr.c = g.c
  hst : tr.st = g.st
  hsentB : tr.sentB = g.sentB
  hsendCtr : tr.sendCtr = g.sendCtr

private theorem kemGood_of_stepKemFailSend_none (F : ShaCompress) (K : MlKem)
    (tr : KemFailTrackState F) (g : Ghost F) (hTm : TrackMatchesGhost F tr g)
    (P : Party) (r : BitVec 512)
    (hnone : (stepKemFailSend F K tr P r).cand.isSome = false) :
    CryptoVerification.SpqrV1Sync.TopLog.KemGood F K g P r := by
  intro hek s r' hDraws hr'
  rcases hDraws with ⟨hc_eq, hr_st, hst_eq⟩
  unfold stepKemFailSend at hnone
  have hcand' : (match tr.cand with
      | some p => some p
      | none =>
        if CryptoVerification.SpqrV1Sync.Braid.ekSide tr.e != kemBraidParty P then
          match tr.c, tr.st P with
          | .seed s, .headerReceived _ =>
            if K.honestExchangeFails s (CryptoVerification.SpqrV1Sync.Braid.encRandOf r) then
              some (s, CryptoVerification.SpqrV1Sync.Braid.encRandOf r)
            else none
          | _, _ => none
        else none).isSome = false := by
    cases hsend : (tr.st P).send K (coinBytes r) with
    | error _ => rw [hsend] at hnone; exact hnone
    | ok _ => rw [hsend] at hnone; exact hnone
  have hbp : kemBraidParty P = CryptoVerification.SpqrV1Sync.TopLog.braidParty P := by
    cases P <;> rfl
  have hne : (CryptoVerification.SpqrV1Sync.Braid.ekSide tr.e != kemBraidParty P) = true := by
    rw [hTm.he, hbp]; simp [hek]
  rw [hTm.hcand, hne, hTm.hc, hc_eq, hTm.hst, hst_eq] at hcand'
  simp only [↓reduceIte] at hcand'
  have hhf : K.honestExchangeFails s (CryptoVerification.SpqrV1Sync.Braid.encRandOf r) = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    simp [h] at hcand'
  have hr_eq : r' = CryptoVerification.SpqrV1Sync.Braid.encRandOf r := by
    apply List.Vector.eq
    rw [hr']
    simp [CryptoVerification.SpqrV1Sync.Braid.encRandOf]
  rw [hr_eq]
  exact LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain.kemOk_of_honestFail K s _ hhf

private theorem trackMatchesGhost_send (F : ShaCompress) (K : MlKem)
    (tr : KemFailTrackState F) (g : Ghost F) (hTm : TrackMatchesGhost F tr g)
    (P : Party) (r : BitVec 512)
    (hnone : (stepKemFailSend F K tr P r).cand.isSome = false) :
    TrackMatchesGhost F (stepKemFailSend F K tr P r) (ghostSend F K g P r) := by
  have hcand0 : (stepKemFailSend F K tr P r).cand = none :=
    Option.not_isSome_iff_eq_none.mp (by simp [hnone])
  unfold stepKemFailSend ghostSend
  cases hsend : (g.st P).send K (coinBytes r) with
  | error e =>
    have hcand1 : (stepKemFailSend F K tr P r).cand = none := hcand0
    simp only [stepKemFailSend, hTm.hst, hsend] at hcand1
    simp only [hTm.he, hTm.hauth, hTm.hc, hTm.hst, hTm.hsentB, hTm.hsendCtr, hsend]
    exact ⟨by simpa [hTm.he, hTm.hc] using hcand1, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | ok v =>
    have hcand1 : (stepKemFailSend F K tr P r).cand = none := hcand0
    simp only [stepKemFailSend, hTm.hst, hsend] at hcand1
    simp only [hTm.he, hTm.hauth, hTm.hc, hTm.hst, hTm.hsentB, hTm.hsendCtr, hsend]
    exact ⟨by simpa [hTm.he, hTm.hc] using hcand1, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem trackMatchesGhost_deliver (F : ShaCompress) (K : MlKem)
    (tr : KemFailTrackState F) (g : Ghost F) (hTm : TrackMatchesGhost F tr g)
    (Q : Party) (j : ℕ) :
    TrackMatchesGhost F (stepKemFailDeliver F K tr Q j) (ghostDeliver F K g Q j) := by
  unfold stepKemFailDeliver ghostDeliver
  rw [hTm.hsentB, hTm.hst, hTm.he, hTm.hc, hTm.hauth]
  cases hget : g.sentB[j]? with
  | none => exact hTm
  | some p =>
    dsimp only
    cases hrecv : (g.st Q).recv K p.1 with
    | error e => exact hTm
    | ok out =>
      dsimp only
      split_ifs
      · cases hcg : g.c with
        | init => exact ⟨hTm.hcand, rfl, rfl, rfl, rfl, rfl, hTm.hsendCtr⟩
        | seed _ => exact ⟨hTm.hcand, rfl, rfl, rfl, rfl, rfl, hTm.hsendCtr⟩
        | both s r => exact ⟨hTm.hcand, rfl, rfl, rfl, rfl, rfl, hTm.hsendCtr⟩
      · exact ⟨hTm.hcand, rfl, rfl, rfl, rfl, rfl, hTm.hsendCtr⟩

/-- Synchronized state invariant between two honest parties right before party `P` transmits
in epoch `t + 1` (with `t ≤ 13`), carrying exact Double Ratchet and SPQR V1 state relations. -/
private structure HonestSyncInv {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idA idB : IdentityKey) (ℓ : ℕ) (b : Bool) (pqr0 : BitVec 256)
    (t : ℕ) (P : Party) (skP skOther : BitVec 256) (rkOther : RootKey) (tL? : Option ℕ)
    (needNoColl : Bool)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (spqrS : SpqrGameState Bytes) (g : Ghost C.F) : Prop where
  htLe : t ≤ 13
  hParity : (t % 2 = 0 ∧ P = .A) ∨ (t % 2 = 1 ∧ P = .B)
  -- GameState fields
  hBit : gs.b = b
  hWin : gs.win = false
  hTrans : gs.trans = []
  hChall : gs.chall = []
  hTL : gs.tL = tL?
  hEpochA : gs.epoch .A = t
  hEpochB : gs.epoch .B = t
  -- Party GhostStates
  hPartyA : (gs.st .A).party = .A
  hPartyB : (gs.st .B).party = .B
  hGsEpochA : (gs.st .A).epoch = t
  hGsEpochB : (gs.st .B).epoch = t
  -- Session metadata
  hVerP : (gs.st P).session.sessionVersion = BitVec.ofNat 32 currentVersion.toNat
  hVerO : (gs.st P.other).session.sessionVersion = BitVec.ofNat 32 currentVersion.toNat
  hIdP : (gs.st P).session.localIdentity = idsOf idA idB P ∧
    (gs.st P).session.remoteIdentity = some (idsOf idA idB P.other)
  hIdO : (gs.st P.other).session.localIdentity = idsOf idA idB P.other ∧
    (gs.st P.other).session.remoteIdentity = some (idsOf idA idB P)
  hPendA : (gs.st .A).session.pendingPreKey = decide (t ≤ 1)
  hPendB : (gs.st .B).session.pendingPreKey = false
  -- Double Ratchet key sync
  hRootO : (gs.st P.other).session.rootKey = rkOther
  hSendO : ∃ ckO, (gs.st P.other).session.senderChain = some ⟨KeyPair.generate C skOther, ckO⟩
  hRootSendP :
    let pr := Ratchet.rootKdf C.F rkOther (encPt (Dh.dh skP (Dh.dh skOther Dh.base)))
    (gs.st P).session.rootKey = pr.1 ∧
    (gs.st P).session.senderChain = some ⟨KeyPair.generate C skP, ⟨pr.2, 0⟩⟩
  hRcLenA : (gs.st .A).session.receiverChains.length ≤ 5
  hRcLenB : (gs.st .B).session.receiverChains.length ≤ 5
  hNoColl : needNoColl = true →
    (gs.st P.other).session.receiverChains.any
      (fun rc => rc.senderRatchetKey == encT (Dh.dh skP Dh.base)) = false
  -- SPQR V1 + tracker sync
  hFifo : FifoAll C.F K pqr0 spqrS g
  hTrack : TrackMatchesGhost C.F tr g
  hSentLen : spqrS.sent.length = t
  hSpqrA : (gs.st .A).session.pqRatchetState = (spqrS.st .A).1
  hSpqrB : (gs.st .B).session.pqRatchetState = (spqrS.st .B).1
  hLogCounts :
    (spqrS.st .A).2.sent.length = (t + 1) / 2 ∧
    (spqrS.st .B).2.recvd.length = (t + 1) / 2 ∧
    (spqrS.st .B).2.sent.length = t / 2 ∧
    (spqrS.st .A).2.recvd.length = t / 2
  hSendIdx :
    (sendIdx spqrS.sent .A).length = (t + 1) / 2 ∧
    (sendIdx spqrS.sent .B).length = t / 2
  hHwLen : hw.length = t
  hHwPos : ∀ wp ∈ hw,
    ∃ msg E i, SignalMessage.tryFrom protoSignalCodec wp.1 = .ok msg ∧
      spqrPos msg.pqRatchet = some (E, i) ∧ (E, i) ∈ posList (spqrS.st wp.2).2.sent
  hInitA : t = 0 → ∃ u, g.st .A = .keysUnsampled u
  hAliceEarly : 1 ≤ t → AliceEarly C.F (t / 2) (g.st .A)

private theorem init_a_ok (F : ShaCompress) (pqr0 : BitVec 256) :
    States.init_a spqrPolyApi (spqrAuthApi F) (authOf pqr0) =
      .ok (.keysUnsampled { uc := { epoch := 1#64, auth := Authenticator.new F (authOf pqr0) 1#64 } }) := by
  unfold States.init_a CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.new
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.new
  simp [spqrAuthApi, Authenticator.new, authOf, liftM, monadLift, MonadLift.monadLift, bind,
    Except.bind]
  rfl

private theorem init_b_ok (F : ShaCompress) (pqr0 : BitVec 256) :
    States.init_b spqrPolyApi (spqrAuthApi F) (authOf pqr0) =
      .ok (.noHeaderReceived
        { uc := { epoch := 1#64, auth := Authenticator.new F (authOf pqr0) 1#64 },
          receiving_hdr := CryptoVerification.SpqrV1Sync.InSync.freshDec 96 }) := by
  unfold States.init_b CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.new
    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.new
  simp [spqrAuthApi, Authenticator.new, spqrPolyApi, PolyDecoder.new,
    PolyDecoder.newWithPolyCount, CryptoVerification.SpqrV1Sync.InSync.freshDec, authOf]
  rfl

private theorem honestSyncInv_init {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idA idB : IdentityKey) (ℓ : ℕ) (b : Bool)
    (hX : X25519RealizesDh C Dh encPt encT)
    (s : BitVec 256) (k : SampledSessionKey) :
    let P_p := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    let sch := sessionSchemeFixedSpk P_p ℓ s
    let gs0 := SM.initState sch.sendPart k b
    let tr0 := initKemFailTrack C.F k.2.2
    let stA0 : St C.F := .keysUnsampled { uc := { epoch := 1#64, auth := Authenticator.new C.F (authOf k.2.2) 1#64 } }
    let stB0 : St C.F := .noHeaderReceived
      { uc := { epoch := 1#64, auth := Authenticator.new C.F (authOf k.2.2) 1#64 },
        receiving_hdr := CryptoVerification.SpqrV1Sync.InSync.freshDec 96 }
    HonestSyncInv C K Dh encPt encT idA idB ℓ b k.2.2 0 .A k.2.1 s k.1.1 none true
      gs0 tr0 []
      ⟨fun Q => (spqrV1SessionUniformCoins C.F K).withLog.init (spqrDir Q) k.2.2, [], false⟩
      (initGhost C.F k.2.2 stA0 stB0) := by
  intro P_p sch gs0 tr0 stA0 stB0
  have hInitA : initializeInitiatorSession C (spqrV1SessionUniformCoins C.F K) idA idB
      (KeyPair.generate C s).publicKey k.1.1 k.1.2 k.2.2 k.2.1 =
      .ok (((SessionState.new currentVersion idA idB
          (Ratchet.rootKdf C.F k.1.1 (encPt (Dh.dh k.2.1 (Dh.dh s Dh.base)))).1
          ((spqrV1SessionUniformCoins C.F K).init .a2b k.2.2)).addReceiverChain
          (KeyPair.generate C s).publicKey ⟨k.1.2, 0⟩).setSenderChain
          (KeyPair.generate C k.2.1)
          ⟨(Ratchet.rootKdf C.F k.1.1 (encPt (Dh.dh k.2.1 (Dh.dh s Dh.base)))).2, 0⟩) := by
    unfold initializeInitiatorSession
    dsimp only
    rw [KeyPair_generate_publicKey hX s, KeyPair_generate_privateKey C k.2.1,
      rootCreateChain_encT hX (dh_base_ne_zero hX s) k.1.1 k.2.1]
    simp [bind, Except.bind, pure, Except.pure]
  have hStA : gs0.st .A =
      ⟨.A, (((SessionState.new currentVersion idA idB
          (Ratchet.rootKdf C.F k.1.1 (encPt (Dh.dh k.2.1 (Dh.dh s Dh.base)))).1
          ((spqrV1SessionUniformCoins C.F K).init .a2b k.2.2)).addReceiverChain
          (KeyPair.generate C s).publicKey ⟨k.1.2, 0⟩).setSenderChain
          (KeyPair.generate C k.2.1)
          ⟨(Ratchet.rootKdf C.F k.1.1 (encPt (Dh.dh k.2.1 (Dh.dh s Dh.base)))).2, 0⟩).setUnacknowledgedPreKeyMessage,
        0, [0]⟩ := by
    simp [gs0, SM.initState, SMSchemeR.sendPart, sch, sessionSchemeFixedSpk, initKeysOfSampled,
      Params.initA, P_p, paramsIdsWithSpqr, hInitA]
  have hStB : gs0.st .B =
      ⟨.B, initializeRecipientSession (spqrV1SessionUniformCoins C.F K) idB idA
          (KeyPair.generate C s) k.1.1 k.1.2 k.2.2, 0, []⟩ := by
    simp [gs0, SM.initState, SMSchemeR.sendPart, sch, sessionSchemeFixedSpk, initKeysOfSampled,
      Params.initB, P_p, paramsIdsWithSpqr]
  refine
    { htLe := by omega
      hParity := Or.inl ⟨rfl, rfl⟩
      hBit := rfl
      hWin := rfl
      hTrans := rfl
      hChall := rfl
      hTL := rfl
      hEpochA := rfl
      hEpochB := rfl
      hPartyA := by rw [hStA]
      hPartyB := by rw [hStB]
      hGsEpochA := by rw [hStA]
      hGsEpochB := by rw [hStB]
      hVerP := by rw [hStA]; rfl
      hVerO := by rw [Party.other_A, hStB]; rfl
      hIdP := by rw [hStA]; exact ⟨rfl, rfl⟩
      hIdO := by rw [Party.other_A, hStB]; exact ⟨rfl, rfl⟩
      hPendA := by rw [hStA]; rfl
      hPendB := by rw [hStB]; rfl
      hRootO := by rw [Party.other_A, hStB]; rfl
      hSendO := ⟨⟨k.1.2, 0⟩, by rw [Party.other_A, hStB]; rfl⟩
      hRootSendP := by rw [hStA]; exact ⟨rfl, rfl⟩
      hRcLenA := by
        rw [hStA]
        simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
          SessionState.setUnacknowledgedPreKeyMessage, maxReceiverChains]
      hRcLenB := by
        rw [hStB]
        simp [initializeRecipientSession, SessionState.new, SessionState.setSenderChain]
      hNoColl := fun _ => by rw [Party.other_A, hStB]; rfl
      hFifo := fifoAll_init C.F K k.2.2 stA0 stB0 (init_a_ok C.F k.2.2) (init_b_ok C.F k.2.2)
      hTrack := ⟨rfl, rfl, rfl, rfl, funext fun Q => by cases Q <;> rfl, rfl, rfl⟩
      hSentLen := rfl
      hSpqrA := by rw [hStA]; rfl
      hSpqrB := by rw [hStB]; rfl
      hLogCounts := ⟨rfl, rfl, rfl, rfl⟩
      hSendIdx := ⟨rfl, rfl⟩
      hHwLen := rfl
      hHwPos := fun _ h => by cases h
      hInitA := fun _ => ⟨_, rfl⟩
      hAliceEarly := fun h => by omega }

/-! ## Deterministic `Params.send` and `Params.receive` step lemmas -/

private theorem addressCheckPasses_self (a : Option (List (BitVec 8))) :
    LibsignalAead.addressCheckPasses a a = true := by
  cases a <;> simp [LibsignalAead.addressCheckPasses]

private theorem padOrTruncatePlain_eq {ℓ : ℕ} (m : Plain ℓ) :
    Ratchet.padOrTruncatePlain ℓ m.toList = m := by
  apply List.Vector.eq
  simp [Ratchet.padOrTruncatePlain, List.Vector.toList, m.2]

private theorem mexec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s = match Mut.exec m s with
      | (.ok a, s') => Mut.exec (f a) s'
      | (.error e, s') => (.error e, s') := by
  unfold Mut.exec
  simp only [Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.run, StateT.run, StateT.bind,
    ExceptT.bindCont]
  rcases m s with ⟨res, s'⟩; cases res <;> rfl

private theorem spqrSend_not_panics_of_some (F : ShaCompress) (K : MlKem)
    (st : Bytes) (r : BitVec 512) (st' : Bytes) (salt : Salt) (pqMsg : Bytes)
    (h : (spqrV1SessionUniformCoins F K).send st r = some (st', salt, pqMsg)) :
    (spqrV1SessionUniformCoins F K).sendPanics st r = false := by
  simp only [spqrV1SessionUniformCoins, spqrV1_eq, toSpqrModel, sendPanicsPureB] at h ⊢
  cases hs : (CryptoVerification.LibsignalSpqrV1.send (spqrDeps F K) (spqrHkdfWith F) st (coinBytes r)).1 with
  | ok _ => rfl
  | error e => rw [hs] at h; cases h

private theorem spqrRecv_not_panics_of_ok (F : ShaCompress) (K : MlKem)
    (st : Bytes) (msg : Bytes) (st' : Bytes) (salt : Salt)
    (h : (spqrV1SessionUniformCoins F K).recv st msg = .ok (st', salt)) :
    (spqrV1SessionUniformCoins F K).recvPanics st msg = false := by
  simp only [spqrV1SessionUniformCoins, spqrV1_eq, toSpqrModel, recvPanicsB] at h ⊢
  cases hr : CryptoVerification.LibsignalSpqrV1.recv (spqrDeps F K) (spqrHkdfWith F) st msg with
  | ok _ => rfl
  | error e => rw [hr] at h; cases e <;> cases h

/-- Exact evaluation of `Params.send` on a synced sender state. -/
private theorem params_send_sync (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (ℓ : ℕ)
    (P : Party) (gS : GhostState Bytes) (m : Plain ℓ) (coins : BitVec 512)
    (kp : KeyPair) (ck : BitVec 256) (pqr' : Bytes) (salt : Salt) (pqMsg : Bytes)
    (hParty : gS.party = P)
    (hVer : gS.session.sessionVersion = BitVec.ofNat 32 currentVersion.toNat)
    (hId : gS.session.localIdentity = idsOf idA idB P ∧
      gS.session.remoteIdentity = some (idsOf idA idB P.other))
    (hSend : gS.session.senderChain = some ⟨kp, ⟨ck, 0⟩⟩)
    (hSpqr : (spqrV1SessionUniformCoins C.F K).send gS.session.pqRatchetState coins =
      some (pqr', salt, pqMsg))
    (hEpNot : P.sendsIn gS.epoch = false) :
    let P_p := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    let mk := ((⟨ck, 0⟩ : ChainKey).messageKeys C.F).generateKeys C.F salt
    let addrs := if gS.session.pendingPreKey then P_p.sendAddrs P else none
    let ct := aesCbcEncrypt C.E mk.cipherKey mk.iv m.toList
    let msg := SignalMessage.new C.F protoSignalCodec currentVersion mk.macKey addrs
      kp.publicKey 0 gS.session.previousCounter ct (idsOf idA idB P) (idsOf idA idB P.other) pqMsg
    let ckNext : ChainKey := ⟨bytesToKey32 (Ratchet.chainHmac C.F ck Ratchet.chainKeySeed), 1⟩
    P_p.send gS m.toList coins =
      ({ gS with
          session := { gS.session with
            senderChain := some ⟨kp, ckNext⟩
            pqRatchetState := pqr' }
          epoch := gS.epoch + 1 }, msg.serialized) := by
  intro P_p mk addrs ct msg ckNext
  have hnp : (spqrV1SessionUniformCoins C.F K).sendPanics gS.session.pqRatchetState coins = false :=
    spqrSend_not_panics_of_some C.F K _ coins pqr' salt pqMsg hSpqr
  have hVerVal : gS.session.version = BitVec.ofNat 32 currentVersion.toNat := by
    unfold SessionState.version; rw [hVer]; decide
  have hVerLt : ¬ (256 ≤ gS.session.version.toNat) := by rw [hVerVal]; decide
  have hVer8 : BitVec.ofNat 8 gS.session.version.toNat = currentVersion := by
    rw [hVerVal]; decide
  have h0ne : (0 : BitVec 32) ≠ BitVec.allOnes 32 := by decide
  have hFrom : Mut.exec OutgoingTripleRatchet.fromSessionState gS.session =
      (.ok { senderRatchetKey := kp
             senderChainKey := ⟨ck, 0⟩
             previousCounter := gS.session.previousCounter
             pqrState := gS.session.pqRatchetState
             sessionVersion := currentVersion
             localIdentityKey := idsOf idA idB P
             remoteIdentityKey := idsOf idA idB P.other },
       { gS.session with pqRatchetState := default }) := by
    unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState
    rw [mexec_bind]
    have hg1 : Mut.exec (get : Mut (SessionState Bytes) _) gS.session = (.ok gS.session, gS.session) := rfl
    rw [hg1]; dsimp only; rw [hSend]; dsimp only
    rw [mexec_bind]
    have hm1 : Mut.exec (modifyGet (fun s : SessionState Bytes => (s.pqRatchetState, { s with pqRatchetState := default })) :
        Mut (SessionState Bytes) _) gS.session = (.ok gS.session.pqRatchetState, { gS.session with pqRatchetState := default }) := rfl
    rw [hm1]; dsimp only
    rw [mexec_bind]
    have hg2 : Mut.exec (get : Mut (SessionState Bytes) _) { gS.session with pqRatchetState := default } =
        (.ok { gS.session with pqRatchetState := default }, { gS.session with pqRatchetState := default }) := rfl
    rw [hg2]; dsimp only
    have hVerEq' : ({ gS.session with pqRatchetState := default } : SessionState Bytes).version =
        gS.session.version := rfl
    rw [hVerEq', ite_eq_right (fun h => absurd h hVerLt), hId.1, hId.2, hVer8, hSend]
    rfl
  set o0 : OutgoingTripleRatchet Bytes :=
    { senderRatchetKey := kp, senderChainKey := ⟨ck, 0⟩, previousCounter := gS.session.previousCounter,
      pqrState := gS.session.pqRatchetState, sessionVersion := currentVersion,
      localIdentityKey := idsOf idA idB P, remoteIdentityKey := idsOf idA idB P.other }
  have hEnc : Mut.exec (OutgoingTripleRatchet.encrypt P_p.C P_p.codec P_p.spqr m.toList addrs coins) o0 =
      (.ok msg, { o0 with senderChainKey := ckNext, pqrState := pqr' }) := by
    unfold OutgoingTripleRatchet.encrypt
    rw [mexec_bind]
    have hg : Mut.exec (get : Mut (OutgoingTripleRatchet Bytes) _) o0 = (.ok o0, o0) := rfl
    rw [hg]; dsimp only
    simp only [show P_p.spqr = spqrV1SessionUniformCoins C.F K from rfl,
      show o0.pqrState = gS.session.pqRatchetState from rfl, hnp, hSpqr,
      Bool.false_eq_true, ↓reduceIte]
    rw [mexec_bind]
    have hnk : o0.senderChainKey.nextChainKey P_p.C.F = .ok ckNext := by
      simp [o0, ChainKey.nextChainKey, ckNext, P_p, paramsIdsWithSpqr]
    rw [hnk]
    have hl : Mut.exec (liftE (.ok ckNext) : Mut (OutgoingTripleRatchet Bytes) ChainKey) o0 = (.ok ckNext, o0) := rfl
    rw [hl]; dsimp only
    rw [mexec_bind]
    have hs : Mut.exec (set ({ o0 with senderChainKey := ckNext, pqrState := pqr' }) :
        Mut (OutgoingTripleRatchet Bytes) Unit) o0 =
        (.ok (), { o0 with senderChainKey := ckNext, pqrState := pqr' }) := rfl
    rw [hs]; rfl
  unfold Params.send SessionState.messageEncrypt
  rw [hParty, hFrom]
  dsimp only
  simp only [SessionState.encryptAddresses]
  rw [show (if gS.session.pendingPreKey = true then P_p.sendAddrs P else none) = addrs from rfl, hEnc]
  simp only [OutgoingTripleRatchet.applyToSessionState, hSend, Option.map_some, hEpNot,
    Bool.false_eq_true, ↓reduceIte]

/-- Exact evaluation of `Params.receive` on a synced receiver state when the incoming ratchet key
is fresh (not in `receiverChains`). -/
private theorem params_receive_sync {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idA idB : IdentityKey) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (hD : ∀ k x, C.D k (C.E k x) = x) (hDh : Dh.Commutes)
    (hX : X25519RealizesDh C Dh encPt encT)
    (Q : Party) (gR : GhostState Bytes) (m : Plain ℓ) (rc : BitVec 256)
    (skS skR : BitVec 256) (rkR : RootKey) (ckR : ChainKey) (prevCnt : BitVec 32)
    (addrs : Option (List (BitVec 8))) (pqr' : Bytes) (salt : Salt) (pqMsg : Bytes)
    (hParty : gR.party = Q)
    (hVer : gR.session.sessionVersion = BitVec.ofNat 32 currentVersion.toNat)
    (hId : gR.session.localIdentity = idsOf idA idB Q ∧
      gR.session.remoteIdentity = some (idsOf idA idB Q.other))
    (hRoot : gR.session.rootKey = rkR)
    (hSend : gR.session.senderChain = some ⟨KeyPair.generate C skR, ckR⟩)
    (hNoColl : gR.session.receiverChains.any
      (fun r => r.senderRatchetKey == encT (Dh.dh skS Dh.base)) = false)
    (hSpqrRecv : (spqrV1SessionUniformCoins C.F K).recv gR.session.pqRatchetState pqMsg =
      .ok (pqr', salt))
    (hSentPq : SentPq (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) pqMsg)
    (hSentAddrs : SentAddrs (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) addrs)
    (hAddrOk : LibsignalAead.addressCheckPasses addrs
      ((paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB).expectedAddrs Q) = true) :
    let P_p := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    let pr1 := Ratchet.rootKdf C.F rkR (encPt (Dh.dh skS (Dh.dh skR Dh.base)))
    let pr2 := Ratchet.rootKdf C.F pr1.1 (encPt (Dh.dh rc (Dh.dh skS Dh.base)))
    let mk := ((⟨pr1.2, 0⟩ : ChainKey).messageKeys C.F).generateKeys C.F salt
    let ct := aesCbcEncrypt C.E mk.cipherKey mk.iv m.toList
    let msg := SignalMessage.new C.F protoSignalCodec currentVersion mk.macKey addrs
      (KeyPair.generate C skS).publicKey 0 prevCnt ct (idsOf idA idB Q.other) (idsOf idA idB Q) pqMsg
    let rcNew : ReceiverChain :=
      ⟨encT (Dh.dh skS Dh.base),
        some ⟨bytesToKey32 (Ratchet.chainHmac C.F pr1.2 Ratchet.chainKeySeed), 1⟩, []⟩
    let rcs' := RatchetState.evictReceiverChains (gR.session.receiverChains ++ [rcNew])
    ∃ epochs',
      P_p.receive gR msg.serialized rc =
        some ({ gR with
            session :=
              { gR.session with
                rootKey := pr2.1
                previousCounter := if ckR.index = 0 then 0 else ckR.index - 1
                senderChain := some ⟨KeyPair.generate C rc, ⟨pr2.2, 0⟩⟩
                receiverChains := rcs'
                pendingPreKey := false
                pqRatchetState := pqr' }
            epoch := gR.epoch + 1
            chainEpochs := epochs' }, gR.epoch + 1, 1, m.toList) := by
  intro P_p pr1 pr2 mk ct msg rcNew rcs'
  have hL : LengthsOk P_p ℓ :=
    CryptoVerification.LibsignalSession.HeadlineV1.lengthsOk_paramsIdsWithSpqr_v1 C K idA idB ℓ hℓ
  have hrt : RtHyp P_p ℓ := ⟨signalRoundTripShort_proto, hL, signalEncodeFits32_proto⟩
  have hctLen : ct.length = 16 * nBlocks ℓ := by
    rw [length_aesCbcEncrypt, m.toList_length]
  have hTry : SignalMessage.tryFrom protoSignalCodec msg.serialized = .ok msg :=
    tryFrom_new C.F currentVersion mk.macKey addrs (KeyPair.generate C skS).publicKey 0 prevCnt ct
      (idsOf idA idB Q.other) (idsOf idA idB Q) pqMsg
      (hrt.parse _ ct rfl hSentPq hSentAddrs hctLen)
  have hnp : (spqrV1SessionUniformCoins C.F K).recvPanics gR.session.pqRatchetState pqMsg = false :=
    spqrRecv_not_panics_of_ok C.F K _ pqMsg pqr' salt hSpqrRecv
  have hpkS : (KeyPair.generate C skS).publicKey = encT (Dh.dh skS Dh.base) :=
    KeyPair_generate_publicKey hX skS
  have hrc1 : rootCreateChain C rkR (encT (Dh.dh skS Dh.base)) (KeyPair.generate C skR).privateKey =
      .ok (pr1.1, ⟨pr1.2, 0⟩) := by
    rw [KeyPair_generate_privateKey C skR, rootCreateChain_encT hX (dh_base_ne_zero hX skS) rkR skR]
    simp only [pr1, hDh skR skS]
  have hrc2 : rootCreateChain C pr1.1 (encT (Dh.dh skS Dh.base)) (KeyPair.generate C rc).privateKey =
      .ok (pr2.1, ⟨pr2.2, 0⟩) := by
    rw [KeyPair_generate_privateKey C rc, rootCreateChain_encT hX (dh_base_ne_zero hX skS) pr1.1 rc]
  have hFindNone : gR.session.receiverChains.findIdx?
      (fun r => r.senderRatchetKey == encT (Dh.dh skS Dh.base)) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro r hr
    by_contra h
    simp only [Bool.not_eq_false] at h
    have hany : gR.session.receiverChains.any
        (fun r => r.senderRatchetKey == encT (Dh.dh skS Dh.base)) = true :=
      List.any_eq_true.mpr ⟨r, hr, h⟩
    rw [hany] at hNoColl; cases hNoColl
  set e0 : ReceiverChain := ⟨encT (Dh.dh skS Dh.base), some ⟨pr1.2, 0⟩, []⟩
  have hFindLast :
      (RatchetState.evictReceiverChains (gR.session.receiverChains ++ [e0])).findIdx?
        (fun r => r.senderRatchetKey == encT (Dh.dh skS Dh.base)) =
      some ((RatchetState.evictReceiverChains (gR.session.receiverChains ++ [e0])).length - 1) := by
    set L := gR.session.receiverChains
    have hLnone : ∀ r ∈ L, (r.senderRatchetKey == encT (Dh.dh skS Dh.base)) = false := by
      intro r hr
      by_contra h
      simp only [Bool.not_eq_false] at h
      have hany : L.any (fun r => r.senderRatchetKey == encT (Dh.dh skS Dh.base)) = true :=
        List.any_eq_true.mpr ⟨r, hr, h⟩
      rw [hany] at hNoColl; cases hNoColl
    have hDrop : RatchetState.evictReceiverChains (L ++ [e0]) =
        L.drop ((L.length + 1) - maxReceiverChains) ++ [e0] := by
      unfold RatchetState.evictReceiverChains
      rw [List.length_append, List.length_singleton, List.drop_append]
      have hle : (L.length + 1) - maxReceiverChains ≤ L.length := by unfold maxReceiverChains; omega
      simp [Nat.sub_eq_zero_of_le hle]
    rw [hDrop]
    have hDnone : ∀ r ∈ L.drop ((L.length + 1) - maxReceiverChains),
        (r.senderRatchetKey == encT (Dh.dh skS Dh.base)) = false :=
      fun r hr => hLnone r (List.mem_of_mem_drop hr)
    have haux : ∀ (xs : List ReceiverChain),
        (∀ r ∈ xs, (r.senderRatchetKey == encT (Dh.dh skS Dh.base)) = false) →
        (xs ++ [e0]).findIdx? (fun r => r.senderRatchetKey == encT (Dh.dh skS Dh.base)) =
          some xs.length := by
      intro xs hxs
      induction xs with
      | nil => simp [e0]
      | cons x xs ih =>
        have hx : (x.senderRatchetKey == encT (Dh.dh skS Dh.base)) = false :=
          hxs x List.mem_cons_self
        simp only [List.cons_append, List.findIdx?_cons, hx, Bool.false_eq_true, ↓reduceIte,
          ih (fun r hr => hxs r (List.mem_cons_of_mem _ hr)), Option.map_some, List.length_cons]
    rw [haux _ hDnone, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  have hSetLast :
      let ev := RatchetState.evictReceiverChains (gR.session.receiverChains ++ [e0])
      ev.set (ev.length - 1) rcNew = rcs' := by
    set L := gR.session.receiverChains
    have h1 : RatchetState.evictReceiverChains (L ++ [e0]) =
        L.drop ((L.length + 1) - maxReceiverChains) ++ [e0] := by
      unfold RatchetState.evictReceiverChains
      rw [List.length_append, List.length_singleton, List.drop_append]
      have hle : (L.length + 1) - maxReceiverChains ≤ L.length := by unfold maxReceiverChains; omega
      simp [Nat.sub_eq_zero_of_le hle]
    have h2 : rcs' = L.drop ((L.length + 1) - maxReceiverChains) ++ [rcNew] := by
      change RatchetState.evictReceiverChains (L ++ [rcNew]) = _
      unfold RatchetState.evictReceiverChains
      rw [List.length_append, List.length_singleton, List.drop_append]
      have hle : (L.length + 1) - maxReceiverChains ≤ L.length := by unfold maxReceiverChains; omega
      simp [Nat.sub_eq_zero_of_le hle]
    rw [h1, h2]
    dsimp only
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel]
    have hset : ∀ (xs : List ReceiverChain), (xs ++ [e0]).set xs.length rcNew = xs ++ [rcNew] := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    exact hset _
  have hEvLenPos : 0 < (RatchetState.evictReceiverChains (gR.session.receiverChains ++ [e0])).length := by
    rw [RatchetState.evictReceiverChains, List.length_drop, List.length_append, List.length_singleton]
    unfold maxReceiverChains; omega
  have hLastElem :
      (RatchetState.evictReceiverChains (gR.session.receiverChains ++ [e0]))[
        (RatchetState.evictReceiverChains (gR.session.receiverChains ++ [e0])).length - 1]? = some e0 := by
    set L := gR.session.receiverChains
    have hdrop : RatchetState.evictReceiverChains (L ++ [e0]) =
        L.drop ((L.length + 1) - maxReceiverChains) ++ [e0] := by
      unfold RatchetState.evictReceiverChains
      rw [List.length_append, List.length_singleton, List.drop_append]
      have hle : (L.length + 1) - maxReceiverChains ≤ L.length := by unfold maxReceiverChains; omega
      simp [Nat.sub_eq_zero_of_le hle]
    rw [hdrop, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    simp
  have hVerEq : gR.session.version.toNat = currentVersion.toNat := by
    unfold SessionState.version; rw [hVer]; decide
  have hMac : msg.verifyMacWithAddresses C.F (P_p.expectedAddrs Q) (idsOf idA idB Q.other)
      (idsOf idA idB Q) mk.macKey = true :=
    verifyMacWithAddresses_new C.F protoSignalCodec currentVersion mk.macKey addrs
      (P_p.expectedAddrs Q) (KeyPair.generate C skS).publicKey 0 prevCnt ct
      (idsOf idA idB Q.other) (idsOf idA idB Q) pqMsg hAddrOk
  have hAes : aesCbcDecrypt C.D mk.cipherKey mk.iv ct = some m.toList :=
    aesCbcDecrypt_aesCbcEncrypt hD mk.cipherKey mk.iv m.toList
  have h0ne : (0 : BitVec 32) ≠ BitVec.allOnes 32 := by decide
  -- Decompose `Mut.exec` steps cleanly using `mexec_bind`.
  have hZoom : ∀ {S T α : Type} (proj : S → T) (upd : S → T → S) (act : Mut T α) (s : S),
      Mut.exec (zoom proj upd act) s =
        match Mut.exec act (proj s) with
        | (.ok a, t') => (.ok a, upd s t')
        | (.error e, t') => (.error e, upd s t') := by
    intro S T α proj upd act s
    unfold zoom
    rw [mexec_bind]
    have hg : Mut.exec (get : Mut S S) s = (.ok s, s) := rfl
    rw [hg]; dsimp only
    cases hact : Mut.exec act (proj s) with
    | mk r t' =>
      dsimp only
      rw [mexec_bind]
      have hs : Mut.exec (set (upd s t') : Mut S Unit) s = (.ok (), upd s t') := rfl
      rw [hs]; dsimp only
      cases r <;> rfl
  set r0 : RatchetState :=
    { rootKey := rkR
      previousCounter := gR.session.previousCounter
      senderChain := some ⟨KeyPair.generate C skR, ckR⟩
      receiverChains := gR.session.receiverChains
      maxForwardJumps := maxForwardJumps }
  set sTaken : SessionState Bytes :=
    { gR.session with receiverChains := [], pqRatchetState := default }
  set t0 : TripleRatchet Bytes :=
    { ratchet := r0
      pqrState := gR.session.pqRatchetState
      localIdentityKey := idsOf idA idB Q
      remoteIdentityKey := idsOf idA idB Q.other }
  have hFromT : Mut.exec TripleRatchet.fromSessionState gR.session = (.ok t0, sTaken) := by
    unfold TripleRatchet.fromSessionState
    rw [mexec_bind]
    have hm1 : Mut.exec (SessionState.takeRatchetState : Mut (SessionState Bytes) RatchetState)
        gR.session = (.ok r0, { gR.session with receiverChains := [] }) := by
      unfold SessionState.takeRatchetState
      let rRaw : RatchetState :=
        { rootKey := gR.session.rootKey, senderChain := gR.session.senderChain,
          receiverChains := gR.session.receiverChains, previousCounter := gR.session.previousCounter,
          maxForwardJumps := maxForwardJumps }
      change (Except.ok rRaw, { gR.session with receiverChains := [] }) = _
      simp [rRaw, r0, hRoot, hSend]
    rw [hm1]; dsimp only
    rw [mexec_bind]
    have hm2 : Mut.exec (SessionState.takePqRatchetState : Mut (SessionState Bytes) Bytes)
        { gR.session with receiverChains := [] } =
        (.ok gR.session.pqRatchetState, sTaken) := rfl
    rw [hm2]; dsimp only
    rw [mexec_bind]
    have hg : Mut.exec (get : Mut (SessionState Bytes) _) sTaken = (.ok sTaken, sTaken) := rfl
    rw [hg]; dsimp only
    simp [sTaken, hId.1, hId.2, t0]
    rfl
  set r1 : RatchetState :=
    { r0 with
      rootKey := pr2.1
      previousCounter := if ckR.index = 0 then 0 else ckR.index - 1
      senderChain := some ⟨KeyPair.generate C rc, ⟨pr2.2, 0⟩⟩
      receiverChains := RatchetState.evictReceiverChains (gR.session.receiverChains ++ [e0]) }
  have hEnsure : Mut.exec (RatchetState.ensureReceiverChain C msg.senderRatchetKey rc) r0 =
      (.ok ⟨pr1.2, 0⟩, r1) := by
    have hmpk : msg.senderRatchetKey = encT (Dh.dh skS Dh.base) := hpkS
    rw [hmpk]
    unfold RatchetState.ensureReceiverChain
    rw [mexec_bind]
    have hg : Mut.exec (get : Mut RatchetState _) r0 = (.ok r0, r0) := rfl
    rw [hg]; dsimp only
    rw [mexec_bind]
    have hfr : r0.findReceiverChainKey (encT (Dh.dh skS Dh.base)) = .ok none := by
      unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
      simp [r0, hFindNone]
    rw [hfr]
    have hl : Mut.exec (liftE (.ok none) : Mut RatchetState (Option ChainKey)) r0 = (.ok none, r0) := rfl
    rw [hl]; dsimp only
    unfold RatchetState.dhRatchetStep RatchetState.takeRootKey
    rw [mexec_bind, hg]; dsimp only
    rw [mexec_bind]
    have htr : Mut.exec (modifyGet (fun s : RatchetState => (s.rootKey, { s with rootKey := 0 })) :
        Mut RatchetState RootKey) r0 = (.ok rkR, { r0 with rootKey := 0 }) := rfl
    rw [htr]; dsimp only
    rw [mexec_bind, hrc1]
    have hl1 : Mut.exec (liftE (.ok (pr1.1, ⟨pr1.2, 0⟩)) : Mut RatchetState (RootKey × ChainKey))
        { r0 with rootKey := 0 } = (.ok (pr1.1, ⟨pr1.2, 0⟩), { r0 with rootKey := 0 }) := rfl
    rw [hl1]; dsimp only
    rw [mexec_bind, hrc2]
    have hl2 : Mut.exec (liftE (.ok (pr2.1, ⟨pr2.2, 0⟩)) : Mut RatchetState (RootKey × ChainKey))
        { r0 with rootKey := 0 } = (.ok (pr2.1, ⟨pr2.2, 0⟩), { r0 with rootKey := 0 }) := rfl
    rw [hl2]; dsimp only
    rw [mexec_bind]
    have hmod : Mut.exec (modify (fun s : RatchetState =>
        { s with
          previousCounter := if ckR.index = 0 then 0 else ckR.index - 1
          rootKey := pr2.1
          senderChain := some ⟨KeyPair.generate C rc, ⟨pr2.2, 0⟩⟩
          receiverChains := RatchetState.evictReceiverChains (s.receiverChains ++ [e0]) }) :
        Mut RatchetState Unit) { r0 with rootKey := 0 } = (.ok (), r1) := rfl
    rw [hmod]; rfl
  set r2 : RatchetState := { r1 with receiverChains := rcs' }
  have hConsume : Mut.exec (RatchetState.consumeMessageKey C.F msg.senderRatchetKey ⟨pr1.2, 0⟩ 0 .whisper) r1 =
      (.ok ((⟨pr1.2, 0⟩ : ChainKey).messageKeys C.F), r2) := by
    have hmpk : msg.senderRatchetKey = encT (Dh.dh skS Dh.base) := hpkS
    rw [hmpk]
    unfold RatchetState.consumeMessageKey
    simp only [show ¬ ((0 : BitVec 32) < 0) by decide,
      show ((0 : BitVec 32) - 0).toNat = 0 by decide, ↓reduceIte]
    rw [mexec_bind]
    have hg : Mut.exec (get : Mut RatchetState _) r1 = (.ok r1, r1) := rfl
    rw [hg]; dsimp only
    simp only [show ¬ (r1.maxForwardJumps < 0) by omega, ↓reduceIte]
    rw [mexec_bind]
    have hadv : Mut.exec (RatchetState.advanceChain C.F (encT (Dh.dh skS Dh.base)) 0 0 ⟨pr1.2, 0⟩) r1 =
        (.ok ⟨pr1.2, 0⟩, r1) := rfl
    rw [hadv]; dsimp only
    rw [mexec_bind]
    have hnk : (⟨pr1.2, 0⟩ : ChainKey).nextChainKey C.F =
        .ok ⟨bytesToKey32 (Ratchet.chainHmac C.F pr1.2 Ratchet.chainKeySeed), 1⟩ := by
      simp [ChainKey.nextChainKey]
    rw [hnk]
    have hl : Mut.exec (liftE (.ok ⟨bytesToKey32 (Ratchet.chainHmac C.F pr1.2 Ratchet.chainKeySeed), 1⟩) :
        Mut RatchetState ChainKey) r1 =
        (.ok ⟨bytesToKey32 (Ratchet.chainHmac C.F pr1.2 Ratchet.chainKeySeed), 1⟩, r1) := rfl
    rw [hl]; dsimp only
    rw [mexec_bind]
    have hset : Mut.exec (RatchetState.setReceiverChainKey (encT (Dh.dh skS Dh.base))
        ⟨bytesToKey32 (Ratchet.chainHmac C.F pr1.2 Ratchet.chainKeySeed), 1⟩) r1 = (.ok (), r2) := by
      unfold RatchetState.setReceiverChainKey RatchetState.findReceiverChainIndex
      rw [mexec_bind, hg]; dsimp only
      simp only [r1, hFindLast, hLastElem]
      dsimp only [e0]
      rw [show ({ senderRatchetKey := encT (Dh.dh skS Dh.base),
                  chainKey := some ⟨bytesToKey32 (Ratchet.chainHmac C.F pr1.2 Ratchet.chainKeySeed), 1⟩,
                  messageKeys := [] } : ReceiverChain) = rcNew from rfl, hSetLast]
      rfl
    rw [hset]; rfl
  have hDec : Mut.exec (TripleRatchet.decrypt P_p.C P_p.spqr (P_p.expectedAddrs Q) msg .whisper rc) t0 =
      (.ok m.toList, { t0 with ratchet := r2, pqrState := pqr' }) := by
    unfold TripleRatchet.decrypt TripleRatchet.onRatchet
    rw [mexec_bind, hZoom, show P_p.C = C from rfl, hEnsure]; dsimp only
    rw [mexec_bind, hZoom, show msg.counter = 0 from rfl, hConsume]; dsimp only
    rw [mexec_bind]
    have hg : Mut.exec (get : Mut (TripleRatchet Bytes) _) { t0 with ratchet := r2 } =
        (.ok { t0 with ratchet := r2 }, { t0 with ratchet := r2 }) := rfl
    rw [hg]; dsimp only
    simp only [t0, show P_p.spqr = spqrV1SessionUniformCoins C.F K from rfl,
      show msg.pqRatchet = pqMsg from rfl, hnp, hSpqrRecv, Bool.false_eq_true, ↓reduceIte]
    rw [mexec_bind]
    have hp : Mut.exec (pure (pqr', salt) : Mut (TripleRatchet Bytes) (Bytes × Salt)) { t0 with ratchet := r2 } =
        (.ok (pqr', salt), { t0 with ratchet := r2 }) := rfl
    rw [hp]; dsimp only
    rw [show msg.ciphertext = ct from rfl]
    dsimp only [mk] at hMac hAes
    simp only [hMac, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAes]
    rw [mexec_bind]
    have hmod : Mut.exec (modify (fun t : TripleRatchet Bytes => { t with pqrState := pqr' }) :
        Mut (TripleRatchet Bytes) Unit) { t0 with ratchet := r2 } =
        (.ok (), { t0 with ratchet := r2, pqrState := pqr' }) := rfl
    rw [hmod]; rfl
  refine ⟨(gR.chainEpochs ++ [gR.epoch + 1]).drop
      ((gR.chainEpochs ++ [gR.epoch + 1]).length - rcs'.length), ?_⟩
  unfold Params.receive
  rw [show P_p.codec = protoSignalCodec from rfl, hTry, hParty]
  dsimp only
  unfold SessionState.tryDecryptFromRecord
  have hMsgVer : msg.messageVersion = currentVersion := rfl
  rw [hVerEq, hMsgVer]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  unfold SessionState.tryDecryptWithState
  rw [mexec_bind, hFromT]; dsimp only
  rw [hDec]; dsimp only
  rw [mexec_bind]
  have hl : Mut.exec (liftE (.ok m.toList) : Mut (SessionState Bytes) (List (BitVec 8))) sTaken =
      (.ok m.toList, sTaken) := rfl
  rw [hl]; dsimp only
  rw [mexec_bind]
  have hm : Mut.exec (modify (fun s : SessionState Bytes =>
      ({ t0 with ratchet := r2, pqrState := pqr' }.applyToSessionState s).clearUnacknowledgedPreKeyMessage) :
      Mut (SessionState Bytes) Unit) sTaken =
      (.ok (), ({ t0 with ratchet := r2, pqrState := pqr' }.applyToSessionState sTaken).clearUnacknowledgedPreKeyMessage) := rfl
  rw [hm]; dsimp only
  simp only [TripleRatchet.applyToSessionState, SessionState.clearUnacknowledgedPreKeyMessage,
    show msg.senderRatchetKey = encT (Dh.dh skS Dh.base) from hpkS, hFindNone]
  rfl

/-! ## Single-step `transmit + deliver` lemma on `gameRTrackHalted` -/

private theorem evalDist_bind_le_of_pred_add {α : Type} (mx : ProbComp α) (f : α → ProbComp Bool)
    (p : α → Bool) (B : ℝ≥0∞)
    (h : ∀ a : α, 𝒟[f a] {true} ≤ (if p a then 1 else 0) + B) :
    𝒟[mx >>= f] {true} ≤ 𝒟[mx >>= fun a => pure (p a)] {true} + B := by
  have hp : ∀ oa : ProbComp Bool, 𝒟[oa] {true} = Pr{let y ← oa}[y = true] := fun oa => by
    simp only [prEvent_eq_evalDist_of_discrete, Set.ofPred_eq_eq_singleton]
  rw [hp, hp, prEvent_bind_eq_expVal, prEvent_bind_eq_expVal]
  calc expVal mx (fun a => Pr{let y ← f a}[y = true])
      ≤ expVal mx (fun a => (if p a then (1 : ℝ≥0∞) else 0) + B) :=
        expVal_mono mx fun a => (hp (f a)) ▸ h a
    _ = expVal mx (fun a => if p a then (1 : ℝ≥0∞) else 0) + expVal mx (fun _ => B) := by
        unfold expVal
        exact lintegral_add_right _ measurable_const
    _ = expVal mx (fun a => Pr{let y ← (pure (p a) : ProbComp Bool)}[y = true]) + B := by
        rw [expVal_const]
        exact congrArg (· + B) (congrArg (expVal mx) (funext fun a => by cases p a <;> simp))

private theorem findIdx?_append_fresh {α : Type} (xs : List α) (x : α) (p : α → Bool)
    (hxs : ∀ y ∈ xs, p y = false) (hx : p x = true) :
    (xs ++ [x]).findIdx? p = some xs.length := by
  induction xs with
  | nil => simp [hx]
  | cons y ys ih =>
    have hy : p y = false := hxs y List.mem_cons_self
    simp only [List.cons_append, List.findIdx?_cons, hy, Bool.false_eq_true, ↓reduceIte,
      ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz)), Option.map_some, List.length_cons]

/-- Advances `HonestSyncInv` across one honest transmit+deliver round once the post-send and
post-deliver states (`stP1`, `stO2`, `spqrS₁`, `spqrS₂`, `g₁`, `g₂`) have been computed. -/
private theorem honestSyncInv_step {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idA idB : IdentityKey) (ℓ : ℕ)
    (b : Bool) (pqr0 : BitVec 256) (t : ℕ) (ht12 : t ≤ 12)
    (P : Party) (skP skOther rc : BitVec 256) (rkOther : RootKey) (tL? : Option ℕ)
    (needNextNoColl : Bool)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (spqrS : SpqrGameState Bytes) (g : Ghost C.F)
    (hInv : HonestSyncInv C K Dh encPt encT idA idB ℓ b pqr0 t P skP skOther rkOther tL? true
      gs tr hw spqrS g)
    (coins : BitVec 512) (pqrP' : Bytes) (salt : Salt) (pqMsg : Bytes)
    (stO_log : Bytes × SpqrLog) (ckO : ChainKey) (epochs' : List ℕ)
    (msg : SignalMessage)
    (hcandF : (stepKemFailSend C.F K tr P coins).cand.isSome = false)
    (hSpqrStep1 :
      (spqrSendStep (spqrV1SessionUniformCoins C.F K) spqrS P coins).2 =
        { st := Function.update spqrS.st P
            (pqrP', { (spqrS.st P).2 with sent := pqMsg :: (spqrS.st P).2.sent })
          sent := spqrS.sent ++ [(P, pqMsg, salt)]
          win := spqrS.win })
    (hsucc : (spqrSendStep (spqrV1SessionUniformCoins C.F K) spqrS P coins).2.sent.length =
      spqrS.sent.length + 1)
    (hFifo1 : FifoAll C.F K pqr0 (spqrSendStep (spqrV1SessionUniformCoins C.F K) spqrS P coins).2
      (ghostSend C.F K g P coins))
    (hFifo2 : FifoAll C.F K pqr0
      (spqrDeliverStep (spqrV1SessionUniformCoins C.F K)
        (spqrSendStep (spqrV1SessionUniformCoins C.F K) spqrS P coins).2 P.other t true).2
      (ghostDeliver C.F K (ghostSend C.F K g P coins) P.other t))
    (hSpqrS2 :
      (spqrDeliverStep (spqrV1SessionUniformCoins C.F K)
        (spqrSendStep (spqrV1SessionUniformCoins C.F K) spqrS P coins).2 P.other t true).2 =
        { (spqrSendStep (spqrV1SessionUniformCoins C.F K) spqrS P coins).2 with
          st := Function.update
            (spqrSendStep (spqrV1SessionUniformCoins C.F K) spqrS P coins).2.st P.other stO_log })
    (hLogO : stO_log.2 =
      { ((spqrSendStep (spqrV1SessionUniformCoins C.F K) spqrS P coins).2.st P.other).2 with
        recvd := pqMsg :: ((spqrSendStep (spqrV1SessionUniformCoins C.F K) spqrS P coins).2.st P.other).2.recvd })
    (hTryMsg : SignalMessage.tryFrom protoSignalCodec msg.serialized = .ok msg)
    (hMsgPq : msg.pqRatchet = pqMsg)
    (hPosMsg : spqrPos msg.pqRatchet =
      some ((g.st P).epoch.toNat, g.sendCtr P ((g.st P).epoch.toNat - 1) + 1))
    (hNoCollRc : needNextNoColl = true →
      (gs.st P).session.receiverChains.any
        (fun r => r.senderRatchetKey == encT (Dh.dh rc Dh.base)) = false) :
    let pr1 := Ratchet.rootKdf C.F rkOther (encPt (Dh.dh skP (Dh.dh skOther Dh.base)))
    let s₁ : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
      { gs with epoch := Function.update gs.epoch P (t + 1), idx := Function.update gs.idx P 0 }
    let stP1 : GhostState Bytes :=
      { gs.st P with
        session := { (gs.st P).session with
          senderChain := some ⟨KeyPair.generate C skP,
            ⟨bytesToKey32 (Ratchet.chainHmac C.F pr1.2 Ratchet.chainKeySeed), 1⟩⟩
          pqRatchetState := pqrP' }
        epoch := t + 1 }
    let gs₁ := s₁.record 3 P stP1 ⟨⟨P, t + 1, 1⟩, plain0 ℓ, msg.serialized⟩ false
    let stO2 : GhostState Bytes :=
      { gs.st P.other with
        session :=
          { (gs.st P.other).session with
            rootKey := (Ratchet.rootKdf C.F pr1.1 (encPt (Dh.dh rc (Dh.dh skP Dh.base)))).1
            previousCounter := if ckO.index = 0 then 0 else ckO.index - 1
            senderChain := some ⟨KeyPair.generate C rc,
              ⟨(Ratchet.rootKdf C.F pr1.1 (encPt (Dh.dh rc (Dh.dh skP Dh.base)))).2, 0⟩⟩
            receiverChains := RatchetState.evictReceiverChains ((gs.st P.other).session.receiverChains ++
              [⟨encT (Dh.dh skP Dh.base),
                some ⟨bytesToKey32 (Ratchet.chainHmac C.F pr1.2 Ratchet.chainKeySeed), 1⟩, []⟩])
            pendingPreKey := false
            pqRatchetState := stO_log.1 }
        epoch := t + 1
        chainEpochs := epochs' }
    let gs₂ := gs₁.accept P.other stO2 ⟨P, t + 1, 1⟩
    let tr₁ := stepKemFailSend C.F K tr P coins
    let tr₂ := stepKemFailDeliver C.F K tr₁ P.other t
    let hw₁ := (msg.serialized, P) :: hw
    let spqrS₁ := (spqrSendStep (spqrV1SessionUniformCoins C.F K) spqrS P coins).2
    let spqrS₂ := (spqrDeliverStep (spqrV1SessionUniformCoins C.F K) spqrS₁ P.other t true).2
    let g₁ := ghostSend C.F K g P coins
    let g₂ := ghostDeliver C.F K g₁ P.other t
    HonestSyncInv C K Dh encPt encT idA idB ℓ b pqr0 (t + 1) P.other rc skP pr1.1 tL?
      needNextNoColl gs₂ tr₂ hw₁ spqrS₂ g₂ := by
  intro pr1 s₁ stP1 gs₁ stO2 gs₂ tr₁ tr₂ hw₁ spqrS₁ spqrS₂ g₁ g₂
  have hSpqrS2' : spqrS₂ = { spqrS₁ with st := Function.update spqrS₁.st P.other stO_log } := hSpqrS2
  have hSpqrStep1' : spqrS₁ =
      { st := Function.update spqrS.st P
          (pqrP', { (spqrS.st P).2 with sent := pqMsg :: (spqrS.st P).2.sent })
        sent := spqrS.sent ++ [(P, pqMsg, salt)]
        win := spqrS.win } := hSpqrStep1
  have hLogO' : stO_log.2 =
      { (spqrS₁.st P.other).2 with recvd := pqMsg :: (spqrS₁.st P.other).2.recvd } := hLogO
  have hGs2StP : gs₂.st P = stP1 := by
    simp only [gs₂, GameState.accept, GameState.delete, gs₁, GameState.record, s₁,
      Function.update_of_ne (Party.other_ne P).symm, Function.update_self]
  have hGs2StO : gs₂.st P.other = stO2 := by
    simp only [gs₂, GameState.accept, Function.update_self]
  have hGs2StA : gs₂.st .A = if P = .A then stP1 else stO2 := by
    cases P with | A => exact hGs2StP | B => exact hGs2StO
  have hGs2StB : gs₂.st .B = if P = .B then stP1 else stO2 := by
    cases P with | A => exact hGs2StO | B => exact hGs2StP
  have hRcLenO : stO2.session.receiverChains.length ≤ 5 := by
    simp only [stO2, RatchetState.evictReceiverChains, List.length_drop, maxReceiverChains]
    omega
  have hRcLenP : stP1.session.receiverChains.length ≤ 5 := by
    cases P <;> [exact hInv.hRcLenA; exact hInv.hRcLenB]
  have hAliceEarlyNext : AliceEarly C.F ((t + 1) / 2) (g₂.st .A) := by
    cases hPeq : P with
    | A =>
      have hg2A : g₂.st .A = g₁.st .A := by
        dsimp only [g₂]; rw [hPeq]
        exact CryptoVerification.SpqrV1Sync.TopLog.ghostDeliver_st_other _ _ _ _ _ _ (by decide)
      rw [hg2A]
      have hEven : t % 2 = 0 := by
        rcases hInv.hParity with ⟨h, _⟩ | ⟨_, h⟩
        · exact h
        · cases hPeq.symm.trans h
      have hDiv : (t + 1) / 2 = t / 2 := by omega
      rw [hDiv]
      dsimp only [g₁]; rw [hPeq]; unfold ghostSend
      cases hs : (g.st .A).send K (coinBytes coins) with
      | error _ =>
        have hlen1 := hFifo1.htop.hsentLen
        have hlen0 := hInv.hFifo.htop.hsentLen
        rw [hPeq] at hlen1 hsucc
        simp only [ghostSend, hs] at hlen1
        rw [hsucc] at hlen1
        omega
      | ok val =>
        rcases val with ⟨out, tape'⟩
        dsimp only; rw [Function.update_self]
        by_cases ht0 : t = 0
        · obtain ⟨u, hu⟩ := hInv.hInitA ht0
          rw [ht0]; simp only [Nat.zero_div]
          rw [hu] at hs
          exact aliceEarly_of_keysUnsampled_send C.F K u (coinBytes coins) tape' out hs
        · exact (aliceEarly_send_tape_indep C.F K (t / 2) (g.st .A)
            (hInv.hAliceEarly (by omega)) (coinBytes coins) (coinBytes coins)).2 out tape' hs
    | B =>
      have hg1A : g₁.st .A = g.st .A := by
        dsimp only [g₁]; rw [hPeq]
        exact CryptoVerification.SpqrV1Sync.TopLog.ghostSend_st_other _ _ _ _ _ _ (by decide)
      have hOdd : t % 2 = 1 := by
        rcases hInv.hParity with ⟨_, h⟩ | ⟨h, _⟩
        · cases hPeq.symm.trans h
        · exact h
      have hEarlyBefore : AliceEarly C.F (t / 2) (g₁.st .A) := by
        rw [hg1A]; exact hInv.hAliceEarly (by omega)
      have hDiv : (t + 1) / 2 = t / 2 + 1 := by omega
      rw [hDiv]
      dsimp only [g₂]
      rw [hPeq, Party.other_B]
      exact aliceEarly_ghostDeliver_A C.F K g₁ t (t / 2) (by omega) hEarlyBefore
  refine
    { htLe := by omega
      hParity := by
        rcases hInv.hParity with ⟨hmod, rfl⟩ | ⟨hmod, rfl⟩
        · exact Or.inr ⟨by omega, rfl⟩
        · exact Or.inl ⟨by omega, rfl⟩
      hBit := hInv.hBit
      hWin := hInv.hWin
      hTrans := by
        simp only [gs₂, GameState.accept, GameState.delete, gs₁, GameState.record, s₁, hInv.hTrans,
          List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
      hChall := by
        simp only [gs₂, GameState.accept, GameState.delete, gs₁, GameState.record, s₁, hInv.hChall,
          Bool.false_eq_true, ↓reduceIte, List.filter_nil]
      hTL := hInv.hTL
      hEpochA := by
        cases P with
        | A =>
          simp only [gs₂, GameState.accept, GameState.delete, gs₁, GameState.record, s₁,
            Party.other, Function.update_of_ne (by decide : Party.A ≠ .B), Function.update_self]
        | B =>
          simp only [gs₂, GameState.accept, GameState.delete, gs₁, GameState.record, s₁,
            Party.other, Function.update_self, Function.update_of_ne (by decide : Party.A ≠ .B),
            hInv.hEpochA]
          exact Nat.max_eq_right (Nat.le_succ t)
      hEpochB := by
        cases P with
        | A =>
          simp only [gs₂, GameState.accept, GameState.delete, gs₁, GameState.record, s₁,
            Party.other, Function.update_self, Function.update_of_ne (by decide : Party.B ≠ .A),
            hInv.hEpochB]
          exact Nat.max_eq_right (Nat.le_succ t)
        | B =>
          simp only [gs₂, GameState.accept, GameState.delete, gs₁, GameState.record, s₁,
            Party.other, Function.update_of_ne (by decide : Party.B ≠ .A), Function.update_self]
      hPartyA := by
        rw [hGs2StA]; cases P with
        | A => exact hInv.hPartyA
        | B => exact hInv.hPartyA
      hPartyB := by
        rw [hGs2StB]; cases P with
        | A => exact hInv.hPartyB
        | B => exact hInv.hPartyB
      hGsEpochA := by rw [hGs2StA]; cases P <;> rfl
      hGsEpochB := by rw [hGs2StB]; cases P <;> rfl
      hVerP := by rw [hGs2StO]; exact hInv.hVerO
      hVerO := by rw [Party.other_other, hGs2StP]; exact hInv.hVerP
      hIdP := by rw [hGs2StO, Party.other_other]; exact hInv.hIdO
      hIdO := by rw [Party.other_other, hGs2StP]; exact hInv.hIdP
      hPendA := by
        rw [hGs2StA]
        cases hPeq : P with
        | A =>
          have hEven : t % 2 = 0 := by
            rcases hInv.hParity with ⟨h, _⟩ | ⟨_, h⟩
            · exact h
            · cases hPeq.symm.trans h
          dsimp only [stP1]
          rw [hPeq, hInv.hPendA]
          by_cases ht0 : t = 0
          · subst ht0; rfl
          · have h1 : ¬ (t ≤ 1) := by omega
            have h2 : ¬ (t + 1 ≤ 1) := by omega
            simp only [↓reduceIte, decide_eq_false h1, decide_eq_false h2]
        | B =>
          have hOdd : t % 2 = 1 := by
            rcases hInv.hParity with ⟨_, h⟩ | ⟨h, _⟩
            · cases hPeq.symm.trans h
            · exact h
          dsimp only [stO2]
          exact (decide_eq_false (by omega : ¬ (t + 1 ≤ 1))).symm
      hPendB := by
        rw [hGs2StB]
        cases P with
        | A => rfl
        | B => exact hInv.hPendB
      hRootO := by rw [Party.other_other, hGs2StP]; exact hInv.hRootSendP.1
      hSendO := by
        rw [Party.other_other, hGs2StP]
        exact ⟨_, rfl⟩
      hRootSendP := by
        rw [hGs2StO]
        exact ⟨rfl, rfl⟩
      hRcLenA := by rw [hGs2StA]; cases P with | A => exact hRcLenP | B => exact hRcLenO
      hRcLenB := by rw [hGs2StB]; cases P with | A => exact hRcLenO | B => exact hRcLenP
      hNoColl := fun hnn => by rw [Party.other_other, hGs2StP]; exact hNoCollRc hnn
      hFifo := hFifo2
      hTrack := trackMatchesGhost_deliver C.F K tr₁ g₁
        (trackMatchesGhost_send C.F K tr g hInv.hTrack P coins hcandF) P.other t
      hSentLen := by rw [hSpqrS2']; exact hsucc.trans (by rw [hInv.hSentLen])
      hSpqrA := by
        rw [hGs2StA, hSpqrS2']
        cases P with
        | A =>
          simp only [↓reduceIte, stP1]
          rw [Function.update_of_ne (by decide), hSpqrStep1']
          simp only [Function.update_self]
        | B => simp only [reduceCtorEq, ↓reduceIte, stO2, Party.other, Function.update_self]
      hSpqrB := by
        rw [hGs2StB, hSpqrS2']
        cases P with
        | A => simp only [reduceCtorEq, ↓reduceIte, stO2, Party.other, Function.update_self]
        | B =>
          simp only [↓reduceIte, stP1]
          rw [Function.update_of_ne (by decide), hSpqrStep1']
          simp only [Function.update_self]
      hLogCounts := by
        have hlc := hInv.hLogCounts
        have hEv : (t % 2 = 0 ∧ P = .A) ∨ (t % 2 = 1 ∧ P = .B) := hInv.hParity
        rcases hEv with ⟨hm, rfl⟩ | ⟨hm, rfl⟩
        · simp only [hSpqrS2', hSpqrStep1', Party.other, Function.update_self,
            Function.update_of_ne (by decide : Party.A ≠ .B),
            Function.update_of_ne (by decide : Party.B ≠ .A), hLogO', List.length_cons]
          refine ⟨by omega, by omega, by omega, by omega⟩
        · simp only [hSpqrS2', hSpqrStep1', Party.other, Function.update_self,
            Function.update_of_ne (by decide : Party.A ≠ .B),
            Function.update_of_ne (by decide : Party.B ≠ .A), hLogO', List.length_cons]
          refine ⟨by omega, by omega, by omega, by omega⟩
      hSendIdx := by
        have hsi := hInv.hSendIdx
        have hEv : (t % 2 = 0 ∧ P = .A) ∨ (t % 2 = 1 ∧ P = .B) := hInv.hParity
        rcases hEv with ⟨hm, rfl⟩ | ⟨hm, rfl⟩
        · simp only [hSpqrS2', hSpqrStep1',
            CryptoVerification.SpqrV1Sync.TopLog.sendIdx_append_self,
            CryptoVerification.SpqrV1Sync.TopLog.sendIdx_append_other _ _ _ _ (by decide : Party.B ≠ .A),
            List.length_append, List.length_singleton]
          exact ⟨by omega, by omega⟩
        · simp only [hSpqrS2', hSpqrStep1',
            CryptoVerification.SpqrV1Sync.TopLog.sendIdx_append_self,
            CryptoVerification.SpqrV1Sync.TopLog.sendIdx_append_other _ _ _ _ (by decide : Party.A ≠ .B),
            List.length_append, List.length_singleton]
          exact ⟨by omega, by omega⟩
      hHwLen := by simp only [hw₁, List.length_cons, hInv.hHwLen]
      hHwPos := by
        intro wp hwp
        simp only [hw₁, List.mem_cons] at hwp
        rcases hwp with rfl | hmem
        · refine ⟨msg, (g.st P).epoch.toNat, g.sendCtr P ((g.st P).epoch.toNat - 1) + 1,
            hTryMsg, hPosMsg, ?_⟩
          rw [hSpqrS2']
          dsimp only
          rw [Function.update_of_ne (Party.other_ne P).symm, hSpqrStep1']
          have hPosPq : spqrPos pqMsg =
              some ((g.st P).epoch.toNat, g.sendCtr P ((g.st P).epoch.toNat - 1) + 1) :=
            hMsgPq ▸ hPosMsg
          simp only [Function.update_self, posList, List.filterMap_cons, hPosPq, List.mem_cons,
            true_or]
        · obtain ⟨m', E', i', ht', hp', hm'⟩ := hInv.hHwPos wp hmem
          refine ⟨m', E', i', ht', hp', ?_⟩
          rw [hSpqrS2']; dsimp only
          by_cases hQ : wp.2 = P.other
          · rw [hQ] at hm' ⊢
            rw [Function.update_self, hLogO', hSpqrStep1']
            dsimp only; rw [Function.update_of_ne (Party.other_ne P)]; exact hm'
          · have hQP : wp.2 = P := by
              cases hP1 : P <;> cases hW : wp.2
              · rfl
              · simp [hP1, hW, Party.other] at hQ
              · simp [hP1, hW, Party.other] at hQ
              · rfl
            rw [hQP] at hm' ⊢
            rw [Function.update_of_ne (Party.other_ne P).symm, hSpqrStep1']
            simp only [Function.update_self, posList, List.filterMap_cons]
            cases spqrPos pqMsg with
            | none => exact hm'
            | some x => exact List.mem_cons_of_mem x hm'
      hInitA := fun h => by omega
      hAliceEarly := fun _ => hAliceEarlyNext }

/-- Advances `HonestSyncInv t P` across one `runRound P (plain0 ℓ)` (`transmit` + `deliver`),
returning the exact wire ciphertext `c` to the continuation `cont`, with collision error
`(if needNextNoColl then 5 * δ_dh else 0)`. -/
private theorem step_runRound_bound {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA idB : IdentityKey) (ℓ qep : ℕ) (δ_dh : ℝ≥0∞)
    (hGroupKem : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : Bool) (s : BitVec 256) (pqr0 : BitVec 256)
    (t : ℕ) (htq : t + 1 ≤ qep) (ht12 : t ≤ 12)
    (P : Party) (skP skOther : BitVec 256) (rkOther : RootKey) (tL? : Option ℕ)
    (needNextNoColl : Bool)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (spqrS : SpqrGameState Bytes) (g : Ghost C.F)
    (hInv : HonestSyncInv C K Dh encPt encT idA idB ℓ b pqr0 t P skP skOther rkOther tL? true
      gs tr hw spqrS g)
    (cont : Option Bytes → SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    {B : ℝ≥0∞}
    (hCont : ∀ (rc : BitVec 256) (c : Bytes) (gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes)
      (tr' : KemFailTrackState C.F) (hw' : List (Bytes × Party))
      (spqrS' : SpqrGameState Bytes) (g' : Ghost C.F)
      (msg : SignalMessage) (pqrP' pqrO' : Bytes) (salt : Salt) (pqMsg : Bytes),
      let pr1 := Ratchet.rootKdf C.F rkOther (encPt (Dh.dh skP (Dh.dh skOther Dh.base)))
      HonestSyncInv C K Dh encPt encT idA idB ℓ b pqr0 (t + 1) P.other rc skP pr1.1 tL?
        needNextNoColl gs' tr' hw' spqrS' g' →
      SignalMessage.tryFrom protoSignalCodec c = .ok msg →
      msg.senderRatchetKey = encT (Dh.dh skP Dh.base) →
      msg.pqRatchet = pqMsg →
      (spqrV1SessionUniformCoins C.F K).recv (gs.st P.other).session.pqRatchetState pqMsg =
        .ok (pqrO', salt) →
      (gs'.st P).session.pqRatchetState = pqrP' →
      (gs'.st P.other).session.pqRatchetState = pqrO' →
      (∃ coins : BitVec 512, (spqrV1SessionUniformCoins C.F K).send (gs.st P).session.pqRatchetState coins =
        some (pqrP', salt, pqMsg)) →
      𝒟[(((simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
                (StateT (KemFailSessionTrack C.F Bytes) ProbComp)) +
            oracleImplRTrackHalted C.F K
              (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
              3 qep (configRefuseEarlyBobCorr decT encT))
          (cont (some c))).run gs').run (tr', hw')) >>= fun z => pure (badOut b z)] {true} ≤ B) :
    let sch := sessionSchemeFixedSpk
      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s
    let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
    𝒟[(((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
              (StateT (KemFailSessionTrack C.F Bytes) ProbComp)) +
          oracleImplRTrackHalted C.F K sch 3 qep cfg)
        (runRound P (plain0 ℓ) >>= cont)).run gs).run (tr, hw)) >>= fun z => pure (badOut b z)]
      {true} ≤
      (if needNextNoColl then 5 * δ_dh else 0) + B := by
  intro sch cfg
  let P_p := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
        (StateT (KemFailSessionTrack C.F Bytes) ProbComp)) +
    oracleImplRTrackHalted C.F K sch 3 qep cfg
  have hPsends : P.sendsIn (t + 1) = true := by
    rcases hInv.hParity with ⟨hmod, rfl⟩ | ⟨hmod, rfl⟩ <;> simp [Party.sendsIn] <;> omega
  have hPnot : P.sendsIn t = false := by
    rcases hInv.hParity with ⟨hmod, rfl⟩ | ⟨hmod, rfl⟩ <;> simp [Party.sendsIn] <;> omega
  have hSendOK : cfg.sendOK gs P = true := by
    rcases hInv.hParity with ⟨_, rfl⟩ | ⟨hmod, rfl⟩
    · rfl
    · simp [cfg, configRefuseEarlyBobCorr, configR1OnCurve, configR1, noBobSendInEpoch0,
        hInv.hEpochB]
      omega
  have hEpP : gs.epoch P = t := by cases P <;> [exact hInv.hEpochA; exact hInv.hEpochB]
  have hEpO : gs.epoch P.other = t := by cases P <;> [exact hInv.hEpochB; exact hInv.hEpochA]
  have hGsEpP : (gs.st P).epoch = t := by cases P <;> [exact hInv.hGsEpochA; exact hInv.hGsEpochB]
  have hGsEpO : (gs.st P.other).epoch = t := by cases P <;> [exact hInv.hGsEpochB; exact hInv.hGsEpochA]
  have hPartyP : (gs.st P).party = P := by cases P <;> [exact hInv.hPartyA; exact hInv.hPartyB]
  have hPartyO : (gs.st P.other).party = P.other := by
    cases P <;> [exact hInv.hPartyB; exact hInv.hPartyA]
  have hSpqrP : (gs.st P).session.pqRatchetState = (spqrS.st P).1 := by
    cases P <;> [exact hInv.hSpqrA; exact hInv.hSpqrB]
  have hSpqrO : (gs.st P.other).session.pqRatchetState = (spqrS.st P.other).1 := by
    cases P <;> [exact hInv.hSpqrB; exact hInv.hSpqrA]
  have hEpMgmt : gs.epMgmt 3 qep P false =
      some { gs with epoch := Function.update gs.epoch P (t + 1),
                     idx := Function.update gs.idx P 0 } := by
    unfold GameState.epMgmt
    rw [hEpP, hPsends]
    simp [hEpP, show ¬ (qep < t + 1) by omega]
  -- Step 1: `transmitQuery P (plain0 ℓ) none`
  unfold runRound SM.transmitQuery
  simp only [bind_assoc, pure_bind]
  rw [simulateQ_bind, simulateQ_direct_query, StateT.run_bind, StateT.run_bind, bind_assoc]
  have hRunTx :
      (((impl (.inr (.inl (.inl (.inl (.inl (P, plain0 ℓ, none))))))).run gs).run (tr, hw)) =
      (($ᵗ BitVec 512 : ProbComp (BitVec 512)) >>= fun coins =>
        let s₁ : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
          { gs with epoch := Function.update gs.epoch P (t + 1), idx := Function.update gs.idx P 0 }
        let tr' := stepKemFailSend C.F K tr P coins
        if tr'.cand.isSome then
          pure ((none, gs), ({ tr with cand := tr'.cand }, hw))
        else
          let out := sch.send (s₁.st P) (plain0 ℓ) coins
          pure ((some out.2, s₁.record 3 P out.1 ⟨⟨P, t + 1, 1⟩, plain0 ℓ, out.2⟩ false),
            (tr', (out.2, P) :: hw))) := by
    change (((transmitRTrackHalted C.F K sch 3 qep cfg (P, plain0 ℓ, none)).run gs).run (tr, hw)) = _
    unfold transmitRTrackHalted samIfNec
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hSendOK, hInv.hWin, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, StateT.run_lift, StateT.run_monadLift, monadLift_self,
      bind_assoc, hEpMgmt]
    congr 1; funext coins
    split_ifs <;> simp [StateT.run_set, Function.update_self]
  rw [hRunTx, bind_assoc]
  generalize ($ᵗ BitVec 512 : ProbComp (BitVec 512)) = sampCoins
  refine evalDist_bind_le_of_support sampCoins _ true fun coins _ => ?_
  dsimp only
  by_cases hcand : (stepKemFailSend C.F K tr P coins).cand.isSome = true
  · simp only [hcand, ↓reduceIte, pure_bind]
    exact (evalDist_badOut_zero_of_cand_isSome C.F K sch 3 qep cfg b _ gs _ hcand).trans zero_le
  · have hcandF : (stepKemFailSend C.F K tr P coins).cand.isSome = false :=
      Bool.eq_false_iff.mpr hcand
    simp only [hcandF, Bool.false_eq_true, ↓reduceIte, pure_bind]
    have hKemG : CryptoVerification.SpqrV1Sync.TopLog.KemGood C.F K g P coins :=
      kemGood_of_stepKemFailSend_none C.F K tr g hInv.hTrack P coins hcandF
    obtain ⟨hsucc, hFifo1⟩ := fifoAll_send C.F K pqr0 14 (by decide) spqrS g hInv.hFifo
      (by rw [hInv.hSentLen]; omega) P coins hKemG
    obtain ⟨pqrP', salt, pqMsg, hSpqrSend, hSpqrStep1⟩ :=
      spqrSendStep_succ (spqrV1SessionUniformCoins C.F K) spqrS P coins hsucc
    obtain ⟨_, _, pqMsg0, hStepShape, hPosNew, _, _⟩ :=
      send_step_shape C.F K pqr0 14 (by decide) spqrS g hInv.hFifo.htop
        (by rw [hInv.hSentLen]; omega) P coins hKemG
    have hEqPq : pqMsg = pqMsg0 := by
      have h1 := hSpqrStep1.symm.trans hStepShape
      have h2 := congrArg (fun x => x.sent[t]?) h1
      simp [hInv.hSentLen] at h2
      exact h2.1
    set spqrS₁ := (spqrSendStep (spqrV1SessionUniformCoins C.F K) spqrS P coins).2
    set g₁ := ghostSend C.F K g P coins
    have hSpqrSendP : (spqrV1SessionUniformCoins C.F K).send (gs.st P).session.pqRatchetState coins =
        some (pqrP', salt, pqMsg) := by rwa [hSpqrP]
    set pr1 := Ratchet.rootKdf C.F rkOther (encPt (Dh.dh skP (Dh.dh skOther Dh.base)))
    have hSendEq := params_send_sync C K idA idB ℓ P (gs.st P) (plain0 ℓ) coins
      (KeyPair.generate C skP) pr1.2 pqrP' salt pqMsg hPartyP hInv.hVerP hInv.hIdP
      hInv.hRootSendP.2 hSpqrSendP (by rw [hGsEpP]; exact hPnot)
    set mk := ((⟨pr1.2, 0⟩ : ChainKey).messageKeys C.F).generateKeys C.F salt
    set addrs := if (gs.st P).session.pendingPreKey then P_p.sendAddrs P else none
    set ct := aesCbcEncrypt C.E mk.cipherKey mk.iv (plain0 ℓ).toList
    set msg := SignalMessage.new C.F protoSignalCodec currentVersion mk.macKey addrs
      (KeyPair.generate C skP).publicKey 0 (gs.st P).session.previousCounter ct
      (idsOf idA idB P) (idsOf idA idB P.other) pqMsg
    have hSchSend : sch.send (gs.st P) (plain0 ℓ) coins =
        ({ gs.st P with
            session := { (gs.st P).session with
              senderChain := some ⟨KeyPair.generate C skP,
                ⟨bytesToKey32 (Ratchet.chainHmac C.F pr1.2 Ratchet.chainKeySeed), 1⟩⟩
              pqRatchetState := pqrP' }
            epoch := t + 1 }, msg.serialized) := by
      simpa [sch, sessionSchemeFixedSpk, P_p, hGsEpP, mk, addrs, ct, msg] using hSendEq
    -- Check `SignalMessage.tryFrom` on `msg.serialized` and freshness in `hw`!
    have hL : LengthsOk P_p ℓ :=
      CryptoVerification.LibsignalSession.HeadlineV1.lengthsOk_paramsIdsWithSpqr_v1 C K idA idB ℓ
        hGroupKem.plain_bound
    have hrt : RtHyp P_p ℓ := ⟨signalRoundTripShort_proto, hL, signalEncodeFits32_proto⟩
    have hSentPq : SentPq P_p pqMsg := Or.inr ⟨_, coins, pqrP', salt, hSpqrSendP⟩
    have hSentAddrs : SentAddrs P_p addrs := sentAddrs_send P_p (gs.st P).session.pendingPreKey P
    have hTryMsg : SignalMessage.tryFrom protoSignalCodec msg.serialized = .ok msg :=
      tryFrom_new C.F currentVersion mk.macKey addrs (KeyPair.generate C skP).publicKey 0
        (gs.st P).session.previousCounter ct (idsOf idA idB P) (idsOf idA idB P.other) pqMsg
        (hrt.parse _ ct rfl hSentPq hSentAddrs
          (by rw [length_aesCbcEncrypt, (plain0 ℓ).toList_length]))
    have hPosMsg : spqrPos pqMsg =
        some ((g.st P).epoch.toNat, g.sendCtr P ((g.st P).epoch.toNat - 1) + 1) := by
      rw [hEqPq]; exact hPosNew
    have hHwFresh : ∀ wp ∈ hw.reverse, (wp.1 == msg.serialized && wp.2 == P) = false := by
      intro wp hwp
      have hwp' : wp ∈ hw := List.mem_reverse.mp hwp
      by_contra h
      simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨hw1, hw2⟩
      obtain ⟨msg', E', i', htry', hpos', hmem'⟩ := hInv.hHwPos wp hwp'
      rw [hw1, hTryMsg, Except.ok.injEq] at htry'
      subst htry'
      have hpm : msg.pqRatchet = pqMsg := rfl
      rw [hpm, hPosMsg, Option.some.injEq, Prod.mk.injEq] at hpos'
      rcases hpos' with ⟨rfl, rfl⟩
      rw [hw2] at hmem'
      obtain ⟨_, _, hla⟩ := hInv.hFifo.htop.hparty P
      have hle := ((hla.hsent _ _).mp hmem').2.2
      omega
    have hFindIdx :
        ((msg.serialized, P) :: hw).reverse.findIdx?
          (fun wp => wp.1 == msg.serialized && wp.2 == P.other.other) = some t := by
      rw [Party.other_other, List.reverse_cons,
        findIdx?_append_fresh hw.reverse (msg.serialized, P) _ hHwFresh (by simp),
        List.length_reverse, hInv.hHwLen]
    -- SPQR FIFO deliver at index `t`!
    have hFifoNext : fifoNext spqrS₁ P.other = some t := by
      unfold fifoNext
      rw [Party.other_other]
      have hSent1 : spqrS₁.sent = spqrS.sent ++ [(P, pqMsg, salt)] := by
        rw [show spqrS₁ = _ from hSpqrStep1]
      have hRecvd1 : (spqrS₁.st P.other).2.recvd.length = (sendIdx spqrS.sent P).length := by
        rw [show spqrS₁ = _ from hSpqrStep1]
        dsimp only
        rw [Function.update_of_ne (Party.other_ne P)]
        cases P <;> [exact hInv.hLogCounts.2.1.trans hInv.hSendIdx.1.symm;
          exact hInv.hLogCounts.2.2.2.trans hInv.hSendIdx.2.symm]
      rw [hSent1, CryptoVerification.SpqrV1Sync.TopLog.sendIdx_append_self, hRecvd1,
        List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, hInv.hSentLen]
    obtain ⟨pqMsg', salt', hjs1, hwin1⟩ := fifo_window C.F K pqr0 spqrS₁ g₁ hFifo1
      (by rw [hsucc, hInv.hSentLen]; omega) P.other t hFifoNext
    have hjs1_eq : (P, pqMsg', salt') = (P, pqMsg, salt) := by
      have h1 : spqrS₁.sent[t]? = some (P, pqMsg, salt) := by
        rw [show spqrS₁ = _ from hSpqrStep1]; simp [hInv.hSentLen]
      rw [Party.other_other, h1] at hjs1
      exact Option.some.inj hjs1.symm
    obtain ⟨_, rfl, rfl⟩ := hjs1_eq
    obtain ⟨stO_log, hRecvO_log, _, _⟩ := deliver_inWindow C.F K pqr0 14 (by decide) spqrS₁ g₁
      hFifo1.htop (by rw [hsucc, hInv.hSentLen]; omega) P.other t pqMsg salt hjs1 hwin1
    obtain ⟨_, hFifo2⟩ := fifoAll_deliver C.F K pqr0 14 (by decide) spqrS₁ g₁ hFifo1
      (by rw [hsucc, hInv.hSentLen]; omega) P.other t hFifoNext
    obtain ⟨hSpqrRecvO, hLogO⟩ :=
      withLog_recv_ok (spqrV1SessionUniformCoins C.F K) (spqrS₁.st P.other) pqMsg stO_log salt hRecvO_log
    have hSpqrO1 : (spqrS₁.st P.other).1 = (gs.st P.other).session.pqRatchetState := by
      rw [show spqrS₁ = _ from hSpqrStep1]
      dsimp only
      rw [Function.update_of_ne (Party.other_ne P), ← hSpqrO]
    rw [hSpqrO1] at hSpqrRecvO
    -- Step 2: `deliverQuery P.other msg.serialized`
    rw [hSchSend]
    dsimp only
    unfold SM.deliverQuery
    rw [simulateQ_bind, simulateQ_direct_query, StateT.run_bind, StateT.run_bind, bind_assoc]
    set s₁ : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
      { gs with epoch := Function.update gs.epoch P (t + 1), idx := Function.update gs.idx P 0 }
    set stP1 : GhostState Bytes :=
      { gs.st P with
        session := { (gs.st P).session with
          senderChain := some ⟨KeyPair.generate C skP,
            ⟨bytesToKey32 (Ratchet.chainHmac C.F pr1.2 Ratchet.chainKeySeed), 1⟩⟩
          pqRatchetState := pqrP' }
        epoch := t + 1 }
    set gs₁ := s₁.record 3 P stP1 ⟨⟨P, t + 1, 1⟩, plain0 ℓ, msg.serialized⟩ false
    set tr₁ := stepKemFailSend C.F K tr P coins
    set hw₁ := (msg.serialized, P) :: hw
    have hGs1StO : gs₁.st P.other = gs.st P.other := by
      simp [gs₁, GameState.record, s₁, Function.update_of_ne (Party.other_ne P)]
    have hGs1InTr : gs₁.inTransit P.other.other msg.serialized =
        some ⟨⟨P, t + 1, 1⟩, plain0 ℓ, msg.serialized⟩ := by
      simp [gs₁, GameState.record, s₁, GameState.inTransit, hInv.hTrans]
    have hAddrOk : LibsignalAead.addressCheckPasses addrs (P_p.expectedAddrs P.other) = true := by
      dsimp only [addrs]
      split_ifs
      · cases P <;> [exact addressCheckPasses_self P_p.addrAB;
          exact addressCheckPasses_self P_p.addrBA]
      · rfl
    have hRunDel :
        (((impl (.inr (.inl (.inl (.inr (P.other, msg.serialized)))))).run gs₁).run (tr₁, hw₁)) =
        (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
          match sch.receive (gs.st P.other) msg.serialized rc with
          | none => pure ((some .rejected, gs₁), (tr₁, hw₁))
          | some (st', t', i', m') =>
            pure ((some (.accepted t' i' (if gs₁.chall.contains ⟨P, t + 1, 1⟩ then none else some m')),
              gs₁.accept P.other st' ⟨P, t + 1, 1⟩),
              (stepKemFailDeliver C.F K tr₁ P.other t, hw₁))) := by
      change (((deliverRTrackHalted C.F K sch cfg (P.other, msg.serialized)).run gs₁).run (tr₁, hw₁)) = _
      unfold deliverRTrackHalted deliverR
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind,
        liftStateT_run_state,
        show gs₁.win = false from hInv.hWin, Bool.false_eq_true, ↓reduceIte,
        hGs1InTr, hGs1StO, cfg, configRefuseEarlyBobCorr, configR1OnCurve, configR1, Config.h1,
        Bool.false_and, StateT.run_monadLift, monadLift_self, bind_assoc]
      congr 1; funext rc
      cases sch.receive (gs.st P.other) msg.serialized rc with
      | none => simp [StateT.run_pure]
      | some v =>
        rcases v with ⟨st', t', i', m'⟩
        have hBeq : ∀ (a b : Bytes), @BEq.beq Bytes instBEqOfDecidableEq a b = (a == b) := fun a b => by
          by_cases h : a = b <;> simp [h]
        have hFi : hw₁.reverse.findIdx? (fun wp => wp.1 == msg.serialized && wp.2 == P) = some t := by
          simpa [Party.other_other] using hFindIdx
        simp only [StateT.run_set, StateT.run_pure, pure_bind, Party.other_other, hBeq, hFi,
          StateT.run_bind, StateT.run_lift, StateT.run_modify]
    simp only [Option.getD_some]
    rw [hRunDel, bind_assoc]
    -- Now split over `rc ← $ᵗ BitVec 256`: if `needNextNoColl`, pay `≤ 5 * δ_dh` on collision with
    -- `(stP1.session.receiverChains)`, otherwise pay `0`!
    let collPred : BitVec 256 → Bool := fun rc =>
      needNextNoColl &&
      stP1.session.receiverChains.any (fun r => r.senderRatchetKey == encT (Dh.dh rc Dh.base))
    have hBoundRc : ∀ rc : BitVec 256,
        𝒟[(match sch.receive (gs.st P.other) msg.serialized rc with
            | none => pure ((some (SM.RecvResult.rejected : SM.RecvResult (Plain ℓ)), gs₁), (tr₁, hw₁))
            | some (st', t', i', m') =>
              pure ((some (SM.RecvResult.accepted t' i'
                  (if gs₁.chall.contains ⟨P, t + 1, 1⟩ then none else some m')),
                gs₁.accept P.other st' ⟨P, t + 1, 1⟩),
                (stepKemFailDeliver C.F K tr₁ P.other t, hw₁))) >>= fun y =>
            (((simulateQ impl (cont (some msg.serialized))).run y.1.2).run y.2) >>=
              fun z => pure (badOut b z)] {true} ≤
          (if collPred rc then 1 else 0) + B := by
      intro rc
      by_cases hcol : collPred rc = true
      · simp only [hcol, ↓reduceIte]
        exact MeasureTheory.prob_le_one.trans le_self_add
      · simp only [Bool.eq_false_iff.mpr hcol, Bool.false_eq_true, ↓reduceIte, zero_add]
        obtain ⟨ckO, hSendO⟩ := hInv.hSendO
        obtain ⟨epochs', hRecvEq⟩ := params_receive_sync C K Dh encPt encT idA idB ℓ
          hGroupKem.plain_bound hGroupKem.sym_roundtrip hGroupKem.dh_commutes
          hGroupKem.x25519_realizes P.other (gs.st P.other) (plain0 ℓ) rc skP skOther rkOther ckO
          (gs.st P).session.previousCounter addrs stO_log.1 salt pqMsg hPartyO hInv.hVerO
          (by simpa [Party.other_other] using hInv.hIdO) hInv.hRootO hSendO (hInv.hNoColl rfl)
          hSpqrRecvO hSentPq hSentAddrs hAddrOk
        set stO2 : GhostState Bytes :=
          { gs.st P.other with
            session :=
              { (gs.st P.other).session with
                rootKey := (Ratchet.rootKdf C.F pr1.1 (encPt (Dh.dh rc (Dh.dh skP Dh.base)))).1
                previousCounter := if ckO.index = 0 then 0 else ckO.index - 1
                senderChain := some ⟨KeyPair.generate C rc,
                  ⟨(Ratchet.rootKdf C.F pr1.1 (encPt (Dh.dh rc (Dh.dh skP Dh.base)))).2, 0⟩⟩
                receiverChains := RatchetState.evictReceiverChains ((gs.st P.other).session.receiverChains ++
                  [⟨encT (Dh.dh skP Dh.base),
                    some ⟨bytesToKey32 (Ratchet.chainHmac C.F pr1.2 Ratchet.chainKeySeed), 1⟩, []⟩])
                pendingPreKey := false
                pqRatchetState := stO_log.1 }
            epoch := t + 1
            chainEpochs := epochs' }
        have hSchRecv : sch.receive (gs.st P.other) msg.serialized rc =
            some (stO2, t + 1, 1, plain0 ℓ) := by
          unfold sch sessionSchemeFixedSpk
          dsimp only
          rw [show paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB = P_p from rfl]
          rw [show msg = SignalMessage.new C.F protoSignalCodec currentVersion mk.macKey addrs
              (KeyPair.generate C skP).publicKey 0 (gs.st P).session.previousCounter ct
              (idsOf idA idB P.other.other) (idsOf idA idB P.other) pqMsg by
              simp [msg]]
          rw [hRecvEq]
          simp [stO2, hGsEpO, padOrTruncatePlain_eq, pr1]
        rw [hSchRecv]
        simp only [pure_bind]
        set gs₂ := gs₁.accept P.other stO2 ⟨P, t + 1, 1⟩
        set tr₂ := stepKemFailDeliver C.F K tr₁ P.other t
        set spqrS₂ := (spqrDeliverStep (spqrV1SessionUniformCoins C.F K) spqrS₁ P.other t true).2
        set g₂ := ghostDeliver C.F K g₁ P.other t
        have hSpqrS2 : spqrS₂ = { spqrS₁ with st := Function.update spqrS₁.st P.other stO_log } := by
          dsimp only [spqrS₂]
          rw [spqrDeliverStep_accept (spqrV1SessionUniformCoins C.F K) spqrS₁ P.other t pqMsg salt
            stO_log hFifo1.htop.hwin hjs1 hRecvO_log
            (by
              simp only [Spqr.withLog]
              exact spqrRecv_not_panics_of_ok C.F K (spqrS₁.st P.other).1 pqMsg stO_log.1 salt
                (by rw [hSpqrO1]; exact hSpqrRecvO))]
        have hGs2StP : gs₂.st P = stP1 := by
          simp only [gs₂, GameState.accept, GameState.delete, gs₁, GameState.record, s₁,
            Function.update_of_ne (Party.other_ne P).symm, Function.update_self]
        have hGs2StO : gs₂.st P.other = stO2 := by
          simp only [gs₂, GameState.accept, Function.update_self]
        have hInvNext : HonestSyncInv C K Dh encPt encT idA idB ℓ b pqr0 (t + 1) P.other rc skP pr1.1
            tL? needNextNoColl gs₂ tr₂ hw₁ spqrS₂ g₂ :=
          honestSyncInv_step C K Dh encPt encT idA idB ℓ b pqr0 t ht12 P skP skOther rc rkOther tL?
            needNextNoColl gs tr hw spqrS g hInv coins pqrP' salt pqMsg stO_log ckO epochs' msg
            hcandF hSpqrStep1 hsucc hFifo1 hFifo2 hSpqrS2 hLogO hTryMsg rfl hPosMsg
            (fun hnn => by
              simp only [collPred, hnn, Bool.true_and, Bool.not_eq_true] at hcol
              exact hcol)
        exact hCont rc msg.serialized gs₂ tr₂ hw₁ spqrS₂ g₂ msg pqrP' stO_log.1 salt pqMsg
          hInvNext hTryMsg (KeyPair_generate_publicKey hGroupKem.x25519_realizes skP) rfl hSpqrRecvO
          (by rw [hGs2StP]) (by rw [hGs2StO]) ⟨coins, hSpqrSendP⟩
    -- Integrate `hBoundRc` over `rc ← $ᵗ BitVec 256`!
    refine (evalDist_bind_le_of_pred_add ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _ collPred B hBoundRc).trans ?_
    refine add_le_add ?_ le_rfl
    cases needNextNoColl with
    | false =>
      have hf : ∀ rc : BitVec 256, collPred rc = false := fun rc => rfl
      simp [hf]
    | true =>
      have hcoll : collPred = fun rc =>
          (stP1.session.receiverChains.map ReceiverChain.senderRatchetKey).any
            (fun k => k == encT (Dh.dh rc Dh.base)) := by
        funext rc
        simp [collPred, List.any_map, Function.comp_def]
      rw [hcoll]
      have hRcLenP : stP1.session.receiverChains.length ≤ 5 := by
        cases P <;> [exact hInv.hRcLenA; exact hInv.hRcLenB]
      calc 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
              pure ((stP1.session.receiverChains.map ReceiverChain.senderRatchetKey).any
                (fun k => k == encT (Dh.dh rc Dh.base)))] {true}
          ≤ ((stP1.session.receiverChains.map ReceiverChain.senderRatchetKey).length : ℝ≥0∞) * δ_dh :=
            evalDist_dh_mem_list_le hGroupKem.x25519_realizes hGroupKem.dh_base_coll _
        _ ≤ (5 : ℝ≥0∞) * δ_dh := by
            rw [List.length_map]
            gcongr
            exact_mod_cast hRcLenP
        _ = if true = true then 5 * δ_dh else 0 := by simp

/-! ## Multi-round loop, epoch-11 corruption, and epoch-14 challenge recovery -/

private theorem runRounds_bound {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA idB : IdentityKey) (ℓ qep : ℕ) (δ_dh : ℝ≥0∞)
    (hGroupKem : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : Bool) (s : BitVec 256) (pqr0 : BitVec 256) :
    ∀ (n t : ℕ) (_htq : t + n ≤ qep) (_ht13 : t + n ≤ 13)
      (P : Party) (skP skOther : BitVec 256) (rkOther : RootKey) (tL? : Option ℕ)
      (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
      (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
      (spqrS : SpqrGameState Bytes) (g : Ghost C.F),
      HonestSyncInv C K Dh encPt encT idA idB ℓ b pqr0 t P skP skOther rkOther tL? true
        gs tr hw spqrS g →
      ∀ (cont : OracleComp (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool)
        {B : ℝ≥0∞},
        (∀ (skP' skOther' : BitVec 256) (rkOther' : RootKey) (P' : Party)
          (gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes)
          (tr' : KemFailTrackState C.F) (hw' : List (Bytes × Party))
          (spqrS' : SpqrGameState Bytes) (g' : Ghost C.F),
          HonestSyncInv C K Dh encPt encT idA idB ℓ b pqr0 (t + n) P' skP' skOther' rkOther' tL? true
            gs' tr' hw' spqrS' g' →
          𝒟[(((simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                  (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
                    (StateT (KemFailSessionTrack C.F Bytes) ProbComp)) +
                oracleImplRTrackHalted C.F K
                  (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
                  3 qep (configRefuseEarlyBobCorr decT encT))
              cont).run gs').run (tr', hw')) >>= fun z => pure (badOut b z)] {true} ≤ B) →
        𝒟[(((simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
                  (StateT (KemFailSessionTrack C.F Bytes) ProbComp)) +
              oracleImplRTrackHalted C.F K
                (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
                3 qep (configRefuseEarlyBobCorr decT encT))
            (runRounds n P (plain0 ℓ) >>= fun _ => cont)).run gs).run (tr, hw)) >>=
              fun z => pure (badOut b z)] {true} ≤
          (n : ℝ≥0∞) * (5 * δ_dh) + B
  | 0, t, _, _, P, skP, skOther, rkOther, tL?, gs, tr, hw, spqrS, g, hInv, cont, B, hCont => by
    simp only [runRounds, pure_bind, Nat.cast_zero, zero_mul, zero_add]
    exact hCont skP skOther rkOther P gs tr hw spqrS g hInv
  | n + 1, t, htq, ht13, P, skP, skOther, rkOther, tL?, gs, tr, hw, spqrS, g, hInv, cont, B, hCont => by
    unfold runRounds
    simp only [bind_assoc]
    have hstep := step_runRound_bound C K Dh encPt encT decT idA idB ℓ qep δ_dh hGroupKem b s pqr0
      t (by omega) (by omega) P skP skOther rkOther tL? true gs tr hw spqrS g hInv
      (fun _ => (runRounds n P.other (plain0 ℓ) >>= fun _ => cont :
        OracleComp (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool))
      (B := (n : ℝ≥0∞) * (5 * δ_dh) + B)
      (fun rc _ gs' tr' hw' spqrS' g' _ _ _ _ _ hInv' _ _ _ _ _ _ _ =>
        runRounds_bound C K Dh encPt encT decT idA idB ℓ qep δ_dh hGroupKem b s pqr0
          n (t + 1) (by omega) (by omega) P.other rc skP _ tL? gs' tr' hw' spqrS' g' hInv' cont
          (fun skP' skOther' rkOther' P' gs'' tr'' hw'' spqrS'' g'' hInv'' =>
            hCont skP' skOther' rkOther' P' gs'' tr'' hw'' spqrS'' g''
              (by rwa [show t + 1 + n = t + (n + 1) by omega] at hInv'')))
    refine hstep.trans (le_of_eq ?_)
    simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    ac_rfl

/-- From synced epoch 11 (`t = 11, P = .B, tL = none`), the tail
`corr .A; ep12; ep13; chall .B; recoverSessionBit` fails (`badOut b = true`) with probability at
most `5 * δ_dh` (the single DH collision check during ep 12's receive). -/
private theorem after_11_rounds_bound {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA idB : IdentityKey) (ℓ qep : ℕ) (hℓpos : 0 < ℓ) (hqep : 14 ≤ qep) (δ_dh : ℝ≥0∞)
    (hGroupKem : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : Bool) (s : BitVec 256) (pqr0 : BitVec 256)
    (P : Party) (skB11 skA11 : BitVec 256) (rkA11 : RootKey)
    (gs11 : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr11 : KemFailTrackState C.F) (hw11 : List (Bytes × Party))
    (spqrS11 : SpqrGameState Bytes) (g11 : Ghost C.F)
    (hInv11 : HonestSyncInv C K Dh encPt encT idA idB ℓ b pqr0 11 P skB11 skA11 rkA11 none true
      gs11 tr11 hw11 spqrS11 g11) :
    let sch := sessionSchemeFixedSpk
      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s
    let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
    let tail : OracleComp (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool := do
      let stA11? ← SM.corrQuery .A
      let c12? ← runRound .B (plain0 ℓ)
      let c13? ← runRound .A (plain0 ℓ)
      let c14? ← SM.challQuery .B (plain0 ℓ) (plain1 ℓ) none
      pure (recoverSessionBit C K Dh encT ℓ stA11? c12? c13? c14?)
    𝒟[(((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
              (StateT (KemFailSessionTrack C.F Bytes) ProbComp)) +
          oracleImplRTrackHalted C.F K sch 3 qep cfg)
        tail).run gs11).run (tr11, hw11)) >>= fun z => pure (badOut b z)] {true} ≤ 5 * δ_dh := by
  intro sch cfg tail
  have hPB : P = .B := by
    rcases hInv11.hParity with ⟨hm, _⟩ | ⟨_, h⟩
    · omega
    · exact h
  subst hPB
  let P_p := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
        (StateT (KemFailSessionTrack C.F Bytes) ProbComp)) +
    oracleImplRTrackHalted C.F K sch 3 qep cfg
  -- Step 1: `SM.corrQuery .A` succeeds, returning `some (gs11.st .A)` and latching `tL = some 11`.
  dsimp only [tail]
  unfold SM.corrQuery
  rw [simulateQ_bind, simulateQ_direct_query, StateT.run_bind, StateT.run_bind, bind_assoc]
  have hCorrOK : cfg.corrOK gs11 .A = true := by
    simp [cfg, configRefuseEarlyBobCorr, configR1OnCurve, configR1, noAliceCorrWhileAliceBelowEpoch10,
      noBobCorrInEpoch0, noBobCorrWhileAliceBelowEpoch10, hInv11.hEpochA]
  have hCorrAllowed : gs11.corrAllowed .A = true := by
    simp [GameState.corrAllowed, hInv11.hChall, hInv11.hTrans]
  have hInWin : inWindow gs11 .A = false := by
    simp [inWindow, hInv11.hEpochA, Party.sendsIn]
  have hRunCorr :
      (((impl (.inr (.inr .A))).run gs11).run (tr11, hw11)) =
        pure ((some (gs11.st .A), gs11.afterCorr .A), (tr11, hw11)) := by
    change (((CryptoVerification.E2E.liftStateT (m := ProbComp)
      (n := StateT (KemFailSessionTrack C.F Bytes) ProbComp)
      (corrR cfg .A)).run gs11).run (tr11, hw11)) = _
    rw [liftStateT_run_state]
    unfold corrR
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hInv11.hWin, hCorrAllowed, hInWin,
      hCorrOK, Bool.not_true, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      StateT.run_set, StateT.run_pure]
  rw [hRunCorr, pure_bind]
  set gs11c := gs11.afterCorr .A
  have hTLc : gs11c.tL = some 11 := by
    simp [gs11c, GameState.afterCorr, GameState.leak, maxOpt, hInv11.hTL, hInv11.hEpochA,
      hInv11.hEpochB]
  have hInv11c : HonestSyncInv C K Dh encPt encT idA idB ℓ b pqr0 11 .B skB11 skA11 rkA11 (some 11)
      true gs11c tr11 hw11 spqrS11 g11 :=
    { hInv11 with hTL := hTLc }
  obtain ⟨ckA11, hSendA11⟩ := hInv11.hSendO
  -- Step 2: Ep 12 (`B → A`), `needNextNoColl = true`, error `5 * δ_dh`.
  let cont12 : Option Bytes → OracleComp (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool :=
    fun c12? => do
      let c13? ← runRound .A (plain0 ℓ)
      let c14? ← SM.challQuery .B (plain0 ℓ) (plain1 ℓ) none
      pure (recoverSessionBit C K Dh encT ℓ (some (gs11.st .A)) c12? c13? c14?)
  have hEp12 := step_runRound_bound C K Dh encPt encT decT idA idB ℓ qep δ_dh hGroupKem b s pqr0
    11 (by omega) (by omega) .B skB11 skA11 rkA11 (some 11) true gs11c tr11 hw11 spqrS11 g11 hInv11c
    cont12 (B := 0)
  refine (hEp12 ?_).trans (by simp)
  intro skA13 c12 gs12 tr12 hw12 spqrS12 g12 msg12 pqrB12 pqrA12 salt12 pqMsg12
  dsimp only
  intro hInv12 hTry12 hPk12 hPq12 hRecvA12 _ hStA12 _
  set pr12 := Ratchet.rootKdf C.F rkA11 (encPt (Dh.dh skB11 (Dh.dh skA11 Dh.base)))
  -- Step 3: Ep 13 (`A → B`), `needNextNoColl = false`, error `0`.
  let cont13 : Option Bytes → OracleComp (unifSpec + SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool :=
    fun c13? => do
      let c14? ← SM.challQuery .B (plain0 ℓ) (plain1 ℓ) none
      pure (recoverSessionBit C K Dh encT ℓ (some (gs11.st .A)) (some c12) c13? c14?)
  have hEp13 := step_runRound_bound C K Dh encPt encT decT idA idB ℓ qep δ_dh hGroupKem b s pqr0
    12 (by omega) (by omega) .A skA13 skB11 pr12.1 (some 11) false gs12 tr12 hw12 spqrS12 g12 hInv12
    cont13 (B := 0)
  refine (hEp13 ?_).trans (by simp)
  intro skB14 c13 gs13 tr13 hw13 spqrS13 g13 msg13 pqrA13 pqrB13 salt13 pqMsg13
  dsimp only
  intro hInv13 hTry13 hPk13 _ _ hStA13 _ hSend13
  set pr13 := Ratchet.rootKdf C.F pr12.1 (encPt (Dh.dh skA13 (Dh.dh skB11 Dh.base)))
  -- Step 4: Ep 14 (`chall .B (plain0 ℓ) (plain1 ℓ) none`).
  dsimp only [cont13]
  unfold SM.challQuery
  rw [simulateQ_bind, simulateQ_direct_query, StateT.run_bind, StateT.run_bind, bind_assoc]
  have hSendOK14 : cfg.sendOK gs13 .B = true := by
    simp [cfg, configRefuseEarlyBobCorr, configR1OnCurve, configR1, noBobSendInEpoch0, hInv13.hEpochB]
  set gs13' : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
    { gs13 with epoch := Function.update gs13.epoch .B 14,
                idx := Function.update gs13.idx .B 0 }
  have hEpMgmt14 : gs13.epMgmt 3 qep .B false = some gs13' := by
    unfold GameState.epMgmt
    rw [hInv13.hEpochB]
    simp [gs13', hInv13.hEpochB, Party.sendsIn, show ¬ (qep < 14) by omega]
  have hSafeCh14 : gs13'.safeCh 3 .B = true := by
    simp [gs13', GameState.safeCh, healedBy, hInv13.hTL]
  have hRunCh :
      (((impl (.inr (.inl (.inl (.inl (.inr (.B, plain0 ℓ, plain1 ℓ, none))))))).run gs13).run
          (tr13, hw13)) =
      (($ᵗ BitVec 512 : ProbComp (BitVec 512)) >>= fun coins14 =>
        let s₁ : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
          { gs13 with epoch := Function.update gs13.epoch .B 14,
                      idx := Function.update gs13.idx .B 0 }
        let tr14 := stepKemFailSend C.F K tr13 .B coins14
        if tr14.cand.isSome then
          pure ((none, gs13), ({ tr13 with cand := tr14.cand }, hw13))
        else
          let mb := if b then plain1 ℓ else plain0 ℓ
          let out := sch.send (s₁.st .B) mb coins14
          pure ((some out.2, s₁.record 3 .B out.1 ⟨⟨.B, 14, 1⟩, mb, out.2⟩ true),
            (tr14, (out.2, .B) :: hw13))) := by
    change (((challRTrackHalted C.F K sch 3 qep cfg (.B, plain0 ℓ, plain1 ℓ, none)).run gs13).run
        (tr13, hw13)) = _
    unfold challRTrackHalted samIfNec
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hSendOK14, hInv13.hWin, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, StateT.run_lift, StateT.run_monadLift, monadLift_self,
      bind_assoc, hEpMgmt14, hSafeCh14]
    simp only [cfg, configRefuseEarlyBobCorr, configR1OnCurve, configR1, Config.h1,
      Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.getD_none, hInv13.hBit,
      StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind]
    congr 1; funext coins14
    by_cases hc : (stepKemFailSend C.F K tr13 .B coins14).cand.isSome = true <;>
      simp [hc, StateT.run_set, gs13', hInv13.hBit, hInv13.hWin]
  rw [hRunCh, bind_assoc]
  generalize ($ᵗ BitVec 512 : ProbComp (BitVec 512)) = sampCoins14
  refine evalDist_bind_le_of_support sampCoins14 _ true fun coins14 _ => ?_
  dsimp only
  by_cases hcand : (stepKemFailSend C.F K tr13 .B coins14).cand.isSome = true
  · simp only [hcand, ↓reduceIte, pure_bind, simulateQ_pure, StateT.run_pure, badOut]
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hcand
    simp [hp]
  · have hcandF : (stepKemFailSend C.F K tr13 .B coins14).cand.isSome = false :=
      Bool.eq_false_iff.mpr hcand
    simp only [hcandF, Bool.false_eq_true, ↓reduceIte, pure_bind, simulateQ_pure, StateT.run_pure]
    -- Show `recoverSessionBit ... = b`, so `badOut b ... = false`!
    have hKemG14 : CryptoVerification.SpqrV1Sync.TopLog.KemGood C.F K g13 .B coins14 :=
      kemGood_of_stepKemFailSend_none C.F K tr13 g13 hInv13.hTrack .B coins14 hcandF
    obtain ⟨hsucc14, hFifo14⟩ := fifoAll_send C.F K pqr0 14 (by decide) spqrS13 g13 hInv13.hFifo
      (by rw [hInv13.hSentLen]; omega) .B coins14 hKemG14
    obtain ⟨pqrB14, salt14, pqMsg14, hSpqrSend14, hSpqrStep14⟩ :=
      spqrSendStep_succ (spqrV1SessionUniformCoins C.F K) spqrS13 .B coins14 hsucc14
    set spqrS14 := (spqrSendStep (spqrV1SessionUniformCoins C.F K) spqrS13 .B coins14).2
    set g14 := ghostSend C.F K g13 .B coins14
    have hFifoNext14 : fifoNext spqrS14 .A = some 13 := by
      unfold fifoNext
      have hSent14 : spqrS14.sent = spqrS13.sent ++ [(.B, pqMsg14, salt14)] := by
        rw [show spqrS14 = _ from hSpqrStep14]
      have hRecvd14 : (spqrS14.st .A).2.recvd.length = (sendIdx spqrS13.sent .B).length := by
        rw [show spqrS14 = _ from hSpqrStep14]; dsimp only
        rw [Function.update_of_ne (by decide)]
        exact hInv13.hLogCounts.2.2.2.trans hInv13.hSendIdx.2.symm
      rw [Party.other_A, hSent14, CryptoVerification.SpqrV1Sync.TopLog.sendIdx_append_self,
        hRecvd14, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        hInv13.hSentLen]
    obtain ⟨pqMsg14', salt14', hjs14, hwin14⟩ := fifo_window C.F K pqr0 spqrS14 g14 hFifo14
      (by rw [hsucc14, hInv13.hSentLen]; omega) .A 13 hFifoNext14
    have hjs14_eq : (Party.B, pqMsg14', salt14') = (.B, pqMsg14, salt14) := by
      have h1 : spqrS14.sent[13]? = some (.B, pqMsg14, salt14) := by
        rw [show spqrS14 = _ from hSpqrStep14]; simp [hInv13.hSentLen]
      rw [Party.other_A, h1] at hjs14
      exact Option.some.inj hjs14.symm
    obtain ⟨_, rfl, rfl⟩ := hjs14_eq
    obtain ⟨stA14_log, hRecvA14_log, _, _⟩ := deliver_inWindow C.F K pqr0 14 (by decide) spqrS14 g14
      hFifo14.htop (by rw [hsucc14, hInv13.hSentLen]) .A 13 pqMsg14 salt14 hjs14 hwin14
    obtain ⟨hSpqrRecvA14, _⟩ :=
      withLog_recv_ok (spqrV1SessionUniformCoins C.F K) (spqrS14.st .A) pqMsg14 stA14_log salt14
        hRecvA14_log
    have hSpqrA14_st : (spqrS14.st .A).1 = pqrA13 := by
      rw [show spqrS14 = _ from hSpqrStep14]; dsimp only
      rw [Function.update_of_ne (by decide), ← hInv13.hSpqrA, hStA13]
    rw [hSpqrA14_st] at hSpqrRecvA14
    -- Evaluate `sch.send (gs13.st .B) mb coins14`.
    set mb := if b then plain1 ℓ else plain0 ℓ
    set pr14 := Ratchet.rootKdf C.F pr13.1 (encPt (Dh.dh skB14 (Dh.dh skA13 Dh.base)))
    set mk14 := ((⟨pr14.2, 0⟩ : ChainKey).messageKeys C.F).generateKeys C.F salt14
    set addrs14 := if (gs13.st .B).session.pendingPreKey then P_p.sendAddrs .B else none
    set ct14 := aesCbcEncrypt C.E mk14.cipherKey mk14.iv mb.toList
    set msg14 := SignalMessage.new C.F protoSignalCodec currentVersion mk14.macKey addrs14
      (KeyPair.generate C skB14).publicKey 0 (gs13.st .B).session.previousCounter ct14
      (idsOf idA idB .B) (idsOf idA idB .A) pqMsg14
    have hSpqrSendB14 : (spqrV1SessionUniformCoins C.F K).send (gs13.st .B).session.pqRatchetState
        coins14 = some (pqrB14, salt14, pqMsg14) := by
      rwa [hInv13.hSpqrB]
    have hSend14Eq := params_send_sync C K idA idB ℓ .B (gs13.st .B) mb coins14
      (KeyPair.generate C skB14) pr14.2 pqrB14 salt14 pqMsg14 hInv13.hPartyB hInv13.hVerP
      hInv13.hIdP hInv13.hRootSendP.2 hSpqrSendB14 (by rw [hInv13.hGsEpochB]; rfl)
    have hOut2 : (sch.send (gs13.st .B) mb coins14).2 = msg14.serialized := by
      have h := congrArg Prod.snd hSend14Eq
      simpa [sch, sessionSchemeFixedSpk, P_p, mk14, addrs14, ct14, msg14] using h
    have hL : LengthsOk P_p ℓ :=
      CryptoVerification.LibsignalSession.HeadlineV1.lengthsOk_paramsIdsWithSpqr_v1 C K idA idB ℓ
        hGroupKem.plain_bound
    have hrt : RtHyp P_p ℓ := ⟨signalRoundTripShort_proto, hL, signalEncodeFits32_proto⟩
    have hTry14 : SignalMessage.tryFrom protoSignalCodec msg14.serialized = .ok msg14 :=
      tryFrom_new C.F currentVersion mk14.macKey addrs14 (KeyPair.generate C skB14).publicKey 0
        (gs13.st .B).session.previousCounter ct14 (idsOf idA idB .B) (idsOf idA idB .A) pqMsg14
        (hrt.parse _ ct14 rfl (Or.inr ⟨_, coins14, pqrB14, salt14, hSpqrSendB14⟩)
          (sentAddrs_send P_p (gs13.st .B).session.pendingPreKey .B)
          (by rw [length_aesCbcEncrypt, mb.toList_length]))
    -- Trace every step of `recoverSessionBit`!
    have hRootA11 : (gs11.st .A).session.rootKey = rkA11 := hInv11.hRootO
    have hSendA11' : (gs11.st .A).session.senderChain = some ⟨KeyPair.generate C skA11, ckA11⟩ :=
      hSendA11
    have hStA12' : (gs12.st .A).session.pqRatchetState = pqrA12 := hStA12
    have hRecvA12' : (spqrV1SessionUniformCoins C.F K).recv (gs11.st .A).session.pqRatchetState
        pqMsg12 = .ok (pqrA12, salt12) := hRecvA12
    have hRcc12 : rootCreateChain C (gs11.st .A).session.rootKey msg12.senderRatchetKey
        (KeyPair.generate C skA11).privateKey = .ok (pr12.1, ⟨pr12.2, 0⟩) := by
      rw [hRootA11, hPk12, KeyPair_generate_privateKey C skA11,
        rootCreateChain_encT hGroupKem.x25519_realizes (dh_base_ne_zero hGroupKem.x25519_realizes skB11)
          rkA11 skA11]
      simp only [pr12, hGroupKem.dh_commutes skA11 skB11]
    -- Unbounded DH dlog on `msg13.senderRatchetKey`:
    set skA13_raw := dhDlog Dh encT msg13.senderRatchetKey
    have hDlogPub : Dh.dh skA13_raw Dh.base = Dh.dh skA13 Dh.base := by
      have hspec : encT (Dh.dh skA13_raw Dh.base) = msg13.senderRatchetKey :=
        Classical.epsilon_spec (p := fun x : BitVec 256 => encT (Dh.dh x Dh.base) = msg13.senderRatchetKey)
          ⟨skA13, hPk13.symm⟩
      rw [hPk13] at hspec
      exact encT_injective hGroupKem.x25519_realizes hspec
    set skA13' : PrivateKey := ⟨Ratchet.keyToBytesVec32 (clamp256 skA13_raw)⟩
    have hSkA13' : skA13' = (KeyPair.generate C skA13_raw).privateKey :=
      (KeyPair_generate_privateKey C skA13_raw).symm
    have hRcc13 : rootCreateChain C pr12.1 msg12.senderRatchetKey skA13' =
        .ok (pr13.1, ⟨pr13.2, 0⟩) := by
      rw [hSkA13', hPk12, KeyPair_generate_privateKey C skA13_raw,
        rootCreateChain_encT hGroupKem.x25519_realizes (dh_base_ne_zero hGroupKem.x25519_realizes skB11)
          pr12.1 skA13_raw]
      have hdh : Dh.dh skA13_raw (Dh.dh skB11 Dh.base) = Dh.dh skA13 (Dh.dh skB11 Dh.base) := by
        calc Dh.dh skA13_raw (Dh.dh skB11 Dh.base)
            = Dh.dh skB11 (Dh.dh skA13_raw Dh.base) := hGroupKem.dh_commutes skA13_raw skB11
          _ = Dh.dh skB11 (Dh.dh skA13 Dh.base) := by rw [hDlogPub]
          _ = Dh.dh skA13 (Dh.dh skB11 Dh.base) := (hGroupKem.dh_commutes skA13 skB11).symm
      simp only [pr13, hdh]
    -- Tape-independence of Alice's ep-13 SPQR send:
    obtain ⟨coins13, hSend13_c⟩ := hSend13
    have hSpqr13_zero : (spqrV1SessionUniformCoins C.F K).send pqrA12 0#512 =
        some (pqrA13, salt13, pqMsg13) := by
      have hT := spqrV1SessionUniformCoins_send_tape_indep C.F K pqr0 spqrS12 g12
        hInv12.hFifo.htop 6 (hInv12.hAliceEarly (by omega)) 0#512 coins13
      rw [← hInv12.hSpqrA, hStA12'] at hT
      rw [hT, ← hStA12']
      exact hSend13_c
    have hPk14 : msg14.senderRatchetKey = encT (Dh.dh skB14 Dh.base) :=
      KeyPair_generate_publicKey hGroupKem.x25519_realizes skB14
    have hRcc14 : rootCreateChain C pr13.1 msg14.senderRatchetKey skA13' =
        .ok (pr14.1, ⟨pr14.2, 0⟩) := by
      rw [hSkA13', hPk14, KeyPair_generate_privateKey C skA13_raw,
        rootCreateChain_encT hGroupKem.x25519_realizes (dh_base_ne_zero hGroupKem.x25519_realizes skB14)
          pr13.1 skA13_raw]
      have hdh : Dh.dh skA13_raw (Dh.dh skB14 Dh.base) = Dh.dh skB14 (Dh.dh skA13 Dh.base) := by
        calc Dh.dh skA13_raw (Dh.dh skB14 Dh.base)
            = Dh.dh skB14 (Dh.dh skA13_raw Dh.base) := hGroupKem.dh_commutes skA13_raw skB14
          _ = Dh.dh skB14 (Dh.dh skA13 Dh.base) := by rw [hDlogPub]
      simp only [pr14, hdh]
    have hAes14 : aesCbcDecrypt C.D mk14.cipherKey mk14.iv msg14.ciphertext = some mb.toList :=
      aesCbcDecrypt_aesCbcEncrypt hGroupKem.sym_roundtrip mk14.cipherKey mk14.iv mb.toList
    have hRec : recoverSessionBit C K Dh encT ℓ (some (gs11.st .A)) (some c12) (some c13)
        (some (sch.send (gs13.st .B) mb coins14).2) = b := by
      rw [hOut2]
      unfold recoverSessionBit
      dsimp only [skA13', skA13_raw] at hRcc13 hRcc14
      dsimp only [mk14] at hAes14
      simp only [hSendA11', hTry12, hTry13, hTry14, hRcc12, hPq12, hRecvA12', hRcc13, hSpqr13_zero,
        hRcc14, show msg14.pqRatchet = pqMsg14 from rfl, hSpqrRecvA14, hAes14]
      cases b
      · simp [mb, plain0_ne_plain1 hℓpos]
      · simp [mb]
    simp [badOut, hRec]

/-! ## Pointwise-in-initial-key export (`fixedKeyScheme`) and live Lemma 2 theorem -/

/-- Single-key `SMSchemeR` fixing `sm`'s initial key to a constant `k`, allowing
`trackHalted_good_le_gameR` and `prEvent_gameRTrackHalted_cand_le` to apply pointwise in `k`. -/
@[expose] def fixedKeyScheme {Key St Msg Coins RCoins C : Type}
    (sm : SMSchemeR Key St Msg Coins RCoins C) (k : Key) :
    SMSchemeR (Fin 1) St Msg Coins RCoins C where
  initA _ := sm.initA k
  initB _ := sm.initB k
  send := sm.send
  receive := sm.receive

/-- `SM.oracleImplR` for `fixedKeyScheme sm k` is definitionally identical to `sm`'s oracle implementation. -/
theorem oracleImplR_fixedKey {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (k : Key) (Δ qep : ℕ)
    (cfg : ConfigR St Msg C) :
    SM.oracleImplR (fixedKeyScheme sm k) Δ qep cfg = SM.oracleImplR sm Δ qep cfg := by
  apply QueryImpl.ext; intro q; rcases q with (((_ | _) | _) | _) | _ <;> rfl

/-- Initial `SM.State` of `fixedKeyScheme sm k` agrees with `SM.initState sm.sendPart k b`. -/
theorem initState_fixedKey {Key St Msg Coins RCoins C : Type}
    (sm : SMSchemeR Key St Msg Coins RCoins C) (k : Key) (u : Fin 1) (b : Bool) :
    SM.initState (fixedKeyScheme sm k).sendPart u b = SM.initState sm.sendPart k b := by
  unfold fixedKeyScheme SM.initState SMSchemeR.sendPart
  rfl

private theorem oracleImplRTrackHalted_fixedKey {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (k : Key)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    oracleImplRTrackHalted F K (fixedKeyScheme sm k) Δ qep cfg =
      oracleImplRTrackHalted F K sm Δ qep cfg := by
  apply QueryImpl.ext; intro q; rcases q with (((_ | _) | _) | _) | _ <;> rfl

/-- Pointwise-in-initial-key failure bound: for **every** fixed initial session key
`k : SampledSessionKey` (and any `idA, idB, s`), `sessionUnboundedAdv` loses `SM.gameR` on
`fixedKeyScheme (sessionSchemeFixedSpk ...)` with probability at most `60 * δ_dh + 28 * δ_spqr`.
Also reused by `ComposedAttack` to lift this attack to arbitrary `CompositionBaseScenario`s! -/
theorem session_fixedKey_false_le {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA idB : IdentityKey) (ℓ qep : ℕ) (hℓpos : 0 < ℓ) (hqep : 14 ≤ qep)
    (δ_dh δ_spqr : ℝ≥0∞)
    (hGroupKem : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (hSpqrKem : K.CorrectWith δ_spqr)
    (s : BitVec 256) (k : SampledSessionKey) :
    let P_p := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    let smFixed := fixedKeyScheme (sessionSchemeFixedSpk P_p ℓ s) k
    let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
    𝒟[SM.gameR smFixed 3 qep cfg (sessionUnboundedAdv C K Dh encT ℓ)] {false} ≤
      60 * δ_dh + 28 * δ_spqr := by
  intro P_p smFixed cfg
  let A := sessionUnboundedAdv C K Dh encT ℓ
  -- Step 1: bound `badOut` in `gameRTrackHalted` by `60 * δ_dh`.
  have hBadTrack :
      Pr{let z ← gameRTrackHalted (fun _ : Fin 1 => k.2.2) C.F K smFixed 3 qep cfg A}[
        z.1 = false ∧ z.2.1.cand = none] ≤ 60 * δ_dh := by
    have hrew :
        Pr{let z ← gameRTrackHalted (fun _ : Fin 1 => k.2.2) C.F K smFixed 3 qep cfg A}[
          z.1 = false ∧ z.2.1.cand = none] =
        𝒟[gameRTrackHalted (fun _ : Fin 1 => k.2.2) C.F K smFixed 3 qep cfg A >>= fun z =>
            pure (!z.1 && z.2.1.cand.isNone)] {true} := by
      have hp : 𝒟[gameRTrackHalted (fun _ : Fin 1 => k.2.2) C.F K smFixed 3 qep cfg A >>= fun z =>
            pure (!z.1 && z.2.1.cand.isNone)] {true} =
          Pr{let y ← gameRTrackHalted (fun _ : Fin 1 => k.2.2) C.F K smFixed 3 qep cfg A >>= fun z =>
            pure (!z.1 && z.2.1.cand.isNone)}[y = true] := by
        simp only [prEvent_eq_evalDist_of_discrete, Set.ofPred_eq_eq_singleton]
      rw [hp, show (gameRTrackHalted (fun _ : Fin 1 => k.2.2) C.F K smFixed 3 qep cfg A >>= fun z =>
            pure (!z.1 && z.2.1.cand.isNone)) =
          (fun z => !z.1 && z.2.1.cand.isNone) <$>
            gameRTrackHalted (fun _ : Fin 1 => k.2.2) C.F K smFixed 3 qep cfg A by
            simp [bind_pure_comp], prEvent_map]
      exact prEvent_congr _ _ _ fun z => by cases z.1 <;> cases z.2.1.cand <;> simp
    rw [hrew]
    unfold gameRTrackHalted
    simp only [bind_assoc, pure_bind]
    refine evalDist_bind_le_of_support _ _ _ fun b _ => ?_
    refine evalDist_bind_le_of_support _ _ _ fun u _ => ?_
    have hInit := honestSyncInv_init C K Dh encPt encT idA idB ℓ b hGroupKem.x25519_realizes s k
    have h11 := runRounds_bound C K Dh encPt encT decT idA idB ℓ qep δ_dh hGroupKem b s k.2.2
      11 0 (by omega) (by omega) .A k.2.1 s k.1.1 none _ _ _ _ _ hInit
      (sessionUnboundedTail C K Dh encT ℓ)
      (B := 5 * δ_dh)
      (fun skP' skOther' rkOther' P' gs' tr' hw' spqrS' g' hInv' =>
        after_11_rounds_bound C K Dh encPt encT decT idA idB ℓ qep hℓpos hqep δ_dh hGroupKem
          b s k.2.2 P' skP' skOther' rkOther' gs' tr' hw' spqrS' g' hInv')
    have hAlg : ((11 : ℕ) : ℝ≥0∞) * (5 * δ_dh) + 5 * δ_dh = 60 * δ_dh := by
      calc ((11 : ℕ) : ℝ≥0∞) * (5 * δ_dh) + 5 * δ_dh
          = ((11 : ℝ≥0∞) + 1) * (5 * δ_dh) := by rw [add_mul, one_mul]; simp
        _ = ((12 : ℝ≥0∞) * 5) * δ_dh := by rw [mul_assoc]; norm_num
        _ = 60 * δ_dh := by norm_num
    rw [hAlg] at h11
    refine le_trans (le_of_eq ?_) h11
    refine congrArg (fun x => 𝒟[x] {true}) ?_
    rw [oracleImplRTrackHalted_fixedKey, initState_fixedKey]
    dsimp only [A]
    unfold sessionUnboundedAdv
    refine bind_congr fun ⟨⟨_, _⟩, _⟩ => rfl
  -- Step 2: bound `cand.isSome` in `gameRTrackHalted` by `28 * δ_spqr`.
  have hCandTrack :
      Pr{let z ← gameRTrackHalted (fun _ : Fin 1 => k.2.2) C.F K smFixed 3 qep cfg A}[
        z.2.1.cand.isSome = true] ≤ 28 * δ_spqr := by
    simpa using prEvent_gameRTrackHalted_cand_le (fun _ : Fin 1 => k.2.2) C.F K
      hGroupKem.encaps1_total hSpqrKem smFixed 3 qep cfg A
      (sessionUnboundedAdv_makesAtMostQueries C K Dh encT ℓ)
      (sessionUnboundedAdv_honestSendCoins C K Dh encT ℓ)
  -- Step 3: combine with `trackHalted_good_le_gameR` (`b = true`).
  have hGoodLe :
      Pr{let z ← gameRTrackHalted (fun _ : Fin 1 => k.2.2) C.F K smFixed 3 qep cfg A}[
        z.1 = true ∧ ¬ z.2.1.cand.isSome = true] ≤
      Pr{let b' ← SM.gameR smFixed 3 qep cfg A}[b' = true] :=
    trackHalted_good_le_gameR (fun _ : Fin 1 => k.2.2) C.F K smFixed 3 qep cfg A true
  set gT := gameRTrackHalted (fun _ : Fin 1 => k.2.2) C.F K smFixed 3 qep cfg A
  have hOneLe : (1 : ℝ≥0∞) ≤
      𝒟[SM.gameR smFixed 3 qep cfg A] {true} + (60 * δ_dh + 28 * δ_spqr) := by
    calc (1 : ℝ≥0∞)
        = Pr{let _ ← gT}[True] := (prEvent_true_eq_one gT).symm
      _ ≤ Pr{let z ← gT}[(z.1 = true ∧ ¬ z.2.1.cand.isSome = true) ∨
            ((z.1 = false ∧ z.2.1.cand = none) ∨ z.2.1.cand.isSome = true)] :=
          prEvent_mono gT _ _ fun z _ => by
            cases z.1 <;> cases z.2.1.cand <;> simp
      _ ≤ Pr{let z ← gT}[z.1 = true ∧ ¬ z.2.1.cand.isSome = true] +
            Pr{let z ← gT}[(z.1 = false ∧ z.2.1.cand = none) ∨ z.2.1.cand.isSome = true] :=
          prEvent_or_le gT _ _
      _ ≤ Pr{let z ← gT}[z.1 = true ∧ ¬ z.2.1.cand.isSome = true] +
            (Pr{let z ← gT}[z.1 = false ∧ z.2.1.cand = none] +
              Pr{let z ← gT}[z.2.1.cand.isSome = true]) :=
          add_le_add le_rfl (prEvent_or_le gT _ _)
      _ ≤ 𝒟[SM.gameR smFixed 3 qep cfg A] {true} + (60 * δ_dh + 28 * δ_spqr) := by
          refine add_le_add ?_ (add_le_add hBadTrack hCandTrack)
          simpa [gT, prEvent_eq_evalDist_of_discrete, Set.ofPred_eq_eq_singleton] using hGoodLe
  have hSum := evalDist_true_add_false (SM.gameR smFixed 3 qep cfg A)
  rw [← hSum] at hOneLe
  exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).mp hOneLe

/-- Pointwise-in-initial-key bias bound for `sessionUnboundedAdv` on `fixedKeyScheme`. -/
theorem session_fixedKey_bias {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA idB : IdentityKey) (ℓ qep : ℕ) (hℓpos : 0 < ℓ) (hqep : 14 ≤ qep)
    (δ_dh δ_spqr : ℝ≥0∞)
    (hGroupKem : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (hSpqrKem : K.CorrectWith δ_spqr)
    (s : BitVec 256) (k : SampledSessionKey) :
    let P_p := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    let smFixed := fixedKeyScheme (sessionSchemeFixedSpk P_p ℓ s) k
    let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
    1 - (120 * δ_dh + 56 * δ_spqr) ≤
      𝒟[SM.gameR smFixed 3 qep cfg (sessionUnboundedAdv C K Dh encT ℓ)].boolBias := by
  intro P_p smFixed cfg
  have h := one_sub_two_mul_le_boolBias _
    (session_fixedKey_false_le C K Dh encPt encT decT idA idB ℓ qep hℓpos hqep δ_dh δ_spqr
      hGroupKem hSpqrKem s k)
  refine (le_of_eq ?_).trans h
  congr 1
  rw [mul_add, ← mul_assoc, ← mul_assoc,
    show (2 : ℝ≥0∞) * 60 = 120 by norm_num,
    show (2 : ℝ≥0∞) * 28 = 56 by norm_num]

/-- **Unbounded-adversary non-vacuity for Lemma 2 (`SessionSecureReadable` / `SessionScenario.advantage`).**
For any valid `SessionScenario Pt ℓ` with non-empty plaintext (`0 < ℓ`) and epoch cap `14 ≤ sc.qep`,
there exists a 28-query honest-coin adversary `A : SessAdvA ℓ` achieving distinguishing bias at least
`1 - (120 * sc.δ_dh + 56 * sc.δ_spqr)`. -/
theorem session_unbounded_attack {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [MainSecurity.BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (sc : SessionScenario Pt ℓ) (hℓpos : 0 < ℓ) (hqep : 14 ≤ sc.qep) :
    ∃ A : SessAdvA ℓ,
      SM.MakesAtMostQueries A 28 ∧
      SMHonestSendCoins A ∧
      1 - (120 * sc.δ_dh + 56 * sc.δ_spqr) ≤ sc.advantage A := by
  refine ⟨sessionUnboundedAdv sc.C sc.K sc.Dh sc.encT ℓ,
    sessionUnboundedAdv_makesAtMostQueries sc.C sc.K sc.Dh sc.encT ℓ,
    sessionUnboundedAdv_honestSendCoins sc.C sc.K sc.Dh sc.encT ℓ, ?_⟩
  unfold SessionScenario.advantage
  set P_p := paramsIdsWithSpqr sc.C (spqrV1SessionUniformCoins sc.C.F sc.K) sc.idA sc.idB
  set sch := sessionSchemeFixedSpk P_p ℓ sc.s
  set cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) sc.decT sc.encT
  set A := sessionUnboundedAdv sc.C sc.K sc.Dh sc.encT ℓ
  have hFalse : 𝒟[SM.gameR sch 3 sc.qep cfg A] {false} ≤ 60 * sc.δ_dh + 28 * sc.δ_spqr := by
    have hSwap :
        𝒟[SM.gameR sch 3 sc.qep cfg A] =
        𝒟[($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= fun k =>
            SM.gameR (fixedKeyScheme sch k) 3 sc.qep cfg A] := by
      unfold SM.gameR SM.runR
      simp only [bind_assoc, oracleImplR_fixedKey, initState_fixedKey]
      rw [OracleComp.evalDist_bind_bind_swap]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun k _ => ?_
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun b _ => ?_
      symm
      exact (OracleComp.evalDist_bind_const ($ᵗ Fin 1) _)
    rw [hSwap]
    exact evalDist_bind_le_of_support _ _ _ fun k _ =>
      session_fixedKey_false_le sc.C sc.K sc.Dh sc.encPt sc.encT sc.decT sc.idA sc.idB ℓ sc.qep
        hℓpos hqep sc.δ_dh sc.δ_spqr sc.hGroupKem sc.hSpqrKem sc.s k
  have hBias := one_sub_two_mul_le_boolBias _ hFalse
  refine (le_of_eq ?_).trans hBias
  congr 1
  rw [mul_add, ← mul_assoc, ← mul_assoc,
    show (2 : ℝ≥0∞) * 60 = 120 by norm_num,
    show (2 : ℝ≥0∞) * 28 = 56 by norm_num]

private theorem ep1_send_and_receive_aux {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA idB : IdentityKey) (ℓ : ℕ) (δ_dh : ℝ≥0∞)
    (hGroupKem : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (s : BitVec 256) (k : SampledSessionKey) (b : Bool)
    (m : Plain ℓ) (coins : BitVec 512) (rc : BitVec 256)
    (gs0 : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr0 : KemFailTrackState C.F)
    (spqrS0 : SpqrGameState Bytes)
    (g0 : Ghost C.F)
    (hInit : HonestSyncInv C K Dh encPt encT idA idB ℓ b k.2.2 0 .A k.2.1 s k.1.1 none true
      gs0 tr0 [] spqrS0 g0)
    (hg0e : g0.e = 1#64)
    (hSent0 : spqrS0.sent = [])
    (hRecB0 : (spqrS0.st .B).2.recvd.length = 0)
    (hSpqrB0 : (gs0.st .B).session.pqRatchetState =
      CryptoVerification.LibsignalSpqrV1.spqrV1Init C.F K .b2a k.2.2) :
    let P_p := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    let sch := sessionSchemeFixedSpk P_p ℓ s
    let pr1 := Ratchet.rootKdf C.F k.1.1 (encPt (Dh.dh k.2.1 (Dh.dh s Dh.base)))
    ∃ (msg : SignalMessage) (pqrB' : Bytes) (salt : Salt),
      (sch.send (gs0.st .A) m coins).2 = msg.serialized ∧
      SignalMessage.tryFrom protoSignalCodec msg.serialized = .ok msg ∧
      msg.senderRatchetKey = encT (Dh.dh k.2.1 Dh.base) ∧
      (spqrV1SessionUniformCoins C.F K).recv
          (CryptoVerification.LibsignalSpqrV1.spqrV1Init C.F K .b2a k.2.2) msg.pqRatchet =
        .ok (pqrB', salt) ∧
      aesCbcDecrypt C.D
        (((⟨pr1.2, 0⟩ : ChainKey).messageKeys C.F).generateKeys C.F salt).cipherKey
        (((⟨pr1.2, 0⟩ : ChainKey).messageKeys C.F).generateKeys C.F salt).iv
        msg.ciphertext = some m.toList ∧
      (sch.receive (gs0.st .B) msg.serialized rc).isSome = true := by
  intro P_p sch pr1
  have hKemG : CryptoVerification.SpqrV1Sync.TopLog.KemGood C.F K g0 .A coins := by
    intro hne
    rw [hg0e] at hne
    exact absurd (by decide) hne
  obtain ⟨hsucc, hFifo1⟩ := fifoAll_send C.F K k.2.2 14 (by decide) spqrS0 g0 hInit.hFifo
    (by rw [hInit.hSentLen]; omega) .A coins hKemG
  obtain ⟨pqrA', salt, pqMsg, hSpqrSend, hSpqrStep1⟩ :=
    spqrSendStep_succ (spqrV1SessionUniformCoins C.F K) spqrS0 .A coins hsucc
  have hSpqrSendA : (spqrV1SessionUniformCoins C.F K).send (gs0.st .A).session.pqRatchetState coins =
      some (pqrA', salt, pqMsg) := by
    rwa [hInit.hSpqrA]
  have hSendEq := params_send_sync C K idA idB ℓ .A (gs0.st .A) m coins
    (KeyPair.generate C k.2.1) pr1.2 pqrA' salt pqMsg hInit.hPartyA hInit.hVerP hInit.hIdP
    hInit.hRootSendP.2 hSpqrSendA (by rw [hInit.hGsEpochA]; rfl)
  set mk := ((⟨pr1.2, 0⟩ : ChainKey).messageKeys C.F).generateKeys C.F salt
  set addrs := if (gs0.st .A).session.pendingPreKey then P_p.sendAddrs .A else none
  set ct := aesCbcEncrypt C.E mk.cipherKey mk.iv m.toList
  set msg := SignalMessage.new C.F protoSignalCodec currentVersion mk.macKey addrs
    (KeyPair.generate C k.2.1).publicKey 0 (gs0.st .A).session.previousCounter ct
    (idsOf idA idB .A) (idsOf idA idB .B) pqMsg
  have hOut2 : (sch.send (gs0.st .A) m coins).2 = msg.serialized := by
    have h := congrArg Prod.snd hSendEq
    simpa [sch, sessionSchemeFixedSpk, P_p, mk, addrs, ct, msg] using h
  have hL : LengthsOk P_p ℓ :=
    CryptoVerification.LibsignalSession.HeadlineV1.lengthsOk_paramsIdsWithSpqr_v1 C K idA idB ℓ
      hGroupKem.plain_bound
  have hrt : RtHyp P_p ℓ := ⟨signalRoundTripShort_proto, hL, signalEncodeFits32_proto⟩
  have hTry : SignalMessage.tryFrom protoSignalCodec msg.serialized = .ok msg :=
    tryFrom_new C.F currentVersion mk.macKey addrs (KeyPair.generate C k.2.1).publicKey 0
      (gs0.st .A).session.previousCounter ct (idsOf idA idB .A) (idsOf idA idB .B) pqMsg
      (hrt.parse _ ct rfl (Or.inr ⟨_, coins, pqrA', salt, hSpqrSendA⟩)
        (sentAddrs_send P_p (gs0.st .A).session.pendingPreKey .A)
        (by rw [length_aesCbcEncrypt, m.toList_length]))
  set spqrS1 := (spqrSendStep (spqrV1SessionUniformCoins C.F K) spqrS0 .A coins).2
  set g1 := ghostSend C.F K g0 .A coins
  have hFifoNext : fifoNext spqrS1 .B = some 0 := by
    unfold fifoNext
    have hSent1 : spqrS1.sent = [(Party.A, pqMsg, salt)] := by
      rw [show spqrS1 = _ from hSpqrStep1, hSent0]; rfl
    have hRecvd1 : (spqrS1.st .B).2.recvd.length = 0 := by
      rw [show spqrS1 = _ from hSpqrStep1]; dsimp only
      rw [Function.update_of_ne (by decide)]; exact hRecB0
    rw [Party.other_B, hSent1, hRecvd1]; rfl
  obtain ⟨pqMsg', salt', hjs1, hwin1⟩ := fifo_window C.F K k.2.2 spqrS1 g1 hFifo1
    (by rw [hsucc, hInit.hSentLen]; omega) .B 0 hFifoNext
  have hjs1_eq : (Party.A, pqMsg', salt') = (Party.A, pqMsg, salt) := by
    have h1 : spqrS1.sent[0]? = some (.A, pqMsg, salt) := by
      rw [show spqrS1 = _ from hSpqrStep1, hSent0]; rfl
    exact Option.some.inj (hjs1.symm.trans h1)
  obtain ⟨_, rfl, rfl⟩ := hjs1_eq
  obtain ⟨stB_log, hRecvB_log, _, _⟩ := deliver_inWindow C.F K k.2.2 14 (by decide) spqrS1 g1
    hFifo1.htop (by rw [hsucc, hInit.hSentLen]; omega) .B 0 pqMsg salt hjs1 hwin1
  obtain ⟨hSpqrRecvB, _⟩ :=
    withLog_recv_ok (spqrV1SessionUniformCoins C.F K) (spqrS1.st .B) pqMsg stB_log salt hRecvB_log
  have hSpqrB1 : (spqrS1.st .B).1 = (gs0.st .B).session.pqRatchetState := by
    rw [hSpqrStep1]; dsimp only
    rw [Function.update_of_ne (by decide)]
    exact hInit.hSpqrB.symm
  rw [hSpqrB1] at hSpqrRecvB
  obtain ⟨ckB0, hSendB0⟩ := hInit.hSendO
  obtain ⟨_, hRecvEq⟩ := params_receive_sync C K Dh encPt encT idA idB ℓ
    hGroupKem.plain_bound hGroupKem.sym_roundtrip hGroupKem.dh_commutes
    hGroupKem.x25519_realizes .B (gs0.st .B) m rc k.2.1 s k.1.1 ckB0
    (gs0.st .A).session.previousCounter addrs stB_log.1 salt pqMsg hInit.hPartyB hInit.hVerO
    (by simpa [Party.other_A] using hInit.hIdO) hInit.hRootO hSendB0 (hInit.hNoColl rfl)
    hSpqrRecvB (Or.inr ⟨_, coins, pqrA', salt, hSpqrSendA⟩)
    (sentAddrs_send P_p (gs0.st .A).session.pendingPreKey .A)
    (by
      have hpa : (gs0.st .A).session.pendingPreKey = true := hInit.hPendA
      simp only [addrs, hpa, ↓reduceIte, P_p, paramsIdsWithSpqr, Params.sendAddrs,
        Params.expectedAddrs, addressCheckPasses_self])
  have hSchRecv : (sch.receive (gs0.st .B) msg.serialized rc).isSome = true := by
    unfold sch sessionSchemeFixedSpk
    dsimp only [P_p]
    change (Option.map _ ((paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB).receive
      (gs0.st .B) msg.serialized rc)).isSome = true
    have hmsgEq : msg = SignalMessage.new C.F protoSignalCodec currentVersion mk.macKey addrs
        (KeyPair.generate C k.2.1).publicKey 0 (gs0.st .A).session.previousCounter ct
        (idsOf idA idB Party.B.other) (idsOf idA idB .B) pqMsg := rfl
    rw [hmsgEq, hRecvEq]
    rfl
  refine ⟨msg, stB_log.1, salt, hOut2, hTry, KeyPair_generate_publicKey hGroupKem.x25519_realizes k.2.1,
    ?_, aesCbcDecrypt_aesCbcEncrypt hGroupKem.sym_roundtrip mk.cipherKey mk.iv m.toList, hSchRecv⟩
  rw [← hSpqrB0]; exact hSpqrRecvB

/-- Epoch-1 deterministic send & receive theorem: from
`SM.initState (sessionSchemeFixedSpk ...).sendPart k b`, for **every** `m : Plain ℓ`,
`coins : BitVec 512`, and `rc : BitVec 256`:
1. Alice's epoch-1 send produces a valid `SignalMessage` `msg` whose `senderRatchetKey` is
   `encT (Dh.dh k.2.1 Dh.base)` and whose `ciphertext` decrypts to `m.toList` under the epoch-1
   root/chain key and SPQR salt `salt`;
2. Bob's initial SPQR state `spqrV1Init C.F K .b2a k.2.2` deterministically receives `msg.pqRatchet`
   yielding the exact same `salt` (with zero SPQR failure, since Alice is in `.keysUnsampled`);
3. Bob's epoch-1 `sch.receive` deterministically accepts `msg.serialized` (with zero DH collision,
   since Bob's `receiverChains` is initially empty). -/
theorem ep1_send_and_receive_ok {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA idB : IdentityKey) (ℓ : ℕ) (δ_dh : ℝ≥0∞)
    (hGroupKem : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (s : BitVec 256) (k : SampledSessionKey) (b : Bool)
    (m : Plain ℓ) (coins : BitVec 512) (rc : BitVec 256) :
    let P_p := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    let sch := sessionSchemeFixedSpk P_p ℓ s
    let gs0 := SM.initState sch.sendPart k b
    let pr1 := Ratchet.rootKdf C.F k.1.1 (encPt (Dh.dh k.2.1 (Dh.dh s Dh.base)))
    ∃ (msg : SignalMessage) (pqrB' : Bytes) (salt : Salt),
      (sch.send (gs0.st .A) m coins).2 = msg.serialized ∧
      SignalMessage.tryFrom protoSignalCodec msg.serialized = .ok msg ∧
      msg.senderRatchetKey = encT (Dh.dh k.2.1 Dh.base) ∧
      (spqrV1SessionUniformCoins C.F K).recv
          (CryptoVerification.LibsignalSpqrV1.spqrV1Init C.F K .b2a k.2.2) msg.pqRatchet =
        .ok (pqrB', salt) ∧
      aesCbcDecrypt C.D
        (((⟨pr1.2, 0⟩ : ChainKey).messageKeys C.F).generateKeys C.F salt).cipherKey
        (((⟨pr1.2, 0⟩ : ChainKey).messageKeys C.F).generateKeys C.F salt).iv
        msg.ciphertext = some m.toList ∧
      (sch.receive (gs0.st .B) msg.serialized rc).isSome = true :=
  ep1_send_and_receive_aux C K Dh encPt encT decT idA idB ℓ δ_dh hGroupKem s k b m coins rc
    _ _ _ _ (honestSyncInv_init C K Dh encPt encT idA idB ℓ b hGroupKem.x25519_realizes s k)
    rfl rfl rfl (by
      simp [SM.initState, SMSchemeR.sendPart, sessionSchemeFixedSpk, initKeysOfSampled,
        Params.initB, paramsIdsWithSpqr, initializeRecipientSession, SessionState.new,
        SessionState.setSenderChain, spqrV1SessionUniformCoins])

end CryptoVerification.Tests.NonVacuity.UnboundedWins.SessionAttack
