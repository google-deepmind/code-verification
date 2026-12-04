/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import GameRTrackHaltedHonestAns/SessHonestAns appear in public theorems
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.SmReachInv
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Unconditional `GameRTrackHaltedHonestAns` for `gameRTrackHalted` (`TrackHaltedHonestAns`)

**Not trusted.** Discharges `ModelSessLeafLink.GameRTrackHaltedHonestAns` unconditionally (with zero
`Cli` imports, shared by both Lemma 3 Composition and Main CLI):
1. `oracleImplRTrackHalted_step_honest`: along `≤ qMax` queries (`2 * (qMax + 1) + 25002 < 2 ^ 32`),
   every answer emitted by `oracleImplRTrackHalted` on `TrackReachInv` states satisfies
   `SessHonestAns ℓ` while advancing `TrackReachInv C K ℓ used` to `TrackReachInv C K ℓ (used + 1)`.
2. `gameRTrackHaltedHonestAns_holds`, `gameRTrackHalted_deq_of_honestBound`, and
   `prefixStage_runTrack_deq_of_deqOnAnsPred`: flattened `StateT` challenger bridges.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec OracleRangeCodec RAMMacros RAMSnapshot
  RAMTransducerMid ShortAnsAt TwoStageRAMTransducer capDec capImpl capQ evalRAMPhase natToBits
  runRAMHandleLoop runRAMStage1Loop stepFuel unifBridge)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndResponse Primitives QueryBudget Setup
  primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.CryptoGames (Party SMSchemeR)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (ChainKey Crypto GhostState IdentityKey Mut
  OutgoingTripleRatchet Params PublicKey SessionState SignalMessage SignalProtocolError liftE)
open _root_.CryptoGames.SM (ConfigR GameState MakesAtMostQueries RecvResult challR corrR deliverR
  initState injectR)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes SampledSessionKey SessAdv bhModelSmDefault
  configRefuseEarlyBobCorr liftStateT paramsIdsWithSpqr sessionSchemeFixedSpk stageOneAsProbComp)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG modelCls modelDflt
  prefixStage1 prefixStage2 prefixWire)
open CryptoVerification.E2E.Abstract (ModelPrimBundle mprimAnsBudget)
open Computational.Proofs.E2E.Dsl.ClampsLossless (aesCbcEncrypt_length_eq
  signalMsgNew_serialized_length_le)
open Computational.Proofs.E2E.Dsl.SmReachInv (GameReachInv gameReachInv_initState)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv partyReachInv_fixedSpk_receive
  partyReachInv_fixedSpk_send serializedPartyAddresses_length_le_128 spqrV1Send_pqMsg_length_le_96)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack challRTrackHalted
  deliverRTrackHalted gameRTrackHalted initKemFailTrack oracleImplRTrackHalted sampledSessionPqrOf
  stepKemFailSend transmitRTrackHalted)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_tightShortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight
  deqOnAnsPred restrictAnsPred simulateQ_stateT_deq_of_deqOnAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (GameRTrackHaltedHonestAns
  MPrimSessHonest RAMStage1ChainHonestRespPred RAMStage1LoopHonestRespPred
  RAMStage2PausedHonestRespPred RAMStage2PostLoopHonestRespPred SessAnsWordWF SessHonestAns
  modelSessChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded isGameKind
  restrictHonest specHonest supportHonest)

/-! ## §1. `BitCodec` Length Helpers & `ShortAnsLe` Wrappers -/

private abbrev ShortAnsLe {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) (q : spec.Domain) (a : spec.Range q) : Prop :=
  ShortAnsAt spec (fun _ => nAns) q a

private theorem shortAnsLe_add_inl {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {nAns : ℕ} {q : S₁.Domain} {a : S₁.Range q} (h : ShortAnsLe S₁ nAns q a) :
    ShortAnsLe (S₁ + S₂) nAns (.inl q) a := by
  unfold ShortAnsLe ShortAnsAt at h ⊢; dsimp only at h ⊢
  change (false :: BitCodec.encode (⟨q, a⟩ : Σ q', S₁.Range q')).length ≤
    (false :: BitCodec.encode q).length + nAns
  simp only [List.length_cons]; omega

private theorem shortAnsLe_add_inr {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {nAns : ℕ} {q : S₂.Domain} {a : S₂.Range q} (h : ShortAnsLe S₂ nAns q a) :
    ShortAnsLe (S₁ + S₂) nAns (.inr q) a := by
  unfold ShortAnsLe ShortAnsAt at h ⊢; dsimp only at h ⊢
  change (true :: BitCodec.encode (⟨q, a⟩ : Σ q', S₂.Range q')).length ≤
    (true :: BitCodec.encode q).length + nAns
  simp only [List.length_cons]; omega

private theorem shortAnsLe_single {Q R : Type} [BitCodec Q] [BitCodec R]
    {nAns : ℕ} (q : Q) {a : R} (ha : (BitCodec.encode a).length ≤ nAns) :
    ShortAnsLe (Q →ₒ R) nAns q a := by
  unfold ShortAnsLe ShortAnsAt; dsimp only
  change (BitCodec.encode q ++ BitCodec.encode a).length ≤ (BitCodec.encode q).length + nAns
  rw [List.length_append]; omega

private theorem flatMap_two_length {α : Type} (f : α → Bool) :
    ∀ bs : List α, (bs.flatMap fun b => [true, f b]).length = 2 * bs.length
  | [] => rfl
  | _ :: xs => by simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, flatMap_two_length f xs]; omega

private theorem natToBits_length_le : ∀ (k m : ℕ), m < 2 ^ k → (natToBits m).length ≤ k
  | 0, m, hm => by have hm0 : m = 0 := (by simp at hm; exact hm); subst hm0; simp [natToBits]
  | _ + 1, 0, _ => by simp [natToBits]
  | k + 1, m + 1, hm => by
      rw [natToBits]; simp only [List.length_cons]
      have ih := natToBits_length_le k ((m + 1) / 2) (by rw [Nat.pow_succ] at hm; omega)
      omega

private theorem encode_nat_length_eq (m : ℕ) :
    (BitCodec.encode m).length = 2 * (natToBits m).length + 2 := by
  change (((natToBits m).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flatMap_two_length]; rfl

private theorem encode_nat_length_le {k m : ℕ} (hm : m < 2 ^ k) :
    (BitCodec.encode m).length ≤ 2 * k + 2 := by
  rw [encode_nat_length_eq]; have := natToBits_length_le k m hm; omega

private theorem encode_list_length_le {α : Type} [BitCodec α] (M : ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, (BitCodec.encode x).length ≤ M) →
      (BitCodec.encode xs).length ≤ xs.length * (M + 1) + 1
  | [], _ => by change ([false] : List Bool).length ≤ _; simp
  | x :: xs, hx => by
      change (true :: (BitCodec.encode x ++ BitCodec.encode xs)).length ≤ _
      simp only [List.length_cons, List.length_append]
      have hx0 := hx x List.mem_cons_self
      have hxs := encode_list_length_le M xs (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      have : (xs.length + 1) * (M + 1) + 1 = xs.length * (M + 1) + M + 2 := by ring
      omega

private theorem encode_bytes_bv8_length (bs : List (BitVec 8)) :
    (BitCodec.encode bs).length ≤ 9 * bs.length + 1 := by
  have h := encode_list_length_le 8 bs (fun _ _ => by change (List.ofFn _).length ≤ 8; simp)
  omega

private theorem encode_prod_len {α β : Type} [BitCodec α] [BitCodec β] (a : α) (b : β) :
    (BitCodec.encode (a, b)).length = (BitCodec.encode a).length + (BitCodec.encode b).length :=
  List.length_append

private theorem encode_some_len {α : Type} [BitCodec α] (a : α) :
    (BitCodec.encode (some a : Option α)).length = (BitCodec.encode a).length + 1 := by
  change (true :: BitCodec.encode a).length = _; simp

private theorem encode_bitvec_len {k : ℕ} (v : BitVec k) : (BitCodec.encode v).length = k :=
  List.length_ofFn

private theorem flatMap_encode_bv8_len : ∀ l : List (BitVec 8), (l.flatMap BitCodec.encode).length = 8 * l.length
  | [] => rfl
  | b :: bs => by
      simp only [List.flatMap_cons, List.length_append, flatMap_encode_bv8_len bs, List.length_cons, encode_bitvec_len]
      omega

private theorem encode_plain_length {ℓ : ℕ} (m : Plain ℓ) : (BitCodec.encode m).length = 8 * ℓ := by
  change (m.toList.flatMap BitCodec.encode).length = 8 * ℓ
  rw [flatMap_encode_bv8_len, m.toList_length]

/-! ## §2. `TrackReachInv` & Per-Query `SessHonestAns` Invariant for `oracleImplRTrackHalted` -/

private def TrackReachInv (C : Crypto) (K : MlKem) (ℓ used : ℕ)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes) : Prop :=
  GameReachInv C K gs ∧ ∀ p : Party, (gs.st p).epoch ≤ used ∧ ∀ e ∈ (gs.st p).chainEpochs, e ≤ used

private theorem fixedSpk_send_wire_and_epoch_le (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (ℓ : ℕ) (s : BitVec 256)
    {g : GhostState Bytes} (_hg : PartyReachInv C K g) (m : Plain ℓ) (r : BitVec 512) :
    let out := (sessionSchemeFixedSpk
      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s).send g m r
    out.1.epoch ≤ g.epoch + 1 ∧ out.1.chainEpochs = g.chainEpochs ∧ out.2.length ≤ 32 * (ℓ / 32) + 450 := by
  let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  change ((P.send g m.toList r).1.epoch ≤ g.epoch + 1) ∧ ((P.send g m.toList r).1.chainEpochs = g.chainEpochs) ∧
    ((P.send g m.toList r).2.length ≤ 32 * (ℓ / 32) + 450)
  unfold Params.send SessionState.messageEncrypt
  cases hfrom : OutgoingTripleRatchet.fromSessionState.exec g.session with | mk resFrom taken =>
  cases resFrom with
  | error _ => simp
  | ok o0 =>
    dsimp only
    cases henc : (OutgoingTripleRatchet.encrypt P.C P.codec P.spqr m.toList
        (g.session.encryptAddresses (P.sendAddrs g.party)) r).exec o0 with | mk resEnc o1 =>
    cases resEnc with
    | error _ => simp
    | ok msg =>
      dsimp only; refine ⟨by split_ifs <;> omega, rfl, ?_⟩
      unfold OutgoingTripleRatchet.encrypt at henc
      have hmut_bind : ∀ {σ α β : Type} (m0 : Mut σ α) (f : α → Mut σ β) (st0 : σ),
          (m0 >>= f).exec st0 = match m0.exec st0 with | (.error e, st1) => (.error e, st1) | (.ok a, st1) => (f a).exec st1 := by
        intro _ _ _ m0 f st0; unfold Mut.exec; rw [ExceptT.run_bind, StateT.run_bind]
        cases m0.run.run st0 with | mk res _ => cases res <;> rfl
      have hmut_pure : ∀ {σ α : Type} (a : α) (st0 : σ), (pure a : Mut σ α).exec st0 = (.ok a, st0) := fun _ _ => rfl
      have hmut_set : ∀ {σ : Type} (s' st0 : σ), (set s' : Mut σ Unit).exec st0 = (.ok (), s') := fun _ _ => rfl
      have hmut_throw : ∀ {σ α : Type} (e : SignalProtocolError) (st0 : σ), (throw e : Mut σ α).exec st0 = (.error e, st0) := fun _ _ => rfl
      have hmut_liftE : ∀ {σ α : Type} (res : Except SignalProtocolError α) (st0 : σ), (liftE res : Mut σ α).exec st0 = (res, st0) := by
        intro _ _ res _; cases res <;> rfl
      rw [hmut_bind, show (get : Mut _ _).exec o0 = (.ok o0, o0) from rfl] at henc; dsimp only at henc
      cases hpan : P.spqr.sendPanics o0.pqrState r
      · simp only [hpan, Bool.false_eq_true, ↓reduceIte] at henc; try rw [hmut_bind, hmut_pure] at henc
        cases hsp : P.spqr.send o0.pqrState r with
        | none => rw [hsp, hmut_throw] at henc; cases henc
        | some triple =>
          rcases triple with ⟨newPq, pqKey, pqMsg⟩
          rw [hsp] at henc; dsimp only at henc; rw [hmut_bind, hmut_liftE] at henc
          cases hnext : o0.senderChainKey.nextChainKey P.C.F with
          | error _ => rw [hnext] at henc; cases henc
          | ok ckNext =>
            rw [hnext] at henc; dsimp only at henc; rw [hmut_bind, hmut_set] at henc; dsimp only at henc
            rw [hmut_pure] at henc; injection henc with hmsg _; injection hmsg with hmsg'; rw [← hmsg']
            exact signalMsgNew_serialized_length_le C.F _ _ _ _ _ _ _ _ _ pqMsg
              (by rw [aesCbcEncrypt_length_eq]; omega) (spqrV1Send_pqMsg_length_le_96 C.F K o0.pqrState r hsp)
              (fun a ha => by
                unfold SessionState.encryptAddresses at ha; split_ifs at ha
                · cases hp : g.party <;> (rw [hp] at ha; exact serializedPartyAddresses_length_le_128 _ _ _ a ha)
                · cases ha)
      · simp only [hpan, ↓reduceIte] at henc; try rw [hmut_bind] at henc; rw [hmut_throw] at henc; cases henc

private theorem fixedSpk_receive_bounds (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (ℓ : ℕ) (s : BitVec 256)
    {g g' : GhostState Bytes} {c : Bytes} {rc : BitVec 256} {t idx : ℕ} {m : Plain ℓ}
    (hrecv : (sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s).receive g c rc =
      some (g', t, idx, m)) :
    g'.epoch ≤ g.epoch + 1 ∧
    (∀ e ∈ g'.chainEpochs, (∃ e₀ ∈ g.chainEpochs, e = e₀) ∨ e = g.epoch + 1) ∧
    (t ≤ g.epoch + 1 ∨ ∃ e₀ ∈ g.chainEpochs, t = e₀) ∧ idx ≤ 2 ^ 32 := by
  dsimp only [sessionSchemeFixedSpk] at hrecv
  rcases Option.mem_map.mp hrecv with ⟨⟨g1, t1, idx1, m1⟩, hraw, htup⟩
  simp only [Prod.mk.injEq] at htup; rcases htup with ⟨rfl, rfl, rfl, _⟩
  unfold Params.receive at hraw
  cases htry : SignalMessage.tryFrom _ c with
  | error _ => rw [htry] at hraw; cases hraw
  | ok msg =>
    rw [htry] at hraw; dsimp only at hraw
    cases hdec : SessionState.tryDecryptFromRecord _ _ _ msg .whisper rc g.session with | mk res sOut =>
    rw [hdec] at hraw
    cases res with
    | error _ => cases hraw
    | ok pt =>
      dsimp only at hraw; injection hraw with hq
      rcases Prod.mk.inj hq with ⟨rfl, hq2⟩; rcases Prod.mk.inj hq2 with ⟨rfl, hq3⟩; rcases Prod.mk.inj hq3 with ⟨rfl, _⟩
      have hctr : msg.counter.toNat + 1 ≤ 2 ^ 32 := msg.counter.isLt
      cases hfind : g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) with
      | some i =>
        dsimp only; refine ⟨Nat.le_succ _, fun e he => Or.inl ⟨e, List.mem_of_mem_drop he, rfl⟩, ?_, hctr⟩
        by_cases hi : i < g.chainEpochs.length
        · exact Or.inr ⟨g.chainEpochs[i], List.getElem_mem hi, by simp [List.getD, hi]⟩
        · exact Or.inl (by simp [List.getD, hi])
      | none =>
        dsimp only; refine ⟨le_rfl, fun e he => ?_, Or.inl le_rfl, hctr⟩
        rcases List.mem_append.mp (List.mem_of_mem_drop he) with hmem | hsing
        · exact Or.inl ⟨e, hmem, rfl⟩
        · exact Or.inr (List.mem_singleton.mp hsing)

private theorem encode_ghostState_length_le {C : Crypto} {K : MlKem}
    {g : GhostState Bytes} (hg : PartyReachInv C K g)
    (hep : g.epoch < 2 ^ 32) (hce : ∀ e ∈ g.chainEpochs, e < 2 ^ 32) :
    (BitCodec.encode (some g : Option (GhostState Bytes))).length ≤ 2 ^ 26 := by
  have hpk : ∀ pk : PublicKey, (BitCodec.encode pk).length = 256 := fun pk => by
    change (pk.bytes.toList.flatMap BitCodec.encode).length = 256; rw [flatMap_encode_bv8_len, pk.bytes.toList_length]
  have hid : ∀ ik : IdentityKey, (BitCodec.encode ik).length = 256 := fun ik => hpk ik.publicKey
  have hck : ∀ ck : ChainKey, (BitCodec.encode ck).length = 288 := fun ck => by
    change (BitCodec.encode (ck.key, ck.index)).length = 288; rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
  have hsc : (BitCodec.encode g.session.senderChain).length ≤ 801 := by
    cases g.session.senderChain with
    | none => change ([false] : List Bool).length ≤ 801; simp
    | some sc =>
      rw [encode_some_len]
      have hscV : (BitCodec.encode sc).length = (BitCodec.encode ((sc.ratchetKey.publicKey, sc.ratchetKey.privateKey), sc.chainKey)).length := rfl
      have hpr : (BitCodec.encode sc.ratchetKey.privateKey).length = 256 := by
        change (sc.ratchetKey.privateKey.bytes.toList.flatMap BitCodec.encode).length = 256
        rw [flatMap_encode_bv8_len, sc.ratchetKey.privateKey.bytes.toList_length]
      rw [hscV, encode_prod_len, encode_prod_len, hpk, hck, hpr]
  have hrcs : (BitCodec.encode g.session.receiverChains).length ≤ 5 * 646001 + 1 := by
    refine Nat.le_trans (encode_list_length_le 646000 g.session.receiverChains fun rc hrc => ?_) (by have := hg.receiverChains_le_five; omega)
    have hrcV : (BitCodec.encode rc).length = (BitCodec.encode (rc.senderRatchetKey, rc.chainKey, rc.messageKeys)).length := rfl
    have hock : (BitCodec.encode rc.chainKey).length ≤ 289 := by
      cases rc.chainKey with
      | none => change ([false] : List Bool).length ≤ 289; simp
      | some c => rw [encode_some_len, hck]
    have hmks : (BitCodec.encode rc.messageKeys).length ≤ 2000 * 322 + 1 :=
      Nat.le_trans (encode_list_length_le 321 rc.messageKeys fun mk hmk => by
        have hmkV : (BitCodec.encode mk).length = (BitCodec.encode (mk.seed, mk.counter)).length := rfl
        rw [hmkV, encode_prod_len, encode_bitvec_len]
        have := encode_bytes_bv8_length mk.seed; have := hg.messageKeySeed_eq rc hrc mk hmk; omega)
        (by have := hg.messageKeys_le_2000 rc hrc; omega)
    rw [hrcV, encode_prod_len, encode_prod_len, hpk]; omega
  have hpq : (BitCodec.encode g.session.pqRatchetState).length ≤ 9 * 286196 + 1 := by
    have := encode_bytes_bv8_length g.session.pqRatchetState; have := hg.pqRatchetState_length_le; omega
  have hceL : (BitCodec.encode g.chainEpochs).length ≤ 5 * 67 + 1 :=
    Nat.le_trans (encode_list_length_le 66 g.chainEpochs fun e he => encode_nat_length_le (k := 32) (hce e he))
      (by rw [hg.aligned]; have := hg.receiverChains_le_five; omega)
  have hepL : (BitCodec.encode g.epoch).length ≤ 66 := encode_nat_length_le (k := 32) hep
  have hrem : (BitCodec.encode g.session.remoteIdentity).length ≤ 257 := by
    cases g.session.remoteIdentity with
    | none => change ([false] : List Bool).length ≤ 257; simp
    | some idR => rw [encode_some_len, hid]
  rw [encode_some_len]
  have hgV : (BitCodec.encode g).length = (BitCodec.encode (g.party, g.session, g.epoch, g.chainEpochs)).length := rfl
  have hsV : (BitCodec.encode g.session).length =
      (BitCodec.encode (g.session.sessionVersion, g.session.localIdentity, g.session.remoteIdentity,
        g.session.rootKey, g.session.previousCounter, g.session.senderChain, g.session.receiverChains,
        g.session.pendingPreKey, g.session.pqRatchetState)).length := rfl
  have hpB : (BitCodec.encode g.party).length = 1 := by cases g.party <;> rfl
  have hppB : (BitCodec.encode g.session.pendingPreKey).length = 1 := rfl
  rw [hgV]; simp only [encode_prod_len, hsV, hid, encode_bitvec_len]; omega

private theorem liftStateT_run_state {σ τ α : Type} (m : StateT σ ProbComp α) (s : σ) (tr : τ) :
    ((liftStateT m : StateT σ (StateT τ ProbComp) α).run s).run tr = (fun x => (x, tr)) <$> m.run s := by
  show (StateT.lift (m.run s)).run tr = _; simp [StateT.run_lift, map_eq_bind_pure_comp]

private theorem mem_support_fmap {ι α β : Type} {spec : OracleSpec ι}
    (f : α → β) (oa : OracleComp spec α) {y : β} (hy : y ∈ support (f <$> oa)) :
    ∃ x ∈ support oa, f x = y := by
  rwa [support_map, Set.mem_image] at hy

private theorem oracleImplRTrackHalted_step_honest (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (ℓ qep qMax : ℕ) (hq32 : 2 * (qMax + 1) + 25002 < 2 ^ 32)
    (s : BitVec 256) (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes) :
    let sm := sessionSchemeFixedSpk
      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s
    ∀ used gs tr q, used + 1 ≤ qMax → TrackReachInv C K ℓ used gs →
      ∀ p ∈ support (((oracleImplRTrackHalted C.F K sm 3 qep cfg q).run gs).run tr),
        SessHonestAns ℓ q p.1.1 ∧ TrackReachInv C K ℓ (used + 1) p.1.2 := by
  intro sm used gs tr q hused hInv p hp
  have hInvMono : TrackReachInv C K ℓ (used + 1) gs :=
    ⟨hInv.1, fun P => ⟨(hInv.2 P).1.trans (by omega), fun e he => (hInv.2 P).2 e he |>.trans (by omega)⟩⟩
  have hUpdate : ∀ (P : Party) (st' : GhostState Bytes),
      PartyReachInv C K st' → st'.epoch ≤ (gs.st P).epoch + 1 →
      (∀ e ∈ st'.chainEpochs, (∃ e₀ ∈ (gs.st P).chainEpochs, e = e₀) ∨ e = (gs.st P).epoch + 1) →
      ∀ (gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes), gs'.st = Function.update gs.st P st' →
        TrackReachInv C K ℓ (used + 1) gs' := fun P st' hP' hep' hce' gs' hstEq => by
    refine ⟨⟨by rw [hstEq]; cases P <;> simp [Function.update, hP', hInv.1.alice],
      by rw [hstEq]; cases P <;> simp [Function.update, hP', hInv.1.bob]⟩, fun Q => ?_⟩
    rw [hstEq]
    by_cases hQP : Q = P
    · subst hQP; simp only [Function.update_self]; have h1 := (hInv.2 Q).1
      refine ⟨by omega, fun e he => ?_⟩
      rcases hce' e he with ⟨e₀, he₀, rfl⟩ | rfl
      · have := (hInv.2 Q).2 e he₀; omega
      · omega
    · simp only [Function.update_of_ne hQP]; exact hInvMono.2 Q
  have hSendLen : ∀ (P : Party) (m : Plain ℓ) (coins : BitVec 512),
      (BitCodec.encode (some (sm.send (gs.st P) m coins).2)).length ≤ 18 * ℓ + 2 ^ 26 := fun P m coins => by
    obtain ⟨_, _, hwLen⟩ := fixedSpk_send_wire_and_epoch_le C K idA idB ℓ s (hInv.1.party P) m coins
    rw [encode_some_len]; have hb := encode_bytes_bv8_length (sm.send (gs.st P) m coins).2
    dsimp only [sm] at hwLen hb ⊢; omega
  have hSendInv : ∀ (P : Party) (m : Plain ℓ) (coins : BitVec 512)
      (gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes),
      gs'.st = Function.update gs.st P (sm.send (gs.st P) m coins).1 →
      TrackReachInv C K ℓ (used + 1) gs' := fun P m coins gs' hstEq => by
    have hP_send := partyReachInv_fixedSpk_send C K idA idB ℓ s (hInv.1.party P) m coins
    obtain ⟨hep', hce', _⟩ := fixedSpk_send_wire_and_epoch_le C K idA idB ℓ s (hInv.1.party P) m coins
    exact hUpdate P _ hP_send hep' (fun e he => Or.inl ⟨e, hce' ▸ he, rfl⟩) gs' hstEq
  have hAccLen : ∀ {t i : ℕ} (mOpt : Option (Plain ℓ)), t < 2 ^ 32 → i < 2 ^ 33 →
      (BitCodec.encode (some (RecvResult.accepted t i mOpt))).length ≤ 8 * ℓ + 1024 := fun {t i} mOpt ht32 hi33 => by
    rw [encode_some_len]
    have hrV : (BitCodec.encode (RecvResult.accepted t i mOpt)).length =
        (true :: (BitCodec.encode t ++ (BitCodec.encode i ++ BitCodec.encode mOpt))).length := rfl
    rw [hrV]; simp only [List.length_cons, List.length_append]
    have htB := encode_nat_length_le (k := 32) ht32
    have hiB := encode_nat_length_le (k := 33) hi33
    have hmB : (BitCodec.encode mOpt).length ≤ 8 * ℓ + 1 := by
      cases mOpt with
      | none => change ([false] : List Bool).length ≤ _; simp
      | some mv => rw [encode_some_len, encode_plain_length]
    omega
  have hNoneOpt : ∀ {α : Type} [BitCodec α], (BitCodec.encode (none : Option α)).length ≤ 18 * ℓ + 2 ^ 26 :=
    fun {_ _} => by change ([false] : List Bool).length ≤ _; simp
  have hNoneOptDl : ∀ {α : Type} [BitCodec α], (BitCodec.encode (none : Option α)).length ≤ 8 * ℓ + 1024 :=
    fun {_ _} => by change ([false] : List Bool).length ≤ _; simp
  have hRejLen : (BitCodec.encode (some (.rejected : RecvResult (Plain ℓ)))).length ≤ 8 * ℓ + 1024 := by
    change ([true, false] : List Bool).length ≤ _; simp
  rcases q with (((⟨P, msg, optR⟩ | ⟨P, m0, m1, optR⟩) | ⟨Q, w⟩) | ⟨P, c⟩) | qCr
  · -- transmit
    dsimp only [oracleImplRTrackHalted, Sum.elim, QueryImpl.add_apply, transmitRTrackHalted] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    have wrap : ∀ {a : Option Bytes}, (BitCodec.encode a).length ≤ 18 * ℓ + 2 ^ 26 →
        SessHonestAns ℓ (.inl (.inl (.inl (.inl (P, msg, optR))))) a := fun h =>
      ⟨shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_single _ h)))), trivial⟩
    split_ifs at hp
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨wrap hNoneOpt, hInvMono⟩
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨wrap hNoneOpt, hInvMono⟩
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, mem_support_bind_iff] at hp
      rcases hp with ⟨⟨⟨⟨coins, bad⟩, s0⟩, tr0⟩, ⟨_, -, hx2⟩, hp1⟩
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx2
      have hs0 : s0 = gs := congrArg (fun z => z.1.2) hx2; subst s0; dsimp only at hp1
      cases hep : gs.epMgmt 3 qep P bad with
      | none => rw [hep] at hp1; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp1; subst hp1; exact ⟨wrap hNoneOpt, hInvMono⟩
      | some s1 =>
        have hs1_st : s1.st = gs.st := by unfold GameState.epMgmt at hep; split_ifs at hep <;> simp only [Option.some.injEq] at hep <;> subst hep <;> rfl
        rw [hep] at hp1; dsimp only at hp1; simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_pure, pure_bind] at hp1
        split_ifs at hp1
        · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hp1
          subst hp1; exact ⟨wrap hNoneOpt, hInvMono⟩
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_lift, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hp1
          subst hp1; rw [hs1_st]
          exact ⟨wrap (hSendLen P msg coins), hSendInv P msg coins _ (by simp [GameState.record, hs1_st])⟩
  · -- chall
    dsimp only [oracleImplRTrackHalted, Sum.elim, QueryImpl.add_apply, challRTrackHalted] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    have wrap : ∀ {a : Option Bytes}, (BitCodec.encode a).length ≤ 18 * ℓ + 2 ^ 26 →
        SessHonestAns ℓ (.inl (.inl (.inl (.inr (P, m0, m1, optR))))) a := fun h =>
      ⟨shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single _ h)))), trivial⟩
    by_cases hok : (!cfg.sendOK gs P) = true
    · simp only [hok, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨wrap hNoneOpt, hInvMono⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hp
      by_cases hwin : gs.win = true
      · simp only [hwin, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨wrap hNoneOpt, hInvMono⟩
      · simp only [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, mem_support_bind_iff] at hp
        rcases hp with ⟨⟨⟨⟨coins, bad⟩, s0⟩, tr0⟩, ⟨_, -, hx2⟩, hp1⟩
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx2
        have hs0 : s0 = gs := congrArg (fun z => z.1.2) hx2; subst s0; dsimp only at hp1
        cases hep : gs.epMgmt 3 qep P bad with
        | none => rw [hep] at hp1; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp1; subst hp1; exact ⟨wrap hNoneOpt, hInvMono⟩
        | some s1 =>
          have hs1_st : s1.st = gs.st := by unfold GameState.epMgmt at hep; split_ifs at hep <;> simp only [Option.some.injEq] at hep <;> subst hep <;> rfl
          rw [hep] at hp1; dsimp only at hp1
          by_cases hch : (!s1.safeCh 3 P || !cfg.base.challAllowedIn (s1.epoch P)) = true
          · simp only [hch, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp1; subst hp1; exact ⟨wrap hNoneOpt, hInvMono⟩
          · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind] at hp1
            by_cases hcand : (stepKemFailSend C.F K tr0.1 P coins).cand.isSome = true
            · simp only [hcand, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hp1
              subst hp1; exact ⟨wrap hNoneOpt, hInvMono⟩
            · simp only [hcand, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_lift, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hp1
              subst hp1; rw [hs1_st]
              exact ⟨wrap (hSendLen P _ coins), hSendInv P ((cfg.base.challMsg (s1.epoch P)).getD (if gs.b then m1 else m0)) coins _ (by simp [GameState.record, hs1_st])⟩
  · -- deliver
    dsimp only [oracleImplRTrackHalted, Sum.elim, QueryImpl.add_apply, deliverRTrackHalted] at hp
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_pure, pure_bind] at hp
    rw [liftStateT_run_state, mem_support_bind_iff] at hp
    have wrap : ∀ {a : Option (RecvResult (Plain ℓ))}, (BitCodec.encode a).length ≤ 8 * ℓ + 1024 →
        SessAnsWordWF ℓ (.inl (.inl (.inr (Q, w)))) a → SessHonestAns ℓ (.inl (.inl (.inr (Q, w)))) a :=
      fun h hwf => ⟨shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single _ h))), hwf⟩
    have hNone : SessHonestAns ℓ (.inl (.inl (.inr (Q, w)))) none := wrap hNoneOptDl (by intro _ _ _ h; cases h)
    have hRej : SessHonestAns ℓ (.inl (.inl (.inr (Q, w)))) (some .rejected) := wrap hRejLen (by intro _ _ _ h; cases h)
    rcases hp with ⟨⟨⟨res, gs'⟩, tr1⟩, hdel, hp1⟩
    obtain ⟨x, hdel', hxeq⟩ := mem_support_fmap _ _ hdel
    injection hxeq with hx1 htr1; subst hx1 htr1
    have hfinP : p.1 = (res, gs') := by
      cases res with
      | none => simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp1; subst hp1; rfl
      | some r =>
        cases r with
        | rejected => simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp1; subst hp1; rfl
        | accepted _ _ _ =>
          split at hp1 <;>
            (simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hp1; subst hp1; rfl)
    rw [hfinP]; unfold deliverR at hdel'; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hdel'
    split_ifs at hdel'
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hdel'; injection hdel' with hr hgs; subst hr hgs; exact ⟨hNone, hInvMono⟩
    · cases htr : gs.inTransit Q.other w with
      | none => rw [htr] at hdel'; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hdel'; injection hdel' with hr hgs; subst hr hgs; exact ⟨hNone, hInvMono⟩
      | some rec_ =>
        rw [htr] at hdel'; dsimp only at hdel'
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, mem_support_bind_iff] at hdel'
        rcases hdel' with ⟨⟨rc, s0⟩, ⟨_, -, hs0Eq⟩, hdel2⟩
        simp only [support_pure, Set.mem_singleton_iff] at hs0Eq; injection hs0Eq with _ hs0; subst s0; dsimp only at hdel2
        cases hrecv : sm.receive (gs.st Q) w rc with
        | none =>
          rw [hrecv] at hdel2
          split_ifs at hdel2 <;>
            (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hdel2
             injection hdel2 with hr hgs; subst hr hgs; exact ⟨hRej, ⟨⟨hInv.1.alice, hInv.1.bob⟩, hInvMono.2⟩⟩)
        | some quad =>
          rcases quad with ⟨st', t, i, m'⟩; rw [hrecv] at hdel2; dsimp only at hdel2
          have hP' := partyReachInv_fixedSpk_receive C K idA idB ℓ s (hInv.1.party Q) hrecv
          obtain ⟨hep', hce', ht', hi'⟩ := fixedSpk_receive_bounds C K idA idB ℓ s hrecv
          have ht32 : t < 2 ^ 32 := by rcases ht' with htle | ⟨e₀, he₀, rfl⟩; { have := (hInv.2 Q).1; omega }; { have := (hInv.2 Q).2 t he₀; omega }
          have hi33 : i < 2 ^ 33 := by omega
          have hAcc : ∀ mOpt, SessHonestAns ℓ (.inl (.inl (.inr (Q, w)))) (some (RecvResult.accepted t i mOpt)) :=
            fun mOpt => wrap (hAccLen mOpt ht32 hi33) (fun _ _ _ hEq => by injection hEq with hEq'; cases hEq'; exact ⟨ht32, hi33⟩)
          split_ifs at hdel2 <;>
            (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hdel2
             injection hdel2 with hr hgs; subst hr hgs
             exact ⟨hAcc _, hUpdate Q st' hP' hep' hce' _ rfl⟩)
  · -- inject
    dsimp only [oracleImplRTrackHalted, Sum.elim, QueryImpl.add_apply] at hp
    rw [liftStateT_run_state] at hp; obtain ⟨⟨res, gs'⟩, hinj, hpEq⟩ := mem_support_fmap _ _ hp; subst hpEq
    have wrap : ∀ {a : Option (RecvResult (Plain ℓ))}, (BitCodec.encode a).length ≤ 8 * ℓ + 1024 →
        SessAnsWordWF ℓ (.inl (.inr (P, c))) a → SessHonestAns ℓ (.inl (.inr (P, c))) a :=
      fun h hwf => ⟨shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single _ h)), hwf⟩
    have hNone : SessHonestAns ℓ (.inl (.inr (P, c))) none := wrap hNoneOptDl (by intro _ _ _ h; cases h)
    have hRej : SessHonestAns ℓ (.inl (.inr (P, c))) (some .rejected) := wrap hRejLen (by intro _ _ _ h; cases h)
    unfold injectR at hinj; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hinj
    split_ifs at hinj
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hinj; injection hinj with hr hgs; subst hr hgs; exact ⟨hNone, hInvMono⟩
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, mem_support_bind_iff] at hinj
      rcases hinj with ⟨⟨rc, s0⟩, ⟨_, -, hs0Eq⟩, hinj2⟩
      simp only [support_pure, Set.mem_singleton_iff] at hs0Eq; injection hs0Eq with _ hs0; subst s0; dsimp only at hinj2
      cases hrecv : sm.receive (gs.st P) c rc with
      | none => rw [hrecv] at hinj2; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hinj2; injection hinj2 with hr hgs; subst hr hgs; exact ⟨hRej, hInvMono⟩
      | some quad =>
        rcases quad with ⟨st', t, i, m'⟩; rw [hrecv] at hinj2; dsimp only at hinj2
        have hP' := partyReachInv_fixedSpk_receive C K idA idB ℓ s (hInv.1.party P) hrecv
        obtain ⟨hep', hce', ht', hi'⟩ := fixedSpk_receive_bounds C K idA idB ℓ s hrecv
        split_ifs at hinj2
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hinj2; injection hinj2 with hr hgs; subst hr hgs; exact ⟨hRej, hInvMono⟩
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hinj2
          injection hinj2 with hr hgs; subst hr hgs
          have ht32 : t < 2 ^ 32 := by rcases ht' with htle | ⟨e₀, he₀, rfl⟩; { have := (hInv.2 P).1; omega }; { have := (hInv.2 P).2 t he₀; omega }
          have hi33 : i < 2 ^ 33 := by omega
          exact ⟨wrap (hAccLen (some m') ht32 hi33) (fun _ _ _ hEq => by injection hEq with hEq'; cases hEq'; exact ⟨ht32, hi33⟩),
            hUpdate P st' hP' hep' hce' _ rfl⟩
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hinj2
          injection hinj2 with hr hgs; subst hr hgs; exact ⟨hRej, ⟨⟨hInv.1.alice, hInv.1.bob⟩, hInvMono.2⟩⟩
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hinj2
          injection hinj2 with hr hgs; subst hr hgs; exact ⟨hRej, hInvMono⟩
  · -- corr
    dsimp only [oracleImplRTrackHalted, Sum.elim, QueryImpl.add_apply] at hp
    rw [liftStateT_run_state] at hp; obtain ⟨⟨res, gs'⟩, hcr, hpEq⟩ := mem_support_fmap _ _ hp; subst hpEq
    unfold corrR at hcr; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hcr
    split_ifs at hcr
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hcr; injection hcr with hr hgs; subst hr hgs
      exact ⟨⟨shortAnsLe_add_inr (shortAnsLe_single _ hNoneOpt), by intro _ h; cases h⟩, hInvMono⟩
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hcr
      injection hcr with hr hgs; subst hr hgs
      have hep32 : (gs.st qCr).epoch < 2 ^ 32 := by have := (hInv.2 qCr).1; omega
      have hce32 : ∀ e ∈ (gs.st qCr).chainEpochs, e < 2 ^ 32 := fun e he => by have := (hInv.2 qCr).2 e he; omega
      have hceLen32 : (gs.st qCr).chainEpochs.length < 2 ^ 32 := by rw [(hInv.1.party qCr).aligned]; have := (hInv.1.party qCr).receiverChains_le_five; omega
      exact ⟨⟨shortAnsLe_add_inr (shortAnsLe_single _ (Nat.le_trans (encode_ghostState_length_le (hInv.1.party qCr) hep32 hce32) (by change _ ≤ 18 * ℓ + 2 ^ 26; omega))),
        fun _ hEq => by injection hEq with hEq'; subst hEq'; exact ⟨hep32, hceLen32, hce32⟩⟩,
        ⟨⟨hInv.1.alice, hInv.1.bob⟩, hInvMono.2⟩⟩

private theorem trackReachInv_initState (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (ℓ : ℕ) (s : BitVec 256) (k : SampledSessionKey) (b : Bool) :
    TrackReachInv C K ℓ 0 (initState
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s).sendPart k b) := by
  refine ⟨gameReachInv_initState C K idA idB ℓ s k b, fun P => ?_⟩
  cases P
  · dsimp only [initState, SMSchemeR.sendPart, sessionSchemeFixedSpk, Params.initA]; split <;> simp
  · dsimp only [initState, SMSchemeR.sendPart, sessionSchemeFixedSpk, Params.initB]; simp

/-! ## §3. Flattened Query-Counted `StateT` Bridge & Unconditional `gameRTrackHaltedHonestAns_holds` -/

private def sessNoneDflt (ℓ : ℕ) : (q : (SessG ℓ).Domain) → (SessG ℓ).Range q
  | .inl (.inl (.inl (.inl _))) => none
  | .inl (.inl (.inl (.inr _))) => none
  | .inl (.inl (.inr _)) => none
  | .inl (.inr _) => none
  | .inr _ => none

private theorem sessNoneDflt_honest (ℓ : ℕ) (q : (SessG ℓ).Domain) :
    SessHonestAns ℓ q (sessNoneDflt ℓ q) := by
  have h0 : ∀ {α : Type} [BitCodec α], (BitCodec.encode (none : Option α)).length ≤ 18 * ℓ + 2 ^ 26 :=
    fun {_ _} => by change ([false] : List Bool).length ≤ _; simp
  have h0Dl : ∀ {α : Type} [BitCodec α], (BitCodec.encode (none : Option α)).length ≤ 8 * ℓ + 1024 :=
    fun {_ _} => by change ([false] : List Bool).length ≤ _; simp
  rcases q with (((qTr | qCh) | qDl) | qIj) | qCr
  · exact ⟨shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_single qTr h0)))), trivial⟩
  · exact ⟨shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single qCh h0)))), trivial⟩
  · exact ⟨shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single qDl h0Dl))), by intro _ _ _ h; cases h⟩
  · exact ⟨shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single qIj h0Dl)), by intro _ _ _ h; cases h⟩
  · exact ⟨shortAnsLe_add_inr (shortAnsLe_single qCr h0), by intro _ h; cases h⟩

private def implCapped {ι σ₁ σ₂ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ₁ (StateT σ₂ ProbComp)))
    (dflt : (q : spec.Domain) → spec.Range q) (qMax : ℕ) :
    QueryImpl spec (StateT (σ₁ × σ₂ × ℕ) ProbComp) := fun q ⟨s₁, s₂, used⟩ =>
  if used + 1 ≤ qMax then (fun x => (x.1.1, (x.1.2, x.2, used + 1))) <$> (((impl q).run s₁).run s₂)
  else pure (dflt q, (s₁, s₂, used))

private theorem run_simulateQ_stateT_qbind {ι σ α : Type}
    {T : OracleSpec ι} {M : Type → Type} [Monad M] [LawfulMonad M]
    (impl : QueryImpl T (StateT σ M)) (i : ι) (mx : T i → OracleComp T α) (s : σ) :
    (simulateQ impl (liftM (T.query i) >>= mx)).run s =
      (impl i).run s >>= fun p => (simulateQ impl (mx p.1)).run p.2 := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, StateT.run_bind]; rfl

private theorem implCapped_run_eq {ι σ₁ σ₂ α : Type} {spec : OracleSpec ι}
    {pPred : (unifSpec + spec).Domain → Prop} [DecidablePred pPred]
    (hp_inl : ∀ u, ¬ pPred (.inl u)) (hp_inr : ∀ q, pPred (.inr q))
    (impl : QueryImpl spec (StateT σ₁ (StateT σ₂ ProbComp)))
    (dflt : (q : spec.Domain) → spec.Range q) (qMax : ℕ) (oa : OracleComp (unifSpec + spec) α) :
    ∀ {used m : ℕ} {s₁ : σ₁} {s₂ : σ₂}, used + m ≤ qMax → oa.IsQueryBoundP pPred m →
      (fun x => ((x.1, x.2.1), x.2.2.1)) <$>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (σ₁ × σ₂ × ℕ) ProbComp) + implCapped impl dflt qMax) oa).run (s₁, s₂, used) =
        ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₁ (StateT σ₂ ProbComp)) + impl)
          oa).run s₁).run s₂ := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _; simp
  | query_bind t mx ih =>
      intro used m s₁ s₂ hle hqb
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hqb
      rw [run_simulateQ_stateT_qbind, run_simulateQ_stateT_qbind]; simp only [StateT.run_bind, map_bind]
      rcases t with u | q
      · dsimp only [Sum.elim, QueryImpl.add_apply]
        simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_bind,
          StateT.run_monadLift, StateT.run_pure, monadLift_self, bind_assoc, pure_bind]
        exact congrArg _ (funext fun v => ih v hle (by simpa [hp_inl u] using hqb.2 v))
      · have hm1 : 1 ≤ m := hqb.1.elim (fun h => (h (hp_inr q)).elim) id
        have hu1 : used + 1 ≤ qMax := by omega
        dsimp only [Sum.elim, QueryImpl.add_apply, implCapped, StateT.run]
        simp only [hu1, ↓reduceIte, bind_map_left]
        exact congrArg _ (funext fun p => ih p.1.1 (m := m - 1) (by omega) (by simpa [hp_inr q] using hqb.2 p.1.1))

private theorem implCapped_run_eq_of_honest {ι σ₁ σ₂ α : Type} {spec : OracleSpec ι}
    {P : (q : spec.Domain) → spec.Range q → Prop} {Inv : σ₁ × σ₂ × ℕ → Prop}
    {pPred : (unifSpec + specAnsPred spec P).Domain → Prop} [DecidablePred pPred]
    (hp_inl : ∀ u, ¬ pPred (.inl u)) (hp_inr : ∀ q, pPred (.inr q))
    (impl : QueryImpl spec (StateT σ₁ (StateT σ₂ ProbComp)))
    (dflt : (q : spec.Domain) → spec.Range q) (qMax : ℕ)
    (hStep : ∀ q s₁ s₂ used, Inv (s₁, s₂, used) → used + 1 ≤ qMax →
      ∀ y ∈ support (((impl q).run s₁).run s₂), P q y.1.1 ∧ Inv (y.1.2, y.2, used + 1))
    (oa : OracleComp (unifSpec + spec) α) :
    ∀ {used m : ℕ} {s₁ : σ₁} {s₂ : σ₂}, used + m ≤ qMax → Inv (s₁, s₂, used) →
      (simulateQ (restrictAnsPred (spec := spec) P) oa).IsQueryBoundP pPred m →
      (fun x => ((x.1, x.2.1), x.2.2.1)) <$>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (σ₁ × σ₂ × ℕ) ProbComp) + implCapped impl dflt qMax) oa).run (s₁, s₂, used) =
        ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₁ (StateT σ₂ ProbComp)) + impl)
          oa).run s₁).run s₂ := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _ _; simp
  | query_bind t mx ih =>
      intro used m s₁ s₂ hle hInv hqb
      rw [run_simulateQ_stateT_qbind, run_simulateQ_stateT_qbind]; simp only [StateT.run_bind, map_bind]
      rcases t with u | q
      · have hSimL : simulateQ (restrictAnsPred (spec := spec) P) (liftM ((unifSpec + spec).query (.inl u)) >>= mx) =
            liftM ((unifSpec + specAnsPred spec P).query (.inl u)) >>= fun v => simulateQ (restrictAnsPred (spec := spec) P) (mx v) := by
          rw [simulateQ_bind, simulateQ_spec_query]; rfl
        rw [hSimL, OracleComp.isQueryBoundP_query_bind_iff] at hqb
        dsimp only [Sum.elim, QueryImpl.add_apply]
        simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_bind,
          StateT.run_monadLift, StateT.run_pure, monadLift_self, bind_assoc, pure_bind]
        exact congrArg _ (funext fun v => ih v hle hInv (by simpa [hp_inl u] using hqb.2 v))
      · have hSimR : simulateQ (restrictAnsPred (spec := spec) P) (liftM ((unifSpec + spec).query (.inr q)) >>= mx) =
            liftM ((unifSpec + specAnsPred spec P).query (.inr q)) >>= fun u : (specAnsPred spec P).Range q =>
              simulateQ (restrictAnsPred (spec := spec) P) (mx u.1) := by
          rw [simulateQ_bind, simulateQ_spec_query]
          change (Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsPred spec P) (.inr q) :
            OracleComp (unifSpec + specAnsPred spec P) _)) >>= _ = _
          rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp, pure_bind]
        rw [hSimR, OracleComp.isQueryBoundP_query_bind_iff] at hqb
        have hm1 : 1 ≤ m := hqb.1.elim (fun h => (h (hp_inr q)).elim) id
        have hu1 : used + 1 ≤ qMax := by omega
        dsimp only [Sum.elim, QueryImpl.add_apply, implCapped, StateT.run]
        simp only [hu1, ↓reduceIte, bind_map_left]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun y hy => ?_
        obtain ⟨hPy, hInv'⟩ := hStep q s₁ s₂ used hInv hu1 y hy
        exact ih y.1.1 (m := m - 1) (by omega) hInv' (by simpa [hp_inr q] using hqb.2 ⟨y.1.1, hPy⟩)

private theorem gameRTrackHalted_deq_core {Pt : Type} (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (qep qMax : ℕ)
    (hq32 : 2 * (qMax + 1) + 25002 < 2 ^ 32)
    (s : BitVec 256) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (A₁ A₂ : SessAdv ℓ)
    (hq₁ : MakesAtMostQueries A₁ qMax)
    (hA₂ : ∀ (b : Bool) (k : SampledSessionKey),
      let sm := sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s
      let impl := oracleImplRTrackHalted C.F K sm 3 qep (configRefuseEarlyBobCorr decT encT)
      let s₀ := initState sm.sendPart k b
      let tr₀ : KemFailSessionTrack C.F Bytes := (initKemFailTrack C.F (sampledSessionPqrOf k), [])
      (fun x => ((x.1, x.2.1), x.2.2.1)) <$>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes × KemFailSessionTrack C.F Bytes × ℕ) ProbComp) +
            implCapped impl (sessNoneDflt ℓ) qMax) A₂).run (s₀, tr₀, 0) =
        ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
                (StateT (KemFailSessionTrack C.F Bytes) ProbComp)) + impl) A₂).run s₀).run tr₀)
    (hDeq : deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) A₁ A₂) :
    gameRTrackHalted sampledSessionPqrOf C.F K
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr decT encT) A₁ =ᵈ
      gameRTrackHalted sampledSessionPqrOf C.F K
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr decT encT) A₂ := by
  unfold gameRTrackHalted
  refine EvalDistEq.bind (EvalDistEq.refl _) fun b => EvalDistEq.bind (EvalDistEq.refl _) fun k => ?_
  dsimp only; unfold MakesAtMostQueries at hq₁
  let sm := sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s
  let cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes := configRefuseEarlyBobCorr decT encT
  let impl := oracleImplRTrackHalted C.F K sm 3 qep cfg
  let s₀ := initState sm.sendPart k b
  let tr₀ : KemFailSessionTrack C.F Bytes := (initKemFailTrack C.F (sampledSessionPqrOf k), [])
  let Inv : GameState (GhostState Bytes) (Plain ℓ) Bytes × KemFailSessionTrack C.F Bytes × ℕ → Prop :=
    fun st => st.2.2 ≤ qMax ∧ TrackReachInv C K ℓ st.2.2 st.1
  have hFit : ∀ (q : (SessG ℓ).Domain) st, Inv st →
      ∀ x ∈ support ((implCapped impl (sessNoneDflt ℓ) qMax q).run st), SessHonestAns ℓ q x.1 ∧ Inv x.2 := by
    intro q ⟨s₁, s₂, used⟩ ⟨hused, hTr⟩ x hx
    dsimp only [implCapped, StateT.run] at hx
    split_ifs at hx with hu1
    · rw [support_map, Set.mem_image] at hx; rcases hx with ⟨y, hy, rfl⟩
      obtain ⟨hHon, hTr'⟩ := oracleImplRTrackHalted_step_honest C K idA idB ℓ qep qMax hq32 s cfg used s₁ s₂ q hu1 hTr y hy
      exact ⟨hHon, hu1, hTr'⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨sessNoneDflt_honest ℓ q, hused, hTr⟩
  have hMapDeq := (simulateQ_stateT_deq_of_deqOnAnsPred (SessHonestAns ℓ) Inv
    (implCapped impl (sessNoneDflt ℓ) qMax) hFit hDeq (s₀, tr₀, 0)
    ⟨Nat.zero_le qMax, trackReachInv_initState C K idA idB ℓ s k b⟩).map (fun x => ((x.1, x.2.1), x.2.2.1))
  rw [implCapped_run_eq (fun _ => by simp) (fun _ => by simp) impl (sessNoneDflt ℓ) qMax A₁ (Nat.zero_add qMax).le hq₁,
      hA₂ b k] at hMapDeq
  exact EvalDistEq.bind hMapDeq fun _ => EvalDistEq.refl _

/-- **Unconditional discharge of `GameRTrackHaltedHonestAns ℓ`:**
any two `SessAdv ℓ` adversaries making at most `qMax` queries (`2 * (qMax + 1) + 25002 < 2 ^ 32`)
and agreeing under `deqOnAnsPred (SessHonestAns ℓ)` induce identically distributed
`gameRTrackHalted` runs (`=ᵈ`). -/
theorem gameRTrackHaltedHonestAns_holds {Pt : Type} (ℓ : ℕ) :
    GameRTrackHaltedHonestAns (Pt := Pt) ℓ :=
  fun C K idA idB qep qMax hq32 s decT encT A₁ A₂ hq₁ hq₂ hDeq =>
    gameRTrackHalted_deq_core ℓ C K idA idB qep qMax hq32 s decT encT A₁ A₂ hq₁
      (fun _ _ => implCapped_run_eq (fun _ => by simp) (fun _ => by simp) _ (sessNoneDflt ℓ) qMax A₂ (Nat.zero_add qMax).le hq₂)
      hDeq

/-- Variant of `gameRTrackHaltedHonestAns_holds` requiring syntactic `MakesAtMostQueries A₁ qMax`
on `A₁` and answer-restricted `IsQueryBoundP` along `SessHonestAns ℓ` on `A₂` (since
`oracleImplRTrackHalted` only emits `SessHonestAns ℓ` responses during the first `qMax` queries). -/
theorem gameRTrackHalted_deq_of_honestBound {Pt : Type} (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (qep qMax : ℕ)
    (hq32 : 2 * (qMax + 1) + 25002 < 2 ^ 32)
    (s : BitVec 256) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A₁ A₂ : SessAdv ℓ) (hq₁ : MakesAtMostQueries A₁ qMax)
    (hq₂ : (simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)) A₂).IsQueryBoundP
      (fun q => q matches .inr _) qMax)
    (hDeq : deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) A₁ A₂) :
    gameRTrackHalted sampledSessionPqrOf C.F K
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr decT encT) A₁ =ᵈ
      gameRTrackHalted sampledSessionPqrOf C.F K
        (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr decT encT) A₂ :=
  gameRTrackHalted_deq_core ℓ C K idA idB qep qMax hq32 s decT encT A₁ A₂ hq₁
    (fun b k => implCapped_run_eq_of_honest (P := SessHonestAns ℓ)
      (Inv := fun st => st.2.2 ≤ qMax ∧ TrackReachInv C K ℓ st.2.2 st.1)
      (fun _ => by simp) (fun _ => by simp) _ (sessNoneDflt ℓ) qMax
      (fun q s₁ s₂ used ⟨_, hTr⟩ hu1 y hy => by
        obtain ⟨hHon, hTr'⟩ := oracleImplRTrackHalted_step_honest C K idA idB ℓ qep qMax hq32 s
          (configRefuseEarlyBobCorr decT encT) used s₁ s₂ q hu1 hTr y hy
        exact ⟨hHon, hu1, hTr'⟩)
      A₂ (Nat.zero_add qMax).le ⟨Nat.zero_le qMax, trackReachInv_initState C K idA idB ℓ s k b⟩ hq₂)
    hDeq

/-! ## §4. Flattened 2-Stage `(prefixStage1 >>= gameRTrackHalted ∘ prefixStage2)` `deqOnAnsPred` Congruence -/

section PrefixStageRunTrackCongr

private def bhNoneDflt (S : Setup) (ℓ : ℕ) : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t
  | .inl (.inl _) => KeyIndResponse.noneResp
  | .inl (.inr _) => none
  | .inr ⟨_, smq⟩ => sessNoneDflt ℓ smq

private theorem bhNoneDflt_honest (w : ℕ) (S : Setup) (ℓ : ℕ) (t : (BhG S ℓ).Domain) :
    letI : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec;
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (bhNoneDflt S ℓ t) ∧
      BhAnsWordWFSat w S ℓ t (bhNoneDflt S ℓ t) := by
  let _ : ∀ q : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range q) := OracleRangeCodec.codec
  rcases t with (kq | ctl) | ⟨sid, smq⟩
  · refine ⟨shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_single kq ?_)), trivial⟩
    dsimp only [bhNoneDflt, bhAnsBudgetTight]; change (BitCodec.encode (0 : Nat)).length ≤ 2 ^ 17
    exact Nat.le_trans (encode_nat_length_le (k := 32) (by decide)) (by decide)
  · refine ⟨shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single ctl (by dsimp only [bhNoneDflt, bhAnsBudgetTight]; decide))), fun _ h => by cases h⟩
  · obtain ⟨hShortSm, _⟩ := sessNoneDflt_honest ℓ smq
    refine ⟨?_, ?_⟩
    · have hEqB : bhAnsBudgetTight S ℓ (.inr ⟨sid, smq⟩) =
          Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink.sessHonestAnsBudget ℓ smq := by
        rcases smq with (((_ | _) | _) | _) | _ <;> rfl
      have hS' : (BitCodec.encode (⟨smq, sessNoneDflt ℓ smq⟩ : Σ q', (SessG ℓ).Range q')).length ≤
          (BitCodec.encode smq).length + bhAnsBudgetTight S ℓ (.inr ⟨sid, smq⟩) := by
        rw [hEqB]; exact hShortSm
      unfold ShortAnsAt; dsimp only [bhNoneDflt]
      change (true :: (BitCodec.encode sid ++ BitCodec.encode (⟨smq, sessNoneDflt ℓ smq⟩ : Σ q', (SessG ℓ).Range q'))).length ≤
        (true :: (BitCodec.encode sid ++ BitCodec.encode smq)).length + bhAnsBudgetTight S ℓ (.inr ⟨sid, smq⟩)
      simp only [List.length_cons, List.length_append]; omega
    · dsimp only [bhNoneDflt, sessNoneDflt]
      rcases smq with (((_ | _) | _) | _) | _
      · trivial
      · trivial
      · intro _ _ _ h; cases h
      · intro _ _ _ h; cases h
      · intro _ h; cases h

private theorem bhModelSmDefault_eq_sessNoneDflt (ℓ : ℕ) (q : (SessG ℓ).Domain) :
    bhModelSmDefault (ℓ := ℓ) (PQC := BitVec 512) q = sessNoneDflt ℓ q := by
  rcases q with (((_ | _) | _) | _) | _ <;> rfl

private theorem simulateQ_unifBridge_id {ι : Type} {W : OracleSpec ι} {α : Type}
    (X : OracleComp (unifSpec + W) α) : simulateQ (unifBridge W).toQueryImpl X = X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih => rw [simulateQ_bind, simulateQ_spec_query]; rcases t with u | q <;> exact congrArg _ (funext ih)

private theorem restrictHonest_eq_restrictAnsPred {ι : Type} {W : OracleSpec ι}
    (P : (q : W.Domain) → W.Range q → Prop) : restrictHonest (spec := W) P = restrictAnsPred (spec := W) P := by
  funext t; rcases t with _ | _ <;> rfl

private theorem simulateQ_restrictAnsPred_inl {ι α : Type} {W : OracleSpec ι}
    (P : (q : W.Domain) → W.Range q → Prop) (u : ℕ) (mx : unifSpec.Range u → OracleComp (unifSpec + W) α) :
    simulateQ (restrictAnsPred (spec := W) P) (liftM ((unifSpec + W).query (.inl u)) >>= mx) =
      liftM ((unifSpec + specAnsPred W P).query (.inl u)) >>= fun r => simulateQ (restrictAnsPred (spec := W) P) (mx r) := by
  rw [simulateQ_bind, simulateQ_spec_query]; rfl

private theorem simulateQ_restrictAnsPred_inr {ι α : Type} {W : OracleSpec ι}
    (P : (q : W.Domain) → W.Range q → Prop) (wq : W.Domain) (mx : W.Range wq → OracleComp (unifSpec + W) α) :
    simulateQ (restrictAnsPred (spec := W) P) (liftM ((unifSpec + W).query (.inr wq)) >>= mx) =
      liftM ((unifSpec + specAnsPred W P).query (.inr wq)) >>= fun u : (specAnsPred W P).Range wq =>
        simulateQ (restrictAnsPred (spec := W) P) (mx u.1) := by
  rw [simulateQ_bind, simulateQ_spec_query]
  change (Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsPred W P) (.inr wq) :
    OracleComp (unifSpec + specAnsPred W P) ((specAnsPred W P).Range wq))) >>= _ = _
  rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp, pure_bind]

/-- Answer-predicate-guarded `capImpl` stripping over `StateT σ ProbComp`. -/
private theorem simulateQ_stateT_run_capImpl_eq_of_restrictAnsPred {ι σ : Type} {W : OracleSpec ι}
    {k : ℕ} (ps : Fin k → ℕ ⊕ ι → Bool) (d : (i : ℕ ⊕ ι) → (unifSpec + W).Range i)
    (P_ans : (q : W.Domain) → W.Range q → Prop) (Inv : σ → Prop)
    (impl : QueryImpl W (StateT σ ProbComp))
    (hFit : ∀ (q : W.Domain) (st : σ), Inv st → ∀ x ∈ support ((impl q).run st), P_ans q x.1 ∧ Inv x.2)
    {α : Type} :
    ∀ (X : OracleComp (unifSpec + W) α) (b : Fin k → ℕ) (st : σ), Inv st →
      (∀ j, IsQueryBoundP (simulateQ (restrictAnsPred (spec := W) P_ans) X) (fun i => ps j i = true) (b j)) →
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
          (Prod.fst <$> (simulateQ (capImpl ps d) X).run b)).run st =
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) X).run st := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; simp
  | query_bind i mx ih =>
      intro b st hInv hb
      have hStep : (simulateQ (capImpl ps d) (liftM ((unifSpec + W).query i) >>= mx)).run b =
          capImpl ps d i b >>= fun p => (simulateQ (capImpl ps d) (mx p.1)).run p.2 := by
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]; rfl
      rcases i with u | wq
      · have hb' : ∀ j, (¬ ps j (.inl u) = true ∨ 0 < b j) ∧
            ∀ r, IsQueryBoundP (simulateQ (restrictAnsPred (spec := W) P_ans) (mx r))
              (fun i' => ps j i' = true) (capDec ps (.inl u) b j) := fun j => by
          have hj := hb j; rw [simulateQ_restrictAnsPred_inl, isQueryBoundP_query_bind_iff] at hj
          exact ⟨hj.1, fun r => by simpa [capDec] using hj.2 r⟩
        have hNo : ¬ ∃ j, ps j (.inl u) = true ∧ b j = 0 := by rintro ⟨j, hj, h0⟩; rcases (hb' j).1 with hnp | hpos; exact hnp hj; omega
        have hCap : capImpl ps d (.inl u) b = (fun r => (r, capDec ps (.inl u) b)) <$>
            (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)) := by unfold capImpl; simp [hNo]
        rw [hStep, hCap, bind_map_left, map_bind, simulateQ_bind, StateT.run_bind, run_simulateQ_stateT_qbind]
        dsimp only [Sum.elim, QueryImpl.add_apply]
        simp only [simulateQ_spec_query, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
        exact congrArg _ (funext fun r => ih r (capDec ps (.inl u) b) st hInv fun j => (hb' j).2 r)
      · have hb' : ∀ j, (¬ ps j (.inr wq) = true ∨ 0 < b j) ∧
            ∀ u : (specAnsPred W P_ans).Range wq, IsQueryBoundP (simulateQ (restrictAnsPred (spec := W) P_ans) (mx u.1))
              (fun i' => ps j i' = true) (capDec ps (.inr wq) b j) := fun j => by
          have hj := hb j; rw [simulateQ_restrictAnsPred_inr, isQueryBoundP_query_bind_iff] at hj
          exact ⟨hj.1, fun u => by simpa [capDec] using hj.2 u⟩
        have hNo : ¬ ∃ j, ps j (.inr wq) = true ∧ b j = 0 := by rintro ⟨j, hj, h0⟩; rcases (hb' j).1 with hnp | hpos; exact hnp hj; omega
        have hCap : capImpl ps d (.inr wq) b = (fun a => (a, capDec ps (.inr wq) b)) <$>
            (liftM ((unifSpec + W).query (.inr wq)) : OracleComp (unifSpec + W) (W.Range wq)) := by unfold capImpl; simp [hNo]
        rw [hStep, hCap, bind_map_left, map_bind, simulateQ_bind, StateT.run_bind, run_simulateQ_stateT_qbind]
        have hQ : (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
            (liftM ((unifSpec + W).query (.inr wq)))).run st = (impl wq).run st := by rw [simulateQ_spec_query]; rfl
        rw [hQ]; dsimp only [Sum.elim, QueryImpl.add_apply]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun x hx => ?_
        obtain ⟨hPA, hInv'⟩ := hFit wq st hInv x hx
        exact ih x.1 (capDec ps (.inr wq) b) x.2 hInv' fun j => (hb' j).2 ⟨x.1, hPA⟩

private theorem simulateQ_stateT_support_subset_supportHonest {ι σ : Type} {W : OracleSpec ι}
    (P_ans : (q : W.Domain) → W.Range q → Prop) (Inv : σ → Prop)
    (impl : QueryImpl W (StateT σ ProbComp))
    (hFit : ∀ (q : W.Domain) (st : σ), Inv st → ∀ x ∈ support ((impl q).run st), P_ans q x.1 ∧ Inv x.2)
    {α : Type} :
    ∀ (X : OracleComp (unifSpec + W) α) (st : σ), Inv st →
      ∀ p ∈ support ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) X).run st),
        p.1 ∈ supportHonest P_ans X ∧ Inv p.2 := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ hInv _ hp; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp; exact ⟨by simp [supportHonest], hInv⟩
  | query_bind i _ ih =>
      intro st hInv p hp; rw [run_simulateQ_stateT_qbind] at hp
      rcases i with u | wq
      · dsimp only [Sum.elim, QueryImpl.add_apply] at hp
        simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at hp
        obtain ⟨r, _, hp'⟩ := hp; obtain ⟨hSub, hInv'⟩ := ih r st hInv p hp'
        refine ⟨?_, hInv'⟩; unfold supportHonest at hSub ⊢; rw [simulateQ_bind, simulateQ_spec_query]
        change p.1 ∈ support (liftM ((unifSpec + specHonest W P_ans).query (.inl u)) >>= _)
        rw [mem_support_bind_iff]; exact ⟨r, mem_support_query (spec := unifSpec + specHonest W P_ans) (.inl u) r, hSub⟩
      · dsimp only [Sum.elim, QueryImpl.add_apply] at hp; rw [mem_support_bind_iff] at hp
        obtain ⟨x, hx, hp'⟩ := hp; obtain ⟨hPA, hInv1⟩ := hFit wq st hInv x hx
        obtain ⟨hSub, hInv2⟩ := ih x.1 x.2 hInv1 p hp'
        refine ⟨?_, hInv2⟩; unfold supportHonest at hSub ⊢; rw [simulateQ_bind, simulateQ_spec_query]
        dsimp only [restrictHonest]; rw [map_eq_bind_pure_comp, bind_assoc]
        simp only [Function.comp, pure_bind, mem_support_bind_iff]
        exact ⟨⟨x.1, hPA⟩, mem_support_query (spec := unifSpec + specHonest W P_ans) (.inr wq) ⟨x.1, hPA⟩, hSub⟩

private theorem advGameBounded_step_unif {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (gw : MainSecurity.GameWireCodec G) {fuel nIO : ℕ} {rem : Fin 2 → ℕ}
    {u : ℕ} {cont : unifSpec.Range u → OracleComp (unifSpec + G) Bool}
    (h : AdvGameBounded gw fuel rem nIO (liftM ((unifSpec + G).query (.inl u)) >>= cont)) (r : unifSpec.Range u) :
    AdvGameBounded gw fuel rem nIO (cont r) := by
  rcases h with ⟨hQF, hQR, hFit⟩
  refine ⟨by rw [isQueryBoundP_query_bind_iff] at hQF; simpa using hQF.2 r, fun k => ?_, hFit r⟩
  have hk := hQR k; rw [isQueryBoundP_query_bind_iff] at hk; simpa [isGameKind] using hk.2 r

private theorem advGameBounded_step_game {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (gw : MainSecurity.GameWireCodec G) {fuel nIO : ℕ} {rem : Fin 2 → ℕ}
    {t : G.Domain} {k : Fin 2} (hkEq : gw.kind t = k.val)
    {cont : G.Range t → OracleComp (unifSpec + G) Bool}
    (h : AdvGameBounded gw fuel rem nIO (liftM ((unifSpec + G).query (.inr t)) >>= cont)) :
    0 < fuel ∧ 0 < rem k ∧ (BitCodec.encode t).length ≤ nIO ∧
      ∀ a, AdvGameBounded gw (fuel - 1) (Function.update rem k (rem k - 1)) nIO (cont a) := by
  rcases h with ⟨hQF, hQR, hFit⟩
  rw [isQueryBoundP_query_bind_iff] at hQF
  have hk := hQR k; rw [isQueryBoundP_query_bind_iff] at hk
  refine ⟨hQF.1.elim (fun hF => by simp at hF) id,
    hk.1.elim (fun hF => (hF (by simp [isGameKind, hkEq])).elim) id, hFit.1, fun a =>
    ⟨by simpa using hQF.2 a, fun j => ?_, hFit.2 a⟩⟩
  have hj := hQR j; rw [isQueryBoundP_query_bind_iff] at hj
  by_cases hjk : j = k
  · subst hjk; simpa [isGameKind, hkEq] using hj.2 a
  · have hF : ¬ isGameKind gw j.val (.inr t) = true := by
      simp only [isGameKind, hkEq, decide_eq_true_eq]; exact fun he => hjk (Fin.ext he.symm)
    simpa [Function.update_of_ne hjk, hF] using hj.2 a

private inductive PrefixTrackSt (C : Crypto) (ℓ r : ℕ) : Type where
  | pre (fuel₁ : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot r)
  | post (fuel₂ : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot r)
      (ctx : PrefixCtx) (bChall : Bool)
      (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
      (tr : KemFailSessionTrack C.F Bytes) (used : ℕ)

/-- **Flattened 1-stage `StateT` congruence for `(prefixStage1 >>= gameRTrackHalted ∘ prefixStage2)`:**
for any compiled 2-stage transducer `R` satisfying `RAMStage1ChainHonestRespPred` and `![0, c]` /
`![qMax, c]` query bounds along `MPrimSessHonest ℓ` paths, any two `AdvGameBounded` `BhG S ℓ`
adversaries `B₁, B₂` agreeing under `deqOnAnsPred (ShortAnsAt (bhAnsBudgetTight S ℓ) ∧ BhAnsWordWFSat w S ℓ)`
induce identically distributed `(stageOneAsProbComp (prefixStage1 … B_i) >>= gameRTrackHalted ∘ prefixStage2)`
outcomes (`=ᵈ`), even when `B₁` and `B₂` sample coins at different points across the Stage-1 pause! -/
theorem prefixStage_runTrack_deq_of_deqOnAnsPred {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w qTot qMax c nIO : ℕ) (counts : Fin 2 → ℕ)
    (R : TwoStageRAMTransducer) (flip : Bool)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (hq32 : 2 * (qMax + 1) + 25002 < 2 ^ 32)
    (hqMax_le : qMax ≤ qTot)
    (hHonestR :
      letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec;
      RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
        (fun _ => True) (fun _ _ => True)
        (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True))
    {B₁ B₂ : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hAdv₁ : AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO B₁)
    (hAdv₂ : AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO B₂)
    (hCap₁ :
      (∀ j : Fin 2,
        IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B₁) () qTot))
          (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
          (![0, c] j)) ∧
      (∀ p ∈ support
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B₁) () qTot)),
        ∀ j : Fin 2,
          IsQueryBoundP
            (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
              (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
            (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
            (![qMax, c] j)))
    (hCap₂ :
      (∀ j : Fin 2,
        IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B₂) () qTot))
          (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
          (![0, c] j)) ∧
      (∀ p ∈ support
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B₂) () qTot)),
        ∀ j : Fin 2,
          IsQueryBoundP
            (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
              (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
            (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
            (![qMax, c] j)))
    (hDeq :
      letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec;
      deqOnAnsPred (spec := BhG S ℓ)
        (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
        B₁ B₂) :
    let runTrack (idA idB : IdentityKey) (s : BitVec 256) (X : SessAdv ℓ) : ProbComp Bool :=
      Prod.fst <$> gameRTrackHalted sampledSessionPqrOf MP.sp.C.F MP.sp.K
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr MP.sp.C (spqrV1SessionUniformCoins MP.sp.C.F MP.sp.K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr MP.sp.decT MP.sp.encT) X
    (stageOneAsProbComp (prefixStage1 MP w qTot c R B₁) >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP w qTot c R o.2 flip)) =ᵈ
      (stageOneAsProbComp (prefixStage1 MP w qTot c R B₂) >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP w qTot c R o.2 flip)) := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  intro runTrack
  let wire := prefixWire S ℓ Pt
  let P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
    fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
  let C := MP.sp.C; let K := MP.sp.K
  let cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes := configRefuseEarlyBobCorr MP.sp.decT MP.sp.encT
  let MP_bun : ModelPrimBundle ℓ Pt := ⟨MP.P, ⟨C, K, MP.sp.Dh, MP.sp.encPt, MP.sp.encT, MP.sp.decT, MP.sp.lam⟩⟩
  have hMpShort := mprim_tightShortAnsAt ℓ Pt hPt MP_bun hP hSpqr
  let mpImpl : QueryImpl (MPrimG ℓ Pt) ProbComp
    | .inl p => primImpl MP.P p
    | .inr p => MP.sp.impl p
  -- 1. Stage-1 stateless implementation into `StateT Unit ProbComp`
  let impl1W : QueryImpl (MPrimG ℓ Pt + SessG ℓ) (StateT Unit ProbComp)
    | .inl mp => StateT.lift (mpImpl mp)
    | .inr smq => pure (bhModelSmDefault smq)
  have hFit1W : ∀ q (st : Unit), True → ∀ x ∈ support ((impl1W q).run st), MPrimSessHonest ℓ q x.1 ∧ True := by
    intro q _ _ x hx
    rcases q with mp | smq
    · dsimp only [impl1W] at hx; rw [StateT.run_lift, mem_support_bind_iff] at hx
      obtain ⟨a, ha, hx'⟩ := hx; simp only [pure] at hx'; subst hx'
      rcases mp with p | p
      · exact ⟨hMpShort (.inl p) a ha, trivial⟩
      · exact ⟨hMpShort (.inr p) a ha, trivial⟩
    · dsimp only [impl1W] at hx; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx; rw [bhModelSmDefault_eq_sessNoneDflt]; exact ⟨sessNoneDflt_honest ℓ smq, trivial⟩
  let run1W {α : Type} (X : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) α) : ProbComp α :=
    Prod.fst <$> (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT Unit ProbComp) + impl1W) X).run ()
  have hLift1_prob : ∀ {β : Type} (py : ProbComp β),
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + (fun q => pure (bhModelSmDefault q) : QueryImpl (SessG ℓ) ProbComp))
        (liftM py : OracleComp (unifSpec + SessG ℓ) β) = py := by
    intro β py; induction py using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u' k ihk =>
        change simulateQ _ (liftM ((unifSpec + SessG ℓ).query (.inl u')) >>= fun v => liftM (k v)) = _
        rw [simulateQ_bind, simulateQ_spec_query]; exact congrArg _ (funext ihk)
  have hRun1W_eq : ∀ {α : Type} (X : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) α),
      stageOneAsProbComp (simulateQ (MP.sim (SessG ℓ)) X) = run1W X := by
    intro α X; induction X using OracleComp.inductionOn with
    | pure _ => simp [stageOneAsProbComp, run1W]
    | query_bind t _ ih =>
        rw [simulateQ_bind, simulateQ_spec_query]; unfold stageOneAsProbComp run1W
        rw [simulateQ_bind, run_simulateQ_stateT_qbind, map_bind]
        rcases t with u | ((p | p) | smq)
        · dsimp only [ModelPrimArgs.sim, Sum.elim, QueryImpl.add_apply]
          simp only [QueryImpl.ofLift_apply, QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
          exact congrArg _ (funext ih)
        · dsimp only [ModelPrimArgs.sim, impl1W, mpImpl, Sum.elim, QueryImpl.add_apply, StateT.lift, StateT.run]
          rw [hLift1_prob]; simp only [bind_assoc, pure_bind]; exact congrArg _ (funext ih)
        · dsimp only [ModelPrimArgs.sim, impl1W, mpImpl, Sum.elim, QueryImpl.add_apply, StateT.lift, StateT.run]
          rw [hLift1_prob]; simp only [bind_assoc, pure_bind]; exact congrArg _ (funext ih)
        · simp only [ModelPrimArgs.sim, impl1W, QueryImpl.add_apply, StateT.run_pure, pure_bind]; exact ih _
  have hRun1W_supp : ∀ {α : Type} (X : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) α) a,
      a ∈ support (run1W X) → a ∈ supportHonest (MPrimSessHonest ℓ) X := fun X a ha => by
    dsimp only [run1W] at ha; rw [support_map, Set.mem_image] at ha; obtain ⟨⟨a', u'⟩, hp, rfl⟩ := ha
    exact (simulateQ_stateT_support_subset_supportHonest (MPrimSessHonest ℓ) (fun _ => True) impl1W hFit1W X () trivial (a', u') hp).1
  -- 2. Stage-2 capped `StateT` implementation
  let TrackTri := GameState (GhostState Bytes) (Plain ℓ) Bytes × KemFailSessionTrack C.F Bytes × ℕ
  let smOf (ctx : PrefixCtx) := sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) ctx.1 ctx.2.1) ℓ ctx.2.2
  let impl2W (ctx : PrefixCtx) : QueryImpl (MPrimG ℓ Pt + SessG ℓ) (StateT TrackTri ProbComp)
    | .inl mp => StateT.lift (mpImpl mp)
    | .inr smq => implCapped (oracleImplRTrackHalted C.F K (smOf ctx) 3 qep cfg) (sessNoneDflt ℓ) qMax smq
  let Inv2W : TrackTri → Prop := fun st => st.2.2 ≤ qMax ∧ TrackReachInv C K ℓ st.2.2 st.1
  have hFit2W : ∀ ctx q st, Inv2W st → ∀ x ∈ support ((impl2W ctx q).run st), MPrimSessHonest ℓ q x.1 ∧ Inv2W x.2 := by
    intro ctx q ⟨gs, tr, used⟩ ⟨hused, hTr⟩ x hx
    rcases q with mp | smq
    · dsimp only [impl2W] at hx; rw [StateT.run_lift, mem_support_bind_iff] at hx
      obtain ⟨a, ha, hx'⟩ := hx; simp only [pure] at hx'; subst hx'
      rcases mp with p | p
      · exact ⟨hMpShort (.inl p) a ha, hused, hTr⟩
      · exact ⟨hMpShort (.inr p) a ha, hused, hTr⟩
    · dsimp only [impl2W, implCapped, StateT.run] at hx
      split_ifs at hx with hu1
      · rw [support_map, Set.mem_image] at hx; rcases hx with ⟨y, hy, rfl⟩
        obtain ⟨hHon, hTr'⟩ := oracleImplRTrackHalted_step_honest C K ctx.1 ctx.2.1 ℓ qep qMax hq32 ctx.2.2 cfg used gs tr smq hu1 hTr y hy
        exact ⟨hHon, hu1, hTr'⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨sessNoneDflt_honest ℓ smq, hused, hTr⟩
  let run2W (ctx : PrefixCtx) {α : Type} (X : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) α) (st : TrackTri) : ProbComp (α × TrackTri) :=
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT TrackTri ProbComp) + impl2W ctx) X).run st
  have hRun2W_supp : ∀ ctx {α : Type} (X : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) α) st,
      Inv2W st → ∀ p ∈ support (run2W ctx X st), p.1 ∈ supportHonest (MPrimSessHonest ℓ) X ∧ Inv2W p.2 :=
    fun ctx _ X st hInv => simulateQ_stateT_support_subset_supportHonest (MPrimSessHonest ℓ) Inv2W (impl2W ctx) (hFit2W ctx) X st hInv
  -- Simultaneous `capImpl` + `implCapped` stripping on Stage 2
  have hStrip2 : ∀ (ctx : PrefixCtx) {α : Type} (X : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) α)
      (b bCap : Fin 2 → ℕ) (used : ℕ) gs tr, b 0 ≤ bCap 0 → b 1 ≤ bCap 1 → used + b 0 ≤ qMax →
      TrackReachInv C K ℓ used gs →
      (∀ j : Fin 2, IsQueryBoundP (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)) X)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (b j)) →
      (((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT (KemFailSessionTrack C.F Bytes) ProbComp)) +
          oracleImplRTrackHalted C.F K (smOf ctx) 3 qep cfg)
        (simulateQ (MP.sim (SessG ℓ))
          (Prod.fst <$> (simulateQ (capImpl (modelCls ℓ Pt (SessG ℓ).Domain) (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault)) X).run bCap))).run gs).run tr) =
        (fun x => ((x.1, x.2.1), x.2.2.1)) <$> run2W ctx X (gs, tr, used) := by
    intro ctx α X
    let impl2T : QueryImpl (unifSpec + SessG ℓ) (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT (KemFailSessionTrack C.F Bytes) ProbComp)) :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) (StateT (KemFailSessionTrack C.F Bytes) ProbComp)) +
        oracleImplRTrackHalted C.F K (smOf ctx) 3 qep cfg
    have hLift2_prob : ∀ {β : Type} (py : ProbComp β) g0 t0,
        (((simulateQ impl2T (liftM py : OracleComp (unifSpec + SessG ℓ) β)).run g0).run t0) = (fun a => ((a, g0), t0)) <$> py := by
      intro β py; induction py using OracleComp.inductionOn with
      | pure _ => intro _ _; simp
      | query_bind u' k ihk =>
          intro g0 t0
          have hLS : (liftM (liftM (unifSpec.query u') >>= k) : OracleComp (unifSpec + SessG ℓ) β) =
              liftM ((unifSpec + SessG ℓ).query (.inl u')) >>= fun v => liftM (k v) := rfl
          rw [hLS, run_simulateQ_stateT_qbind, StateT.run_bind]; dsimp only [impl2T, Sum.elim, QueryImpl.add_apply]
          simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_bind, StateT.run_monadLift, StateT.run_pure, monadLift_self, bind_assoc, pure_bind, map_bind]
          exact congrArg _ (funext fun v => ihk v g0 t0)
    induction X using OracleComp.inductionOn with
    | pure _ => intro _ _ _ _ _ _ _ _ _ _; simp [run2W]
    | query_bind i mx ih =>
        intro b bCap used gs tr hb0 hb1 hused hTr hb
        have hStep : (simulateQ (capImpl (modelCls ℓ Pt (SessG ℓ).Domain) (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault))
            (liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query i) >>= mx)).run bCap =
            capImpl (modelCls ℓ Pt (SessG ℓ).Domain) (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault) i bCap >>= fun p =>
              (simulateQ (capImpl (modelCls ℓ Pt (SessG ℓ).Domain) (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault)) (mx p.1)).run p.2 := by
          rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]; rfl
        rcases i with u | wq
        · have hb' : ∀ r j, IsQueryBoundP (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)) (mx r))
              (fun i' => modelCls ℓ Pt (SessG ℓ).Domain j i' = true) (b j) := fun r j => by
            have hj := hb j; rw [simulateQ_restrictAnsPred_inl, isQueryBoundP_query_bind_iff] at hj
            have hEq : (if modelCls ℓ Pt (SessG ℓ).Domain j (.inl u) = true then b j - 1 else b j) = b j := by simp [modelCls]
            exact hEq ▸ hj.2 r
          have hCap : capImpl (modelCls ℓ Pt (SessG ℓ).Domain) (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault) (.inl u) bCap =
              (fun r => (r, bCap)) <$> (liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query (.inl u)) : OracleComp _ _) := by
            unfold capImpl
            have hNo : ¬ ∃ j, modelCls ℓ Pt (SessG ℓ).Domain j (.inl u) = true ∧ bCap j = 0 := by rintro ⟨j, hj, _⟩; simp [modelCls] at hj
            have hDec : capDec (modelCls ℓ Pt (SessG ℓ).Domain) (.inl u) bCap = bCap := by funext j; simp [capDec, modelCls]
            simp [hNo, hDec]
          dsimp only [run2W]
          rw [hStep, hCap, bind_map_left, map_bind, simulateQ_bind, simulateQ_bind, run_simulateQ_stateT_qbind]
          dsimp only [ModelPrimArgs.sim, Sum.elim, QueryImpl.add_apply]
          simp only [simulateQ_spec_query, StateT.run_bind, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, map_bind]
          exact congrArg _ (funext fun r => ih r b bCap used gs tr hb0 hb1 hused hTr (hb' r))
        · have hQStep : ∀ j, (¬ modelCls ℓ Pt (SessG ℓ).Domain j (.inr wq) = true ∨ 0 < b j) ∧
              ∀ u : (specAnsPred (MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)).Range wq,
                IsQueryBoundP (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)) (mx u.1))
                  (fun i' => modelCls ℓ Pt (SessG ℓ).Domain j i' = true) (capDec (modelCls ℓ Pt (SessG ℓ).Domain) (.inr wq) b j) := fun j => by
            have hj := hb j; rw [simulateQ_restrictAnsPred_inr, isQueryBoundP_query_bind_iff] at hj
            exact ⟨hj.1, fun u => by simpa only [capDec] using hj.2 u⟩
          have hNo : ¬ ∃ j, modelCls ℓ Pt (SessG ℓ).Domain j (.inr wq) = true ∧ bCap j = 0 := by
            rintro ⟨j, hj, h0⟩; rcases (hQStep j).1 with hF | hP'
            · exact hF hj
            · rcases j with ⟨_ | _ | _, _⟩
              · change 0 < b 0 at hP'; change bCap 0 = 0 at h0; omega
              · change 0 < b 1 at hP'; change bCap 1 = 0 at h0; omega
              · omega
          have hCap : capImpl (modelCls ℓ Pt (SessG ℓ).Domain) (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault) (.inr wq) bCap =
              (fun a => (a, capDec (modelCls ℓ Pt (SessG ℓ).Domain) (.inr wq) bCap)) <$>
                (liftM ((unifSpec + (MPrimG ℓ Pt + SessG ℓ)).query (.inr wq)) : OracleComp _ _) := by unfold capImpl; simp [hNo]
          dsimp only [run2W]
          rw [hStep, hCap, bind_map_left, map_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind, StateT.run_bind, run_simulateQ_stateT_qbind]
          rcases wq with mp | smq
          · have hPos1 : 0 < b 1 := (hQStep 1).1.elim (fun h => (h rfl).elim) id
            have hSimMp : MP.sim (SessG ℓ) (.inr (.inl mp)) = (liftM (mpImpl mp) : OracleComp (unifSpec + SessG ℓ) _) := by rcases mp with _ | _ <;> rfl
            dsimp only [impl2W, Sum.elim, QueryImpl.add_apply]; rw [hSimMp, hLift2_prob (mpImpl mp) gs tr, bind_map_left, StateT.run_lift, bind_assoc]
            simp only [pure_bind, map_bind]
            refine OracleComp.bind_congr_of_forall_mem_support _ fun a ha => ?_
            have hPA : MPrimSessHonest ℓ (.inl mp) a := by
              rcases mp with p | p
              · exact hMpShort (.inl p) a ha
              · exact hMpShort (.inr p) a ha
            exact ih a _ _ used gs tr (by simp [capDec, modelCls]; exact hb0) (by simp [capDec, modelCls]; omega)
              (by simp [capDec, modelCls]; exact hused) hTr (fun j => (hQStep j).2 ⟨a, hPA⟩)
          · have hPos0 : 0 < b 0 := (hQStep 0).1.elim (fun h => (h rfl).elim) id
            have hu1 : used + 1 ≤ qMax := by omega
            dsimp only [ModelPrimArgs.sim, impl2W, implCapped, Sum.elim, QueryImpl.add_apply, StateT.run]
            rw [simulateQ_HasQuery_query]; dsimp only [Sum.elim, QueryImpl.add_apply]
            simp only [hu1, ↓reduceIte, bind_map_left, map_bind]
            refine OracleComp.bind_congr_of_forall_mem_support _ fun y hy => ?_
            obtain ⟨hHon, hTr'⟩ := oracleImplRTrackHalted_step_honest C K ctx.1 ctx.2.1 ℓ qep qMax hq32 ctx.2.2 cfg used gs tr smq hu1 hTr y hy
            exact ih y.1.1 _ _ (used + 1) y.1.2 y.2 (by simp [capDec, modelCls]; omega) (by simp [capDec, modelCls]; exact hb1)
              (by simp [capDec, modelCls]; omega) hTr' (fun j => (hQStep j).2 ⟨y.1.1, hHon⟩)
  -- 3. Strip both `B₁` and `B₂` to `uncappedRun`
  let initTrack (ctx : PrefixCtx) : ProbComp (Bool × TrackTri) := do
    let bChall ← ($ᵗ Bool : ProbComp Bool); let key ← ($ᵗ SampledSessionKey : ProbComp SampledSessionKey)
    return (bChall, (initState (smOf ctx).sendPart key bChall, (initKemFailTrack C.F (sampledSessionPqrOf key), []), 0))
  have hInitTrack_inv : ∀ ctx p, p ∈ support (initTrack ctx) → Inv2W p.2 := fun ctx p hp => by
    dsimp only [initTrack] at hp; rw [mem_support_bind_iff] at hp; obtain ⟨bChall, _, hp⟩ := hp
    rw [mem_support_bind_iff] at hp; obtain ⟨key, _, hp⟩ := hp; simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact ⟨Nat.zero_le qMax, trackReachInv_initState C K ctx.1 ctx.2.1 ℓ ctx.2.2 key bChall⟩
  let uncappedRun (B : OracleComp (unifSpec + BhG S ℓ) Bool) : ProbComp Bool := do
    let o ← run1W (R.eval1Kernel w RAMMacros.none wire (fun _ => B) () qTot)
    let (bChall, st₀) ← initTrack o.1
    let (b', st₁) ← run2W o.1 (R.eval2Kernel w RAMMacros.none wire o.2 flip qTot) st₀
    return (bChall == b' || st₁.1.win)
  have hModelCls_eq : ∀ (j : Fin 2) i, (modelCls ℓ Pt (SessG ℓ).Domain j i = true) =
      ((match i with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true) :=
    fun j i => by fin_cases j <;> (rcases i with _ | (_ | _) <;> rfl)
  have hQbPred : ∀ {α' : Type} (p₁ p₂ : (ℕ ⊕ ((MPrimG ℓ Pt + SessG ℓ).Domain)) → Prop)
      [d₁ : DecidablePred p₁] [d₂ : DecidablePred p₂], p₁ = p₂ →
      ∀ {X : OracleComp (unifSpec + specAnsPred (MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)) α'} {m : ℕ},
        @IsQueryBoundP _ _ _ X p₂ d₂ m → @IsQueryBoundP _ _ _ X p₁ d₁ m := by
    rintro _ p₁ _ d₁ d₂ rfl _ _ h; exact Subsingleton.elim d₂ d₁ ▸ h
  have hStrip : ∀ (B : OracleComp (unifSpec + BhG S ℓ) Bool),
      (∀ j : Fin 2, IsQueryBoundP (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
        (R.eval1Kernel w RAMMacros.none wire (fun _ => B) () qTot))
        (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true) (![0, c] j)) →
      (∀ p ∈ support (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
        (R.eval1Kernel w RAMMacros.none wire (fun _ => B) () qTot)),
        ∀ j : Fin 2, IsQueryBoundP (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
          (R.eval2Kernel w RAMMacros.none wire p.2 flip qTot))
          (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true) (![qMax, c] j)) →
      (stageOneAsProbComp (prefixStage1 MP w qTot c R B) >>= fun o =>
          runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP w qTot c R o.2 flip)) = uncappedRun B := by
    intro B hC1 hC2
    have h1 : stageOneAsProbComp (prefixStage1 MP w qTot c R B) = run1W (R.eval1Kernel w RAMMacros.none wire (fun _ => B) () qTot) := by
      unfold prefixStage1 ModelPrimArgs.run TwoStageRAMTransducer.eval1
      change stageOneAsProbComp (simulateQ (MP.sim (SessG ℓ)) (capQ _ _ _ (simulateQ (unifBridge _).toQueryImpl _))) = _
      rw [simulateQ_unifBridge_id, hRun1W_eq]; unfold capQ run1W; rw [StateT.run'_eq]
      exact congrArg (Prod.fst <$> ·) (simulateQ_stateT_run_capImpl_eq_of_restrictAnsPred
        (modelCls ℓ Pt (SessG ℓ).Domain) (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault) (MPrimSessHonest ℓ) (fun _ => True) impl1W hFit1W
        _ ![0, c] () trivial fun j => hQbPred _ _ (funext (hModelCls_eq j)) (hC1 j))
    rw [h1]; unfold uncappedRun
    refine OracleComp.bind_congr_of_forall_mem_support _ fun o ho => ?_
    have hoH : o ∈ support (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
        (R.eval1Kernel w RAMMacros.none wire (fun _ => B) () qTot)) := by rw [← restrictHonest_eq_restrictAnsPred]; exact hRun1W_supp _ o ho
    unfold runTrack gameRTrackHalted initTrack; simp only [bind_assoc, pure_bind, map_bind, map_pure]
    refine congrArg _ (funext fun bChall => congrArg _ (funext fun key => ?_))
    unfold prefixStage2 ModelPrimArgs.run TwoStageRAMTransducer.eval2 capQ
    have hBr2 : wire.bridge₂ = unifBridge (MPrimG ℓ Pt + SessG ℓ) := rfl
    rw [hBr2, simulateQ_unifBridge_id, StateT.run'_eq,
      hStrip2 o.1 (R.eval2Kernel w RAMMacros.none wire o.2 flip qTot) ![qMax, c] ![qTot, c] 0
        (initState (smOf o.1).sendPart key bChall) (initKemFailTrack C.F (sampledSessionPqrOf key), [])
        hqMax_le le_rfl (Nat.zero_add qMax).le (trackReachInv_initState C K o.1.1 o.1.2.1 ℓ o.1.2.2 key bChall)
        (fun j => hQbPred _ _ (funext (hModelCls_eq j)) (hC2 o hoH j)), bind_map_left]
  -- 4. Collapse `uncappedRun B` into a single 1-stage `StateT (PrefixTrackSt C ℓ R.r) ProbComp` challenger
  let ChalT := PrefixTrackSt C ℓ R.r
  let kindOf (t : (BhG S ℓ).Domain) : Fin 2 := ⟨wire.game.kind t % 2, Nat.mod_lt _ (by decide)⟩
  have hKindEq : ∀ t : (BhG S ℓ).Domain, wire.game.kind t = (kindOf t).val := fun t =>
    (Nat.mod_eq_of_lt (CryptoVerification.E2E.bhQueryKind t).isLt).symm
  let implBh : QueryImpl (BhG S ℓ) (StateT ChalT ProbComp) := fun t st => match st with
    | .pre fuel₁ rem snap =>
        let k := kindOf t
        if 0 < fuel₁ ∧ 0 < rem k ∧ (wire.game.encQ t).length ≤ nIO then do
          let (outBits, snap') ← run1W (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK wire.game t) snap (wire.game.encQ t))
          let rem' := Function.update rem k (rem k - 1)
          match outBits with
          | true :: chBits => do
              let ctx := wire.cCh.decodeOut chBits; let (bChall, st₀) ← initTrack ctx
              let ((respBits, snap₁), (gs₁, tr₁, used₁)) ←
                run2W ctx (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.resumeP R.tRes snap' (wire.cIn₂.encode flip)) st₀
              return (wire.game.decR t respBits, .post qTot rem' snap₁ ctx bChall gs₁ tr₁ used₁)
          | false :: respBits => return (wire.game.decR t respBits, .pre (fuel₁ - 1) rem' snap')
          | [] => return (bhNoneDflt S ℓ t, .pre fuel₁ rem snap)
        else pure (bhNoneDflt S ℓ t, .pre fuel₁ rem snap)
    | .post fuel₂ rem snap ctx bChall gs tr used =>
        let k := kindOf t
        if 0 < fuel₂ ∧ 0 < rem k ∧ (wire.game.encQ t).length ≤ nIO then do
          let ((respBits, snap'), (gs', tr', used')) ←
            run2W ctx (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.handlePostP
              (stepFuel w R.tPost R.tPostK wire.game t) snap (wire.game.encQ t)) (gs, tr, used)
          return (wire.game.decR t respBits, .post (fuel₂ - 1) (Function.update rem k (rem k - 1)) snap' ctx bChall gs' tr' used')
        else pure (bhNoneDflt S ℓ t, .post fuel₂ rem snap ctx bChall gs tr used)
  let finishChal (b : Bool) (st : ChalT) : ProbComp Bool := match st with
    | .pre _ _ snap => do
        let (chBits, snap') ← run1W (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.chDoneP R.tCD snap (wire.cAOut.encode b))
        let ctx := wire.cCh.decodeOut chBits; let (bChall, st₀) ← initTrack ctx
        let ((outBits, _), st₁) ← run2W ctx (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.finishP R.tFin snap'
          (wire.cAOut.encode b ++ wire.cIn₂.encode flip)) st₀
        return (bChall == wire.cOut.decodeOut outBits || st₁.1.win)
    | .post _ _ snap ctx bChall gs tr used => do
        let ((outBits, _), st₁) ← run2W ctx (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.finishP R.tFin snap
          (wire.cAOut.encode b ++ wire.cIn₂.encode flip)) (gs, tr, used)
        return (bChall == wire.cOut.decodeOut outBits || st₁.1.win)
  let ChalInv : ChalT → Prop
    | .pre fuel₁ rem snap => RAMStage1LoopHonestRespPred wire R w RAMMacros.none 2 qTot nIO P_bh (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) fuel₁ rem snap
    | .post fuel₂ rem snap _ _ gs _ used => RAMStage2PostLoopHonestRespPred wire R w RAMMacros.none 2 nIO P_bh (MPrimSessHonest ℓ) fuel₂ rem snap ∧ used ≤ qMax ∧ TrackReachInv C K ℓ used gs
  have hImplBh_fit : ∀ t st, ChalInv st → ∀ x ∈ support ((implBh t).run st), P_bh t x.1 ∧ ChalInv x.2 := by
    intro t st hInv x hx
    cases st with
    | pre fuel₁ rem snap =>
        dsimp only [implBh, StateT.run] at hx
        split_ifs at hx with hGuard
        · obtain ⟨hfpos, hrpos, hlen⟩ := hGuard; rcases fuel₁ with _ | fuel₁'; omega
          obtain ⟨_, hLoopStep⟩ := hInv; rw [mem_support_bind_iff] at hx; obtain ⟨⟨outBits, snap'⟩, hout, hx⟩ := hx
          have houtH := hLoopStep t (kindOf t) (hKindEq t) hrpos hlen (outBits, snap') (hRun1W_supp _ _ hout)
          cases outBits with
          | nil => exact False.elim houtH
          | cons hd tl =>
              cases hd with
              | false => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨houtH.2.1, houtH.2.2⟩
              | true =>
                  rw [mem_support_bind_iff] at hx; obtain ⟨⟨bChall, st₀⟩, hinit, hx⟩ := hx
                  rw [mem_support_bind_iff] at hx; obtain ⟨⟨⟨respBits, snap₁⟩, ⟨gs₁, tr₁, used₁⟩⟩, hres, hx⟩ := hx
                  simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
                  obtain ⟨hResH, hInv2'⟩ := hRun2W_supp (wire.cCh.decodeOut tl) _ st₀ (hInitTrack_inv _ _ hinit) _ hres
                  obtain ⟨_, hRespOK, hPostInv⟩ := houtH.2 flip trivial (respBits, snap₁) hResH
                  exact ⟨hRespOK, hPostInv, hInv2'.1, hInv2'.2⟩
        · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨bhNoneDflt_honest w S ℓ t, hInv⟩
    | post fuel₂ rem snap ctx bChall gs tr used =>
        dsimp only [implBh, StateT.run] at hx
        split_ifs at hx with hGuard
        · obtain ⟨hfpos, hrpos, hlen⟩ := hGuard; rcases fuel₂ with _ | fuel₂'; omega
          obtain ⟨hPostLoop, hused, hTr⟩ := hInv; rw [mem_support_bind_iff] at hx
          obtain ⟨⟨⟨respBits, snap'⟩, ⟨gs', tr', used'⟩⟩, hpost, hx⟩ := hx
          simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
          obtain ⟨hPostH, hInv2'⟩ := hRun2W_supp ctx _ (gs, tr, used) ⟨hused, hTr⟩ _ hpost
          obtain ⟨_, hRespOK, hPostInv'⟩ := hPostLoop t (kindOf t) (hKindEq t) hrpos hlen (respBits, snap') hPostH
          exact ⟨hRespOK, hPostInv', hInv2'.1, hInv2'.2⟩
        · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨bhNoneDflt_honest w S ℓ t, hInv⟩
  -- 5. Relate `.post` and `.pre` executions of `implBh` to `uncappedRun B`
  let postComp (mx : OracleComp (unifSpec + BhG S ℓ) Bool) (fuel₂ : ℕ) (snap : RAMSnapshot R.r) :=
    do let (b, snap₂) ← runRAMHandleLoop (W_chal := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.handlePostP
          (stepFuel w R.tPost R.tPostK wire.game) wire.game wire.cAOut mx fuel₂ snap
       let (outBits, _) ← evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.finishP R.tFin snap₂
          (wire.cAOut.encode b ++ wire.cIn₂.encode flip)
       pure (wire.cOut.decodeOut outBits)
  have hPostEq : ∀ (mx : OracleComp (unifSpec + BhG S ℓ) Bool) fuel₂ rem snap ctx bChall gs tr used,
      AdvGameBounded wire.game fuel₂ rem nIO mx →
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT ChalT ProbComp) + implBh) mx).run
        (.post fuel₂ rem snap ctx bChall gs tr used) >>= fun p => finishChal p.1 p.2) =
      (run2W ctx (postComp mx fuel₂ snap) (gs, tr, used) >>= fun x => pure (bChall == x.1 || x.2.1.win)) := by
    intro mx; induction mx using OracleComp.inductionOn with
    | pure _ => intro _ _ _ _ _ _ _ _ _; simp only [simulateQ_pure, StateT.run_pure, pure_bind, finishChal, postComp, runRAMHandleLoop, OracleComp.construct_pure, run2W, simulateQ_bind, StateT.run_bind, bind_assoc]
    | query_bind q cont ih =>
        intro fuel₂ rem snap ctx bChall gs tr used hAdv; rw [run_simulateQ_stateT_qbind]
        rcases q with u | t
        · dsimp only [Sum.elim, QueryImpl.add_apply]
          simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
          have hRHS : run2W ctx (postComp (liftM ((unifSpec + BhG S ℓ).query (.inl u)) >>= cont) fuel₂ snap) (gs, tr, used) =
              ($ᵗ Fin (u + 1) : ProbComp (Fin (u + 1))) >>= fun r => run2W ctx (postComp (cont r) fuel₂ snap) (gs, tr, used) := by
            dsimp only [run2W, postComp, runRAMHandleLoop]; rw [OracleComp.construct_query_bind]; dsimp only
            rw [bind_assoc, simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind]
            dsimp only [Sum.elim, QueryImpl.add_apply]
            simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]; rfl
          rw [hRHS, bind_assoc]; exact congrArg _ (funext fun r => ih r fuel₂ rem snap ctx bChall gs tr used (advGameBounded_step_unif wire.game hAdv r))
        · obtain ⟨hfpos, hrpos, hlen, hAdv'⟩ := advGameBounded_step_game wire.game (hKindEq t) hAdv
          rcases fuel₂ with _ | fuel₂'; omega
          conv_lhs => rw [bind_assoc]; arg 1; dsimp only [Sum.elim, QueryImpl.add_apply, implBh, StateT.run]
          rw [ite_eq_left ⟨hfpos, hrpos, hlen⟩]
          dsimp only [run2W, postComp, runRAMHandleLoop]; rw [OracleComp.construct_query_bind]; dsimp only
          rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]; simp only [bind_assoc]
          refine congrArg _ (funext fun ⟨⟨respBits, snap'⟩, ⟨gs', tr', used'⟩⟩ => ?_)
          have hSub := ih (wire.game.decR t respBits) fuel₂' (Function.update rem (kindOf t) (rem (kindOf t) - 1)) snap' ctx bChall gs' tr' used' (hAdv' _)
          dsimp only [run2W, postComp, runRAMHandleLoop] at hSub
          simpa only [pure_bind, simulateQ_bind, StateT.run_bind, bind_assoc, Nat.add_sub_cancel] using hSub
  have hPreEq : ∀ (mx : OracleComp (unifSpec + BhG S ℓ) Bool) fuel₁ rem snap,
      fuel₁ ≤ qTot → ChalInv (.pre fuel₁ rem snap) → AdvGameBounded wire.game fuel₁ rem nIO mx →
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT ChalT ProbComp) + implBh) mx).run (.pre fuel₁ rem snap) >>=
        fun p => finishChal p.1 p.2) =
      (do let o ← run1W (runRAMStage1Loop (W_chal₁ := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut mx fuel₁ snap)
          let (bChall, st₀) ← initTrack o.1
          let (b', st₁) ← run2W o.1 (R.eval2Kernel w RAMMacros.none wire o.2 flip qTot) st₀
          return (bChall == b' || st₁.1.win)) := by
    intro mx; induction mx using OracleComp.inductionOn with
    | pure b =>
        intro _ _ snap _ _ _
        simp only [simulateQ_pure, StateT.run_pure, pure_bind, finishChal, runRAMStage1Loop, OracleComp.construct_pure]
        have hMap1 : run1W (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.chDoneP R.tCD snap (wire.cAOut.encode b) >>=
              fun p => pure (wire.cCh.decodeOut p.1, RAMTransducerMid.done (G := BhG S ℓ) b p.2)) =
            (run1W (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.chDoneP R.tCD snap (wire.cAOut.encode b)) >>=
              fun p => pure (wire.cCh.decodeOut p.1, RAMTransducerMid.done (G := BhG S ℓ) b p.2)) := by
          dsimp only [run1W]; rw [simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]
          exact congrArg _ (funext fun _ => by simp)
        rw [hMap1]; simp only [bind_assoc, pure_bind, TwoStageRAMTransducer.eval2Kernel]
        refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
        unfold run2W; rw [simulateQ_bind, StateT.run_bind, bind_assoc]; exact congrArg _ (funext fun _ => by simp)
    | query_bind q cont ih =>
        intro fuel₁ rem snap hFuelLe hInv hAdv; rw [run_simulateQ_stateT_qbind]
        rcases q with u | t
        · dsimp only [Sum.elim, QueryImpl.add_apply]
          simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
          have hRHS : run1W (runRAMStage1Loop w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK wire.game)
                R.chDoneP R.tCD wire.game wire.cCh wire.cAOut (liftM ((unifSpec + BhG S ℓ).query (.inl u)) >>= cont) fuel₁ snap) =
              ($ᵗ Fin (u + 1) : ProbComp (Fin (u + 1))) >>= fun r =>
                run1W (runRAMStage1Loop w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK wire.game)
                  R.chDoneP R.tCD wire.game wire.cCh wire.cAOut (cont r) fuel₁ snap) := by
            dsimp only [run1W, runRAMStage1Loop]; rw [OracleComp.construct_query_bind]; dsimp only
            rw [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind, map_bind]; dsimp only [Sum.elim, QueryImpl.add_apply]
            simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]; rfl
          rw [hRHS, bind_assoc]; exact congrArg _ (funext fun r => ih r fuel₁ rem snap hFuelLe hInv (advGameBounded_step_unif wire.game hAdv r))
        · obtain ⟨hfpos, hrpos, hlen, hAdv1'⟩ := advGameBounded_step_game wire.game (hKindEq t) hAdv
          rcases fuel₁ with _ | fuel₁'; omega
          obtain ⟨_, hLoopStep⟩ := hInv
          dsimp only [Sum.elim, QueryImpl.add_apply, implBh, StateT.run]; rw [ite_eq_left ⟨hfpos, hrpos, hlen⟩]
          have hRHS : run1W (runRAMStage1Loop w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK wire.game)
                R.chDoneP R.tCD wire.game wire.cCh wire.cAOut (liftM ((unifSpec + BhG S ℓ).query (.inr t)) >>= cont) (fuel₁' + 1) snap) =
              run1W (evalRAMPhase w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK wire.game t) snap (wire.game.encQ t)) >>= fun p =>
                match p.1 with
                | true :: chBits => pure (wire.cCh.decodeOut chBits, .paused t p.2 cont)
                | false :: respBits => run1W (runRAMStage1Loop w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut (cont (wire.game.decR t respBits)) fuel₁' p.2)
                | [] => run1W (runRAMStage1Loop w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut (cont (wire.game.decR t [])) fuel₁' p.2) := by
            dsimp only [run1W, runRAMStage1Loop]; rw [OracleComp.construct_query_bind]; dsimp only
            rw [simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]
            refine congrArg _ (funext fun ⟨⟨outBits, _⟩, ⟨⟩⟩ => ?_)
            cases outBits with | nil => rfl | cons hd _ => cases hd <;> simp
          rw [hRHS]; simp only [bind_assoc]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨outBits, snap'⟩ hx => ?_
          have houtH := hLoopStep t (kindOf t) (hKindEq t) hrpos hlen (outBits, snap') (hRun1W_supp _ _ hx)
          cases outBits with
          | nil => exact False.elim houtH
          | cons hd tl =>
              cases hd with
              | false =>
                  simp only [pure_bind, Nat.add_sub_cancel]
                  exact ih _ fuel₁' _ snap' (by omega) houtH.2.2 (hAdv1' _)
              | true =>
                  simp only [pure_bind, bind_assoc, TwoStageRAMTransducer.eval2Kernel]
                  refine congrArg _ (funext fun ⟨bChall, st₀⟩ => ?_)
                  have hUnfold2 : run2W (wire.cCh.decodeOut tl) (evalRAMPhase w RAMMacros.none R.resumeP R.tRes snap' (wire.cIn₂.encode flip) >>=
                        fun p => postComp (cont (wire.game.decR t p.1)) qTot p.2) st₀ =
                      run2W (wire.cCh.decodeOut tl) (evalRAMPhase w RAMMacros.none R.resumeP R.tRes snap' (wire.cIn₂.encode flip)) st₀ >>=
                        fun y => run2W (wire.cCh.decodeOut tl) (postComp (cont (wire.game.decR t y.1.1)) qTot y.1.2) y.2 := by
                    unfold run2W; rw [simulateQ_bind, StateT.run_bind]
                  rw [hUnfold2, bind_assoc]
                  refine congrArg _ (funext fun ⟨⟨respBits, snap₁⟩, ⟨gs₁, tr₁, used₁⟩⟩ => ?_)
                  simp only [pure_bind]
                  have h1' := hAdv1' (wire.game.decR t respBits)
                  exact hPostEq _ qTot _ snap₁ (wire.cCh.decodeOut tl) bChall gs₁ tr₁ used₁ ⟨IsQueryBoundP.mono h1'.1 (by omega), h1'.2.1, h1'.2.2⟩
  -- 6. Combine `hStrip`, `hPreEq`, and `simulateQ_stateT_deq_of_deqOnAnsPred`
  rw [hStrip B₁ hCap₁.1 hCap₁.2, hStrip B₂ hCap₂.1 hCap₂.2]
  have hUncEq : ∀ (B : OracleComp (unifSpec + BhG S ℓ) Bool), AdvGameBounded wire.game qTot counts nIO B →
      uncappedRun B = (run1W (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) (wire.cIn₁.encode ())) >>= fun p₀ =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT ChalT ProbComp) + implBh) B).run (.pre qTot counts p₀.2) >>=
          fun p => finishChal p.1 p.2) := fun B hAdvB => by
    have hSplit : uncappedRun B = (run1W (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.initP R.tInit
        (RAMSnapshot.empty R.r) (wire.cIn₁.encode ())) >>= fun p₀ => do
      let o ← run1W (runRAMStage1Loop (W_chal₁ := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none R.handlePreP
        (stepFuel w R.tPre R.tPreK wire.game) R.chDoneP R.tCD wire.game wire.cCh wire.cAOut B qTot p₀.2)
      let (bChall, st₀) ← initTrack o.1
      let (b', st₁) ← run2W o.1 (R.eval2Kernel w RAMMacros.none wire o.2 flip qTot) st₀
      return (bChall == b' || st₁.1.win)) := by
      unfold uncappedRun TwoStageRAMTransducer.eval1Kernel; dsimp only [run1W]
      rw [simulateQ_bind, StateT.run_bind, map_bind, bind_assoc, bind_map_left]
    rw [hSplit]
    exact OracleComp.bind_congr_of_forall_mem_support _ fun p₀ hp₀ =>
      (hPreEq B qTot counts p₀.2 le_rfl (hHonestR () trivial p₀ (hRun1W_supp _ p₀ hp₀)) hAdvB).symm
  rw [hUncEq B₁ hAdv₁, hUncEq B₂ hAdv₂]
  let : MeasurableSpace Bool := ⊤
  refine evalDistEq_iff_evalDist_eq.mpr (OracleComp.evalDist_bind_congr_of_support _ _ _ fun p₀ hp₀ => ?_)
  exact (EvalDistEq.bind (simulateQ_stateT_deq_of_deqOnAnsPred P_bh ChalInv implBh hImplBh_fit hDeq
    (.pre qTot counts p₀.2) (hHonestR () trivial p₀ (hRun1W_supp _ p₀ hp₀))) fun _ => EvalDistEq.refl _).evalDist_eq

end PrefixStageRunTrackCongr

end Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
