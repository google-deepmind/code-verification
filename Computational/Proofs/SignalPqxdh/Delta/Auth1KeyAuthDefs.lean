/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KeyIndDefs
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c3 -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c4
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyCut_AuthGapDhHopC2
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyCut_AuthGapDhHopC2b
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyCut_AuthGapDhHopC3b
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyCut_AuthGapDhHopC6b
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyCut_AuthGapDhHopC6c
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyCut_AuthGapDhHopC6c1 -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyCut_AuthGapDhHopC6c2
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyCut_AuthGapDhHopC6c3
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyCut_AuthGapDhHopC6c4 -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyCut_AuthGapDhHopC6c5
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyCut_AuthHopInterface
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrapBase
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyShallowSims
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyHybrid -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrap_AuthGapDhHopB1 -- proof-setup: allow-public-import

/-!
# One-key authentication δ hop statements

Self-contained KEM correctness bad event `hasBadAuthKemCorr1Key`, up-to-bad predicate
`badSendδ1Key` (using `badAuthFgDh3AnyMono`), and one-key `G3 → G3.5_send` hop interfaces over the
single-scalar identity oracle `pqxdhAuthImpl1KeyG`.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security.PqxdhDelta

/-! ## KEM correctness bad event (one-key) -/

/-- Whether initiator KEM record `i` and responder KEM record `r` share a public key and ciphertext
but decapsulate to a different shared secret. -/
@[expose] def isAuthKemCorrPair1Key {S : Setup} (P : Primitives)
    (i : _root_.SignalPqxdh.Security.InitKemRecord S)
    (r : _root_.SignalPqxdh.Security.RecvKemRecord) : Bool :=
  decide (r.pqspkPk = i.pqspkPk) && decide (r.kemCt = i.kemCt) &&
    decide (P.kemDecaps r.pqspkSk r.kemCt ≠ some i.kemSs)

/-- Whether `AuthHybridState` contains an initiator/responder KEM record pair violating
decapsulation correctness. -/
@[expose] def hasBadAuthKemCorr1Key {S : Setup} (P : Primitives) (h : AuthHybridState S) : Bool :=
  h.initKemRecs.any (fun i => h.recvKemRecs.any (isAuthKemCorrPair1Key P i))

/-- Up-to-bad predicate for the one-key δ `G3 → G3.5_send` step (`DH3` + `respEkColl` +
`hasBadAuthKemCorr1Key`). -/
@[expose] def badSendδ1Key {S : Setup} (P : Primitives) (maxRo : ℕ)
    (s : AuthSendLatchedState S) : Bool :=
  (badAuthFgDh3AnyMono P maxRo s.toFg || s.respEkCollLatched) || hasBadAuthKemCorr1Key P s.hyb

/-- Matching ideal and responder authentication handshakes derive identical `buildSecrets` inputs
when `hasBadAuthKemCorr1Key P hst = false`. -/
theorem matchIdealAuthHandshake_imp_secrets_eqδ1Key {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (hst : AuthHybridState S)
    (hKS : ValidAuthKeyStores S P hst.base)
    (hNoCorr : hasBadAuthKemCorr1Key P hst = false)
    {s : IdealAuthSession S} {sessEntry : AuthInitiatorEntry S}
    {u : Nat} {uEntry : PrincipalEntry} {kemCoins ss_s : Bytes}
    {initRec : _root_.SignalPqxdh.Security.InitKemRecord S}
    (hs : ValidIdealAuthSession S P hst s sessEntry u uEntry kemCoins ss_s initRec)
    {k : Fin S.N_id} {j : Fin S.N_recv}
    {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {opkPk? dh4? : Option Bytes} {ss_r : Bytes}
    {recEntry : _root_.SignalPqxdh.Security.RecvKemRecord} {hdr : HandshakeHdr}
    (hr : ValidAuthRespHandshake S P hst k j kEntry bEntry opkPk? dh4? ss_r recEntry hdr)
    (hMatch : matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk hdr s =
      true) :
    idealSessionSecrets P uEntry sessEntry.ekASk ss_s s =
      recvHandshakeSecrets P kEntry bEntry dh4? ss_r hdr := by
  rcases hKS with ⟨_, _, _, hPrins, hSpks, hOpks, _⟩
  rcases hs with ⟨_, _, _, hekPk, _, _, _, _, huMem, _, hsIkPk, _, hInitMem, hInitPk, hInitCt,
    hInitSs, _, _, _⟩
  rcases hr with ⟨hkMem, hbMem, _, _, _, hDec, hRecMem, hRecPk, hRecSk, hRecCt, _, hrOpkCases⟩
  unfold matchIdealAuthHandshake at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨⟨⟨⟨⟨hPowIkA, hPowIkB⟩, hPowSpk⟩, hOpkMatch⟩, hPowEk⟩, hPqEq⟩, hCtEq⟩
  have huIk := hPrins (u, uEntry) huMem
  have hkIk := hPrins (k.val, kEntry) hkMem
  rcases hSpks ((k.val, j.val), bEntry) hbMem with ⟨_, hbSpkPk, _⟩
  have hSsEq : ss_s = ss_r := by
    have hPkEq : recEntry.pqspkPk = initRec.pqspkPk := by
      rw [hRecPk, hInitPk]; exact hPqEq
    have hCtEq' : recEntry.kemCt = initRec.kemCt := by
      rw [hRecCt, hInitCt]; exact hCtEq
    have hPair : isAuthKemCorrPair1Key P initRec recEntry = false := by
      have h1 : hst.recvKemRecs.any (isAuthKemCorrPair1Key P initRec) = false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp hNoCorr initRec hInitMem)
      exact Bool.eq_false_iff.mpr (List.any_eq_false.mp h1 recEntry hRecMem)
    have hDecS : P.kemDecaps recEntry.pqspkSk recEntry.kemCt = some initRec.kemSs := by
      by_contra hNe
      have hT : isAuthKemCorrPair1Key P initRec recEntry = true := by
        unfold isAuthKemCorrPair1Key
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
          decide_eq_true_iff]
        exact ⟨⟨hPkEq, hCtEq'⟩, hNe⟩
      rw [hT] at hPair; cases hPair
    rw [hRecSk, hRecCt, hInitSs, hDec] at hDecS
    exact (Option.some.inj hDecS).symm
  have hIkAPow : P.pow8 hdr.ikAPk = P.pow8 (P.x25519Base uEntry.secIKA0) := by
    rw [hPowIkA, hsIkPk, huIk.2]
  have hEkPow : P.pow8 hdr.ekAPk = P.pow8 (P.x25519Base sessEntry.ekASk) := by
    rw [hPowEk, hekPk]
  have hDh1 : P.x25519 uEntry.secIKA0 s.peerSpkPk = P.x25519 bEntry.spkSk hdr.ikAPk := by
    have hSpkPow : P.pow8 s.peerSpkPk = P.pow8 (P.x25519Base bEntry.spkSk) := by
      rw [← hPowSpk, hbSpkPk]
    rw [x25519_comm_of_pow8_eq_auth P hP uEntry.secIKA0 bEntry.spkSk s.peerSpkPk hSpkPow]
    exact (hP.x25519_pow8_congr bEntry.spkSk hdr.ikAPk (P.x25519Base uEntry.secIKA0)
      (hP.pow8_base_len hdr.ikAPk uEntry.secIKA0 hIkAPow)
      (hP.x25519Base_len uEntry.secIKA0) hIkAPow).symm
  have hDh2 : P.x25519 sessEntry.ekASk s.peerIkPk = P.x25519 kEntry.secIKA0 hdr.ekAPk := by
    have hIkBPow : P.pow8 s.peerIkPk = P.pow8 (P.x25519Base kEntry.secIKA0) := by
      rw [← hPowIkB, hkIk.2]
    rw [x25519_comm_of_pow8_eq_auth P hP sessEntry.ekASk kEntry.secIKA0 s.peerIkPk hIkBPow]
    exact (hP.x25519_pow8_congr kEntry.secIKA0 hdr.ekAPk (P.x25519Base sessEntry.ekASk)
      (hP.pow8_base_len hdr.ekAPk sessEntry.ekASk hEkPow)
      (hP.x25519Base_len sessEntry.ekASk) hEkPow).symm
  have hDh3 : P.x25519 sessEntry.ekASk s.peerSpkPk = P.x25519 bEntry.spkSk hdr.ekAPk := by
    have hSpkPow : P.pow8 s.peerSpkPk = P.pow8 (P.x25519Base bEntry.spkSk) := by
      rw [← hPowSpk, hbSpkPk]
    rw [x25519_comm_of_pow8_eq_auth P hP sessEntry.ekASk bEntry.spkSk s.peerSpkPk hSpkPow]
    exact (hP.x25519_pow8_congr bEntry.spkSk hdr.ekAPk (P.x25519Base sessEntry.ekASk)
      (hP.pow8_base_len hdr.ekAPk sessEntry.ekASk hEkPow)
      (hP.x25519Base_len sessEntry.ekASk) hEkPow).symm
  unfold idealSessionSecrets recvHandshakeSecrets
  rcases hrOpkCases with ⟨hrOpkNone, hrDh4None⟩ | ⟨o, oEntry, hoMem, hrOpkSome, hrDh4Some⟩
  · rw [hrOpkNone] at hOpkMatch
    cases hsOpk : s.peerOpkPk? with
    | none => rw [hrDh4None, Option.map_none, hDh1, hDh2, hDh3, hSsEq]
    | some _ => rw [hsOpk] at hOpkMatch; nomatch hOpkMatch
  · rw [hrOpkSome] at hOpkMatch
    cases hsOpk : s.peerOpkPk? with
    | none => rw [hsOpk] at hOpkMatch; nomatch hOpkMatch
    | some sOpkPk =>
      rw [hsOpk] at hOpkMatch
      have hPowOpk : P.pow8 oEntry.opkPk = P.pow8 sOpkPk := beq_iff_eq.mp hOpkMatch
      have hoOpk := hOpks ((k.val, j.val, o), oEntry) hoMem
      have hOpkPowBase : P.pow8 sOpkPk = P.pow8 (P.x25519Base oEntry.opkSk) := by
        rw [← hPowOpk, hoOpk.2]
      have hDh4 : P.x25519 sessEntry.ekASk sOpkPk = P.x25519 oEntry.opkSk hdr.ekAPk := by
        rw [x25519_comm_of_pow8_eq_auth P hP sessEntry.ekASk oEntry.opkSk sOpkPk hOpkPowBase]
        exact (hP.x25519_pow8_congr oEntry.opkSk hdr.ekAPk (P.x25519Base sessEntry.ekASk)
          (hP.pow8_base_len hdr.ekAPk sessEntry.ekASk hEkPow)
          (hP.x25519Base_len sessEntry.ekASk) hEkPow).symm
      rw [hrDh4Some, Option.map_some, hDh1, hDh2, hDh3, hDh4, hSsEq]

/-! ## Hop statements -/

/-- One-key `.recvOPK` step coupling on `AuthSendLatchedState` under `CryptoWellFormedPrimitivesδ`
with bad event `badSendδ1Key`. -/
@[expose] def AuthRecvOPKδStmt1Key (S : Setup) : Prop :=
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    ∀ (maxRo : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
      (s35 s3 : AuthSendLatchedState S),
      AuthSendWinGuardedCoupledInv P s35 s3 →
      isAuthG3Abort P s3.hyb = false →
      s3.hyb.base.hasWonAuth = false →
      badSendδ1Key P maxRo s3 = false →
      s3.adv.advRoLog.length ≤ maxRo →
      s3.adv.respRecs.length ≤ S.N_sess_tot →
      RelProbUpToBad
        (fun y35 y3 =>
          (y35.1 = y3.1 ∧ AuthSendWinGuardedCoupledInv P y35.2 y3.2) ∨
          (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
        (fun y3 => badSendδ1Key P maxRo y3.2)
        ((pqxdhAuthSendLatchedStageImpl1Key .g3_5 S P (.recvOPK k j o msg)).run s35)
        ((pqxdhAuthSendLatchedStageImpl1Key .g3 S P (.recvOPK k j o msg)).run s3)

/-- One-key `.recvNoOPK` step coupling on `AuthSendLatchedState` under
`CryptoWellFormedPrimitivesδ` with bad event `badSendδ1Key`. -/
@[expose] def AuthRecvNoOPKδStmt1Key (S : Setup) : Prop :=
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    ∀ (maxRo : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
      (s35 s3 : AuthSendLatchedState S),
      AuthSendWinGuardedCoupledInv P s35 s3 →
      isAuthG3Abort P s3.hyb = false →
      s3.hyb.base.hasWonAuth = false →
      badSendδ1Key P maxRo s3 = false →
      s3.adv.advRoLog.length ≤ maxRo →
      s3.adv.respRecs.length ≤ S.N_sess_tot →
      RelProbUpToBad
        (fun y35 y3 =>
          (y35.1 = y3.1 ∧ AuthSendWinGuardedCoupledInv P y35.2 y3.2) ∨
          (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
        (fun y3 => badSendδ1Key P maxRo y3.2)
        ((pqxdhAuthSendLatchedStageImpl1Key .g3_5 S P (.recvNoOPK k j l msg)).run s35)
        ((pqxdhAuthSendLatchedStageImpl1Key .g3 S P (.recvNoOPK k j l msg)).run s3)

/-- Monotonicity of `hasBadAuthKemCorr1Key` along one-key `.g3` send-latched steps. -/
@[expose] def AuthCorrMonoStmt1Key (S : Setup) : Prop :=
  ∀ (P : Primitives) (q : AuthQuery S) (s : AuthSendLatchedState S),
    hasBadAuthKemCorr1Key P s.hyb = true →
    ∀ y ∈ support ((pqxdhAuthSendLatchedStageImpl1Key .g3 S P q).run s),
      hasBadAuthKemCorr1Key P y.2.hyb = true

/-- One-key `G3 → G3.5_send` cutoff bound with `badAuthFgDh3Any` and `hasBadAuthKemCorr1Key`. -/
@[expose] def AuthCutoffδStmt1Key (S : Setup) : Prop :=
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    ∀ (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      |authFixedAdvG3_1Key S P A.1 - authFixedAdvG3_5_1Key S P A.1| ≤
        2 * (𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
          pure (badAuthFgDh3Any P b.q_ro x.2.2)] {true}).toReal +
        2 * (S.N_send_tot : ℝ) * (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 250 +
        2 * (𝒟[runAuthSendLatchedSim1Key .g3 S P A.1 >>= fun x =>
          pure (hasBadAuthKemCorr1Key P x.2.2.hyb)] {true}).toReal

/-- Derivation of `AuthCutoffδStmt1Key` from the `.recvOPK`/`.recvNoOPK` couplings and bad-event
monotonicity. -/
@[expose] def AuthCutoffGlueStmt1Key (S : Setup) : Prop :=
  AuthRecvOPKδStmt1Key S → AuthRecvNoOPKδStmt1Key S → AuthCorrMonoStmt1Key S → AuthCutoffδStmt1Key S

/-- Transfer of `hasBadAuthKemCorr1Key` in `runAuthSendLatchedSim1Key .g3` to `hasBadKemCorrRecords`
in `runAuthShCrSim1Key`. -/
@[expose] def AuthCorrTransferStmt1Key (S : Setup) : Prop :=
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    ∀ (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      (𝒟[runAuthSendLatchedSim1Key .g3 S P A.1 >>= fun x =>
          pure (hasBadAuthKemCorr1Key P x.2.2.hyb)] {true}).toReal ≤
        (𝒟[runAuthShCrSim1Key S P A.1 >>= fun x =>
          pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal

/-- Per-index reduction from the KEM correctness bad event in `runAuthShCrSim1Key` to
`kemCorrExpProb`. -/
@[expose] def AuthCorrAtStmt1Key (S : Setup) : Prop :=
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    ∀ (A : AuthAdversary S) (idx : ℕ), idx < S.N_spk_tot * S.N_send_tot →
      ∃ choosePk : Bytes → Bytes → ProbComp Bytes,
        (𝒟[runAuthShCrSim1Key S P A >>= fun x =>
            pure (hasBadKemCorrRecordsAt S P idx x.2.2.initKemRecs x.2.2.recvKemRecs)]
          {true}).toReal ≤
          (𝒟[kemCorrExpProb P choosePk] {true}).toReal

/-- Union bound of `N_spk_tot * N_send_tot * δ` on `hasBadKemCorrRecords` in `runAuthShCrSim1Key`. -/
theorem prob_hasBadKemCorrRecords_auth_le1Key (S : Setup) (hAt : AuthCorrAtStmt1Key S)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (δ : ℝ) (hδ : KemDeltaCorrectReal P δ)
    (A : AuthAdversary S) :
    (𝒟[runAuthShCrSim1Key S P A >>= fun x =>
        pure (hasBadKemCorrRecords S P x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal ≤
      (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * δ := by
  have hU := _root_.SignalPqxdh.Security.toReal_any_range_le_sum (runAuthShCrSim1Key S P A)
    (S.N_spk_tot * S.N_send_tot)
    (fun idx x => hasBadKemCorrRecordsAt S P idx x.2.2.initKemRecs x.2.2.recvKemRecs)
  refine le_trans hU ?_
  calc (∑ k ∈ Finset.range (S.N_spk_tot * S.N_send_tot),
        (𝒟[runAuthShCrSim1Key S P A >>= fun x =>
          pure (hasBadKemCorrRecordsAt S P k x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal)
      ≤ ∑ _k ∈ Finset.range (S.N_spk_tot * S.N_send_tot), δ := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        obtain ⟨choosePk, hC⟩ := hAt P hP A k (Finset.mem_range.mp hk)
        exact le_trans hC (kemCorrExpProb_le P δ hδ choosePk)
    _ = (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * δ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end Proofs.SignalPqxdh.Security.PqxdhDelta
