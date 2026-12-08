/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# `Auth.ck` Query/Response Wire Bounds (`AuthCkSimBase4`, `#17`)

Untrusted proof module (`std3` axioms only). Decomposes `AuthQuery` bit-lengths into `ValCk`
(`authQ_valCk`) and bounds `AuthResponse` wire bit-lengths (`rdec_encode_len_of_bound3`,
`rdec_encode_len_of_bound`, `ck_ro_rdec_encode_len_le`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (PB Ty)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authRT)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (BLen LN ParamAuthSide TyCk ValCk
  ValCkShift baseCkBot ckM0 ckM0_bounds tyCkBot tyCkNormSt tyCkStepStB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4a0 (ckBundleShp ckHdrShp ckQShp
  ckRecvQShp ckRespBoundOf ckSendQShp)

noncomputable section CapsAndWireBounds

set_option linter.unusedSimpArgs false

/-! ## §4. Query Encoding `ValCk` Decomposition & Response Wire-Length Bound -/

theorem authQ_valCk {S : Setup} {b : QueryBudget} {w n q_cap Mst : ℕ} (hs : ParamAuthSide S b w n)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ q_cap) :
    let H := avlHeightCap (AuthKindFuels.ofBudget S b).K_cap
    ∃ L1 L2 L3 L4, L1 + L2 + L3 + L4 ≤ q_cap / 9 ∧
      ValCk L1 L2 L3 L4 (ckM0 b) Mst H (q_cap / 9) (authCodec S).Q (ckQShp S) ((authCodec S).qenc t) := by
  intro H
  obtain ⟨_, hId, hRecv, hOpk, hNoOpk, hSOpk, hSNoOpk, _⟩ := ckM0_bounds hs
  have finOk : ∀ {N : ℕ} (u : Fin N), N ≤ ckM0 b →
      ValCk 0 0 0 0 (ckM0 b) Mst H (q_cap / 9) .nat LN.lit0 u.val := fun u hN => by
    change u.val ≤ (LN.lit0).eval (ckM0 b) Mst H (q_cap / 9) + 0
    have := u.isLt; dsimp only [LN.lit0, LN.eval]; omega
  have henc : (BitCodec.encode t).length ≤ q_cap := ht
  cases t with
  | initPrin u => exact ⟨0, 0, 0, 0, Nat.zero_le _, finOk u hId⟩
  | corruptIK u => exact ⟨0, 0, 0, 0, Nat.zero_le _, finOk u hId⟩
  | genSPK u j => exact ⟨0, 0, 0, 0, Nat.zero_le _, finOk u hId, finOk j hRecv⟩
  | genOPK u j o => exact ⟨0, 0, 0, 0, Nat.zero_le _, finOk u hId, finOk j hRecv, finOk o hOpk⟩
  | sendOPK u i bu m0 m1 =>
      have hq : BitCodec.encode (AuthQuery.sendOPK u i bu m0 m1) =
          BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
            BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1 := rfl
      have hbu : BitCodec.encode bu = BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++
          BitCodec.encode bu.spkB ++ BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++
          BitCodec.encode bu.pqspkId ++ BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig := rfl
      rw [hq, hbu] at henc; simp only [List.length_append] at henc
      have := bytes_encode_length bu.ikB; have := bytes_encode_length bu.spkB
      have := bytes_encode_length bu.spkSig; have := bytes_encode_length bu.pqspkB
      have := bytes_encode_length bu.pqspkSig; have := bytes_encode_length m0
      have := bytes_encode_length m1
      have hopk : match bu.opkB? with | none => True | some (_, ob) => ob.length ≤ q_cap / 9 := by
        rcases hop : bu.opkB? with _ | ⟨oid, ob⟩; · trivial
        have ho : BitCodec.encode (some (oid, ob)) = true :: (BitCodec.encode oid ++ BitCodec.encode ob) := rfl
        rw [hop, ho] at henc; simp only [List.length_cons, List.length_append] at henc
        have := bytes_encode_length ob; omega
      refine ⟨bu.ikB.length, bu.spkB.length, m0.length, m1.length, by omega, ?_⟩
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, ReductionDsl.bundleV, ckQShp, ckSendQShp,
        ckBundleShp, ValCk, ValCkShift]
      refine ⟨finOk u hId, finOk i hSOpk, ⟨?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩
      · simp [BLen.eval]
      · simp [BLen.eval]
      · simp [BLen.eval]; omega
      · rcases hop : bu.opkB? with _ | ⟨_, ob⟩; · trivial
        · rw [hop] at hopk; dsimp only at hopk
          dsimp only [ReductionDsl.PU32, PB, ValCkShift, ValCk, BLen.eval]
          exact ⟨rfl, by omega⟩
      · simp [BLen.eval]; omega
      · simp [BLen.eval]; omega
      · simp [BLen.eval]
      · simp [BLen.eval]
  | sendNoOPK u i bu m0 m1 =>
      have hq : BitCodec.encode (AuthQuery.sendNoOPK u i bu m0 m1) =
          BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i ++
            BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1 := rfl
      have hbu : BitCodec.encode bu = BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++
          BitCodec.encode bu.spkB ++ BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++
          BitCodec.encode bu.pqspkId ++ BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig := rfl
      rw [hq, hbu] at henc; simp only [List.length_append] at henc
      have := bytes_encode_length bu.ikB; have := bytes_encode_length bu.spkB
      have := bytes_encode_length bu.spkSig; have := bytes_encode_length bu.pqspkB
      have := bytes_encode_length bu.pqspkSig; have := bytes_encode_length m0
      have := bytes_encode_length m1
      have hopk : match bu.opkB? with | none => True | some (_, ob) => ob.length ≤ q_cap / 9 := by
        rcases hop : bu.opkB? with _ | ⟨oid, ob⟩; · trivial
        have ho : BitCodec.encode (some (oid, ob)) = true :: (BitCodec.encode oid ++ BitCodec.encode ob) := rfl
        rw [hop, ho] at henc; simp only [List.length_cons, List.length_append] at henc
        have := bytes_encode_length ob; omega
      refine ⟨bu.ikB.length, bu.spkB.length, m0.length, m1.length, by omega, ?_⟩
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, ReductionDsl.bundleV, ckQShp, ckSendQShp,
        ckBundleShp, ValCk, ValCkShift]
      refine ⟨finOk u hId, finOk i hSNoOpk, ⟨?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩
      · simp [BLen.eval]
      · simp [BLen.eval]
      · simp [BLen.eval]; omega
      · rcases hop : bu.opkB? with _ | ⟨_, ob⟩; · trivial
        · rw [hop] at hopk; dsimp only at hopk
          dsimp only [ReductionDsl.PU32, PB, ValCkShift, ValCk, BLen.eval]
          exact ⟨rfl, by omega⟩
      · simp [BLen.eval]; omega
      · simp [BLen.eval]; omega
      · simp [BLen.eval]
      · simp [BLen.eval]
  | recvOPK u j o msg =>
      have hq : BitCodec.encode (AuthQuery.recvOPK u j o msg) =
          BitCodec.encode (6 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j ++
            BitCodec.encode o ++ (BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
              BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
              BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt ++
              BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
              BitCodec.encode msg.aeadCt) := rfl
      rw [hq] at henc; simp only [List.length_append] at henc
      have := bytes_encode_length msg.hdr.ikAPk; have := bytes_encode_length msg.hdr.ekAPk
      have := bytes_encode_length msg.hdr.kemCt; have := bytes_encode_length msg.ephAPk
      have := bytes_encode_length msg.pqRatchetMsg; have := bytes_encode_length msg.aeadCt
      refine ⟨msg.hdr.ikAPk.length, msg.ephAPk.length, msg.pqRatchetMsg.length, msg.aeadCt.length, by omega, ?_⟩
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, SignalPqxdh.Costed.preKeyMsgV,
        ReductionDsl.hdrV, ckQShp, ckRecvQShp, ckHdrShp, ValCk, ValCkShift]
      refine ⟨finOk u hId, finOk j hRecv, finOk o hOpk,
        ⟨by simp [BLen.eval], by simp [BLen.eval]; omega, rfl,
          by rcases msg.hdr.opkId? with _ | _ <;> [trivial; rfl], rfl, by simp [BLen.eval]; omega⟩,
        by simp [BLen.eval], by simp [BLen.eval], by simp [BLen.eval]⟩
  | recvNoOPK u j l msg =>
      have hq : BitCodec.encode (AuthQuery.recvNoOPK u j l msg) =
          BitCodec.encode (7 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j ++
            BitCodec.encode l ++ (BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
              BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
              BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt ++
              BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
              BitCodec.encode msg.aeadCt) := rfl
      rw [hq] at henc; simp only [List.length_append] at henc
      have := bytes_encode_length msg.hdr.ikAPk; have := bytes_encode_length msg.hdr.ekAPk
      have := bytes_encode_length msg.hdr.kemCt; have := bytes_encode_length msg.ephAPk
      have := bytes_encode_length msg.pqRatchetMsg; have := bytes_encode_length msg.aeadCt
      refine ⟨msg.hdr.ikAPk.length, msg.ephAPk.length, msg.pqRatchetMsg.length, msg.aeadCt.length, by omega, ?_⟩
      dsimp only [authCodec, SignalPqxdh.Costed.authQenc, SignalPqxdh.Costed.preKeyMsgV,
        ReductionDsl.hdrV, ckQShp, ckRecvQShp, ckHdrShp, ValCk, ValCkShift]
      refine ⟨finOk u hId, finOk j hRecv, finOk l hNoOpk,
        ⟨by simp [BLen.eval], by simp [BLen.eval]; omega, rfl,
          by rcases msg.hdr.opkId? with _ | _ <;> [trivial; rfl], rfl, by simp [BLen.eval]; omega⟩,
        by simp [BLen.eval], by simp [BLen.eval], by simp [BLen.eval]⟩
  | roQuery sec =>
      have hq : BitCodec.encode (AuthQuery.roQuery (S := S) sec) =
          BitCodec.encode (8 : ℕ) ++ BitCodec.encode sec := rfl
      rw [hq, List.length_append, bytes_encode_length] at henc
      exact ⟨sec.length, 0, 0, 0, by omega,
        by simp [authCodec, SignalPqxdh.Costed.authQenc, ckQShp, ValCk, ValCkShift, BLen.eval]⟩
  | roRootQuery rk dh =>
      have hq : BitCodec.encode (AuthQuery.roRootQuery (S := S) rk dh) =
          BitCodec.encode (9 : ℕ) ++ BitCodec.encode rk ++ BitCodec.encode dh := rfl
      rw [hq, List.length_append, List.length_append, bytes_encode_length, bytes_encode_length] at henc
      exact ⟨rk.length, dh.length, 0, 0, by omega,
        by simp [authCodec, SignalPqxdh.Costed.authQenc, ckQShp, ValCk, ValCkShift, BLen.eval]⟩
  | revealDhSecrets => exact ⟨0, 0, 0, 0, Nat.zero_le _, trivial⟩
  | registerKey sk =>
      have hq : BitCodec.encode (AuthQuery.registerKey (S := S) sk) =
          BitCodec.encode (11 : ℕ) ++ BitCodec.encode sk := rfl
      rw [hq, List.length_append, bytes_encode_length] at henc
      exact ⟨sk.length, 0, 0, 0, by omega,
        by simp [authCodec, SignalPqxdh.Costed.authQenc, ckQShp, ValCk, ValCkShift, BLen.eval]⟩

@[expose] def ckRespBoundOf3 (B_sm B_lg B_ro : ℕ) : TyCk authRT :=
  ((), ((.const B_sm, .const B_sm), (.const B_sm, ((.const B_sm, .const B_sm),
    (tyCkBot (.const B_sm) LN.stBase _,
      ((tyCkBot (.const B_sm) LN.stBase _, (.const B_sm, (.const B_lg, .const B_lg))),
        ((tyCkBot (.const B_sm) LN.stBase _,
          (.const B_sm, (.const B_sm,
            (tyCkBot (.const B_sm) LN.stBase _, (.const B_sm, (.const B_lg, .const B_lg)))))),
          ((), ((tyCkBot (.const B_sm) LN.stBase _, (.const B_sm, (.const B_sm, .const B_lg))),
            (tyCkBot (.const B_ro) LN.stBase _,
              ((.const B_ro, .const B_ro), tyCkBot (.const B_sm) LN.stBase _)))))))))))

abbrev ckRespRoBound : TyCk authRT := ckRespBoundOf3 0 0 32

theorem ckRespRoBound_norm : tyCkNormSt authRT ckRespRoBound = ckRespRoBound := by kernel_rfl
theorem ckRespRoBound_stepSt :
    tyCkStepStB authRT ckRespRoBound (tyCkNormSt authRT ckRespRoBound) = true := by kernel_rfl

private theorem tagLen_le_12 (k : ℕ) (hk : k ≤ 11) : (BitCodec.encode k).length ≤ 12 := by
  have h1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
  omega

private theorem rdec_len_v4 {S : Setup} (q : AuthQuery S)
    {v4 : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.preKeyBundleTy).denote}
    {B_sm B_lg B_ro M0 Mst H Lq : ℕ}
    (hb : ValCk 0 0 0 0 M0 Mst H Lq _ (tyCkBot (.const B_sm) LN.stBase _) v4) :
    (BitCodec.encode ((authCodec S).rdec q (.inr (.inr (.inr (.inr (.inl v4))))))).length ≤
      max (81 * B_sm + 18 * B_lg + 500) (27 * B_ro + 200) := by
  have u32Len : ∀ x : UInt32, (BitCodec.encode x).length = 32 := fun _ => rfl
  rcases v4 with ⟨ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig⟩
  dsimp only [ValCk, ValCkShift, tyCkBot, baseCkBot, BLen.const, BLen.eval, Nat.zero_mul] at hb
  have ht := tagLen_le_12 4 (by decide)
  have := bytes_encode_length ik; have := bytes_encode_length spk
  have := bytes_encode_length ssig; have := bytes_encode_length pqpk
  have := bytes_encode_length pqsig
  have hop : (BitCodec.encode (ReductionDsl.bundleOfV (ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig)).opkB?).length ≤
      9 * B_sm + 200 := by
    rcases opk? with _ | ⟨oid, ob⟩
    · change [false].length ≤ _; simp
    · have hob : ob.length ≤ B_sm := by
        have h0 := hb.2.2.2.2.1.2
        dsimp only [ValCkShift, BLen.const, BLen.eval] at h0; omega
      have := bytes_encode_length ob
      change (true :: (BitCodec.encode oid ++ BitCodec.encode ob)).length ≤ _
      simp only [List.length_cons, List.length_append, u32Len]; omega
  change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode sid ++
    BitCodec.encode spk ++ BitCodec.encode ssig ++
    BitCodec.encode (ReductionDsl.bundleOfV (ik, sid, spk, ssig, opk?, pqid, pqpk, pqsig)).opkB? ++
    BitCodec.encode pqid ++ BitCodec.encode pqpk ++ BitCodec.encode pqsig)).length ≤ _
  simp only [List.length_append, u32Len]; omega

private theorem rdec_len_v5 {S : Setup} (q : AuthQuery S)
    {v5 : (_root_.SignalPqxdh.Costed.preKeyMsgT).denote}
    {B_sm B_lg B_ro M0 Mst H Lq : ℕ}
    (hb : ValCk 0 0 0 0 M0 Mst H Lq _ (tyCkBot (.const B_sm) LN.stBase _, (.const B_sm, (.const B_lg, .const B_lg))) v5) :
    (BitCodec.encode ((authCodec S).rdec q (.inr (.inr (.inr (.inr (.inr (.inl v5)))))))).length ≤
      max (81 * B_sm + 18 * B_lg + 500) (27 * B_ro + 200) := by
  have u32Len : ∀ x : UInt32, (BitCodec.encode x).length = 32 := fun _ => rfl
  rcases v5 with ⟨⟨ik, ek, sid, oid?, pqid, kct⟩, eph, pqm, act⟩
  dsimp only [ValCk, ValCkShift, tyCkBot, baseCkBot, BLen.const, BLen.eval, Nat.zero_mul] at hb
  have ht := tagLen_le_12 5 (by decide)
  have := bytes_encode_length ik; have := bytes_encode_length ek
  have := bytes_encode_length kct; have := bytes_encode_length eph
  have := bytes_encode_length pqm; have := bytes_encode_length act
  have ho : (BitCodec.encode oid?).length ≤ 33 := by
    rcases oid? with _ | oid; · decide
    · change (true :: BitCodec.encode oid).length ≤ _; simp [u32Len]
  change (BitCodec.encode (5 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode ek ++
    BitCodec.encode sid ++ BitCodec.encode oid? ++ BitCodec.encode pqid ++
    BitCodec.encode kct ++ BitCodec.encode eph ++ BitCodec.encode pqm ++
    BitCodec.encode act)).length ≤ _
  simp only [List.length_append, u32Len]; omega

private theorem rdec_len_v6 {S : Setup} (q : AuthQuery S)
    {v6 : (Ty.prod (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty))
      (.prod (PB 32) (.prod (PB 32) _root_.SignalPqxdh.Costed.preKeyMsgT))).denote}
    {B_sm B_lg B_ro M0 Mst H Lq : ℕ}
    (hb : ValCk 0 0 0 0 M0 Mst H Lq _
      (tyCkBot (.const B_sm) LN.stBase _,
        (.const B_sm, (.const B_sm,
          (tyCkBot (.const B_sm) LN.stBase _, (.const B_sm, (.const B_lg, .const B_lg)))))) v6) :
    (BitCodec.encode ((authCodec S).rdec q (.inr (.inr (.inr (.inr (.inr (.inr (.inl v6))))))))).length ≤
      max (81 * B_sm + 18 * B_lg + 500) (27 * B_ro + 200) := by
  have u32Len : ∀ x : UInt32, (BitCodec.encode x).length = 32 := fun _ => rfl
  rcases v6 with ⟨⟨dk1, dk2, dk3⟩, a1, a2, ⟨ik, ek, sid, oid?, pqid, kct⟩, eph, pqm, act⟩
  dsimp only [ValCk, ValCkShift, tyCkBot, baseCkBot, BLen.const, BLen.eval, Nat.zero_mul] at hb
  have ht := tagLen_le_12 6 (by decide)
  have := bytes_encode_length dk1; have := bytes_encode_length dk2; have := bytes_encode_length dk3
  have := bytes_encode_length a1; have := bytes_encode_length a2
  have := bytes_encode_length ik; have := bytes_encode_length ek
  have := bytes_encode_length kct; have := bytes_encode_length eph
  have := bytes_encode_length pqm; have := bytes_encode_length act
  have ho : (BitCodec.encode oid?).length ≤ 33 := by
    rcases oid? with _ | oid; · decide
    · change (true :: BitCodec.encode oid).length ≤ _; simp [u32Len]
  change (BitCodec.encode (6 : ℕ) ++
    (BitCodec.encode dk1 ++ BitCodec.encode dk2 ++ BitCodec.encode dk3) ++
    BitCodec.encode a1 ++ BitCodec.encode a2 ++
    ((BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode sid ++
      BitCodec.encode oid? ++ BitCodec.encode pqid ++ BitCodec.encode kct) ++
      BitCodec.encode eph ++ BitCodec.encode pqm ++ BitCodec.encode act)).length ≤ _
  simp only [List.length_append, u32Len]; omega

-- Discharges parameterized response bit-encoding length across all 12 `AuthResponse` constructors.
theorem rdec_encode_len_of_bound3 {S : Setup} (q : AuthQuery S) {r : authRT.denote}
    {B_sm B_lg B_ro M0 Mst H Lq : ℕ} (hno : NoDhSecretsAuth r)
    (hb : ValCk 0 0 0 0 M0 Mst H Lq authRT (ckRespBoundOf3 B_sm B_lg B_ro) r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤
      max (81 * B_sm + 18 * B_lg + 500) (27 * B_ro + 200) := by
  rcases r with u0 | ⟨a, b⟩ | pk | ⟨a, b⟩ | v4 | v5 | v6 | u7 | v8 | ⟨d1, d2, d3⟩ | ⟨a, b⟩ | dh
  · have ht := tagLen_le_12 0 (by decide)
    change (BitCodec.encode (0 : ℕ)).length ≤ _; omega
  · dsimp only [ValCk, ckRespBoundOf3, ValCkShift, BLen.const, BLen.eval, Nat.zero_mul] at hb
    have ht := tagLen_le_12 1 (by decide)
    have := bytes_encode_length a; have := bytes_encode_length b
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
    simp only [List.length_append]; omega
  · dsimp only [ValCk, ckRespBoundOf3, ValCkShift, BLen.const, BLen.eval, Nat.zero_mul] at hb
    have ht := tagLen_le_12 2 (by decide)
    have := bytes_encode_length pk
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk).length ≤ _
    simp only [List.length_append]; omega
  · dsimp only [ValCk, ckRespBoundOf3, ValCkShift, BLen.const, BLen.eval, Nat.zero_mul] at hb
    have ht := tagLen_le_12 3 (by decide)
    have := bytes_encode_length a; have := bytes_encode_length b
    change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
    simp only [List.length_append]; omega
  · exact rdec_len_v4 q hb
  · exact rdec_len_v5 q hb
  · exact rdec_len_v6 q hb
  · have ht := tagLen_le_12 7 (by decide)
    change (BitCodec.encode (7 : ℕ)).length ≤ _; omega
  · rcases v8 with ⟨⟨dk1, dk2, dk3⟩, a1, a2, pt⟩
    dsimp only [ValCk, ckRespBoundOf3, ValCkShift, tyCkBot, baseCkBot, BLen.const, BLen.eval, Nat.zero_mul] at hb
    have ht := tagLen_le_12 8 (by decide)
    have := bytes_encode_length dk1; have := bytes_encode_length dk2; have := bytes_encode_length dk3
    have := bytes_encode_length a1; have := bytes_encode_length a2; have := bytes_encode_length pt
    change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode dk1 ++ BitCodec.encode dk2 ++ BitCodec.encode dk3) ++
      BitCodec.encode a1 ++ BitCodec.encode a2 ++ BitCodec.encode pt).length ≤ _
    simp only [List.length_append]; omega
  · dsimp only [ValCk, ckRespBoundOf3, ValCkShift, tyCkBot, baseCkBot, BLen.const, BLen.eval, Nat.zero_mul] at hb
    have ht := tagLen_le_12 9 (by decide)
    have := bytes_encode_length d1; have := bytes_encode_length d2; have := bytes_encode_length d3
    change (BitCodec.encode (9 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3)).length ≤ _
    simp only [List.length_append]; omega
  · dsimp only [ValCk, ckRespBoundOf3, ValCkShift, BLen.const, BLen.eval, Nat.zero_mul] at hb
    have ht := tagLen_le_12 10 (by decide)
    have := bytes_encode_length a; have := bytes_encode_length b
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ _
    simp only [List.length_append]; omega
  · exact hno.elim

theorem rdec_encode_len_of_bound {S : Setup} (q : AuthQuery S) {r : authRT.denote}
    {B_sm B_lg M0 Mst H Lq : ℕ} (hno : NoDhSecretsAuth r)
    (hb : ValCk 0 0 0 0 M0 Mst H Lq authRT (ckRespBoundOf B_sm B_lg) r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 81 * B_sm + 18 * B_lg + 2000 := by
  have h0 := rdec_encode_len_of_bound3 (B_sm := B_sm) (B_lg := B_lg) (B_ro := B_sm) q hno hb
  omega

theorem ck_ro_rdec_encode_len_le {S : Setup} (q : AuthQuery S) {r : authRT.denote}
    {M0 Mst H Lq : ℕ} (hno : NoDhSecretsAuth r)
    (hb : ValCk 0 0 0 0 M0 Mst H Lq authRT ckRespRoBound r) :
    (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 3000 :=
  le_trans (rdec_encode_len_of_bound3 q hno hb) (by decide)

end CapsAndWireBounds

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase4
