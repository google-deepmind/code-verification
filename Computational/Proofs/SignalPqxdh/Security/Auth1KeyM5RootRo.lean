/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Base -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDhC
import Computational.Proofs.SignalPqxdh.Security.RoKemHopA
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Audit M5 `G3.5_send → G3.6_send` (`RootKdfRO` on ideal send sessions)

Proves `authM5_hop_G3_5_G3_6_le`: replacing `evalRootKdfOrRo` with fresh uniform `(rk1, ck1_0)`
on ideal send sessions (and routing Type (a) recvs to `(s.rk1, s.ck1_0)` and Type (b1) recvs to
`idealRootCache (s.sid, dhRatchet)`) loses at most `2 * N_send_tot * (q_roRoot + N_sess_tot) / 2^256`.

Because Audit M5 persists `rootRoCache'` even on rejected `send*`/`recv*` queries, the bad event
`cacheHasRk rkStar rootRoCache` is directly monotonic without any side-tracking list.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## `sampleBytes32` collision bound (self-contained, reused by `Auth1KeyM5BadRootRecv`) -/

@[expose] def cacheHasRkM5 (rkStar : Bytes)
    (c : List ((Bytes × Bytes) × (Bytes × Bytes))) : Bool :=
  c.any (fun (inp, _) => inp.1 == rkStar)

@[expose] def filterOutRkM5 (rkStar : Bytes)
    (c : List ((Bytes × Bytes) × (Bytes × Bytes))) : List ((Bytes × Bytes) × (Bytes × Bytes)) :=
  c.filter (fun (inp, _) => inp.1 != rkStar)

private def bytesToWord256NatM5 : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesToWord256NatM5 bs

private def encodeLEBytesM5 : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat (x % 256) :: encodeLEBytesM5 n (x / 256)

private theorem bytesToWord256NatM5_encodeLEBytesM5 : ∀ (n x : Nat), x < 256 ^ n →
    bytesToWord256NatM5 (encodeLEBytesM5 n x) = x
  | 0, x, hx => by simp at hx; simp [encodeLEBytesM5, bytesToWord256NatM5, hx]
  | n + 1, x, hx => by
    simp only [encodeLEBytesM5, bytesToWord256NatM5]
    have hdiv : x / 256 < 256 ^ n := by rw [pow_succ'] at hx; omega
    rw [bytesToWord256NatM5_encodeLEBytesM5 n (x / 256) hdiv]
    have hmod : (UInt8.ofNat (x % 256)).toNat = x % 256 := by simp
    omega

private theorem word256ToBytes_eq_encodeLEBytesM5 (w : BitVec 256) :
    word256ToBytes w = encodeLEBytesM5 32 w.toNat := by
  unfold word256ToBytes
  have hgen : ∀ (k x : Nat),
      List.ofFn (fun (i : Fin k) => UInt8.ofNat ((x >>> (8 * i.val)) % 256)) =
        encodeLEBytesM5 k x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [List.ofFn_succ]
      simp only [encodeLEBytesM5, Fin.val_zero, Nat.mul_zero, Nat.shiftRight_zero]
      congr 1
      rw [← ih (x / 256)]
      congr 1; funext i
      simp only [Fin.val_succ, Nat.shiftRight_eq_div_pow]
      rw [Nat.div_div_eq_div_mul]
      have hpow : 256 * 2 ^ (8 * i.val) = 2 ^ (8 * (i.val + 1)) := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; ring
      rw [hpow]
  exact hgen 32 w.toNat

theorem word256ToBytes_injectiveM5 : Function.Injective word256ToBytes := by
  intro w1 w2 h
  rw [word256ToBytes_eq_encodeLEBytesM5, word256ToBytes_eq_encodeLEBytesM5] at h
  have h1 := bytesToWord256NatM5_encodeLEBytesM5 32 w1.toNat (by have := w1.isLt; simpa using this)
  have h2 := bytesToWord256NatM5_encodeLEBytesM5 32 w2.toNat (by have := w2.isLt; simpa using this)
  apply BitVec.eq_of_toNat_eq
  rw [← h1, ← h2, h]

theorem evalDist_sampleBytes32_beq_leM5 (target : Bytes) :
    𝒟[sampleBytes32 >>= fun rk => pure (target == rk)] {true} ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
  unfold sampleBytes32
  have hmap : ((word256ToBytes <$> ($ᵗ BitVec 256)) >>= fun rk => pure (target == rk)) =
      (fun x : BitVec 256 => target == word256ToBytes x) <$> ($ᵗ BitVec 256) := by
    simp [map_eq_bind_pure_comp]
  rw [hmap, evalDist_map ($ᵗ BitVec 256) Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton true),
    SampleableType.evalDist_bitVec]
  have hpre : ((fun x : BitVec 256 => target == word256ToBytes x) ⁻¹' {true}) =
      {x : BitVec 256 | target == word256ToBytes x} := by ext x; simp
  rw [hpre, ProbabilityTheory.uniformOn_univ_apply_setOf]
  have hcard : (Finset.filter (fun x : BitVec 256 =>
      (target == word256ToBytes x) = true) Finset.univ).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at ha hb
    exact word256ToBytes_injectiveM5 (ha.symm.trans hb)
  have hinv : (1 : ℝ≥0∞) / (Fintype.card (BitVec 256) : ℝ≥0∞) =
      ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
    rw [Fintype.card_bitVec, div_eq_mul_inv, one_mul, one_div,
      ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
    simp; norm_num
  rw [← hinv]
  exact ENNReal.div_le_div_right (by exact_mod_cast hcard) _

theorem evalDist_sampleBytes32_any_leM5 :
    ∀ (L : List Bytes),
      𝒟[sampleBytes32 >>= fun rk => pure (L.any (fun x => x == rk))] {true} ≤
        (L.length : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256)
  | [] => by simp
  | t :: ts => by
    have h_le :
        𝒟[sampleBytes32 >>= fun rk => pure ((t :: ts).any (fun x => x == rk))] {true} ≤
        𝒟[sampleBytes32 >>= fun rk => pure (t == rk)] {true} +
        𝒟[sampleBytes32 >>= fun rk => pure (ts.any (fun x => x == rk))] {true} := by
      rw [evalDist_bind_true_eq_probExpect, evalDist_bind_true_eq_probExpect,
          evalDist_bind_true_eq_probExpect]
      let _ : MeasurableSpace Bytes := ⊤
      have _ : DiscreteMeasurableSpace Bytes := ⟨fun _ => trivial⟩
      unfold probExpect
      rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete]
      apply MeasureTheory.lintegral_mono; intro rk
      simp only [List.any_cons]
      cases (t == rk) <;> simp
    calc 𝒟[sampleBytes32 >>= fun rk => pure ((t :: ts).any (fun x => x == rk))] {true}
        ≤ 𝒟[sampleBytes32 >>= fun rk => pure (t == rk)] {true} +
          𝒟[sampleBytes32 >>= fun rk => pure (ts.any (fun x => x == rk))] {true} := h_le
      _ ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ 256) +
          (ts.length : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) :=
        add_le_add (evalDist_sampleBytes32_beq_leM5 t) (evalDist_sampleBytes32_any_leM5 ts)
      _ = ((t :: ts).length : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

theorem evalDist_sampleBytes32_cacheHasRkM5_le
    (cache : List ((Bytes × Bytes) × (Bytes × Bytes))) :
    𝒟[sampleBytes32 >>= fun rk => pure (cacheHasRkM5 rk cache)] {true} ≤
      (cache.length : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
  have heq : (sampleBytes32 >>= fun rk => pure (cacheHasRkM5 rk cache)) =
      (sampleBytes32 >>= fun rk => pure ((cache.map (fun e => e.1.1)).any (fun x => x == rk))) := by
    congr 1; funext rk; congr 1
    unfold cacheHasRkM5; rw [List.any_map]; rfl
  rw [heq]
  simpa using evalDist_sampleBytes32_any_leM5 (cache.map (fun e => e.1.1))

/-! ## Send-counter cutoff hybrid for `G3.5_send → G3.6_send` -/

/-- Hybrid state augmenting `AuthM5State S` with a per-send query counter and `sid ↦ sendIdx` map. -/
structure AuthM5SendRkState (S : Setup) where
  mst       : AuthM5State S
  sendCount : Nat := 0
  slotOfSid : List (SessionId S × Nat) := []

@[expose] def AuthM5SendRkState.empty (S : Setup) (secb : Bool) : AuthM5SendRkState S :=
  { mst := AuthM5State.empty S secb }

@[expose] def lookupSlotOfSid {S : Setup} (tbl : List (SessionId S × Nat))
    (sid : SessionId S) : Option Nat :=
  (tbl.find? (fun p => p.1 == sid)).map Prod.snd

/-- Hybrid `send` step parameterised by `sampRkAt : Nat → ProbComp Bytes` and cutoff `cut`. -/
@[expose] def authM5RkSendStep (S : Setup) (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (rst : AuthM5SendRkState S) : ProbComp (AuthResponse × AuthM5SendRkState S) := do
  let mst := rst.mst
  let hst := mst.hyb
  let st := hst.base
  let sendIdx := rst.sendCount
  let rstBump : AuthM5SendRkState S := { rst with sendCount := sendIdx + 1 }
  if m0.length != m1.length then return (.noneResp, rstBump)
  if st.usedSendSessions.contains sid then return (.noneResp, rstBump)
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val)
    | return (.noneResp, rstBump)
  let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
  let isFreshPeer : Bool :=
    match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted
    | none             => false
  if !isFreshPeer && m0 != m1 then
    return (.noneResp, rstBump)
  let msgPlain := if isFreshPeer then (if st.secb then m1 else m0) else m0
  if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return (.noneResp, rstBump)
  let ekASk ← sampleScalar32
  let kemCoins ← sampleCoins32
  let ephASk ← sampleScalar32
  let spqrCoins ← sampleCoins32
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return (.noneResp, rstBump)
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins
    | return (.noneResp, rstBump)
  let ekAPk := P.x25519Base ekASk
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle
  let spkHonIdeal := checkBundleSpkHonIdeal P st.principals st.spkBundles bundle
  let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKey, roCache') ←
    if isIdealSend then do
      let rk ← sampRkAt sendIdx
      let ck ← sampleBytes32
      let pk ← sampleBytes32
      pure ({ rootKey := rk, chainKey := ck, pqrKey := pk }, st.roCache)
    else
      evalHkdfOrRo true P st.roCache secrets
  let ephAPk := P.x25519Base ephASk
  let dhRatchet := P.x25519 ephASk bundle.spkB
  let ((rk1, ck1_0), rootRoCache') ←
    if isIdealSend && decide (sendIdx < cut) then do
      let r ← sampleBytes32
      let c ← sampleBytes32
      pure ((r, c), st.rootRoCache)
    else
      evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { hst with base := { st with roCache := roCache', rootRoCache := rootRoCache' } } }
  let mkSeed := P.chainKdfSeed ck1_0
  let ck1_1 := P.chainKdfNext ck1_0
  let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins
    | return (.noneResp, { mst := mstPersisted, sendCount := sendIdx + 1, slotOfSid := rst.slotOfSid })
  let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
  let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
  let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
  let (resp, mst') := finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
    ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon
    drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain
    roCache' rootRoCache' mst
  let slotOfSid' := if isIdealSend then (sid, sendIdx) :: rst.slotOfSid else rst.slotOfSid
  return (resp, { mst := mst', sendCount := sendIdx + 1, slotOfSid := slotOfSid' })

/-- Hybrid receive schedule for `G3.5_send → G3.6_send` at cutoff `cut`. -/
@[expose] def evalAuthM5RkRecvSchedule {S : Setup} (P : Primitives) (cut : Nat)
    (rst : AuthM5SendRkState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    ProbComp (AuthM5RecvScheduleRes S) := do
  let mst := rst.mst
  let st := mst.hyb.base
  let matchedSess? : Option (IdealAuthSession S) :=
    mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr)
  let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
  let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
  match matchedSess? with
  | some s =>
    let drKey := s.drKey
    let sameEph : Bool := P.pow8 msg.ephAPk == P.pow8 s.ephAPk
    let useIdealRk : Bool :=
      match lookupSlotOfSid rst.slotOfSid s.sid with
      | some slotIdx => decide (slotIdx < cut)
      | none         => false
    if sameEph then
      let ((rk1, ck1_0), rootRoCache') ←
        if useIdealRk then
          pure ((s.rk1, s.ck1_0), st.rootRoCache)
        else
          evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return (none, st.roCache, rootRoCache', mst.idealRootCache, mst.mkSaltCache)
      | some (_pqrStB, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk ad msg.aeadCt with
        | none =>
          return (none, st.roCache, rootRoCache', mst.idealRootCache, mst.mkSaltCache)
        | some pt =>
          return (some (drKey, rk1, ck1_1, pt),
            st.roCache, rootRoCache', mst.idealRootCache, mst.mkSaltCache)
    else
      let ((rk1, ck1_0), rootRoCache', idealRootCache') ←
        if useIdealRk then do
          let (out, irc') ← evalIdealRootCache mst.idealRootCache s.sid dhRatchet
          pure (out, st.rootRoCache, irc')
        else do
          let (out, rrc') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
          pure (out, rrc', mst.idealRootCache)
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return (none, st.roCache, rootRoCache', idealRootCache', mst.mkSaltCache)
      | some (_pqrStB, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk ad msg.aeadCt with
        | none =>
          return (none, st.roCache, rootRoCache', idealRootCache', mst.mkSaltCache)
        | some pt =>
          return (some (drKey, rk1, ck1_1, pt),
            st.roCache, rootRoCache', idealRootCache', mst.mkSaltCache)
  | none =>
    let (drKey, roCache') ← evalHkdfOrRo true P st.roCache secrets
    let ((rk1, ck1_0), rootRoCache') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
    let mkSeed := P.chainKdfSeed ck1_0
    let ck1_1 := P.chainKdfNext ck1_0
    match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
    | none =>
      return (none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache)
    | some (_pqrStB, spqrSalt?) =>
      let mk := P.deriveMsgKeys mkSeed spqrSalt?
      match P.aeadDec mk ad msg.aeadCt with
      | none =>
        return (none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache)
      | some pt =>
        return (some (drKey, rk1, ck1_1, pt),
          roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache)

/-- Direct `ProbComp` hybrid step for `G3.5_send → G3.6_send`. -/
@[expose] def authM5RkStep (S : Setup) (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat) (q : AuthQuery S)
    (rst : AuthM5SendRkState S) : ProbComp (AuthResponse × AuthM5SendRkState S) := do
  let mst := rst.mst
  let hst := mst.hyb
  let st := hst.base
  if st.hasWonAuth then
    match q with
    | .sendOPK _ _ _ _ _ | .sendNoOPK _ _ _ _ _ =>
      return (.noneResp, { rst with sendCount := rst.sendCount + 1 })
    | _ => return (.noneResp, rst)
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then return (.noneResp, { rst with sendCount := rst.sendCount + 1 })
    authM5RkSendStep S P sampRkAt cut (.sendOPK u i) u bundle m0 m1 rst
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then return (.noneResp, { rst with sendCount := rst.sendCount + 1 })
    authM5RkSendStep S P sampRkAt cut (.sendNoOPK u i) u bundle m0 m1 rst
  | .recvOPK k j o msg =>
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, rst)
    if st.usedRecvOPK.contains (k.val, j.val, o.val) then return (.noneResp, rst)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, rst)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, rst)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, rst)
    let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
      | return (.noneResp, rst)
    if oEntry.consumed then return (.noneResp, rst)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then return (.noneResp, rst)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, rst)
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
    }
    let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
    let rstDec := { rst with mst := { mst with hyb := hstDec } }
    let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
    let dh4 := P.x25519 oEntry.opkSk msg.hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 (some dh4) ss
    let schedRes ← evalAuthM5RkRecvSchedule P cut rstDec kEntry bEntry (some oEntry.opkPk) secrets msg
    let (resp, mst') := finishAuthM5RecvOPK true P k j o kEntry bEntry oEntry usedTriples' msg hstDec schedRes
    return (resp, { rst with mst := mst' })
  | .recvNoOPK k j l msg =>
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == none &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, rst)
    if st.usedRecvNoOPK.contains (k.val, j.val, l.val) then return (.noneResp, rst)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, rst)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, rst)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, rst)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then return (.noneResp, rst)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, rst)
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
    }
    let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
    let rstDec := { rst with mst := { mst with hyb := hstDec } }
    let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 none ss
    let schedRes ← evalAuthM5RkRecvSchedule P cut rstDec kEntry bEntry none secrets msg
    let (resp, mst') := finishAuthM5RecvNoOPK true P k j l kEntry bEntry usedTriples' msg hstDec schedRes
    return (resp, { rst with mst := mst' })
  | q_other => do
    let (resp, st') ← (pqxdhAuthImpl1KeyG true true S P q_other).run st
    return (resp, { rst with mst := { mst with hyb := { hst with base := st' } } })

@[expose] def authM5RkImpl (S : Setup) (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat) :
    QueryImpl (authSpec S) (StateT (AuthM5SendRkState S) ProbComp) :=
  fun q => StateT.mk (authM5RkStep S P sampRkAt cut q)

@[expose] def authM5RkCutExp (cut : Nat) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let initSt := AuthM5SendRkState.empty S secb
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5SendRkState S) ProbComp) +
    authM5RkImpl S P (fun _ => sampleBytes32) cut
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  finalizeAuthM5 S P true secb b' finalSt.mst

@[expose] noncomputable def authM5RkCutAdv (cut : Nat) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ℝ :=
  (𝒟[authM5RkCutExp cut S P A].boolBias).toReal

/-! ## Boundary equivalences (`cut = 0` ↔ `.g3_5_send`, `cut = S.N_send_tot` ↔ `.g3_6_send`) -/

private theorem map_mst_authM5RkSendStep_aux (S : Setup) (P : Primitives) (cut : Nat)
    (stage : AuthM5Stage)
    (hStage : (stage = .g3_5_send ∧ cut = 0) ∨ (stage = .g3_6_send ∧ ∀ _ : AuthM5SendRkState S, True))
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (rst : AuthM5SendRkState S)
    (hCutEq : decide (rst.sendCount < cut) = stage.idealRkSend)
    (hStFlags : stage.idealFreshAead = false ∧ stage.idealCkSend = false ∧ stage.idealMkSend = false) :
    Prod.map id AuthM5SendRkState.mst <$>
      authM5RkSendStep S P (fun _ => sampleBytes32) cut sid u bundle m0 m1 rst =
    authM5SendStep stage S P sid u bundle m0 m1 rst.mst := by
  have hMapIte : ∀ {α β : Type} {f : α → β} {c : Bool} {a1 b1 : ProbComp α} {a2 b2 : ProbComp β},
      (c = true → f <$> a1 = a2) → (c = false → f <$> b1 = b2) →
      f <$> (if c then a1 else b1) = (if c then a2 else b2) := by
    intro _ _ _ c _ _ _ _ hT hF; cases c <;> simp_all
  have _ := hStage
  unfold authM5RkSendStep authM5SendStep
  simp only [hCutEq, hStFlags.1, hStFlags.2.1, hStFlags.2.2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine hMapIte (fun _ => by simp only [map_pure, Prod.map, id_eq]) fun _ =>
    hMapIte (fun _ => by simp only [map_pure, Prod.map, id_eq]) fun _ => ?_
  cases rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp only [map_pure, Prod.map, id_eq]
  | some p =>
    rcases p with ⟨_, uEntry⟩; dsimp only
    cases findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB <;>
    · first | (rename_i fp; cases fp with | mk _ pEntry => skip) | skip
      dsimp only
      refine hMapIte (fun _ => by simp only [map_pure, Prod.map, id_eq]) fun _ =>
        hMapIte (fun _ => by simp only [map_pure, Prod.map, id_eq]) fun _ => ?_
      rw [map_bind]; refine bind_congr fun _ => ?_
      rw [map_bind]; refine bind_congr fun kemCoins => ?_
      rw [map_bind]; refine bind_congr fun _ => ?_
      rw [map_bind]; refine bind_congr fun spqrCoins => ?_
      refine hMapIte (fun _ => by simp only [map_pure, Prod.map, id_eq]) fun _ => ?_
      cases P.kemEncaps bundle.pqspkB kemCoins with
      | none => simp only [map_pure, Prod.map, id_eq]
      | some km =>
        rcases km with ⟨ss, kemCt⟩; dsimp only
        refine hMapIte (fun hId => ?_) (fun hId => ?_)
        · simp only [hId, Bool.true_and, sampleDRKey96, bind_assoc, pure_bind, map_bind]
          refine bind_congr fun _ => bind_congr fun _ => bind_congr fun pk => ?_
          cases stage.idealRkSend
          · simp only [Bool.false_eq_true, ↓reduceIte, map_bind]
            refine bind_congr fun _ => ?_
            cases P.spqrInitSend pk spqrCoins <;> simp only [map_pure, Prod.map, id_eq, Prod.eta]
          · simp only [↓reduceIte, map_bind]
            refine bind_congr fun _ => bind_congr fun _ => ?_
            cases P.spqrInitSend pk spqrCoins <;> simp only [map_pure, Prod.map, id_eq, Prod.eta]
        · simp only [hId, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, map_bind]
          refine bind_congr fun dkp => bind_congr fun _ => ?_
          cases P.spqrInitSend dkp.1.pqrKey spqrCoins <;> simp only [map_pure, Prod.map, id_eq, Prod.eta]

private theorem map_mst_authM5RkStep_eq (S : Setup) (P : Primitives) (cut : Nat) (stage : AuthM5Stage)
    (gq : AuthQuery S) (rst : AuthM5SendRkState S)
    (hSend : isAuthSendQuery (.inr gq) → ∀ sid u bu m0 m1,
      Prod.map id AuthM5SendRkState.mst <$>
        authM5RkSendStep S P (fun _ => sampleBytes32) cut sid u bu m0 m1 rst =
      authM5SendStep stage S P sid u bu m0 m1 rst.mst)
    (hRecv : ∀ kEntry bEntry opkPk? secrets msg rRec,
      evalAuthM5RkRecvSchedule P cut
        { rst with mst := { rst.mst with hyb := { rst.mst.hyb with recvKemRecs := rRec :: rst.mst.hyb.recvKemRecs } } }
        kEntry bEntry opkPk? secrets msg =
      evalAuthM5RecvSchedule stage P
        { rst.mst with hyb := { rst.mst.hyb with recvKemRecs := rRec :: rst.mst.hyb.recvKemRecs } }
        kEntry bEntry opkPk? secrets msg) :
    Prod.map id AuthM5SendRkState.mst <$> authM5RkStep S P (fun _ => sampleBytes32) cut gq rst =
      authM5Step stage true S P gq rst.mst := by
  unfold authM5RkStep authM5Step
  cases hWon : rst.mst.hyb.base.hasWonAuth with
  | true => cases gq <;> simp only [hWon, Bool.true_and, ↓reduceIte, map_pure, Prod.map, id_eq]
  | false =>
    simp only [hWon, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    cases gq with
    | sendOPK u i bundle m0 m1 =>
      cases hN : bundle.opkB?.isNone
      · simp only [hN, Bool.false_eq_true, ↓reduceIte]; exact hSend trivial (.sendOPK u i) u bundle m0 m1
      · simp only [hN, ↓reduceIte, map_pure, Prod.map, id_eq]
    | sendNoOPK u i bundle m0 m1 =>
      cases hS : bundle.opkB?.isSome
      · simp only [hS, Bool.false_eq_true, ↓reduceIte]; exact hSend trivial (.sendNoOPK u i) u bundle m0 m1
      · simp only [hS, ↓reduceIte, map_pure, Prod.map, id_eq]
    | recvOPK k j o msg =>
      dsimp only
      iterate 3 (split; · simp only [map_pure, Prod.map, id_eq])
      cases rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
      | none => simp only [map_pure, Prod.map, id_eq]
      | some pk =>
        cases rst.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => simp only [map_pure, Prod.map, id_eq]
        | some pb =>
          cases rst.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
          | none => simp only [map_pure, Prod.map, id_eq]
          | some po =>
            dsimp only
            iterate 2 (split; · simp only [map_pure, Prod.map, id_eq])
            cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
            | none => simp only [map_pure, Prod.map, id_eq]
            | some _ =>
              dsimp only; rw [hRecv, map_bind]
              refine bind_congr fun _ => by simp only [map_pure, Prod.map, id_eq, Prod.eta]
    | recvNoOPK k j l msg =>
      dsimp only
      iterate 3 (split; · simp only [map_pure, Prod.map, id_eq])
      cases rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
      | none => simp only [map_pure, Prod.map, id_eq]
      | some pk =>
        cases rst.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => simp only [map_pure, Prod.map, id_eq]
        | some pb =>
          dsimp only
          split; · simp only [map_pure, Prod.map, id_eq]
          cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
          | none => simp only [map_pure, Prod.map, id_eq]
          | some _ =>
            dsimp only; rw [hRecv, map_bind]
            refine bind_congr fun _ => by simp only [map_pure, Prod.map, id_eq, Prod.eta]
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      rw [map_bind]; refine bind_congr fun _ => by simp only [map_pure, Prod.map, id_eq]

private theorem evalAuthM5RkRecvSchedule_zero (P : Primitives) {S : Setup}
    (rst : AuthM5SendRkState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    evalAuthM5RkRecvSchedule P 0 rst kEntry bEntry opkPk? secrets msg =
    evalAuthM5RecvSchedule .g3_5_send P rst.mst kEntry bEntry opkPk? secrets msg := by
  unfold evalAuthM5RkRecvSchedule evalAuthM5RecvSchedule
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
    AuthM5Stage.forcedNone]
  simp only [Nat.not_lt_zero, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases rst.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none => rfl
  | some s =>
    dsimp only
    cases lookupSlotOfSid rst.slotOfSid s.sid <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) <;> rfl

theorem authM5RkCutExp_zero_eq (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    authM5RkCutExp 0 S P A = authM5Exp .g3_5_send S P A := by
  unfold authM5RkCutExp authM5Exp authM5ExpWith
  apply bind_congr; intro secb
  have hsim := _root_.Proofs.SignalPqxdh.Security.map_proj_simulateQ
    AuthM5SendRkState.mst
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5SendRkState S) ProbComp) +
      authM5RkImpl S P (fun _ => sampleBytes32) 0)
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
      pqxdhAuthM5Impl1Key .g3_5_send true S P)
    (fun q rst => by
      cases q with
      | inl _ => simp [QueryImpl.liftTarget, StateT.run_monadLift, Prod.map]
      | inr gq =>
        exact map_mst_authM5RkStep_eq S P 0 .g3_5_send gq rst
          (fun _ sid u bu m0 m1 => map_mst_authM5RkSendStep_aux S P 0 .g3_5_send (Or.inl ⟨rfl, rfl⟩)
            sid u bu m0 m1 rst (by simp [AuthM5Stage.idealRkSend]) ⟨rfl, rfl, rfl⟩)
          (fun kE bE opk sec msg rRec => evalAuthM5RkRecvSchedule_zero P _ kE bE opk sec msg))
    A.run (AuthM5SendRkState.empty S secb)
  dsimp only [AuthM5SendRkState.empty] at hsim ⊢
  rw [← hsim, bind_map_left]; rfl

/-- Well-formedness invariant tracking `slotOfSid` slots `< sendCount`, `usedSendSessions`,
    and `spk_wf` / `ideal_eph_wf`. -/
structure AuthM5RkWf {S : Setup} (P : Primitives) (rst : AuthM5SendRkState S) : Prop where
  spk_wf : ∀ p ∈ rst.mst.hyb.base.spkBundles,
    p.2.spkSk.length = 32 ∧ p.2.spkPk = P.x25519Base p.2.spkSk
  slot_lt : ∀ p ∈ rst.slotOfSid, p.2 < rst.sendCount
  slot_unique : ∀ p1 ∈ rst.slotOfSid, ∀ p2 ∈ rst.slotOfSid, p1.2 = p2.2 → p1 = p2
  slot_used : ∀ p ∈ rst.slotOfSid, rst.mst.hyb.base.usedSendSessions.contains p.1 = true
  ideal_has_slot : ∀ s ∈ rst.mst.hyb.idealSessions,
    rst.mst.hyb.base.usedSendSessions.contains s.sid = true ∧
    (∃ k, lookupSlotOfSid rst.slotOfSid s.sid = some k ∧ k < rst.sendCount) ∧
    (∃ ephASk, s.ephAPk = P.x25519Base ephASk)
  ideal_sid_nodup : ∀ s1 ∈ rst.mst.hyb.idealSessions, ∀ s2 ∈ rst.mst.hyb.idealSessions,
    s1.sid = s2.sid → s1 = s2
  ideal_sender_hon : ∀ s ∈ rst.mst.hyb.idealSessions,
    ∃ p ∈ rst.mst.hyb.base.principals, p.2.ikAPk = s.ikAPk
  irc_has_used : ∀ e ∈ rst.mst.idealRootCache,
    rst.mst.hyb.base.usedSendSessions.contains e.1.1 = true

private theorem authM5RkWf_empty (S : Setup) (P : Primitives) (secb : Bool) :
    AuthM5RkWf P (AuthM5SendRkState.empty S secb) where
  spk_wf := fun _ h => nomatch h
  slot_lt := fun _ h => nomatch h
  slot_unique := fun _ h => nomatch h
  slot_used := fun _ h => nomatch h
  ideal_has_slot := fun _ h => nomatch h
  ideal_sid_nodup := fun _ h => nomatch h
  ideal_sender_hon := fun _ h => nomatch h
  irc_has_used := fun _ h => nomatch h

private theorem lookupSlotOfSid_cons {S : Setup} (sid : SessionId S) (k : Nat)
    (tbl : List (SessionId S × Nat)) (sid' : SessionId S) :
    lookupSlotOfSid ((sid, k) :: tbl) sid' =
      if sid == sid' then some k else lookupSlotOfSid tbl sid' := by
  unfold lookupSlotOfSid
  simp only [List.find?_cons]
  cases (sid == sid') <;> rfl

private theorem AuthM5RkWf.bump {S : Setup} {P : Primitives} {rst : AuthM5SendRkState S}
    (hWf : AuthM5RkWf P rst) : AuthM5RkWf P { rst with sendCount := rst.sendCount + 1 } :=
  ⟨hWf.spk_wf, fun p hp => Nat.lt_succ_of_lt (hWf.slot_lt p hp), hWf.slot_unique, hWf.slot_used,
    fun s hs => let ⟨hu, ⟨k, hk, hlt⟩, he⟩ := hWf.ideal_has_slot s hs; ⟨hu, ⟨k, hk, Nat.lt_succ_of_lt hlt⟩, he⟩,
    hWf.ideal_sid_nodup, hWf.ideal_sender_hon, hWf.irc_has_used⟩

private theorem AuthM5RkWf.withBase {S : Setup} {P : Primitives} {rst : AuthM5SendRkState S}
    (hWf : AuthM5RkWf P rst) (st' : AuthState S)
    (hSpk : ∀ p ∈ st'.spkBundles, p.2.spkSk.length = 32 ∧ p.2.spkPk = P.x25519Base p.2.spkSk)
    (hUsed : st'.usedSendSessions = rst.mst.hyb.base.usedSendSessions)
    (hPrin : ∀ s ∈ rst.mst.hyb.idealSessions, ∃ p ∈ st'.principals, p.2.ikAPk = s.ikAPk) :
    AuthM5RkWf P { rst with mst := { rst.mst with hyb := { rst.mst.hyb with base := st' } } } :=
  ⟨hSpk, hWf.slot_lt, hWf.slot_unique,
    fun p hp => hUsed ▸ hWf.slot_used p hp,
    fun s hs => let ⟨hu, hsl, he⟩ := hWf.ideal_has_slot s hs; ⟨hUsed ▸ hu, hsl, he⟩,
    hWf.ideal_sid_nodup, hPrin, fun e he => hUsed ▸ hWf.irc_has_used e he⟩

private theorem AuthM5RkWf.withCachesBump {S : Setup} {P : Primitives} {rst : AuthM5SendRkState S}
    (hWf : AuthM5RkWf P rst) (rc rrc : _) :
    AuthM5RkWf P { rst with
      mst := { rst.mst with hyb := { rst.mst.hyb with base :=
        { rst.mst.hyb.base with roCache := rc, rootRoCache := rrc } } },
      sendCount := rst.sendCount + 1 } :=
  (hWf.withBase { rst.mst.hyb.base with roCache := rc, rootRoCache := rrc } hWf.spk_wf rfl hWf.ideal_sender_hon).bump

private theorem evalRootKdfOrRo_step (P : Primitives)
    (c : List ((Bytes × Bytes) × (Bytes × Bytes))) (rk dh : Bytes) :
    ∀ y ∈ support (evalRootKdfOrRo true P c rk dh),
      y.2 = c ∨ ∃ e, y.2 = e :: c := by
  unfold evalRootKdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases c.find? (fun (inp, _) => inp == (rk, dh)) with
  | some _ => intro y hy; simp at hy; subst hy; exact Or.inl rfl
  | none =>
    intro y hy
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
    rcases hy with ⟨r, _, c0, _, rfl⟩; exact Or.inr ⟨((rk, dh), (r, c0)), rfl⟩

private theorem pqxdhAuthImpl1KeyG_other_props {S : Setup} (P : Primitives)
    {q : AuthQuery S} {st : AuthState S} {p : AuthResponse × AuthState S}
    (hp : p ∈ support ((pqxdhAuthImpl1KeyG true true S P q).run st))
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q)) :
    p.2.usedSendSessions = st.usedSendSessions ∧
    (∀ e ∈ p.2.spkBundles, e ∈ st.spkBundles ∨ (e.2.spkSk.length = 32 ∧ e.2.spkPk = P.x25519Base e.2.spkSk)) ∧
    (∀ e ∈ st.principals, ∃ e' ∈ p.2.principals, e'.2.ikAPk = e.2.ikAPk) ∧
    (p.2.rootRoCache = st.rootRoCache ∨
      (isAuthRoRootQuery (.inr q) ∧ ∃ e, p.2.rootRoCache = e :: st.rootRoCache)) := by
  have hSame : ∀ (st' : AuthState S), st' = st →
      st'.usedSendSessions = st.usedSendSessions ∧
      (∀ e ∈ st'.spkBundles, e ∈ st.spkBundles ∨ (e.2.spkSk.length = 32 ∧ e.2.spkPk = P.x25519Base e.2.spkSk)) ∧
      (∀ e ∈ st.principals, ∃ e' ∈ st'.principals, e'.2.ikAPk = e.2.ikAPk) ∧
      (st'.rootRoCache = st.rootRoCache ∨
        (isAuthRoRootQuery (.inr q) ∧ ∃ e, st'.rootRoCache = e :: st.rootRoCache)) :=
    fun _ h => by subst h; exact ⟨rfl, fun _ => Or.inl, fun e he => ⟨e, he, rfl⟩, Or.inl rfl⟩
  unfold pqxdhAuthImpl1KeyG at hp
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
  | initPrin u =>
    by_cases hA : (st.principals.any (fun (idx, _) => idx == u.val)) = true
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      exact hSame _ (Prod.mk.inj hp).2
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
      exact ⟨rfl, fun _ => Or.inl, fun e he => ⟨e, List.mem_cons_of_mem _ he, rfl⟩, Or.inl rfl⟩
  | corruptIK u =>
    cases hF : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      simp only [hF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; exact hSame _ (Prod.mk.inj hp).2
    | some _ =>
      simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
          Set.mem_singleton_iff] at hp
      rw [(Prod.mk.inj hp).2]
      refine ⟨rfl, fun _ => Or.inl, fun ⟨i0, e0⟩ he => ⟨_, List.mem_map.mpr ⟨(i0, e0), he, rfl⟩, ?_⟩, Or.inl rfl⟩
      dsimp only; split_ifs <;> rfl
  | genSPK u j =>
    by_cases hA : (st.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      exact hSame _ (Prod.mk.inj hp).2
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte] at hp
      cases hF : st.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        simp only [hF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; exact hSame _ (Prod.mk.inj hp).2
      | some _ =>
        simp only [hF, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
        rcases hp with ⟨_, ⟨spkSk, hSpk, rfl⟩, _, _, _, _, _, _, hEq⟩
        have hLen : spkSk.length = 32 := by
          unfold sampleScalar32 sampleBytes32 at hSpk
          simp only [map_eq_bind_pure_comp, MonadAttach.mem_support_bind, Function.comp_apply,
            support_pure, Set.mem_singleton_iff] at hSpk
          rcases hSpk with ⟨_, _, rfl⟩; unfold word256ToBytes; simp
        rw [(Prod.mk.inj hEq).2]
        refine ⟨rfl, fun e he => (List.mem_cons.mp he).elim (fun h => Or.inr (h ▸ ⟨hLen, rfl⟩)) Or.inl,
          fun e he => ⟨e, he, rfl⟩, Or.inl rfl⟩
  | genOPK u j o =>
    by_cases hA : (st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = true
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      exact hSame _ (Prod.mk.inj hp).2
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
      exact ⟨rfl, fun _ => Or.inl, fun e he => ⟨e, he, rfl⟩, Or.inl rfl⟩
  | registerKey sk =>
    cases hR : registerAdvKey P st.advKeys sk with
    | none =>
      simp only [hR, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; exact hSame _ (Prod.mk.inj hp).2
    | some _ =>
      simp only [hR, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
          Set.mem_singleton_iff] at hp
      rw [(Prod.mk.inj hp).2]; exact ⟨rfl, fun _ => Or.inl, fun e he => ⟨e, he, rfl⟩, Or.inl rfl⟩
  | roQuery _ =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
    exact ⟨rfl, fun _ => Or.inl, fun e he => ⟨e, he, rfl⟩, Or.inl rfl⟩
  | roRootQuery _ _ =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨_, ⟨_, hRt, rfl⟩, hEq⟩; rw [(Prod.mk.inj hEq).2]
    exact ⟨rfl, fun _ => Or.inl, fun e he => ⟨e, he, rfl⟩,
      (evalRootKdfOrRo_step P _ _ _ _ hRt).elim Or.inl (fun ⟨e, h⟩ => Or.inr ⟨trivial, e, h⟩)⟩
  | revealDhSecrets =>
    simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    exact hSame _ (Prod.mk.inj hp).2

private theorem finishAuthM5RecvOPK_fields {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry : OpkEntry)
    (usedTriples' : List (Nat × UInt32 × UInt32 × Bytes)) (msg : PreKeyMsg)
    (hstDec : AuthHybridState S) (schedRes : AuthM5RecvScheduleRes S) :
    let m' := (finishAuthM5RecvOPK checkAuth P k j o kEntry bEntry oEntry usedTriples' msg hstDec schedRes).2
    m'.hyb.base.spkBundles = hstDec.base.spkBundles ∧
    m'.hyb.base.usedSendSessions = hstDec.base.usedSendSessions ∧
    m'.hyb.base.principals = hstDec.base.principals ∧
    m'.hyb.base.rootRoCache = schedRes.2.2.1 ∧
    m'.hyb.idealSessions = hstDec.idealSessions ∧
    m'.idealRootCache = schedRes.2.2.2.1 := by
  rcases schedRes with ⟨res?, _, _, _, _⟩; unfold finishAuthM5RecvOPK; dsimp only
  cases res? with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some val =>
    rcases val with ⟨_, _, _, _⟩; dsimp only
    cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some p => rcases p with ⟨_, se⟩; dsimp only; cases se.corrupted <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem finishAuthM5RecvNoOPK_fields {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (usedTriples' : List (Nat × UInt32 × UInt32 × Bytes)) (msg : PreKeyMsg)
    (hstDec : AuthHybridState S) (schedRes : AuthM5RecvScheduleRes S) :
    let m' := (finishAuthM5RecvNoOPK checkAuth P k j l kEntry bEntry usedTriples' msg hstDec schedRes).2
    m'.hyb.base.spkBundles = hstDec.base.spkBundles ∧
    m'.hyb.base.usedSendSessions = hstDec.base.usedSendSessions ∧
    m'.hyb.base.principals = hstDec.base.principals ∧
    m'.hyb.base.rootRoCache = schedRes.2.2.1 ∧
    m'.hyb.idealSessions = hstDec.idealSessions ∧
    m'.idealRootCache = schedRes.2.2.2.1 := by
  rcases schedRes with ⟨res?, _, _, _, _⟩; unfold finishAuthM5RecvNoOPK; dsimp only
  cases res? with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some val =>
    rcases val with ⟨_, _, _, _⟩; dsimp only
    cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some p => rcases p with ⟨_, se⟩; dsimp only; cases se.corrupted <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem authM5RkSendStep_preserves_wf {S : Setup} (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (rst : AuthM5SendRkState S) (hWf : AuthM5RkWf P rst) :
    ∀ x ∈ support (authM5RkSendStep S P sampRkAt cut sid u bundle m0 m1 rst),
      AuthM5RkWf P x.2 ∧ x.2.sendCount = rst.sendCount + 1 := by
  have hBump : AuthM5RkWf P { rst with sendCount := rst.sendCount + 1 } ∧
      rst.sendCount + 1 = rst.sendCount + 1 := ⟨hWf.bump, rfl⟩
  unfold authM5RkSendStep; dsimp only
  cases (m0.length != m1.length)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hUsed : rst.mst.hyb.base.usedSendSessions.contains sid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hFindU : rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hBump
      | some p =>
        have hpMem : p ∈ rst.mst.hyb.base.principals := List.mem_of_find?_eq_some hFindU
        rcases p with ⟨uIdx, uEntry⟩; dsimp only
        by_cases hBadM : (!(match findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB with
            | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1)) = true
        · simp only [hBadM, ↓reduceIte]
          intro x hx
          simp only [support_pure, Set.mem_singleton_iff] at hx
          subst hx
          exact hBump
        simp only [Bool.eq_false_iff.mpr hBadM, Bool.false_eq_true, ↓reduceIte]
        by_cases hKosk : (!koskBundleOk P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles
            rst.mst.hyb.base.opkEntries rst.mst.hyb.base.advKeys bundle) = true
        · simp only [hKosk, ↓reduceIte]
          intro x hx
          simp only [support_pure, Set.mem_singleton_iff] at hx
          subst hx
          exact hBump
        simp only [Bool.eq_false_iff.mpr hKosk, Bool.false_eq_true, ↓reduceIte]
        intro x hx; simp only [MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨ekASk, _, kemCoins, _, ephASk, _, spqrCoins, _, hx⟩
        revert x hx
        split; · intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hBump
        cases P.kemEncaps bundle.pqspkB kemCoins with
        | none => intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hBump
        | some km =>
          rcases km with ⟨ss, kemCt⟩; dsimp only
          have hFinish : ∀ (isId : Bool) (drKey : DRKey) (roCache' : List (Bytes × DRKey))
              (rk1 ck1_0 : Bytes) (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
              (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes),
              let mkSeed := P.chainKdfSeed ck1_0
              let ck1_1 := P.chainKdfNext ck1_0
              let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
              let ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
              let msgPlain := if (match findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB with
                  | some (_, pEntry) => !pEntry.corrupted | none => false) then
                (if rst.mst.hyb.base.secb then m1 else m0) else m0
              let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
              let prov := checkBundleProvenanceExact P rst.mst.hyb.base.principals
                rst.mst.hyb.base.spkBundles rst.mst.hyb.base.opkEntries bundle
              let mst' := (finishAuthM5Send P sid uEntry
                (findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB)
                (match findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB with
                  | some (_, pEntry) => !pEntry.corrupted | none => false)
                isId bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk)
                prov.1 prov.2.1 prov.2.2 drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg
                deriveMessageKeys ad aeadCt msgPlain roCache' rootRoCache' rst.mst).2
              let slotOfSid' := if isId then (sid, rst.sendCount) :: rst.slotOfSid else rst.slotOfSid
              AuthM5RkWf P ({ mst := mst', sendCount := rst.sendCount + 1, slotOfSid := slotOfSid' } : AuthM5SendRkState S) := by
            intro isId drKey roCache' rk1 ck1_0 rootRoCache' spqrSalt? pqRatchetMsg
            unfold finishAuthM5Send; dsimp only
            have hNotMem : ∀ s ∈ rst.mst.hyb.idealSessions, s.sid ≠ sid := fun s hs hEq => by
              have hu := (hWf.ideal_has_slot s hs).1; rw [hEq, hUsed] at hu; cases hu
            have hNotMemSlot : ∀ p ∈ rst.slotOfSid, p.2 ≠ rst.sendCount := fun p hp =>
              Nat.ne_of_lt (hWf.slot_lt p hp)
            cases (findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB).isSome <;>
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases isId
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨hWf.spk_wf, fun p hp => Nat.lt_succ_of_lt (hWf.slot_lt p hp), hWf.slot_unique,
                  fun p hp => by rw [List.contains_cons, hWf.slot_used p hp]; simp,
                  fun s hs => let ⟨hu, ⟨k, hk, hlt⟩, he⟩ := hWf.ideal_has_slot s hs
                    ⟨by rw [List.contains_cons, hu]; simp, ⟨k, hk, Nat.lt_succ_of_lt hlt⟩, he⟩,
                  hWf.ideal_sid_nodup, hWf.ideal_sender_hon,
                  fun e he => by rw [List.contains_cons, hWf.irc_has_used e he]; simp⟩
              · simp only [↓reduceIte]
                refine ⟨hWf.spk_wf,
                  fun p hp => (List.mem_cons.mp hp).elim (fun h => by subst h; exact Nat.lt_succ_self _) (fun h => Nat.lt_succ_of_lt (hWf.slot_lt p h)),
                  fun p1 hp1 p2 hp2 hEq => by
                    rcases List.mem_cons.mp hp1 with rfl | hp1' <;> rcases List.mem_cons.mp hp2 with rfl | hp2'
                    · rfl
                    · exact False.elim (hNotMemSlot p2 hp2' hEq.symm)
                    · exact False.elim (hNotMemSlot p1 hp1' hEq)
                    · exact hWf.slot_unique p1 hp1' p2 hp2' hEq,
                  fun p hp => (List.mem_cons.mp hp).elim (fun h => by rw [h, List.contains_cons]; simp)
                    (fun h => by rw [List.contains_cons, hWf.slot_used p h]; simp),
                  fun s hs => (List.mem_cons.mp hs).elim
                    (fun h => by subst h; exact ⟨by rw [List.contains_cons]; simp, ⟨rst.sendCount, by rw [lookupSlotOfSid_cons]; simp, Nat.lt_succ_self _⟩, ⟨ephASk, rfl⟩⟩)
                    (fun hs' => let ⟨hu, ⟨k, hk, hlt⟩, he⟩ := hWf.ideal_has_slot s hs'
                      ⟨by rw [List.contains_cons, hu]; simp,
                       ⟨k, by rw [lookupSlotOfSid_cons, beq_eq_false_iff_ne.mpr (Ne.symm (hNotMem s hs'))]; exact hk, Nat.lt_succ_of_lt hlt⟩, he⟩),
                  fun s1 hs1 s2 hs2 hSidEq => by
                    rcases List.mem_cons.mp hs1 with rfl | hs1' <;> rcases List.mem_cons.mp hs2 with rfl | hs2'
                    · rfl
                    · exact False.elim (hNotMem s2 hs2' hSidEq.symm)
                    · exact False.elim (hNotMem s1 hs1' hSidEq)
                    · exact hWf.ideal_sid_nodup s1 hs1' s2 hs2' hSidEq,
                  fun s hs => (List.mem_cons.mp hs).elim (fun h => by subst h; exact ⟨(uIdx, uEntry), hpMem, rfl⟩) (hWf.ideal_sender_hon s),
                  fun e he => by rw [List.contains_cons, hWf.irc_has_used e he]; simp⟩
          intro x hx
          cases hId0 : ((match findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB with
              | some (_, pEntry) => !pEntry.corrupted | none => false) ||
            ((findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB).isSome &&
              checkBundleSpkHonIdeal P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles bundle &&
              (checkBundleProvenanceExact P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles
                rst.mst.hyb.base.opkEntries bundle).2.2))
          · simp only [hId0, Bool.false_eq_true, Bool.false_and, ↓reduceIte, MonadAttach.mem_support_bind] at hx
            rcases hx with ⟨⟨drKey, roCache'⟩, _, ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩, _, hx⟩
            cases hSpqr : P.spqrInitSend drKey.pqrKey spqrCoins with
            | none =>
              simp only [hSpqr, support_pure, Set.mem_singleton_iff] at hx
              subst hx
              exact ⟨hWf.withCachesBump roCache' rootRoCache', rfl⟩
            | some sp =>
              rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩
              simp only [hSpqr, support_pure, Set.mem_singleton_iff] at hx; subst hx
              exact ⟨hFinish false drKey roCache' rk1 ck1_0 rootRoCache' spqrSalt? pqRatchetMsg, rfl⟩
          · simp only [hId0, ↓reduceIte, Bool.true_and, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
            rcases hx with ⟨rk, _, ck, _, pk, _, _, rfl, hx⟩
            cases hCut0 : decide (rst.sendCount < cut)
            · simp only [hCut0, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind] at hx
              rcases hx with ⟨⟨⟨rk1, ck1_0⟩, rootRoCache'⟩, _, hx⟩
              cases hSpqr : P.spqrInitSend pk spqrCoins with
              | none =>
                simp only [hSpqr, support_pure, Set.mem_singleton_iff] at hx
                subst hx
                exact ⟨hWf.withCachesBump _ rootRoCache', rfl⟩
              | some sp =>
                rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩
                simp only [hSpqr, support_pure, Set.mem_singleton_iff] at hx; subst hx
                exact ⟨hFinish true { rootKey := rk, chainKey := ck, pqrKey := pk } _ rk1 ck1_0 rootRoCache' spqrSalt? pqRatchetMsg, rfl⟩
            · simp only [hCut0, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
              rcases hx with ⟨r, _, c, _, _, rfl, hx⟩
              cases hSpqr : P.spqrInitSend pk spqrCoins with
              | none =>
                simp only [hSpqr, support_pure, Set.mem_singleton_iff] at hx
                subst hx
                exact ⟨hWf.withCachesBump _ _, rfl⟩
              | some sp =>
                rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩
                simp only [hSpqr, support_pure, Set.mem_singleton_iff] at hx; subst hx
                exact ⟨hFinish true { rootKey := rk, chainKey := ck, pqrKey := pk } _ r c _ spqrSalt? pqRatchetMsg, rfl⟩
    · simp only [↓reduceIte]; intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hBump
  · simp only [↓reduceIte]; intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hBump

private theorem evalAuthM5RkRecvSchedule_irc_used {S : Setup} (P : Primitives) (cut : Nat)
    (rst : AuthM5SendRkState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (hWf : AuthM5RkWf P rst) :
    ∀ r ∈ support (evalAuthM5RkRecvSchedule P cut rst kEntry bEntry opkPk? secrets msg),
      ∀ e ∈ r.2.2.2.1, rst.mst.hyb.base.usedSendSessions.contains e.1.1 = true := by
  have hTail : ∀ (pqrKey ck1_0 : Bytes) (drKey : DRKey) (rk1 : Bytes) (rc rrc irc mkc : _),
      (∀ e ∈ irc, rst.mst.hyb.base.usedSendSessions.contains e.1.1 = true) →
      ∀ r ∈ support (match P.spqrInitRecv pqrKey msg.pqRatchetMsg with
        | none => pure (none, rc, rrc, irc, mkc)
        | some (_, spqrSalt?) =>
          match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
              (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
          | none => pure (none, rc, rrc, irc, mkc)
          | some pt => pure (some (drKey, rk1, P.chainKdfNext ck1_0, pt), rc, rrc, irc, mkc) :
        ProbComp (AuthM5RecvScheduleRes S)),
      ∀ e ∈ r.2.2.2.1, rst.mst.hyb.base.usedSendSessions.contains e.1.1 = true := by
    intro _ _ _ _ _ _ _ _ hIrc r hr
    split at hr
    · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hIrc
    · split at hr <;> (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hIrc)
  unfold evalAuthM5RkRecvSchedule; dsimp only
  cases hFind : rst.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none =>
    intro r hr; simp only [MonadAttach.mem_support_bind] at hr
    rcases hr with ⟨⟨drKey, _⟩, _, ⟨⟨rk1, ck1_0⟩, _⟩, _, hr⟩
    exact hTail drKey.pqrKey ck1_0 drKey rk1 _ _ _ _ hWf.irc_has_used r hr
  | some s =>
    have hsUsed := (hWf.ideal_has_slot s (List.mem_of_find?_eq_some hFind)).1
    dsimp only
    cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (match lookupSlotOfSid rst.slotOfSid s.sid with
          | some slotIdx => decide (slotIdx < cut) | none => false)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro r hr; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨⟨⟨_, _⟩, _⟩, _, _, rfl, hr⟩
        exact hTail _ _ _ _ _ _ _ _ hWf.irc_has_used r hr
      · simp only [↓reduceIte]
        intro r hr; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨⟨⟨_, _⟩, irc'⟩, hEval, _, rfl, hr⟩
        refine hTail _ _ _ _ _ _ _ _ (fun e he => ?_) r hr
        unfold evalIdealRootCache at hEval; split at hEval
        · simp only [support_pure, Set.mem_singleton_iff] at hEval
          rw [(Prod.mk.inj hEval).2] at he
          exact hWf.irc_has_used e he
        · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hEval
          rcases hEval with ⟨_, _, _, _, hEq2⟩
          rw [(Prod.mk.inj hEq2).2] at he
          exact (List.mem_cons.mp he).elim (fun h => h ▸ hsUsed) (hWf.irc_has_used e)
    · simp only [↓reduceIte]
      cases (match lookupSlotOfSid rst.slotOfSid s.sid with
          | some slotIdx => decide (slotIdx < cut) | none => false)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro r hr; simp only [MonadAttach.mem_support_bind] at hr
        rcases hr with ⟨⟨⟨_, _⟩, _⟩, _, hr⟩
        exact hTail _ _ _ _ _ _ _ _ hWf.irc_has_used r hr
      · simp only [↓reduceIte, pure_bind]
        exact fun r hr => hTail _ _ _ _ _ _ _ _ hWf.irc_has_used r hr

private theorem authM5RkStep_preserves_wf {S : Setup} (P : Primitives) (_hP : CryptoWellFormedPrimitivesδ P)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat) (q : AuthQuery S)
    (rst : AuthM5SendRkState S) (hWf : AuthM5RkWf P rst) :
    ∀ x ∈ support (authM5RkStep S P sampRkAt cut q rst),
      AuthM5RkWf P x.2 ∧
      x.2.sendCount = rst.sendCount + (if isAuthSendQuery (.inr q) then 1 else 0) := by
  have hWfRecv : ∀ (m' : AuthM5State S),
      m'.hyb.base.spkBundles = rst.mst.hyb.base.spkBundles →
      m'.hyb.base.usedSendSessions = rst.mst.hyb.base.usedSendSessions →
      m'.hyb.base.principals = rst.mst.hyb.base.principals →
      m'.hyb.idealSessions = rst.mst.hyb.idealSessions →
      (∀ e ∈ m'.idealRootCache, rst.mst.hyb.base.usedSendSessions.contains e.1.1 = true) →
      AuthM5RkWf P { rst with mst := m' } := fun m' h1 h2 h3 h4 hIrc =>
    ⟨fun p hp => hWf.spk_wf p (h1 ▸ hp), hWf.slot_lt, hWf.slot_unique,
      fun p hp => h2 ▸ hWf.slot_used p hp,
      fun s hs => let ⟨hu, hsl, he⟩ := hWf.ideal_has_slot s (h4 ▸ hs); ⟨h2 ▸ hu, hsl, he⟩,
      fun s1 h1' s2 h2' => hWf.ideal_sid_nodup s1 (h4 ▸ h1') s2 (h4 ▸ h2'),
      fun s hs => let ⟨p, hp, hik⟩ := hWf.ideal_sender_hon s (h4 ▸ hs); ⟨p, h3 ▸ hp, hik⟩,
      fun e he => h2 ▸ hIrc e he⟩
  unfold authM5RkStep
  cases hWon : rst.mst.hyb.base.hasWonAuth with
  | true =>
    cases q <;> intro x hx <;>
      (simp only [hWon, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx;
       dsimp only [isAuthSendQuery];
       first | exact ⟨hWf.bump, by simp⟩ | exact ⟨hWf, by simp⟩)
  | false =>
    simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    cases q with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      dsimp only [isAuthSendQuery]; simp only [↓reduceIte]
      split
      · intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hWf.bump, rfl⟩
      · exact authM5RkSendStep_preserves_wf P sampRkAt cut _ u bundle m0 m1 rst hWf
    | recvOPK k j o msg =>
      dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
      iterate 3 (split; · intro x hx; simp at hx; subst hx; exact ⟨hWf, rfl⟩)
      cases rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
      | none => intro x hx; simp at hx; subst hx; exact ⟨hWf, rfl⟩
      | some pk =>
        cases rst.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => intro x hx; simp at hx; subst hx; exact ⟨hWf, rfl⟩
        | some pb =>
          cases rst.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
          | none => intro x hx; simp at hx; subst hx; exact ⟨hWf, rfl⟩
          | some po =>
            dsimp only
            iterate 2 (split; · intro x hx; simp at hx; subst hx; exact ⟨hWf, rfl⟩)
            cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
            | none => intro x hx; simp at hx; subst hx; exact ⟨hWf, rfl⟩
            | some _ =>
              intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
              rcases hx with ⟨r, hr, rfl⟩
              have hIrc := evalAuthM5RkRecvSchedule_irc_used P cut _ pk.2 pb.2 (some po.2.opkPk) _ msg
                ⟨hWf.spk_wf, hWf.slot_lt, hWf.slot_unique, hWf.slot_used, hWf.ideal_has_slot,
                 hWf.ideal_sid_nodup, hWf.ideal_sender_hon, hWf.irc_has_used⟩ r hr
              obtain ⟨h1, h2, h3, _, h4, h5⟩ := finishAuthM5RecvOPK_fields true P k j o pk.2 pb.2 po.2 _ msg _ r
              exact ⟨hWfRecv _ h1 h2 h3 h4 (h5 ▸ hIrc), rfl⟩
    | recvNoOPK k j l msg =>
      dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
      iterate 3 (split; · intro x hx; simp at hx; subst hx; exact ⟨hWf, rfl⟩)
      cases rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
      | none => intro x hx; simp at hx; subst hx; exact ⟨hWf, rfl⟩
      | some pk =>
        cases rst.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => intro x hx; simp at hx; subst hx; exact ⟨hWf, rfl⟩
        | some pb =>
          dsimp only
          split; · intro x hx; simp at hx; subst hx; exact ⟨hWf, rfl⟩
          cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
          | none => intro x hx; simp at hx; subst hx; exact ⟨hWf, rfl⟩
          | some _ =>
            intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
            rcases hx with ⟨r, hr, rfl⟩
            have hIrc := evalAuthM5RkRecvSchedule_irc_used P cut _ pk.2 pb.2 none _ msg
              ⟨hWf.spk_wf, hWf.slot_lt, hWf.slot_unique, hWf.slot_used, hWf.ideal_has_slot,
               hWf.ideal_sid_nodup, hWf.ideal_sender_hon, hWf.irc_has_used⟩ r hr
            obtain ⟨h1, h2, h3, _, h4, h5⟩ := finishAuthM5RecvNoOPK_fields true P k j l pk.2 pb.2 _ msg _ r
            exact ⟨hWfRecv _ h1 h2 h3 h4 (h5 ▸ hIrc), rfl⟩
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
      intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
      obtain ⟨hUsed, hSpk, hPrin, _⟩ := pqxdhAuthImpl1KeyG_other_props P hq ⟨id, id⟩
      exact ⟨hWf.withBase st' (fun e he => (hSpk e he).elim (hWf.spk_wf e) id) hUsed
        (fun s hs => let ⟨p, hp, hik⟩ := hWf.ideal_sender_hon s hs; let ⟨p', hp', hEq⟩ := hPrin p hp; ⟨p', hp',
            hEq.trans hik⟩), rfl⟩

private theorem evalAuthM5RkRecvSchedule_ge (P : Primitives) {S : Setup} (cut : Nat)
    (rst : AuthM5SendRkState S) (hWf : AuthM5RkWf P rst) (hLe : rst.sendCount ≤ cut)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    evalAuthM5RkRecvSchedule P cut rst kEntry bEntry opkPk? secrets msg =
    evalAuthM5RecvSchedule .g3_6_send P rst.mst kEntry bEntry opkPk? secrets msg := by
  unfold evalAuthM5RkRecvSchedule evalAuthM5RecvSchedule
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
    AuthM5Stage.forcedNone]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases hFind : rst.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none => rfl
  | some s =>
    obtain ⟨_, ⟨k, hk, hlt⟩, _⟩ := hWf.ideal_has_slot s (List.mem_of_find?_eq_some hFind)
    have hkCut : k < cut := Nat.lt_of_lt_of_le hlt hLe
    dsimp only; rw [hk]; simp only [hkCut, decide_true, ↓reduceIte]
    cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) <;> rfl

private theorem simulateQ_authM5RkImpl_end_eq {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (cut : Nat) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (rem : Nat),
      IsQueryBoundP oa isAuthSendQuery rem →
      ∀ (rst : AuthM5SendRkState S), AuthM5RkWf P rst → rst.sendCount + rem ≤ cut →
      Prod.map id AuthM5SendRkState.mst <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5SendRkState S) ProbComp) +
          authM5RkImpl S P (fun _ => sampleBytes32) cut) oa).run rst =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5State S) ProbComp) +
          pqxdhAuthM5Impl1Key .g3_6_send true S P) oa).run rst.mst := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; simp [simulateQ_pure, Prod.map]
  | query_bind t mx ih =>
    intro rem hBd rst hWf hLe
    rw [isQueryBoundP_query_bind_iff] at hBd; rcases hBd with ⟨hHead, hCont⟩
    rcases t with uq | gq
    · have hNotSend : ¬ isAuthSendQuery (S := S) (.inl uq) := id
      simp only [hNotSend, ↓reduceIte] at hCont
      rw [simulateQ_run_query_inl, simulateQ_run_query_inl, map_bind]
      refine bind_congr fun u => ih u rem (hCont u) rst hWf hLe
    · rw [simulateQ_run_query_inr, simulateQ_run_query_inr]
      change Prod.map id AuthM5SendRkState.mst <$>
          (authM5RkStep S P (fun _ => sampleBytes32) cut gq rst >>= fun x => _) =
        (authM5Step .g3_6_send true S P gq rst.mst >>= fun x => _)
      have hStep :
          Prod.map id AuthM5SendRkState.mst <$> authM5RkStep S P (fun _ => sampleBytes32) cut gq rst =
          authM5Step .g3_6_send true S P gq rst.mst :=
        map_mst_authM5RkStep_eq S P cut .g3_6_send gq rst
          (fun hSend sid u bu m0 m1 =>
            have hPos : 0 < rem := hHead.resolve_left (fun h => h hSend)
            map_mst_authM5RkSendStep_aux S P cut .g3_6_send (Or.inr ⟨rfl, fun _ => trivial⟩)
              sid u bu m0 m1 rst (by simp [AuthM5Stage.idealRkSend, show rst.sendCount < cut by omega]) ⟨rfl, rfl, rfl⟩)
          (fun kE bE opk sec msg rRec => evalAuthM5RkRecvSchedule_ge P cut _
            ⟨hWf.spk_wf, hWf.slot_lt, hWf.slot_unique, hWf.slot_used, hWf.ideal_has_slot,
             hWf.ideal_sid_nodup, hWf.ideal_sender_hon, hWf.irc_has_used⟩ (by omega) kE bE opk sec msg)
      rw [← hStep, bind_map_left, map_bind]
      refine bind_congr_of_support _ _ _ (fun x hx => ?_)
      obtain ⟨hWf', hCnt'⟩ := authM5RkStep_preserves_wf P hP (fun _ => sampleBytes32) cut gq rst hWf x hx
      by_cases hSend : isAuthSendQuery (.inr gq)
      · have hPos : 0 < rem := hHead.resolve_left (fun h => h hSend)
        simp only [hSend, ↓reduceIte] at hCont hCnt'
        exact ih x.1 (rem - 1) (hCont x.1) x.2 hWf' (by omega)
      · simp only [hSend, ↓reduceIte, Nat.add_zero] at hCont hCnt'
        exact ih x.1 rem (hCont x.1) x.2 hWf' (by omega)

theorem authM5RkCutExp_end_eq (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    authM5RkCutExp S.N_send_tot S P A.1 = authM5Exp .g3_6_send S P A.1 := by
  unfold authM5RkCutExp authM5Exp authM5ExpWith
  apply bind_congr; intro secb
  have hsim := simulateQ_authM5RkImpl_end_eq P hP S.N_send_tot A.1.run S.N_send_tot
    A.2.2.1 (AuthM5SendRkState.empty S secb) (authM5RkWf_empty S P secb) (by simp [AuthM5SendRkState.empty])
  dsimp only [AuthM5SendRkState.empty] at hsim ⊢
  rw [← hsim, bind_map_left]; rfl

/-! ## Pre-sampling `rkStar` for send slot `idx` -/

private theorem authM5RkStep_eq_of_gt {S : Setup} (P : Primitives) (idx cut : Nat)
    (rkStar : Bytes) (q : AuthQuery S) (rst : AuthM5SendRkState S)
    (hGt : idx < rst.sendCount) :
    authM5RkStep S P (fun k => if k == idx then pure rkStar else sampleBytes32) cut q rst =
    authM5RkStep S P (fun _ => sampleBytes32) cut q rst := by
  have hNe : (rst.sendCount == idx) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hGt)
  unfold authM5RkStep
  cases hWon : rst.mst.hyb.base.hasWonAuth with
  | true => simp only [hWon, ↓reduceIte]
  | false =>
    simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      dsimp only; split; · rfl
      unfold authM5RkSendStep; dsimp only; simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    | _ => rfl

private theorem authM5RkSendStep_sendCount_ge {S : Setup} (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (rst : AuthM5SendRkState S) :
    ∀ x ∈ support (authM5RkSendStep S P sampRkAt cut sid u bundle m0 m1 rst),
      rst.sendCount ≤ x.2.sendCount := by
  unfold authM5RkSendStep; dsimp only
  cases (m0.length != m1.length)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases rst.mst.hyb.base.usedSendSessions.contains sid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact Nat.le_succ _
      | some _ =>
        dsimp only
        by_cases hBadM : (!(match findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB with
            | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1)) = true
        · simp only [hBadM, ↓reduceIte]; intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact Nat.le_succ _
        simp only [Bool.eq_false_iff.mpr hBadM, Bool.false_eq_true, ↓reduceIte]
        by_cases hKosk : (!koskBundleOk P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles
            rst.mst.hyb.base.opkEntries rst.mst.hyb.base.advKeys bundle) = true
        · simp only [hKosk, ↓reduceIte]; intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact Nat.le_succ _
        simp only [Bool.eq_false_iff.mpr hKosk, Bool.false_eq_true, ↓reduceIte]
        intro x hx; simp only [MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨_, _, kemCoins, _, _, _, spqrCoins, _, hx⟩
        revert x hx
        split; · intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact Nat.le_succ _
        cases P.kemEncaps bundle.pqspkB kemCoins with
        | none => intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact Nat.le_succ _
        | some _ =>
          dsimp only; intro x hx
          cases hId0 : ((match findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB with
              | some (_, pEntry) => !pEntry.corrupted | none => false) ||
            ((findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB).isSome &&
              checkBundleSpkHonIdeal P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles bundle &&
              (checkBundleProvenanceExact P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles
                rst.mst.hyb.base.opkEntries bundle).2.2))
          · simp only [hId0, Bool.false_eq_true, Bool.false_and, ↓reduceIte, MonadAttach.mem_support_bind] at hx
            rcases hx with ⟨⟨dk, _⟩, _, _, _, hx⟩
            cases hS : P.spqrInitSend dk.pqrKey spqrCoins <;> (simp only [hS, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact Nat.le_succ _)
          · simp only [hId0, ↓reduceIte, Bool.true_and, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
            rcases hx with ⟨_, _, _, _, pk, _, _, rfl, hx⟩
            cases hCut0 : decide (rst.sendCount < cut)
            · simp only [hCut0, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind] at hx
              rcases hx with ⟨_, _, hx⟩
              cases hS : P.spqrInitSend pk spqrCoins <;> (simp only [hS, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact Nat.le_succ _)
            · simp only [hCut0, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
              rcases hx with ⟨_, _, _, _, _, rfl, hx⟩
              cases hS : P.spqrInitSend pk spqrCoins <;> (simp only [hS, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact Nat.le_succ _)
    · simp only [↓reduceIte]; intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact Nat.le_succ _
  · simp only [↓reduceIte]; intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact Nat.le_succ _

private theorem authM5RkStep_sendCount_ge {S : Setup} (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat) (q : AuthQuery S)
    (rst : AuthM5SendRkState S) :
    ∀ x ∈ support (authM5RkStep S P sampRkAt cut q rst),
      rst.sendCount ≤ x.2.sendCount := by
  unfold authM5RkStep
  cases hWon : rst.mst.hyb.base.hasWonAuth with
  | true =>
    cases q <;> (intro x hx; simp only [hWon, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; dsimp only; omega)
  | false =>
    simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      dsimp only; split
      · intro x hx; simp at hx; subst hx; exact Nat.le_succ _
      · exact authM5RkSendStep_sendCount_ge P sampRkAt cut _ _ _ _ _ rst
    | recvOPK k j o msg =>
      dsimp only
      iterate 3 (split; · intro x hx; simp at hx; subst hx; exact le_rfl)
      cases rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
      | none => intro x hx; simp at hx; subst hx; exact le_rfl
      | some _ =>
        cases rst.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => intro x hx; simp at hx; subst hx; exact le_rfl
        | some pb =>
          cases rst.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
          | none => intro x hx; simp at hx; subst hx; exact le_rfl
          | some _ =>
            dsimp only
            iterate 2 (split; · intro x hx; simp at hx; subst hx; exact le_rfl)
            cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
            | none => intro x hx; simp at hx; subst hx; exact le_rfl
            | some _ =>
              intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
              rcases hx with ⟨_, _, rfl⟩; exact le_rfl
    | recvNoOPK k j l msg =>
      dsimp only
      iterate 3 (split; · intro x hx; simp at hx; subst hx; exact le_rfl)
      cases rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
      | none => intro x hx; simp at hx; subst hx; exact le_rfl
      | some _ =>
        cases rst.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => intro x hx; simp at hx; subst hx; exact le_rfl
        | some pb =>
          dsimp only
          split; · intro x hx; simp at hx; subst hx; exact le_rfl
          cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
          | none => intro x hx; simp at hx; subst hx; exact le_rfl
          | some _ =>
            intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
            rcases hx with ⟨_, _, rfl⟩; exact le_rfl
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; exact le_rfl

private theorem evalDist_preSample_rkStar_gt {S : Setup} (P : Primitives)
    (idx cut : Nat) (rkStar : Bytes) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (rst : AuthM5SendRkState S), idx < rst.sendCount →
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5SendRkState S) ProbComp) +
          authM5RkImpl S P (fun k => if k == idx then pure rkStar else sampleBytes32) cut) oa).run rst =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5SendRkState S) ProbComp) +
          authM5RkImpl S P (fun _ => sampleBytes32) cut) oa).run rst := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _; rfl
  | query_bind t mx ih =>
    intro rst hGt
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl, simulateQ_run_query_inl]
      refine bind_congr fun u => ih u rst hGt
    · rw [simulateQ_run_query_inr, simulateQ_run_query_inr]
      change (authM5RkStep S P _ cut gq rst >>= _) = (authM5RkStep S P _ cut gq rst >>= _)
      rw [authM5RkStep_eq_of_gt P idx cut rkStar gq rst hGt]
      refine bind_congr_of_support _ _ _ (fun x hx => ?_)
      have hMono := authM5RkStep_sendCount_ge P (fun _ => sampleBytes32) cut gq rst x hx
      exact ih x.1 x.2 (Nat.lt_of_lt_of_le hGt hMono)

private theorem evalDist_preSample_rkStar_eq {S : Setup} (P : Primitives) (idx cut : Nat) :
    ∀ {α β : Type} [MeasurableSpace β] (oa : OracleComp (unifSpec + authSpec S) α)
      (rst : AuthM5SendRkState S) (fin : α × AuthM5SendRkState S → ProbComp β),
      𝒟[sampleBytes32 >>= fun rkStar =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5SendRkState S) ProbComp) +
            authM5RkImpl S P (fun k => if k == idx then pure rkStar else sampleBytes32) cut)
            oa).run rst >>= fin] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5SendRkState S) ProbComp) +
            authM5RkImpl S P (fun _ => sampleBytes32) cut) oa).run rst >>= fin] := by
  intro α β _ oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro rst fin
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact OracleComp.evalDist_bind_const sampleBytes32 _
  | query_bind t mx ih =>
    intro rst fin
    by_cases hGt : idx < rst.sendCount
    · have hCon : ∀ rkStar,
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5SendRkState S) ProbComp) +
            authM5RkImpl S P (fun k => if k == idx then pure rkStar else sampleBytes32) cut)
            (liftM (OracleSpec.query t) >>= mx)).run rst =
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5SendRkState S) ProbComp) +
            authM5RkImpl S P (fun _ => sampleBytes32) cut)
            (liftM (OracleSpec.query t) >>= mx)).run rst :=
        fun rkStar => evalDist_preSample_rkStar_gt P idx cut rkStar _ rst hGt
      have hEq : (sampleBytes32 >>= fun rkStar =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5SendRkState S) ProbComp) +
            authM5RkImpl S P (fun k => if k == idx then pure rkStar else sampleBytes32) cut)
            (liftM (OracleSpec.query t) >>= mx)).run rst >>= fin) =
          (sampleBytes32 >>= fun _ =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5SendRkState S) ProbComp) +
            authM5RkImpl S P (fun _ => sampleBytes32) cut)
            (liftM (OracleSpec.query t) >>= mx)).run rst >>= fin) := by
        refine bind_congr fun rkStar => by rw [hCon rkStar]
      rw [hEq]
      exact OracleComp.evalDist_bind_const sampleBytes32 _
    · rcases t with uq | gq
      · simp only [simulateQ_run_query_inl, bind_assoc]
        rw [OracleComp.evalDist_bind_bind_swap sampleBytes32]
        exact OracleComp.evalDist_bind_congr_of_support _ _ _ (fun u _ => ih u rst fin)
      · simp only [simulateQ_run_query_inr, bind_assoc]
        change 𝒟[sampleBytes32 >>= fun rkStar => authM5RkStep S P _ cut gq rst >>= fun x => _] =
          𝒟[authM5RkStep S P _ cut gq rst >>= fun x => _]
        by_cases hEqIdx : rst.sendCount = idx
        · unfold authM5RkStep
          cases hWon : rst.mst.hyb.base.hasWonAuth with
          | true =>
            cases gq <;>
            · simp only [hWon, ↓reduceIte, pure_bind]
              exact ih .noneResp _ fin
          | false =>
            simp only [hWon, Bool.false_eq_true, ↓reduceIte]
            cases gq with
            | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
              dsimp only
              split
              · simp only [pure_bind]; exact ih .noneResp _ fin
              · unfold authM5RkSendStep; dsimp only
                cases (m0.length != m1.length)
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases rst.mst.hyb.base.usedSendSessions.contains _
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    cases rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
                    | none => simp only [pure_bind]; exact ih .noneResp _ fin
                    | some p =>
                      rcases p with ⟨_, uEntry⟩; dsimp only
                      by_cases hBadM : (!(match findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB with
                          | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1)) = true
                      · simp only [hBadM, ↓reduceIte, pure_bind]; exact ih .noneResp _ fin
                      simp only [Bool.eq_false_iff.mpr hBadM, Bool.false_eq_true, ↓reduceIte]
                      by_cases hKosk : (!koskBundleOk P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles
                          rst.mst.hyb.base.opkEntries rst.mst.hyb.base.advKeys bundle) = true
                      · simp only [hKosk, ↓reduceIte, pure_bind]; exact ih .noneResp _ fin
                      simp only [Bool.eq_false_iff.mpr hKosk, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                      rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleScalar32]
                      refine OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun ekASk _ => ?_
                      rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleCoins32]
                      refine OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun kemCoins _ => ?_
                      rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleScalar32]
                      refine OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun ephASk _ => ?_
                      rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleCoins32]
                      refine OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun spqrCoins _ => ?_
                      split; · simp only [pure_bind]; exact ih .noneResp _ fin
                      cases P.kemEncaps bundle.pqspkB kemCoins with
                      | none => simp only [pure_bind]; exact ih .noneResp _ fin
                      | some km =>
                        rcases km with ⟨ss, kemCt⟩; dsimp only
                        cases ((match findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB with
                            | some (_, pEntry) => !pEntry.corrupted | none => false) ||
                          ((findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB).isSome &&
                            checkBundleSpkHonIdeal P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles bundle &&
                            (checkBundleProvenanceExact P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles
                              rst.mst.hyb.base.opkEntries bundle).2.2))
                        · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, bind_assoc]
                          rw [OracleComp.evalDist_bind_bind_swap sampleBytes32]
                          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun dkp _ => ?_
                          rw [OracleComp.evalDist_bind_bind_swap sampleBytes32]
                          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp _ => ?_
                          cases P.spqrInitSend dkp.1.pqrKey spqrCoins <;>
                            (simp only [pure_bind]; exact ih _ _ fin)
                        · simp only [↓reduceIte, Bool.true_and, hEqIdx, beq_self_eq_true, pure_bind, bind_assoc]
                          refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun rkStar _ => ?_
                          refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ck _ => ?_
                          refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun pk _ => ?_
                          cases decide (idx < cut)
                          · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
                            refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp _ => ?_
                            cases P.spqrInitSend pk spqrCoins <;>
                              (simp only [pure_bind]; rw [evalDist_preSample_rkStar_gt P idx cut rkStar _ _ (by dsimp only; omega)])
                          · simp only [↓reduceIte, bind_assoc]
                            refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun r _ => ?_
                            refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun c _ => ?_
                            cases P.spqrInitSend pk spqrCoins <;>
                              (simp only [pure_bind]; rw [evalDist_preSample_rkStar_gt P idx cut rkStar _ _ (by dsimp only; omega)])
                  · simp only [↓reduceIte, pure_bind]; exact ih .noneResp _ fin
                · simp only [↓reduceIte, pure_bind]; exact ih .noneResp _ fin
            | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
            | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
              rw [OracleComp.evalDist_bind_bind_swap sampleBytes32]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ (fun x _ => ih x.1 x.2 fin)
        · have hNe : (rst.sendCount == idx) = false := beq_eq_false_iff_ne.mpr hEqIdx
          have hSame : ∀ rkStar,
              authM5RkStep S P (fun k => if k == idx then pure rkStar else sampleBytes32) cut gq rst =
              authM5RkStep S P (fun _ => sampleBytes32) cut gq rst := by
            intro rkStar
            unfold authM5RkStep
            cases hWon : rst.mst.hyb.base.hasWonAuth with
            | true => simp only [hWon, ↓reduceIte]
            | false =>
              simp only [hWon, Bool.false_eq_true, ↓reduceIte]
              cases gq with
              | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
                dsimp only; split; · rfl
                unfold authM5RkSendStep; dsimp only; simp only [hNe, Bool.false_eq_true, ↓reduceIte]
              | _ => rfl
          have hEq : (sampleBytes32 >>= fun rkStar =>
              authM5RkStep S P (fun k => if k == idx then pure rkStar else sampleBytes32) cut gq rst >>= fun x =>
                (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                  (StateT (AuthM5SendRkState S) ProbComp) +
                  authM5RkImpl S P (fun k => if k == idx then pure rkStar else sampleBytes32) cut)
                  (mx x.1)).run x.2 >>= fin) =
              (sampleBytes32 >>= fun rkStar =>
              authM5RkStep S P (fun _ => sampleBytes32) cut gq rst >>= fun x =>
                (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                  (StateT (AuthM5SendRkState S) ProbComp) +
                  authM5RkImpl S P (fun k => if k == idx then pure rkStar else sampleBytes32) cut)
                  (mx x.1)).run x.2 >>= fin) := by
            refine bind_congr fun rkStar => by rw [hSame rkStar]
          rw [hEq, OracleComp.evalDist_bind_bind_swap sampleBytes32]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ (fun x _ => ih x.1 x.2 fin)

/-! ## Per-step coupling up to bad (`cacheHasRkM5 rkStar rootRoCache`) -/

@[expose] def setSlotRkIdealSessionM5 {S : Setup} (tbl : List (SessionId S × Nat))
    (idx : Nat) (rkStar : Bytes) (s : IdealAuthSession S) : IdealAuthSession S :=
  if lookupSlotOfSid tbl s.sid == some idx then
    { s with drKey := { s.drKey with rootKey := rkStar } }
  else
    s

private theorem matchIdealAuthHandshake_setSlotRkM5 {S : Setup} (P : Primitives)
    (tbl : List (SessionId S × Nat)) (idx : Nat) (rkStar : Bytes)
    (ikBPk spkBPk : Bytes) (opkBPk? : Option Bytes) (pqspkBPk : Bytes)
    (hdr : HandshakeHdr) (s : IdealAuthSession S) :
    matchIdealAuthHandshake P ikBPk spkBPk opkBPk? pqspkBPk hdr
      (setSlotRkIdealSessionM5 tbl idx rkStar s) =
    matchIdealAuthHandshake P ikBPk spkBPk opkBPk? pqspkBPk hdr s := by
  unfold setSlotRkIdealSessionM5; split <;> rfl

private theorem find?_matchIdealAuthHandshake_map_setSlotRkM5 {S : Setup} (P : Primitives)
    (tbl : List (SessionId S × Nat)) (idx : Nat) (rkStar : Bytes)
    (ikBPk spkBPk : Bytes) (opkBPk? : Option Bytes) (pqspkBPk : Bytes)
    (hdr : HandshakeHdr) :
    ∀ (L : List (IdealAuthSession S)),
      (L.map (setSlotRkIdealSessionM5 tbl idx rkStar)).find?
        (matchIdealAuthHandshake P ikBPk spkBPk opkBPk? pqspkBPk hdr) =
      (L.find? (matchIdealAuthHandshake P ikBPk spkBPk opkBPk? pqspkBPk hdr)).map
        (setSlotRkIdealSessionM5 tbl idx rkStar)
  | [] => rfl
  | s :: rest => by
    simp only [List.map_cons, List.find?_cons, matchIdealAuthHandshake_setSlotRkM5]
    split
    · rfl
    · exact find?_matchIdealAuthHandshake_map_setSlotRkM5 P tbl idx rkStar ikBPk spkBPk opkBPk? pqspkBPk hdr rest

private theorem dhRatchet_eq_iff_sameEphM5 (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (spkSk spkPk ephASk ephAPk peerSpkPk msgEphAPk : Bytes)
    (hSpkLen : spkSk.length = 32) (hSpkPk : spkPk = P.x25519Base spkSk)
    (hEphPk : ephAPk = P.x25519Base ephASk)
    (hPeerSpk : P.pow8 spkPk = P.pow8 peerSpkPk)
    (hMsgEphLen : msgEphAPk.length = 32) :
    (P.x25519 spkSk msgEphAPk == P.x25519 ephASk peerSpkPk) = (P.pow8 msgEphAPk == P.pow8 ephAPk) := by
  have hComm : P.x25519 spkSk ephAPk = P.x25519 ephASk peerSpkPk := by
    have hPowBase : P.pow8 (P.x25519Base spkSk) = P.pow8 peerSpkPk := hSpkPk ▸ hPeerSpk
    rw [hEphPk, hP.x25519_comm spkSk ephASk]
    exact hP.x25519_pow8_congr ephASk (P.x25519Base spkSk) peerSpkPk
      (hP.x25519Base_len spkSk) (hP.pow8_base_len peerSpkPk spkSk hPowBase.symm) hPowBase
  rw [← hComm]
  exact Bool.eq_iff_iff.mpr (by
    rw [beq_iff_eq, beq_iff_eq]
    exact x25519_eq_iff_pow8_eq P hP spkSk msgEphAPk ephAPk hSpkLen hMsgEphLen
      (hEphPk ▸ hP.x25519Base_len ephASk))

/-- Agreement relation between `cut = idx` (pre-sampled `rkStar`) and `cut = idx + 1` (fresh `rk`),
    up to the bad event `cacheHasRkM5 rkStar r6.mst.hyb.base.rootRoCache = true`. -/
@[expose] def AgreeOffRkM5 {S : Setup} (P : Primitives) (rkStar : Bytes) (idx : Nat)
    (r5 r6 : AuthM5SendRkState S) : Prop :=
  ∃ (c5 : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc5 : List ((SessionId S × Bytes) × (Bytes × Bytes))),
    r5 = { mst :=
            { hyb := { r6.mst.hyb with
                base := { r6.mst.hyb.base with rootRoCache := c5 }
                idealSessions := r6.mst.hyb.idealSessions.map
                  (setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar) }
              idealRootCache := irc5
              mkSaltCache := r6.mst.mkSaltCache }
           sendCount := r6.sendCount
           slotOfSid := r6.slotOfSid } ∧
    cacheHasRkM5 rkStar r6.mst.hyb.base.rootRoCache = false ∧
    filterOutRkM5 rkStar c5 = r6.mst.hyb.base.rootRoCache ∧
    (r6.sendCount ≤ idx → c5 = r6.mst.hyb.base.rootRoCache) ∧
    (∀ sid dh, lookupSlotOfSid r6.slotOfSid sid ≠ some idx →
      irc5.find? (fun (k, _) => k == (sid, dh)) =
      r6.mst.idealRootCache.find? (fun (k, _) => k == (sid, dh))) ∧
    AuthM5RkWf P r6 ∧
    (∀ s ∈ r6.mst.hyb.idealSessions, lookupSlotOfSid r6.slotOfSid s.sid = some idx →
      ∃ ephASk : Bytes, s.ephAPk = P.x25519Base ephASk ∧
        ∀ dh : Bytes,
          (c5.find? (fun (inp, _) => inp == (rkStar, dh))).map Prod.snd =
            if dh == P.x25519 ephASk s.peerSpkPk then some (s.rk1, s.ck1_0)
            else (r6.mst.idealRootCache.find? (fun (k, _) => k == (s.sid, dh))).map Prod.snd)

private theorem AgreeOffRkM5.empty {S : Setup} (P : Primitives) (rkStar : Bytes) (idx : Nat) (secb : Bool) :
    AgreeOffRkM5 P rkStar idx (AuthM5SendRkState.empty S secb) (AuthM5SendRkState.empty S secb) :=
  ⟨[], [], rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl, authM5RkWf_empty S P secb, fun _ h => nomatch h⟩

private theorem find?_rk_none_of_cacheHasRk_false (rkStar dh : Bytes) :
    ∀ (c : List ((Bytes × Bytes) × (Bytes × Bytes))),
      cacheHasRkM5 rkStar c = false →
      c.find? (fun (inp, _) => inp == (rkStar, dh)) = none
  | [], _ => rfl
  | ((rk', dh'), out) :: rest, h => by
    unfold cacheHasRkM5 at h; simp only [List.any_cons, Bool.or_eq_false_iff] at h
    have hHead : ((rk', dh') == (rkStar, dh)) = false := by
      rw [beq_eq_false_iff_ne]; intro hEq
      have h1 := h.1; rw [(Prod.mk.inj hEq).1] at h1; simp at h1
    simp only [List.find?_cons, hHead]
    exact find?_rk_none_of_cacheHasRk_false rkStar dh rest h.2

private theorem find?_eq_filterOutRkM5_of_ne (rkStar rk dh : Bytes) (hNe : rk ≠ rkStar) :
    ∀ (c : List ((Bytes × Bytes) × (Bytes × Bytes))),
      c.find? (fun (inp, _) => inp == (rk, dh)) =
      (filterOutRkM5 rkStar c).find? (fun (inp, _) => inp == (rk, dh))
  | [] => rfl
  | ((rk', dh'), out) :: rest => by
    unfold filterOutRkM5; simp only [List.filter_cons]
    by_cases hRk : (rk' != rkStar) = true
    · simp only [hRk, ↓reduceIte, List.find?_cons]
      split
      · rfl
      · exact find?_eq_filterOutRkM5_of_ne rkStar rk dh hNe rest
    · have hRkEq : rk' = rkStar := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hRk; exact hRk
      have hHead : ((rk', dh') == (rk, dh)) = false := by
        rw [beq_eq_false_iff_ne]; intro hEq; exact hNe ((Prod.mk.inj hEq).1.symm.trans hRkEq)
      simp only [hRk, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hHead]
      exact find?_eq_filterOutRkM5_of_ne rkStar rk dh hNe rest

private theorem relProbUpToBad_evalRootKdfOrRo_m5 (P : Primitives) (rkStar rk dh : Bytes)
    (c5 c6 : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (hFilter : filterOutRkM5 rkStar c5 = c6)
    (hNoRk : cacheHasRkM5 rkStar c6 = false) :
    RelProbUpToBad
      (fun y5 y6 => y5.1 = y6.1 ∧
        filterOutRkM5 rkStar y5.2 = y6.2 ∧
        cacheHasRkM5 rkStar y6.2 = false ∧
        (c5 = c6 → y5.2 = y6.2) ∧
        (∀ dh0, y5.2.find? (fun (inp, _) => inp == (rkStar, dh0)) =
          c5.find? (fun (inp, _) => inp == (rkStar, dh0))))
      (fun y6 => cacheHasRkM5 rkStar y6.2)
      (evalRootKdfOrRo true P c5 rk dh)
      (evalRootKdfOrRo true P c6 rk dh) := by
  unfold evalRootKdfOrRo
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hEq : rk = rkStar
  · subst hEq
    have hNone6 : c6.find? (fun (inp, _) => inp == (rk, dh)) = none :=
      find?_rk_none_of_cacheHasRk_false rk dh c6 hNoRk
    rw [hNone6]
    have hBad6 : ∀ y6 ∈ support (sampleBytes32 >>= fun r => sampleBytes32 >>= fun c =>
        pure ((r, c), ((rk, dh), (r, c)) :: c6)), cacheHasRkM5 rk y6.2 = true := by
      intro y6 hy6
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy6
      rcases hy6 with ⟨r, _, c, _, rfl⟩
      unfold cacheHasRkM5; simp
    exact RelProbUpToBad.bad6 _ _ hBad6
  · have hFind : c5.find? (fun (inp, _) => inp == (rk, dh)) =
        c6.find? (fun (inp, _) => inp == (rk, dh)) := by
      rw [← hFilter]; exact find?_eq_filterOutRkM5_of_ne rkStar rk dh hEq c5
    rw [hFind]
    cases c6.find? (fun (inp, _) => inp == (rk, dh)) with
    | some p =>
      exact RelProbUpToBad.of_pure ⟨rfl, hFilter, hNoRk, id, fun _ => rfl⟩
    | none =>
      refine RelProbUpToBad.bind_same sampleBytes32 fun r =>
        RelProbUpToBad.bind_same sampleBytes32 fun c =>
          RelProbUpToBad.of_pure ?_
      have hBne : (rk != rkStar) = true := bne_iff_ne.mpr hEq
      have hBeqF : (rk == rkStar) = false := beq_eq_false_iff_ne.mpr hEq
      refine ⟨rfl, ?_, ?_, fun h => by rw [h], fun dh0 => ?_⟩
      · unfold filterOutRkM5; simp only [List.filter_cons, hBne, ↓reduceIte]; exact congrArg _ hFilter
      · unfold cacheHasRkM5; simp only [List.any_cons, hBeqF, Bool.false_or]; exact hNoRk
      · have hNeP : ((rk, dh) == (rkStar, dh0)) = false := by
          rw [beq_eq_false_iff_ne]; intro h; exact hEq (Prod.mk.inj h).1
        simp only [List.find?_cons, hNeP]

private theorem cacheHasRkM5_mono_step (rkStar : Bytes)
    {c c' : List ((Bytes × Bytes) × (Bytes × Bytes))}
    (hStep : c' = c ∨ ∃ e, c' = e :: c) :
    cacheHasRkM5 rkStar c = true → cacheHasRkM5 rkStar c' = true := by
  intro h; rcases hStep with rfl | ⟨e, rfl⟩
  · exact h
  · unfold cacheHasRkM5 at h ⊢; simp [h]

private theorem evalAuthM5RkRecvSchedule_rootRoCache_step {S : Setup} (P : Primitives) (cut : Nat)
    (rst : AuthM5SendRkState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    ∀ r ∈ support (evalAuthM5RkRecvSchedule P cut rst kEntry bEntry opkPk? secrets msg),
      r.2.2.1 = rst.mst.hyb.base.rootRoCache ∨
      ∃ e, r.2.2.1 = e :: rst.mst.hyb.base.rootRoCache := by
  have hTail : ∀ (drKey : DRKey) (rk1 ck1_0 : Bytes) rc rrc irc mkc,
      ∀ r ∈ support (match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
        | none => pure ((none : Option (DRKey × Bytes × Bytes × Bytes)), rc, rrc, irc, mkc)
        | some (_, spqrSalt?) =>
          let mk := P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?
          let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
          match P.aeadDec mk ad msg.aeadCt with
          | none => pure (none, rc, rrc, irc, mkc)
          | some pt =>
            pure (some (drKey, rk1, P.chainKdfNext ck1_0, pt), rc, rrc, irc,
                mkc) : ProbComp (AuthM5RecvScheduleRes S)),
      r.2.2.1 = rrc := by
    intro drKey _ _ _ _ _ _ r hr
    split at hr
    · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
    · dsimp only at hr; split at hr <;> (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl)
  unfold evalAuthM5RkRecvSchedule; dsimp only
  cases rst.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none =>
    intro r hr; simp only [MonadAttach.mem_support_bind] at hr
    rcases hr with ⟨⟨drKey, _⟩, _, ⟨⟨_, _⟩, rrc0⟩, hr0, hr⟩
    rw [hTail drKey _ _ _ _ _ _ r hr]; exact evalRootKdfOrRo_step P _ _ _ _ hr0
  | some s =>
    dsimp only
    cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) <;>
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (match lookupSlotOfSid rst.slotOfSid s.sid with
          | some slotIdx => decide (slotIdx < cut) | none => false)
      · simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
        intro r hr
        first
        | (rcases hr with ⟨⟨_, rrc0⟩, hr0, _, rfl,
            hr⟩; rw [hTail s.drKey _ _ _ _ _ _ r hr]; exact evalRootKdfOrRo_step P _ _ _ _ hr0)
        | (rcases hr with ⟨⟨_, rrc0⟩, hr0,
            hr⟩; rw [hTail s.drKey _ _ _ _ _ _ r hr]; exact evalRootKdfOrRo_step P _ _ _ _ hr0)
      · simp only [↓reduceIte, pure_bind, MonadAttach.mem_support_bind]
        intro r hr
        first
        | (rcases hr with ⟨⟨_, _⟩, _, hr⟩; rw [hTail s.drKey _ _ _ _ _ _ r hr]; exact Or.inl rfl)
        | (rw [hTail s.drKey _ _ _ _ _ _ r hr]; exact Or.inl rfl)

private theorem authM5RkStep_rootRoCache_step {S : Setup} (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat) (q : AuthQuery S)
    (rst : AuthM5SendRkState S) :
    ∀ y ∈ support (authM5RkStep S P sampRkAt cut q rst),
      y.2.mst.hyb.base.rootRoCache = rst.mst.hyb.base.rootRoCache ∨
      ((isAuthSendQuery (.inr q) ∨ isAuthRecvQuery (.inr q) ∨ isAuthRoRootQuery (.inr q)) ∧
        ∃ e, y.2.mst.hyb.base.rootRoCache = e :: rst.mst.hyb.base.rootRoCache) := by
  unfold authM5RkStep
  cases hWon : rst.mst.hyb.base.hasWonAuth with
  | true =>
    cases q <;> intro y hy <;>
      (simp only [hWon, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl)
  | false =>
    simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    cases q with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      dsimp only
      split; · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
      unfold authM5RkSendStep; dsimp only
      cases (m0.length != m1.length)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases rst.mst.hyb.base.usedSendSessions.contains _
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
          | none => intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
          | some _ =>
            dsimp only
            by_cases hBadM : (!(match findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB with
                | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1)) = true
            · simp only [hBadM, ↓reduceIte]
              intro y hy
              simp only [support_pure, Set.mem_singleton_iff] at hy
              subst hy
              exact Or.inl rfl
            simp only [Bool.eq_false_iff.mpr hBadM, Bool.false_eq_true, ↓reduceIte]
            by_cases hKosk : (!koskBundleOk P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles
                rst.mst.hyb.base.opkEntries rst.mst.hyb.base.advKeys bundle) = true
            · simp only [hKosk, ↓reduceIte]
              intro y hy
              simp only [support_pure, Set.mem_singleton_iff] at hy
              subst hy
              exact Or.inl rfl
            simp only [Bool.eq_false_iff.mpr hKosk, Bool.false_eq_true, ↓reduceIte]
            intro y hy; simp only [MonadAttach.mem_support_bind] at hy
            rcases hy with ⟨ekASk, _, kemCoins, _, ephASk, _, spqrCoins, _, hy⟩
            revert y hy
            split; · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
            cases P.kemEncaps bundle.pqspkB kemCoins with
            | none => intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
            | some _ =>
              dsimp only; intro y hy
              cases hId0 : ((match findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB with
                  | some (_, pEntry) => !pEntry.corrupted | none => false) ||
                ((findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB).isSome &&
                  checkBundleSpkHonIdeal P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles bundle &&
                  (checkBundleProvenanceExact P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles
                    rst.mst.hyb.base.opkEntries bundle).2.2))
              · simp only [hId0, Bool.false_eq_true, Bool.false_and, ↓reduceIte, MonadAttach.mem_support_bind] at hy
                rcases hy with ⟨⟨dk, _⟩, _, ⟨_, rrc'⟩, hrrc, hy⟩
                have hSub := evalRootKdfOrRo_step P _ _ _ _ hrrc
                cases hSpqr : P.spqrInitSend dk.pqrKey spqrCoins with
                | none =>
                  simp only [hSpqr, support_pure,
                      Set.mem_singleton_iff] at hy; subst hy; exact hSub.elim Or.inl (fun ⟨e,
                          h⟩ => Or.inr ⟨Or.inl trivial, e, h⟩)
                | some _ =>
                  simp only [hSpqr, support_pure, Set.mem_singleton_iff] at hy
                  subst hy
                  dsimp only
                  unfold finishAuthM5Send
                  dsimp only
                  cases (findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB).isSome <;>
                    exact hSub.elim Or.inl (fun ⟨e, h⟩ => Or.inr ⟨Or.inl trivial, e, h⟩)
              · simp only [hId0, ↓reduceIte, Bool.true_and, MonadAttach.mem_support_bind, support_pure,
                    Set.mem_singleton_iff] at hy
                rcases hy with ⟨_, _, _, _, pk, _, _, rfl, hy⟩
                cases hCut0 : decide (rst.sendCount < cut)
                · simp only [hCut0, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind] at hy
                  rcases hy with ⟨⟨_, rrc'⟩, hrrc, hy⟩
                  have hSub := evalRootKdfOrRo_step P _ _ _ _ hrrc
                  cases hSpqr : P.spqrInitSend pk spqrCoins with
                  | none =>
                    simp only [hSpqr, support_pure,
                        Set.mem_singleton_iff] at hy; subst hy; exact hSub.elim Or.inl (fun ⟨e,
                            h⟩ => Or.inr ⟨Or.inl trivial, e, h⟩)
                  | some _ =>
                    simp only [hSpqr, support_pure, Set.mem_singleton_iff] at hy
                    subst hy
                    dsimp only
                    unfold finishAuthM5Send
                    dsimp only
                    cases (findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB).isSome <;>
                      exact hSub.elim Or.inl (fun ⟨e, h⟩ => Or.inr ⟨Or.inl trivial, e, h⟩)
                · simp only [hCut0, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
                  rcases hy with ⟨_, _, _, _, _, rfl, hy⟩
                  cases hSpqr : P.spqrInitSend pk spqrCoins with
                  | none => simp only [hSpqr, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
                  | some _ =>
                    simp only [hSpqr, support_pure, Set.mem_singleton_iff] at hy
                    subst hy
                    dsimp only
                    unfold finishAuthM5Send
                    dsimp only
                    cases (findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB).isSome <;> exact Or.inl rfl
        · simp only [↓reduceIte]; intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
      · simp only [↓reduceIte]
        intro y hy
        simp only [support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact Or.inl rfl
    | recvOPK k j o msg =>
      dsimp only
      iterate 3 (split; · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl)
      cases rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
      | none => intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
      | some pk =>
        cases rst.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
        | some pb =>
          cases rst.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
          | none => intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
          | some po =>
            dsimp only
            iterate 2 (split; · intro y hy; simp only [support_pure,
                Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl)
            cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
            | none => intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
            | some ss =>
              intro y hy; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
              rcases hy with ⟨sr, hSch, rfl⟩
              dsimp only; rw [(finishAuthM5RecvOPK_fields true P k j o pk.2 pb.2 po.2 _ msg _ sr).2.2.2.1]
              exact (evalAuthM5RkRecvSchedule_rootRoCache_step P cut _ pk.2 pb.2 (some po.2.opkPk) _ msg sr hSch).elim
                Or.inl (fun ⟨e, h⟩ => Or.inr ⟨Or.inr (Or.inl trivial), e, h⟩)
    | recvNoOPK k j l msg =>
      dsimp only
      iterate 3 (split; · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl)
      cases rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
      | none => intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
      | some pk =>
        cases rst.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
        | some pb =>
          dsimp only
          split; · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
          cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
          | none => intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
          | some ss =>
            intro y hy; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
            rcases hy with ⟨sr, hSch, rfl⟩
            dsimp only; rw [(finishAuthM5RecvNoOPK_fields true P k j l pk.2 pb.2 _ msg _ sr).2.2.2.1]
            exact (evalAuthM5RkRecvSchedule_rootRoCache_step P cut _ pk.2 pb.2 none _ msg sr hSch).elim
              Or.inl (fun ⟨e, h⟩ => Or.inr ⟨Or.inr (Or.inl trivial), e, h⟩)
    | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
      intro y hy; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
      rcases hy with ⟨⟨resp, st'⟩, hq, rfl⟩
      have hP' := (pqxdhAuthImpl1KeyG_other_props P hq ⟨id, id⟩).2.2.2
      exact hP'.elim Or.inl (fun ⟨hRo, e, hE⟩ => Or.inr ⟨Or.inr (Or.inr hRo), e, hE⟩)

private theorem simulateQ_authM5RkImpl_rootRoCache_length_le {S : Setup} (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (nSend nRecv nRoRoot : Nat),
      IsQueryBoundP oa isAuthSendQuery nSend →
      IsQueryBoundP oa isAuthRecvQuery nRecv →
      IsQueryBoundP oa isAuthRoRootQuery nRoRoot →
      ∀ (rst : AuthM5SendRkState S),
      ∀ y ∈ support ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5SendRkState S) ProbComp) + authM5RkImpl S P sampRkAt cut) oa).run rst),
        y.2.mst.hyb.base.rootRoCache.length ≤
          rst.mst.hyb.base.rootRoCache.length + nSend + nRecv + nRoRoot := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _ _ _ _ _ rst y hy
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy; dsimp only; omega
  | query_bind t mx ih =>
    intro nSend nRecv nRoRoot hS hR hO rst y hy
    rw [isQueryBoundP_query_bind_iff] at hS hR hO
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl, MonadAttach.mem_support_bind] at hy
      rcases hy with ⟨u, _, hy⟩
      have h1 : ¬ isAuthSendQuery (S := S) (.inl uq) := id
      have h2 : ¬ isAuthRecvQuery (S := S) (.inl uq) := id
      have h3 : ¬ isAuthRoRootQuery (S := S) (.inl uq) := id
      simp only [h1, h2, h3, ↓reduceIte] at hS hR hO
      exact ih u nSend nRecv nRoRoot (hS.2 u) (hR.2 u) (hO.2 u) rst y hy
    · rw [simulateQ_run_query_inr, MonadAttach.mem_support_bind] at hy
      rcases hy with ⟨x, hx, hy⟩
      have hStep := authM5RkStep_rootRoCache_step P sampRkAt cut gq rst x hx
      by_cases hSend : isAuthSendQuery (.inr gq)
      · have hPos : 0 < nSend := by
          rcases hS.1 with h | h
          · exact False.elim (h hSend)
          · exact h
        have hNR : ¬ isAuthRecvQuery (.inr gq) := by cases gq <;> simp_all [isAuthSendQuery, isAuthRecvQuery]
        have hNO : ¬ isAuthRoRootQuery (.inr gq) := by cases gq <;> simp_all [isAuthSendQuery, isAuthRoRootQuery]
        simp only [hSend, hNR, hNO, ↓reduceIte] at hS hR hO
        have hRec := ih x.1 (nSend - 1) nRecv nRoRoot (hS.2 x.1) (hR.2 x.1) (hO.2 x.1) x.2 y hy
        rcases hStep with hEq | ⟨_, e, hCons⟩
        · rw [hEq] at hRec; omega
        · rw [hCons, List.length_cons] at hRec; omega
      · by_cases hRecv : isAuthRecvQuery (.inr gq)
        · have hPos : 0 < nRecv := by
            rcases hR.1 with h | h
            · exact False.elim (h hRecv)
            · exact h
          have hNO : ¬ isAuthRoRootQuery (.inr gq) := by cases gq <;> simp_all [isAuthRecvQuery, isAuthRoRootQuery]
          simp only [hSend, hRecv, hNO, ↓reduceIte] at hS hR hO
          have hRec := ih x.1 nSend (nRecv - 1) nRoRoot (hS.2 x.1) (hR.2 x.1) (hO.2 x.1) x.2 y hy
          rcases hStep with hEq | ⟨_, e, hCons⟩
          · rw [hEq] at hRec; omega
          · rw [hCons, List.length_cons] at hRec; omega
        · by_cases hRo : isAuthRoRootQuery (.inr gq)
          · have hPos : 0 < nRoRoot := by
              rcases hO.1 with h | h
              · exact False.elim (h hRo)
              · exact h
            simp only [hSend, hRecv, hRo, ↓reduceIte] at hS hR hO
            have hRec := ih x.1 nSend nRecv (nRoRoot - 1) (hS.2 x.1) (hR.2 x.1) (hO.2 x.1) x.2 y hy
            rcases hStep with hEq | ⟨_, e, hCons⟩
            · rw [hEq] at hRec; omega
            · rw [hCons, List.length_cons] at hRec; omega
          · simp only [hSend, hRecv, hRo, ↓reduceIte] at hS hR hO
            have hRec := ih x.1 nSend nRecv nRoRoot (hS.2 x.1) (hR.2 x.1) (hO.2 x.1) x.2 y hy
            rcases hStep with hEq | ⟨hAny, _, _⟩
            · rw [hEq] at hRec; exact hRec
            · exact False.elim (by tauto)

private theorem relProbUpToBad_authM5RkSendStep {S : Setup} (P : Primitives)
    (_hP : CryptoWellFormedPrimitivesδ P) (rkStar : Bytes) (idx : Nat)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (r5 r6 : AuthM5SendRkState S) (hAg : AgreeOffRkM5 P rkStar idx r5 r6) :
    RelProbUpToBad
      (fun y5 y6 => y5.1 = y6.1 ∧ AgreeOffRkM5 P rkStar idx y5.2 y6.2)
      (fun y6 => cacheHasRkM5 rkStar y6.2.mst.hyb.base.rootRoCache)
      (authM5RkSendStep S P (fun k => if k == idx then pure rkStar else sampleBytes32) idx
        sid u bundle m0 m1 r5)
      (authM5RkSendStep S P (fun _ => sampleBytes32) (idx + 1)
        sid u bundle m0 m1 r6) := by
  rcases hAg with ⟨c5, irc5, rfl, hNoRk6, hFilt, hPre, hIrcAg, hWf6, hSlotInv⟩
  have hBumpAg : AgreeOffRkM5 P rkStar idx
      { mst := { hyb := { r6.mst.hyb with
                  base := { r6.mst.hyb.base with rootRoCache := c5 }
                  idealSessions := r6.mst.hyb.idealSessions.map
                    (setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar) }
                 idealRootCache := irc5, mkSaltCache := r6.mst.mkSaltCache }
        sendCount := r6.sendCount + 1, slotOfSid := r6.slotOfSid }
      { r6 with sendCount := r6.sendCount + 1 } :=
    ⟨c5, irc5, rfl, hNoRk6, hFilt, fun h => hPre (by dsimp only at h; omega), hIrcAg,
      ⟨hWf6.spk_wf, fun p hp => Nat.lt_succ_of_lt (hWf6.slot_lt p hp), hWf6.slot_unique,
        hWf6.slot_used,
        fun s hs => by
          obtain ⟨hu, ⟨k, hk, hlt⟩, he⟩ := hWf6.ideal_has_slot s hs
          exact ⟨hu, ⟨k, hk, Nat.lt_succ_of_lt hlt⟩, he⟩,
        hWf6.ideal_sid_nodup, hWf6.ideal_sender_hon, hWf6.irc_has_used⟩,
      hSlotInv⟩
  unfold authM5RkSendStep; dsimp only
  cases (m0.length != m1.length)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hUsed : r6.mst.hyb.base.usedSendSessions.contains sid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hFindU : r6.mst.hyb.base.principals.find? (fun (i, _) => i == u.val) with
      | none => exact RelProbUpToBad.of_pure ⟨rfl, hBumpAg⟩
      | some p =>
        have hpMem : p ∈ r6.mst.hyb.base.principals := List.mem_of_find?_eq_some hFindU
        rcases p with ⟨uIdx, uEntry⟩; dsimp only
        by_cases hBadM : (!(match findHonestPrincipal P r6.mst.hyb.base.principals bundle.ikB with
            | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1)) = true
        · simp only [hBadM, ↓reduceIte]; exact RelProbUpToBad.of_pure ⟨rfl, hBumpAg⟩
        simp only [Bool.eq_false_iff.mpr hBadM, Bool.false_eq_true, ↓reduceIte]
        by_cases hKosk : (!koskBundleOk P r6.mst.hyb.base.principals r6.mst.hyb.base.spkBundles
            r6.mst.hyb.base.opkEntries r6.mst.hyb.base.advKeys bundle) = true
        · simp only [hKosk, ↓reduceIte]; exact RelProbUpToBad.of_pure ⟨rfl, hBumpAg⟩
        simp only [Bool.eq_false_iff.mpr hKosk, Bool.false_eq_true, ↓reduceIte]
        refine RelProbUpToBad.bind_same sampleScalar32 fun ekASk =>
          RelProbUpToBad.bind_same sampleCoins32 fun kemCoins =>
          RelProbUpToBad.bind_same sampleScalar32 fun ephASk =>
          RelProbUpToBad.bind_same sampleCoins32 fun spqrCoins => ?_
        split; · exact RelProbUpToBad.of_pure ⟨rfl, hBumpAg⟩
        cases P.kemEncaps bundle.pqspkB kemCoins with
        | none => exact RelProbUpToBad.of_pure ⟨rfl, hBumpAg⟩
        | some km =>
          rcases km with ⟨ss, kemCt⟩; dsimp only
          cases hId : ((match findHonestPrincipal P r6.mst.hyb.base.principals bundle.ikB with
              | some (_, pEntry) => !pEntry.corrupted | none => false) ||
            ((findHonestPrincipal P r6.mst.hyb.base.principals bundle.ikB).isSome &&
              checkBundleSpkHonIdeal P r6.mst.hyb.base.principals r6.mst.hyb.base.spkBundles bundle &&
              (checkBundleProvenanceExact P r6.mst.hyb.base.principals r6.mst.hyb.base.spkBundles
                r6.mst.hyb.base.opkEntries bundle).2.2))
          · -- Non-ideal send: `roCache` real, `rootRoCache` real on both sides
            simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
            refine RelProbUpToBad.bind_same (evalHkdfOrRo true P r6.mst.hyb.base.roCache _) fun ⟨drKey, roCache'⟩ => ?_
            refine RelProbUpToBad.bind_rel
              (relProbUpToBad_evalRootKdfOrRo_m5 P rkStar drKey.rootKey (P.x25519 ephASk bundle.spkB)
                c5 r6.mst.hyb.base.rootRoCache hFilt hNoRk6)
              (fun y6 hBad z6 hz6 => by
                cases hSp : P.spqrInitSend drKey.pqrKey spqrCoins with
                | none => simp only [hSp, support_pure, Set.mem_singleton_iff] at hz6; subst hz6; exact hBad
                | some _ =>
                  simp only [hSp, support_pure, Set.mem_singleton_iff] at hz6; subst hz6
                  unfold finishAuthM5Send; dsimp only
                  cases hPeer : (findHonestPrincipal P r6.mst.hyb.base.principals bundle.ikB).isSome <;>
                    (simp only [Bool.false_eq_true, ↓reduceIte]; exact hBad))
              (fun y5 y6 ⟨hOut, hFilt', hNoRk', hPre', hFindRk⟩ => ?_)
            rcases y5 with ⟨⟨rk1, ck1_0⟩, c5'⟩
            rcases y6 with ⟨⟨rk1', ck1_0'⟩, c6'⟩
            rcases Prod.mk.inj hOut with ⟨rfl, rfl⟩
            cases P.spqrInitSend drKey.pqrKey spqrCoins with
            | none =>
              exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5, rfl, hNoRk', hFilt',
                fun h => hPre' (hPre (by dsimp only at h; omega)), hIrcAg,
                ⟨hWf6.spk_wf, fun p hp => Nat.lt_succ_of_lt (hWf6.slot_lt p hp), hWf6.slot_unique,
                  hWf6.slot_used,
                  fun s hs => by
                    obtain ⟨hu, ⟨k, hk, hlt⟩, he⟩ := hWf6.ideal_has_slot s hs
                    exact ⟨hu, ⟨k, hk, Nat.lt_succ_of_lt hlt⟩, he⟩,
                  hWf6.ideal_sid_nodup, hWf6.ideal_sender_hon, hWf6.irc_has_used⟩,
                fun s hs hS => by
                  obtain ⟨e, he, hC⟩ := hSlotInv s hs hS
                  exact ⟨e, he, fun dh => by rw [hFindRk dh]; exact hC dh⟩⟩
            | some sp =>
              rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩
              unfold finishAuthM5Send; dsimp only
              cases hPeer : (findHonestPrincipal P r6.mst.hyb.base.principals bundle.ikB).isSome <;>
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5, rfl, hNoRk', hFilt',
                  fun h => hPre' (hPre (by dsimp only at h; omega)), hIrcAg,
                  ⟨hWf6.spk_wf, fun p hp => Nat.lt_succ_of_lt (hWf6.slot_lt p hp), hWf6.slot_unique,
                    fun p hp => by rw [List.contains_cons, hWf6.slot_used p hp]; simp,
                    fun s hs => by
                      obtain ⟨hu, ⟨k, hk, hlt⟩, he⟩ := hWf6.ideal_has_slot s hs
                      exact ⟨by rw [List.contains_cons, hu]; simp, ⟨k, hk, Nat.lt_succ_of_lt hlt⟩, he⟩,
                    hWf6.ideal_sid_nodup, hWf6.ideal_sender_hon,
                    fun e he => by rw [List.contains_cons, hWf6.irc_has_used e he]; simp⟩,
                  fun s hs hS => by
                    obtain ⟨e, he, hC⟩ := hSlotInv s hs hS
                    exact ⟨e, he, fun dh => by rw [hFindRk dh]; exact hC dh⟩⟩
          · -- Ideal send: `hId = true` implies `peerPrincipal?.isSome = true`
            have hPeerSome : (findHonestPrincipal P r6.mst.hyb.base.principals bundle.ikB).isSome = true := by
              cases hP0 : findHonestPrincipal P r6.mst.hyb.base.principals bundle.ikB with
              | none => simp [hP0] at hId
              | some _ => rfl
            simp only [↓reduceIte, Bool.true_and]
            have hNotMem : ∀ s ∈ r6.mst.hyb.idealSessions, s.sid ≠ sid := fun s hs hEq => by
              have hu := (hWf6.ideal_has_slot s hs).1; rw [hEq, hUsed] at hu; cases hu
            have hNotMemSlot : ∀ p ∈ r6.slotOfSid, p.2 ≠ r6.sendCount := fun p hp =>
              Nat.ne_of_lt (hWf6.slot_lt p hp)
            have hSidNotInSlot : lookupSlotOfSid r6.slotOfSid sid = none := by
              unfold lookupSlotOfSid
              cases hF : r6.slotOfSid.find? (fun p => p.1 == sid) with
              | none => rfl
              | some p =>
                have hpU := hWf6.slot_used p (List.mem_of_find?_eq_some hF)
                have hpEq : p.1 = sid := beq_iff_eq.mp (by simpa using List.find?_some hF)
                rw [hpEq, hUsed] at hpU; cases hpU
            have hMapCons : ∀ (L : List (IdealAuthSession S)),
                (∀ s ∈ L, s.sid ≠ sid) →
                L.map (setSlotRkIdealSessionM5 ((sid, r6.sendCount) :: r6.slotOfSid) idx rkStar) =
                L.map (setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar) := by
              intro L hL
              refine List.map_congr_left (fun s hs => ?_)
              unfold setSlotRkIdealSessionM5
              rw [lookupSlotOfSid_cons, beq_eq_false_iff_ne.mpr (Ne.symm (hL s hs))]
              rfl
            have hWfCons : ∀ (sessEntry : AuthInitiatorEntry S)
                (sentOPK' : List SentOPKEvent) (sentNoOPK' : List SentNoOPKEvent)
                (initRec : _root_.SignalPqxdh.Security.InitKemRecord S) rc' rrc' sNew (hEph : ∃ e, sNew.ephAPk = P.x25519Base e)
                (hSid : sNew.sid = sid) (hIk : sNew.ikAPk = uEntry.ikAPk),
                AuthM5RkWf P {
                  mst := { r6.mst with
                    hyb := { r6.mst.hyb with
                      base := { r6.mst.hyb.base with
                        sessions := sessEntry :: r6.mst.hyb.base.sessions
                        usedSendSessions := sid :: r6.mst.hyb.base.usedSendSessions
                        sentOPKEvents := sentOPK'
                        sentNoOPKEvents := sentNoOPK'
                        roCache := rc'
                        rootRoCache := rrc' }
                      initKemRecs := initRec :: r6.mst.hyb.initKemRecs
                      idealSessions := sNew :: r6.mst.hyb.idealSessions } }
                  sendCount := r6.sendCount + 1
                  slotOfSid := (sid, r6.sendCount) :: r6.slotOfSid } := by
              intro sessEntry sentOPK' sentNoOPK' initRec rc' rrc' sNew hEph hSid hIk
              refine ⟨hWf6.spk_wf, ?_, ?_, ?_, ?_, ?_, ?_,
                fun e he => by rw [List.contains_cons, hWf6.irc_has_used e he]; simp⟩
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact Nat.lt_succ_self _
                · exact Nat.lt_succ_of_lt (hWf6.slot_lt p hp')
              · intro p1 hp1 p2 hp2 hEq
                rcases List.mem_cons.mp hp1 with rfl | hp1' <;>
                rcases List.mem_cons.mp hp2 with rfl | hp2'
                · rfl
                · exact False.elim (hNotMemSlot p2 hp2' hEq.symm)
                · exact False.elim (hNotMemSlot p1 hp1' hEq)
                · exact hWf6.slot_unique p1 hp1' p2 hp2' hEq
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · rw [List.contains_cons]; simp
                · rw [List.contains_cons, hWf6.slot_used p hp']; simp
              · intro s hs
                rcases List.mem_cons.mp hs with rfl | hs'
                · refine ⟨by rw [hSid, List.contains_cons]; simp, ⟨r6.sendCount, ?_, Nat.lt_succ_self _⟩, hEph⟩
                  rw [hSid, lookupSlotOfSid_cons]; simp
                · obtain ⟨hu, ⟨k, hk, hlt⟩, he⟩ := hWf6.ideal_has_slot s hs'
                  refine ⟨by rw [List.contains_cons, hu]; simp, ⟨k, ?_, Nat.lt_succ_of_lt hlt⟩, he⟩
                  rw [lookupSlotOfSid_cons, beq_eq_false_iff_ne.mpr (Ne.symm (hNotMem s hs'))]; exact hk
              · intro s1 hs1 s2 hs2 hEq
                rcases List.mem_cons.mp hs1 with rfl | hs1' <;>
                rcases List.mem_cons.mp hs2 with rfl | hs2'
                · rfl
                · exact False.elim (hNotMem s2 hs2' (hEq.symm.trans hSid))
                · exact False.elim (hNotMem s1 hs1' (hEq.trans hSid))
                · exact hWf6.ideal_sid_nodup s1 hs1' s2 hs2' hEq
              · intro s hs
                rcases List.mem_cons.mp hs with rfl | hs'
                · exact ⟨(uIdx, uEntry), hpMem, hIk.symm⟩
                · exact hWf6.ideal_sender_hon s hs'
            by_cases hAt : r6.sendCount = idx
            · have hC5Eq : c5 = r6.mst.hyb.base.rootRoCache := hPre (by omega)
              simp only [beq_iff_eq.mpr hAt, show decide (r6.sendCount < idx) = false by simp [hAt],
                show decide (r6.sendCount < idx + 1) = true by simp [hAt], ↓reduceIte, Bool.false_eq_true, pure_bind]
              have hBindRight : ∀ {α γ : Type} (R : α → α → Prop) (B : α → Bool)
                  (m5 : ProbComp α) (mg : ProbComp γ) (m6 : γ → ProbComp α),
                  (∀ g, RelProbUpToBad R B m5 (m6 g)) → RelProbUpToBad R B m5 (mg >>= m6) := fun R B m5 mg m6 h =>
                ⟨fun f5 f6 hf5 hBad hRel => by
                  rw [probExpect_bind]
                  calc probExpect m5 f5 = probExpect mg (fun _ => probExpect m5 f5) := (probExpect_eq_const_of_support mg _ _ (fun _ _ => rfl)).symm
                    _ ≤ probExpect mg (fun g => probExpect (m6 g) f6) := probExpect_mono_of_support mg _ _ (fun g _ => (h g).1 f5 f6 hf5 hBad hRel),
                 fun f5 f6 hBad hRel => by
                  rw [probExpect_bind]
                  calc probExpect mg (fun g => probExpect (m6 g) f5) ≤ probExpect mg (fun _ => probExpect m5 f6) := probExpect_mono_of_support mg _ _ (fun g _ => (h g).2 f5 f6 hBad hRel)
                    _ = probExpect m5 f6 := probExpect_eq_const_of_support mg _ _ (fun _ _ => rfl)⟩
              refine hBindRight _ _ _ sampleBytes32 _ fun rk6 =>
                RelProbUpToBad.bind_same sampleBytes32 fun ck =>
                RelProbUpToBad.bind_same sampleBytes32 fun pk => ?_
              unfold evalRootKdfOrRo
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hC5Eq,
                find?_rk_none_of_cacheHasRk_false rkStar _ _ hNoRk6, bind_assoc, pure_bind]
              refine RelProbUpToBad.bind_same sampleBytes32 fun r =>
                RelProbUpToBad.bind_same sampleBytes32 fun c => ?_
              let c5' := ((rkStar, P.x25519 ephASk bundle.spkB), (r, c)) :: r6.mst.hyb.base.rootRoCache
              have hFilt' : filterOutRkM5 rkStar c5' = r6.mst.hyb.base.rootRoCache := by
                unfold c5' filterOutRkM5
                simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                exact hC5Eq ▸ hFilt
              cases P.spqrInitSend pk spqrCoins with
              | none =>
                exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5, rfl, hNoRk6, hFilt', fun h => absurd h
                    (by dsimp only; omega), hIrcAg, hWf6.bump,
                  fun s hs hS => by obtain ⟨_, ⟨k, hk, hlt⟩, _⟩ := hWf6.ideal_has_slot s hs; rw [hS] at hk; injection hk with hEq; omega⟩
              | some sp =>
                rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩
                unfold finishAuthM5Send; dsimp only; simp only [hPeerSome, ↓reduceIte]
                have hNoIrcSid : ∀ dh, r6.mst.idealRootCache.find? (fun (k, _) => k == (sid, dh)) = none := fun dh => by
                  cases hF : r6.mst.idealRootCache.find? (fun (k, _) => k == (sid, dh)) with
                  | none => rfl
                  | some e =>
                    have hePred := List.find?_some hF; simp only [beq_iff_eq] at hePred
                    have heUsed := hWf6.irc_has_used e (List.mem_of_find?_eq_some hF)
                    rw [(Prod.mk.inj hePred).1, hUsed] at heUsed; cases heUsed
                have hSetNew : ∀ sNew : IdealAuthSession S, sNew.sid = sid →
                    setSlotRkIdealSessionM5 ((sid, r6.sendCount) :: r6.slotOfSid) idx rkStar sNew =
                    { sNew with drKey := { sNew.drKey with rootKey := rkStar } } := fun sNew hSid => by
                  unfold setSlotRkIdealSessionM5; rw [hSid, lookupSlotOfSid_cons]; simp [hAt]
                refine RelProbUpToBad.of_pure ⟨rfl, c5', irc5, ?_, hNoRk6, hFilt',
                  fun h => absurd h (by dsimp only; omega), ?_, hWfCons _ _ _ _ _ _ _ ⟨ephASk, rfl⟩ rfl rfl, ?_⟩
                · dsimp only; congr 1; congr 1; congr 1; rw [List.map_cons, hSetNew _ rfl, hMapCons _ hNotMem]
                · intro sid' dh hNe
                  by_cases hSidEq : sid' = sid
                  · subst hSidEq; rw [lookupSlotOfSid_cons] at hNe; simp [hAt] at hNe
                  · rw [lookupSlotOfSid_cons, beq_eq_false_iff_ne.mpr (Ne.symm hSidEq)] at hNe; exact hIrcAg sid' dh hNe
                · intro s hs hS
                  rcases List.mem_cons.mp hs with rfl | hs'
                  · refine ⟨ephASk, rfl, fun dh => ?_⟩; dsimp only [c5']
                    by_cases hDh : (dh == P.x25519 ephASk bundle.spkB) = true
                    · have hDhEq := beq_iff_eq.mp hDh; subst hDhEq; simp
                    · have hNePair : ((rkStar, P.x25519 ephASk bundle.spkB) == (rkStar, dh)) = false := by
                        rw [beq_eq_false_iff_ne]; intro hEq; exact hDh (beq_iff_eq.mpr (Prod.mk.inj hEq).2.symm)
                      simp only [List.find?_cons, hNePair, Bool.eq_false_iff.mpr hDh, Bool.false_eq_true, ↓reduceIte,
                        find?_rk_none_of_cacheHasRk_false rkStar dh _ hNoRk6, hNoIrcSid dh, Option.map_none]
                  · obtain ⟨_, ⟨k, hk, hlt⟩, _⟩ := hWf6.ideal_has_slot s hs'
                    rw [lookupSlotOfSid_cons, beq_eq_false_iff_ne.mpr (Ne.symm (hNotMem s hs'))] at hS
                    rw [hk] at hS; injection hS with hEq; omega
            · have hBeqF : (r6.sendCount == idx) = false := beq_eq_false_iff_ne.mpr hAt
              have hCutEq : decide (r6.sendCount < idx) = decide (r6.sendCount < idx + 1) := by
                by_cases h : r6.sendCount < idx <;> simp [h, show r6.sendCount < idx + 1 ↔ r6.sendCount < idx by omega]
              simp only [hBeqF, Bool.false_eq_true, ↓reduceIte, hCutEq, pure_bind]
              refine RelProbUpToBad.bind_same sampleBytes32 fun rk =>
                RelProbUpToBad.bind_same sampleBytes32 fun ck =>
                RelProbUpToBad.bind_same sampleBytes32 fun pk => ?_
              have hSetOther : ∀ sNew : IdealAuthSession S, sNew.sid = sid →
                  setSlotRkIdealSessionM5 ((sid, r6.sendCount) :: r6.slotOfSid) idx rkStar sNew = sNew :=
                    fun sNew hSid => by
                unfold setSlotRkIdealSessionM5; rw [hSid, lookupSlotOfSid_cons]; simp [hBeqF]
              have hIrcCons : ∀ sid' dh, lookupSlotOfSid ((sid, r6.sendCount) :: r6.slotOfSid) sid' ≠ some idx →
                  irc5.find? (fun (k, _) => k == (sid', dh)) = r6.mst.idealRootCache.find? (fun (k, _) => k == (sid',
                      dh)) := fun sid' dh hNe => by
                by_cases hSidEq : sid' = sid
                · rw [hSidEq]; exact hIrcAg sid dh (by rw [hSidNotInSlot]; simp)
                · rw [lookupSlotOfSid_cons, beq_eq_false_iff_ne.mpr (Ne.symm hSidEq)] at hNe; exact hIrcAg sid' dh hNe
              cases decide (r6.sendCount < idx + 1)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                refine RelProbUpToBad.bind_rel
                  (relProbUpToBad_evalRootKdfOrRo_m5 P rkStar rk
                      (P.x25519 ephASk bundle.spkB) c5 r6.mst.hyb.base.rootRoCache hFilt hNoRk6)
                  (fun y6 hBad z6 hz6 => by
                    cases hSp : P.spqrInitSend pk spqrCoins with
                    | none => simp only [hSp, support_pure, Set.mem_singleton_iff] at hz6; subst hz6; exact hBad
                    | some _ =>
                      simp only [hSp, support_pure, Set.mem_singleton_iff] at hz6
                      subst hz6
                      unfold finishAuthM5Send
                      dsimp only
                      simp only [hPeerSome, ↓reduceIte]
                      exact hBad)
                  (fun ⟨⟨rk1, ck1_0⟩, c5'⟩ ⟨⟨rk1', ck1_0'⟩, c6'⟩ ⟨hOut, hFilt', hNoRk', hPre', hFindRk⟩ => ?_)
                rcases Prod.mk.inj hOut with ⟨rfl, rfl⟩
                cases P.spqrInitSend pk spqrCoins with
                | none =>
                  exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5, rfl, hNoRk', hFilt',
                    fun h => hPre' (hPre (by dsimp only at h; omega)), hIrcAg, hWf6.withCachesBump _ _,
                    fun s hs hS => let ⟨e, he, hC⟩ := hSlotInv s hs hS; ⟨e, he,
                        fun dh => by rw [hFindRk dh]; exact hC dh⟩⟩
                | some sp =>
                  rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩
                  unfold finishAuthM5Send; dsimp only; simp only [hPeerSome, ↓reduceIte]
                  refine RelProbUpToBad.of_pure ⟨rfl, c5', irc5, ?_, hNoRk', hFilt',
                    fun h => hPre' (hPre (by dsimp only at h; omega)), hIrcCons, hWfCons _ _ _ _ _ _ _ ⟨ephASk,
                        rfl⟩ rfl rfl, ?_⟩
                  · dsimp only; congr 1; congr 1; congr 1; rw [List.map_cons, hSetOther _ rfl, hMapCons _ hNotMem]
                  · intro s hs hS
                    rcases List.mem_cons.mp hs with rfl | hs'
                    · rw [lookupSlotOfSid_cons] at hS; simp [hAt] at hS
                    · rw [lookupSlotOfSid_cons, beq_eq_false_iff_ne.mpr (Ne.symm (hNotMem s hs'))] at hS
                      obtain ⟨e, he, hC⟩ := hSlotInv s hs' hS; exact ⟨e, he, fun dh => by rw [hFindRk dh]; exact hC dh⟩
              · simp only [↓reduceIte]
                refine RelProbUpToBad.bind_same sampleBytes32 fun r => RelProbUpToBad.bind_same sampleBytes32 fun c => ?_
                cases P.spqrInitSend pk spqrCoins with
                | none =>
                  exact RelProbUpToBad.of_pure ⟨rfl, c5, irc5, rfl, hNoRk6, hFilt,
                    fun h => hPre (by dsimp only at h; omega), hIrcAg, hWf6.bump, hSlotInv⟩
                | some sp =>
                  rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩
                  unfold finishAuthM5Send; dsimp only; simp only [hPeerSome, ↓reduceIte]
                  refine RelProbUpToBad.of_pure ⟨rfl, c5, irc5, ?_, hNoRk6, hFilt,
                    fun h => hPre (by dsimp only at h; omega), hIrcCons, hWfCons _ _ _ _ _ _ _ ⟨ephASk,
                        rfl⟩ rfl rfl, ?_⟩
                  · dsimp only; congr 1; congr 1; congr 1; rw [List.map_cons, hSetOther _ rfl, hMapCons _ hNotMem]
                  · intro s hs hS
                    rcases List.mem_cons.mp hs with rfl | hs'
                    · rw [lookupSlotOfSid_cons] at hS; simp [hAt] at hS
                    · rw [lookupSlotOfSid_cons, beq_eq_false_iff_ne.mpr (Ne.symm (hNotMem s hs'))] at hS
                      exact hSlotInv s hs' hS
    · simp only [↓reduceIte]; exact RelProbUpToBad.of_pure ⟨rfl, hBumpAg⟩
  · simp only [↓reduceIte]; exact RelProbUpToBad.of_pure ⟨rfl, hBumpAg⟩

private theorem findHonestPrincipal_isSome_of_matchIdeal {S : Setup} (P : Primitives)
    (r6 : AuthM5SendRkState S) (hWf : AuthM5RkWf P r6)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkPk? : Option Bytes) (msg : PreKeyMsg)
    (s : IdealAuthSession S) (hsMem : s ∈ r6.mst.hyb.idealSessions)
    (hMatch : matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr s = true) :
    (findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk).isSome = true := by
  unfold matchIdealAuthHandshake at hMatch
  simp only [Bool.and_eq_true] at hMatch
  have hPowIk : (P.pow8 msg.hdr.ikAPk == P.pow8 s.ikAPk) = true := hMatch.1.1.1.1.1.1
  obtain ⟨p, hpMem, hpIk⟩ := hWf.ideal_sender_hon s hsMem
  rcases p with ⟨idxP, eP⟩
  dsimp only at hpIk
  unfold findHonestPrincipal
  rw [List.find?_isSome]
  exact ⟨(idxP, eP), hpMem, by dsimp only; rw [hpIk]; exact hPowIk⟩

set_option hygiene false in
local macro "finish_spqr_tail" hDr:term "," hNo:term "," hF:term "," hP':term "," hI:term "," hU:term "," hS:term : tactic =>
  `(tactic| (
    cases P.spqrInitRecv _ msg.pqRatchetMsg with
    | none =>
      exact RelProbUpToBad.of_pure ⟨by cases findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk <;> rfl, rfl, rfl, $hNo, $hF, $hP', $hI, $hU, $hS⟩
    | some sp =>
      rcases sp with ⟨_, spqrSalt?⟩; dsimp only
      cases P.aeadDec _ _ msg.aeadCt with
      | none =>
        exact RelProbUpToBad.of_pure ⟨by cases findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk <;> rfl, rfl, rfl, $hNo, $hF, $hP', $hI, $hU, $hS⟩
      | some pt => exact RelProbUpToBad.of_pure ⟨by cases hP0 : findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk with | some _ => rfl | none => exact $hDr hP0, rfl, rfl, $hNo, $hF, $hP', $hI, $hU, $hS⟩))

private theorem relProbUpToBad_authM5RkRecvSchedule {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (rkStar : Bytes) (idx : Nat)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkPk? : Option Bytes)
    (secrets : Bytes) (msg : PreKeyMsg)
    (hSpkLen : bEntry.spkSk.length = 32) (hSpkPk : bEntry.spkPk = P.x25519Base bEntry.spkSk)
    (hMsgEphLen : msg.ephAPk.length = 32)
    (r5 r6 : AuthM5SendRkState S) (hAg : AgreeOffRkM5 P rkStar idx r5 r6) :
    RelProbUpToBad
      (fun z5 z6 =>
        (match findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk with
         | some _ =>
           z5.1.map (fun (_, rk1, ck1_1, pt) => (rk1, ck1_1, pt)) =
           z6.1.map (fun (_, rk1, ck1_1, pt) => (rk1, ck1_1, pt))
         | none => z5.1 = z6.1) ∧
        z5.2.1 = z6.2.1 ∧
        z5.2.2.2.2 = z6.2.2.2.2 ∧
        cacheHasRkM5 rkStar z6.2.2.1 = false ∧
        filterOutRkM5 rkStar z5.2.2.1 = z6.2.2.1 ∧
        (r6.sendCount ≤ idx → z5.2.2.1 = z6.2.2.1) ∧
        (∀ sid dh, lookupSlotOfSid r6.slotOfSid sid ≠ some idx →
          z5.2.2.2.1.find? (fun (k, _) => k == (sid, dh)) =
          z6.2.2.2.1.find? (fun (k, _) => k == (sid, dh))) ∧
        (∀ e ∈ z6.2.2.2.1, r6.mst.hyb.base.usedSendSessions.contains e.1.1 = true) ∧
        (∀ s ∈ r6.mst.hyb.idealSessions, lookupSlotOfSid r6.slotOfSid s.sid = some idx →
          ∃ ephASk : Bytes, s.ephAPk = P.x25519Base ephASk ∧
            ∀ dh : Bytes,
              (z5.2.2.1.find? (fun (inp, _) => inp == (rkStar, dh))).map Prod.snd =
                if dh == P.x25519 ephASk s.peerSpkPk then some (s.rk1, s.ck1_0)
                else (z6.2.2.2.1.find? (fun (k, _) => k == (s.sid, dh))).map Prod.snd))
      (fun z6 => cacheHasRkM5 rkStar z6.2.2.1)
      (evalAuthM5RkRecvSchedule P idx r5 kEntry bEntry opkPk? secrets msg)
      (evalAuthM5RkRecvSchedule P (idx + 1) r6 kEntry bEntry opkPk? secrets msg) := by
  rcases hAg with ⟨c5, irc5, rfl, hNoRk6, hFilt, hPre, hIrcAg, hWf6, hSlotInv⟩
  have hSpqrBad : ∀ (pqrK : Bytes) (drKey : DRKey) (rk1 ck1_0 : Bytes) rc c6' irc' mkc',
      cacheHasRkM5 rkStar c6' = true →
      ∀ z6 ∈ support (match P.spqrInitRecv pqrK msg.pqRatchetMsg with
        | none => pure ((none : Option (DRKey × Bytes × Bytes × Bytes)), rc, c6', irc', mkc')
        | some (_, spqrSalt?) =>
          let mk := P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?
          let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
          match P.aeadDec mk ad msg.aeadCt with
          | none => pure (none, rc, c6', irc', mkc')
          | some pt => pure (some (drKey, rk1, P.chainKdfNext ck1_0, pt), rc, c6', irc', mkc') : ProbComp (AuthM5RecvScheduleRes S)),
      cacheHasRkM5 rkStar z6.2.2.1 = true := by
    intro pqrK _ _ _ _ _ _ _ hBad z6 hz6
    split at hz6
    · simp only [support_pure, Set.mem_singleton_iff] at hz6; subst hz6; exact hBad
    · dsimp only at hz6; split at hz6 <;> (simp only [support_pure, Set.mem_singleton_iff] at hz6; subst hz6; exact hBad)
  unfold evalAuthM5RkRecvSchedule; dsimp only
  rw [find?_matchIdealAuthHandshake_map_setSlotRkM5]
  cases hFind : r6.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none =>
    dsimp only
    refine RelProbUpToBad.bind_same (evalHkdfOrRo true P r6.mst.hyb.base.roCache secrets) fun ⟨drKey, roCache'⟩ =>
      RelProbUpToBad.bind_rel
        (relProbUpToBad_evalRootKdfOrRo_m5 P rkStar drKey.rootKey (P.x25519 bEntry.spkSk msg.ephAPk) c5 r6.mst.hyb.base.rootRoCache hFilt hNoRk6)
        (fun y6 hBad z6 hz6 => hSpqrBad _ _ _ _ _ _ _ _ hBad z6 hz6)
        (fun ⟨⟨rk1, ck1_0⟩, c5'⟩ ⟨⟨rk1', ck1_0'⟩, c6'⟩ ⟨hOut, hFilt', hNoRk', hPre', hFindRk⟩ => by
          rcases Prod.mk.inj hOut with ⟨rfl, rfl⟩
          finish_spqr_tail (fun _ => rfl), hNoRk', hFilt', (fun h => hPre' (hPre h)), hIrcAg, hWf6.irc_has_used,
            (fun s hs hS => let ⟨e, he, hC⟩ := hSlotInv s hs hS; ⟨e, he, fun dh => by rw [hFindRk dh]; exact hC dh⟩))
  | some s =>
    have hsMem : s ∈ r6.mst.hyb.idealSessions := List.mem_of_find?_eq_some hFind
    have hMatch : matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr s = true :=
      List.find?_some hFind
    have hHonSome : (findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk).isSome = true :=
      findHonestPrincipal_isSome_of_matchIdeal P r6 hWf6 kEntry bEntry opkPk? msg s hsMem hMatch
    have hNotNone : findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk = none → False :=
      fun h => by rw [h] at hHonSome; cases hHonSome
    obtain ⟨hsUsed, ⟨k, hk, hkLt⟩, _⟩ := hWf6.ideal_has_slot s hsMem
    have hPeerSpk : P.pow8 bEntry.spkPk = P.pow8 s.peerSpkPk := by
      unfold matchIdealAuthHandshake at hMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
      exact hMatch.1.1.1.1.2
    have hS5F : (setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar s).sid = s.sid ∧
        (setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar s).ephAPk = s.ephAPk ∧
        (setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar s).drKey.pqrKey = s.drKey.pqrKey ∧
        (setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar s).rk1 = s.rk1 ∧
        (setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar s).ck1_0 = s.ck1_0 := by
      unfold setSlotRkIdealSessionM5; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [Option.map_some]
    rw [hS5F.1, hS5F.2.1, hS5F.2.2.1, hS5F.2.2.2.1, hS5F.2.2.2.2, hk]; dsimp only
    by_cases hKAt : k = idx
    · subst hKAt
      have hS5Rk : (setSlotRkIdealSessionM5 r6.slotOfSid k rkStar s).drKey.rootKey = rkStar := by
        unfold setSlotRkIdealSessionM5; rw [hk]; simp
      obtain ⟨ephASk, hEphPk, hC5Spec⟩ := hSlotInv s hsMem hk
      have hDhEq : (P.x25519 bEntry.spkSk msg.ephAPk == P.x25519 ephASk s.peerSpkPk) = (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) :=
        dhRatchet_eq_iff_sameEphM5 P hP bEntry.spkSk bEntry.spkPk ephASk s.ephAPk s.peerSpkPk msg.ephAPk hSpkLen hSpkPk hEphPk hPeerSpk hMsgEphLen
      simp only [show decide (k < k) = false by simp, show decide (k < k + 1) = true by simp, Bool.false_eq_true, ↓reduceIte, hS5Rk]
      cases hSame : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
      · rw [hSame] at hDhEq
        have hSpec := hC5Spec (P.x25519 bEntry.spkSk msg.ephAPk); rw [hDhEq] at hSpec
        simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
        unfold evalRootKdfOrRo evalIdealRootCache; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hF6 : r6.mst.idealRootCache.find? (fun (key, _) => key == (s.sid, P.x25519 bEntry.spkSk msg.ephAPk)) with
        | some e6 =>
          rw [hF6, Option.map_some] at hSpec
          cases hF5 : c5.find? (fun (inp, _) => inp == (rkStar, P.x25519 bEntry.spkSk msg.ephAPk)) with
          | none => simp [hF5] at hSpec
          | some e5 =>
            rw [hF5, Option.map_some, Option.some.injEq] at hSpec; simp only [pure_bind, hSpec]
            finish_spqr_tail (fun h => (hNotNone h).elim), hNoRk6, hFilt, hPre, hIrcAg, hWf6.irc_has_used, hSlotInv
        | none =>
          rw [hF6, Option.map_none] at hSpec
          have hF5 : c5.find? (fun (inp, _) => inp == (rkStar, P.x25519 bEntry.spkSk msg.ephAPk)) = none := by
            cases h0 : c5.find? (fun (inp, _) => inp == (rkStar,
                P.x25519 bEntry.spkSk msg.ephAPk)) with | none => rfl | some _ => simp [h0] at hSpec
          rw [hF5]; simp only [bind_assoc, pure_bind]
          refine RelProbUpToBad.bind_same sampleBytes32 fun r => RelProbUpToBad.bind_same sampleBytes32 fun c => ?_
          finish_spqr_tail (fun h => (hNotNone h).elim), hNoRk6,
            (by unfold filterOutRkM5; simp; exact hFilt), (fun h => absurd h (by omega)),
            (fun sid dh hNe => by
              have hPairNe : ((s.sid, P.x25519 bEntry.spkSk msg.ephAPk) == (sid, dh)) = false := by
                rw [beq_eq_false_iff_ne]; intro hEq; exact hNe ((Prod.mk.inj hEq).1 ▸ hk)
              simp only [List.find?_cons, hPairNe]; exact hIrcAg sid dh hNe),
            (fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact hsUsed) (hWf6.irc_has_used e)),
            (fun s' hs' hS' => by
              have hSidEq : s'.sid = s.sid := by
                unfold lookupSlotOfSid at hk hS'
                cases h1 : r6.slotOfSid.find? (fun p => p.1 == s.sid) with | none => simp [h1] at hk | some p1 =>
                cases h2 : r6.slotOfSid.find? (fun p => p.1 == s'.sid) with | none => simp [h2] at hS' | some p2 =>
                simp only [h1, Option.map_some, Option.some.injEq] at hk
                simp only [h2, Option.map_some, Option.some.injEq] at hS'
                have hpEq := hWf6.slot_unique p1 (List.mem_of_find?_eq_some h1) p2 (List.mem_of_find?_eq_some h2) (hk.trans hS'.symm)
                have h10 := List.find?_some h1; have h1' : p1.1 = s.sid := beq_iff_eq.mp h10
                have h20 := List.find?_some h2; have h2' : p2.1 = s'.sid := beq_iff_eq.mp h20
                rw [← h2', ← hpEq, h1']
              rw [hWf6.ideal_sid_nodup s' hs' s hsMem hSidEq]
              refine ⟨ephASk, hEphPk, fun dh => ?_⟩
              by_cases hDhHit : dh = P.x25519 bEntry.spkSk msg.ephAPk
              · subst hDhHit
                simp only [List.find?_cons, beq_self_eq_true, Option.map_some, hDhEq, Bool.false_eq_true, ↓reduceIte]
              · have hNe1 : ((rkStar, P.x25519 bEntry.spkSk msg.ephAPk) == (rkStar,
                    dh)) = false := by rw [beq_eq_false_iff_ne]; intro hEq; exact hDhHit (Prod.mk.inj hEq).2.symm
                have hNe2 : ((s.sid, P.x25519 bEntry.spkSk msg.ephAPk) == (s.sid,
                    dh)) = false := by rw [beq_eq_false_iff_ne]; intro hEq; exact hDhHit (Prod.mk.inj hEq).2.symm
                simp only [List.find?_cons, hNe1, hNe2]; exact hC5Spec dh)
      · rw [hSame] at hDhEq
        have hSpec := hC5Spec (P.x25519 bEntry.spkSk msg.ephAPk); rw [hDhEq] at hSpec
        simp only [↓reduceIte] at hSpec ⊢
        unfold evalRootKdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hF5 : c5.find? (fun (inp, _) => inp == (rkStar, P.x25519 bEntry.spkSk msg.ephAPk)) with
        | none => simp [hF5] at hSpec
        | some e5 =>
          rw [hF5, Option.map_some, Option.some.injEq] at hSpec; simp only [pure_bind, hSpec]
          finish_spqr_tail (fun h => (hNotNone h).elim), hNoRk6, hFilt, hPre, hIrcAg, hWf6.irc_has_used, hSlotInv
    · have hS5Rk : (setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar s).drKey.rootKey = s.drKey.rootKey := by
        unfold setSlotRkIdealSessionM5; rw [hk]; simp [hKAt]
      by_cases hLt : k < idx
      · simp only [hLt, Nat.lt_succ_of_lt hLt]
        cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
        · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
          have hSlotNe : lookupSlotOfSid r6.slotOfSid s.sid ≠ some idx := by rw [hk]; simp [hKAt]
          unfold evalIdealRootCache; rw [hIrcAg s.sid (P.x25519 bEntry.spkSk msg.ephAPk) hSlotNe]
          cases r6.mst.idealRootCache.find? (fun (key, _) => key == (s.sid, P.x25519 bEntry.spkSk msg.ephAPk)) with
          | some e =>
            simp only [pure_bind]
            finish_spqr_tail (fun h => (hNotNone h).elim), hNoRk6, hFilt, hPre, hIrcAg, hWf6.irc_has_used, hSlotInv
          | none =>
            simp only [bind_assoc, pure_bind]
            refine RelProbUpToBad.bind_same sampleBytes32 fun r => RelProbUpToBad.bind_same sampleBytes32 fun c => ?_
            finish_spqr_tail (fun h => (hNotNone h).elim), hNoRk6, hFilt, hPre,
              (fun sid dh hNe => by
                by_cases hEq : ((s.sid, P.x25519 bEntry.spkSk msg.ephAPk) == (sid, dh)) = true
                · simp only [List.find?_cons, hEq]
                · simp only [List.find?_cons, Bool.eq_false_iff.mpr hEq]; exact hIrcAg sid dh hNe),
              (fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact hsUsed) (hWf6.irc_has_used e)),
              (fun s' hs' hS' => by
                obtain ⟨e, he, hC⟩ := hSlotInv s' hs' hS'
                exact ⟨e, he, fun dh => by
                  have hPNe : ((s.sid, P.x25519 bEntry.spkSk msg.ephAPk) == (s'.sid, dh)) = false := by
                    rw [beq_eq_false_iff_ne]; intro hEq; exact hSlotNe ((Prod.mk.inj hEq).1 ▸ hS')
                  simp only [List.find?_cons, hPNe]; exact hC dh⟩)
        · simp only [↓reduceIte, pure_bind]
          finish_spqr_tail (fun h => (hNotNone h).elim), hNoRk6, hFilt, hPre, hIrcAg, hWf6.irc_has_used, hSlotInv
      · have hLt' : ¬ k < idx + 1 := by omega
        simp only [hLt, hLt', hS5Rk]
        cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) <;>
        · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
          refine RelProbUpToBad.bind_rel
            (relProbUpToBad_evalRootKdfOrRo_m5 P rkStar s.drKey.rootKey
                (P.x25519 bEntry.spkSk msg.ephAPk) c5 r6.mst.hyb.base.rootRoCache hFilt hNoRk6)
            (fun y6 hBad z6 hz6 => hSpqrBad _ _ _ _ _ _ _ _ hBad z6 hz6)
            (fun ⟨⟨rk1, ck1_0⟩, c5'⟩ ⟨⟨rk1', ck1_0'⟩, c6'⟩ ⟨hOut, hFilt', hNoRk', hPre', hFindRk⟩ => by
              rcases Prod.mk.inj hOut with ⟨rfl, rfl⟩
              finish_spqr_tail (fun h => (hNotNone h).elim), hNoRk', hFilt', (fun h => hPre'
                  (hPre h)), hIrcAg, hWf6.irc_has_used,
                (fun s' hs' hS' => let ⟨e, he, hC⟩ := hSlotInv s' hs' hS'; ⟨e, he,
                    fun dh => by rw [hFindRk dh]; exact hC dh⟩))

private theorem relProbUpToBad_bind_same_support {β α : Type} {R : α → α → Prop} {bad : α → Bool}
    (mx : ProbComp β) {f5 f6 : β → ProbComp α}
    (h : ∀ b ∈ support mx, RelProbUpToBad R bad (f5 b) (f6 b)) :
    RelProbUpToBad R bad (mx >>= f5) (mx >>= f6) := by
  refine ⟨fun w5 w6 hw5 hw6 hle => ?_, fun w6 w5 hw6 hle => ?_⟩
  · rw [probExpect_bind, probExpect_bind]
    exact probExpect_mono_of_support mx _ _ (fun b hb => (h b hb).1 w5 w6 hw5 hw6 hle)
  · rw [probExpect_bind, probExpect_bind]
    exact probExpect_mono_of_support mx _ _ (fun b hb => (h b hb).2 w6 w5 hw6 hle)

private theorem relProbUpToBad_authM5RkStep {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (rkStar : Bytes) (idx : Nat)
    (q : AuthQuery S) (r5 r6 : AuthM5SendRkState S) (hAg : AgreeOffRkM5 P rkStar idx r5 r6) :
    RelProbUpToBad
      (fun y5 y6 => y5.1 = y6.1 ∧ AgreeOffRkM5 P rkStar idx y5.2 y6.2)
      (fun y6 => cacheHasRkM5 rkStar y6.2.mst.hyb.base.rootRoCache)
      (authM5RkStep S P (fun k => if k == idx then pure rkStar else sampleBytes32) idx q r5)
      (authM5RkStep S P (fun _ => sampleBytes32) (idx + 1) q r6) := by
  have hAg0 : AgreeOffRkM5 P rkStar idx r5 r6 := hAg
  rcases hAg with ⟨c5, irc5, hR5, hNoRk6, hFilt, hPre, hIrcAg, hWf6, hSlotInv⟩
  have hWonEq : r5.mst.hyb.base.hasWonAuth = r6.mst.hyb.base.hasWonAuth := by rw [hR5]
  have hBumpAg : AgreeOffRkM5 P rkStar idx { r5 with sendCount := r5.sendCount + 1 } { r6 with sendCount := r6.sendCount + 1 } :=
    ⟨c5, irc5, by rw [hR5], hNoRk6, hFilt, fun h => hPre (by dsimp only at h; omega), hIrcAg, hWf6.bump, hSlotInv⟩
  unfold authM5RkStep; dsimp only
  cases hWon : r6.mst.hyb.base.hasWonAuth with
  | true =>
    have hWon5 : r5.mst.hyb.base.hasWonAuth = true := hWonEq.trans hWon
    cases q <;> simp only [hWon5, ↓reduceIte] <;>
      first | exact RelProbUpToBad.of_pure ⟨rfl, hBumpAg⟩ | exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
  | false =>
    have hWon5 : r5.mst.hyb.base.hasWonAuth = false := hWonEq.trans hWon
    simp only [hWon5, Bool.false_eq_true, ↓reduceIte]
    cases q with
    | sendOPK u i bundle m0 m1 =>
      cases hN : bundle.opkB?.isNone
      · simp only [hN, Bool.false_eq_true, ↓reduceIte]
        exact relProbUpToBad_authM5RkSendStep P hP rkStar idx (.sendOPK u i) u bundle m0 m1 r5 r6 hAg0
      · simp only [hN, ↓reduceIte]; exact RelProbUpToBad.of_pure ⟨rfl, hBumpAg⟩
    | sendNoOPK u i bundle m0 m1 =>
      cases hS : bundle.opkB?.isSome
      · simp only [hS, Bool.false_eq_true, ↓reduceIte]
        exact relProbUpToBad_authM5RkSendStep P hP rkStar idx (.sendNoOPK u i) u bundle m0 m1 r5 r6 hAg0
      · simp only [hS, ↓reduceIte]; exact RelProbUpToBad.of_pure ⟨rfl, hBumpAg⟩
    | recvOPK k j o msg =>
      subst hR5; dsimp only
      by_cases hHdr : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
          msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
          msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) = true
      · have hMsgEphLen : msg.ephAPk.length = 32 := by simp only [Bool.and_eq_true, beq_iff_eq] at hHdr; exact hHdr.2
        simp only [hHdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        iterate 2 (split; · exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩)
        cases r6.mst.hyb.base.principals.find? (fun (i, _) => i == k.val) with
        | none => exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
        | some pk =>
          cases hB : r6.mst.hyb.base.spkBundles.find? (fun (i, _) => i == (k.val, j.val)) with
          | none => exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
          | some pb =>
            obtain ⟨hSpkLen, hSpkPk⟩ := hWf6.spk_wf pb (List.mem_of_find?_eq_some hB)
            cases r6.mst.hyb.base.opkEntries.find? (fun (i, _) => i == (k.val, j.val, o.val)) with
            | none => exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
            | some po =>
              dsimp only; iterate 2 (split; · exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩)
              cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
              | none => exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
              | some ss =>
                let rRec : _root_.SignalPqxdh.Security.RecvKemRecord :=
                  { k := k.val, j := j.val, pqspkPk := pb.2.pqspkPk, pqspkSk := pb.2.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
                let r6Dec : AuthM5SendRkState S :=
                  { r6 with mst := { r6.mst with hyb := { r6.mst.hyb with recvKemRecs := rRec :: r6.mst.hyb.recvKemRecs } } }
                let r5Dec : AuthM5SendRkState S :=
                  { mst := { hyb := { r6.mst.hyb with base := { r6.mst.hyb.base with rootRoCache := c5 }, recvKemRecs := rRec :: r6.mst.hyb.recvKemRecs, idealSessions := r6.mst.hyb.idealSessions.map (setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar) }, idealRootCache := irc5, mkSaltCache := r6.mst.mkSaltCache }, sendCount := r6.sendCount, slotOfSid := r6.slotOfSid }
                refine RelProbUpToBad.bind_rel
                  (relProbUpToBad_authM5RkRecvSchedule P hP rkStar idx pk.2 pb.2
                      (some po.2.opkPk) _ msg hSpkLen hSpkPk hMsgEphLen r5Dec r6Dec
                    ⟨c5, irc5, rfl, hNoRk6, hFilt, hPre, hIrcAg, ⟨hWf6.spk_wf, hWf6.slot_lt, hWf6.slot_unique,
                        hWf6.slot_used, hWf6.ideal_has_slot, hWf6.ideal_sid_nodup, hWf6.ideal_sender_hon, hWf6.irc_has_used⟩, hSlotInv⟩)
                  (fun z6 hBad y6 hy6 => by simp only [support_pure, Set.mem_singleton_iff] at hy6; subst hy6; dsimp only; rw [(finishAuthM5RecvOPK_fields true P k j o pk.2 pb.2 po.2 _ msg _ z6).2.2.2.1]; exact hBad)
                  (fun ⟨res5?, rc5', c5', irc5', mkc5'⟩ ⟨res6?, rc6', c6', irc6', mkc6'⟩ ⟨hRes, hRc, hMk, hNoRk',
                      hFilt', hPre', hIrcAg', hIrcUsed', hSlotInv'⟩ => ?_)
                dsimp only at hRes hRc hMk hNoRk' hFilt' hPre' hIrcAg' hIrcUsed' hSlotInv'; subst hRc hMk
                unfold finishAuthM5RecvOPK; dsimp only
                have hWf' : ∀ st0 : AuthState S, st0.spkBundles = r6.mst.hyb.base.spkBundles →
                  st0.usedSendSessions = r6.mst.hyb.base.usedSendSessions →
                    st0.principals = r6.mst.hyb.base.principals →
                    AuthM5RkWf P { mst := { hyb := { r6.mst.hyb with base := st0, recvKemRecs := rRec :: r6.mst.hyb.recvKemRecs }, idealRootCache := irc6', mkSaltCache := mkc5' }, sendCount := r6.sendCount, slotOfSid := r6.slotOfSid } :=
                  fun st0 h1 h2 h3 => ⟨fun p hp => hWf6.spk_wf p (h1 ▸ hp), hWf6.slot_lt, hWf6.slot_unique,
                      fun p hp => h2 ▸ hWf6.slot_used p hp,
                    fun s hs => let ⟨hu, hsl, he⟩ := hWf6.ideal_has_slot s hs; ⟨h2 ▸ hu, hsl, he⟩, hWf6.ideal_sid_nodup,
                    fun s hs => let ⟨p, hp, hik⟩ := hWf6.ideal_sender_hon s hs; ⟨p, h3 ▸ hp,
                        hik⟩, fun e he => h2 ▸ hIrcUsed' e he⟩
                cases hP0 : findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk with
                | none =>
                  rw [hP0] at hRes; subst hRes; cases res5? <;> exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5', rfl,
                      hNoRk', hFilt', hPre', hIrcAg', hWf' _ rfl rfl rfl, hSlotInv'⟩
                | some ps =>
                  rw [hP0] at hRes
                  cases res5? with
                  | none => cases res6? with | none => exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5', rfl, hNoRk',
                      hFilt', hPre', hIrcAg', hWf' _ rfl rfl rfl, hSlotInv'⟩ | some _ => cases hRes
                  | some v5 => rcases v5 with ⟨_, rk5, ck5, pt5⟩; cases res6? with
                    | none => cases hRes
                    | some v6 =>
                      rcases v6 with ⟨_, rk6, ck6, pt6⟩
                      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hRes; rcases hRes with ⟨rfl,
                          rfl, rfl⟩
                      dsimp only; cases ps.2.corrupted <;> exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5', rfl, hNoRk',
                          hFilt', hPre', hIrcAg', hWf' _ rfl rfl rfl, hSlotInv'⟩
      · simp only [Bool.eq_false_iff.mpr hHdr, Bool.not_false, ↓reduceIte]; exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
    | recvNoOPK k j l msg =>
      subst hR5; dsimp only
      by_cases hHdr : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
          msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) = true
      · have hMsgEphLen : msg.ephAPk.length = 32 := by simp only [Bool.and_eq_true, beq_iff_eq] at hHdr; exact hHdr.2
        simp only [hHdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        iterate 2 (split; · exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩)
        cases r6.mst.hyb.base.principals.find? (fun (i, _) => i == k.val) with
        | none => exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
        | some pk =>
          cases hB : r6.mst.hyb.base.spkBundles.find? (fun (i, _) => i == (k.val, j.val)) with
          | none => exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
          | some pb =>
            obtain ⟨hSpkLen, hSpkPk⟩ := hWf6.spk_wf pb (List.mem_of_find?_eq_some hB)
            dsimp only; split; · exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
            cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
            | none => exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
            | some ss =>
              let rRec : _root_.SignalPqxdh.Security.RecvKemRecord :=
                { k := k.val, j := j.val, pqspkPk := pb.2.pqspkPk, pqspkSk := pb.2.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
              let r6Dec : AuthM5SendRkState S :=
                { r6 with mst := { r6.mst with hyb := { r6.mst.hyb with recvKemRecs := rRec :: r6.mst.hyb.recvKemRecs } } }
              let r5Dec : AuthM5SendRkState S :=
                { mst := { hyb := { r6.mst.hyb with base := { r6.mst.hyb.base with rootRoCache := c5 }, recvKemRecs := rRec :: r6.mst.hyb.recvKemRecs, idealSessions := r6.mst.hyb.idealSessions.map (setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar) }, idealRootCache := irc5, mkSaltCache := r6.mst.mkSaltCache }, sendCount := r6.sendCount, slotOfSid := r6.slotOfSid }
              refine RelProbUpToBad.bind_rel
                (relProbUpToBad_authM5RkRecvSchedule P hP rkStar idx pk.2 pb.2 none _ msg hSpkLen hSpkPk hMsgEphLen r5Dec r6Dec
                  ⟨c5, irc5, rfl, hNoRk6, hFilt, hPre, hIrcAg, ⟨hWf6.spk_wf, hWf6.slot_lt, hWf6.slot_unique,
                      hWf6.slot_used, hWf6.ideal_has_slot, hWf6.ideal_sid_nodup, hWf6.ideal_sender_hon, hWf6.irc_has_used⟩, hSlotInv⟩)
                (fun z6 hBad y6 hy6 => by simp only [support_pure, Set.mem_singleton_iff] at hy6; subst hy6; dsimp only; rw [(finishAuthM5RecvNoOPK_fields true P k j l pk.2 pb.2 _ msg _ z6).2.2.2.1]; exact hBad)
                (fun ⟨res5?, rc5', c5', irc5', mkc5'⟩ ⟨res6?, rc6', c6', irc6', mkc6'⟩ ⟨hRes, hRc, hMk, hNoRk', hFilt', hPre', hIrcAg', hIrcUsed', hSlotInv'⟩ => ?_)
              dsimp only at hRes hRc hMk hNoRk' hFilt' hPre' hIrcAg' hIrcUsed' hSlotInv'; subst hRc hMk
              unfold finishAuthM5RecvNoOPK; dsimp only
              have hWf' : ∀ st0 : AuthState S, st0.spkBundles = r6.mst.hyb.base.spkBundles →
                st0.usedSendSessions = r6.mst.hyb.base.usedSendSessions →
                  st0.principals = r6.mst.hyb.base.principals →
                  AuthM5RkWf P { mst := { hyb := { r6.mst.hyb with base := st0, recvKemRecs := rRec :: r6.mst.hyb.recvKemRecs }, idealRootCache := irc6', mkSaltCache := mkc5' }, sendCount := r6.sendCount, slotOfSid := r6.slotOfSid } :=
                fun st0 h1 h2 h3 => ⟨fun p hp => hWf6.spk_wf p (h1 ▸ hp), hWf6.slot_lt, hWf6.slot_unique,
                    fun p hp => h2 ▸ hWf6.slot_used p hp,
                  fun s hs => let ⟨hu, hsl, he⟩ := hWf6.ideal_has_slot s hs; ⟨h2 ▸ hu, hsl, he⟩, hWf6.ideal_sid_nodup,
                  fun s hs => let ⟨p, hp, hik⟩ := hWf6.ideal_sender_hon s hs; ⟨p, h3 ▸ hp,
                      hik⟩, fun e he => h2 ▸ hIrcUsed' e he⟩
              cases hP0 : findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk with
              | none =>
                rw [hP0] at hRes; subst hRes; cases res5? <;> exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5', rfl,
                    hNoRk', hFilt', hPre', hIrcAg', hWf' _ rfl rfl rfl, hSlotInv'⟩
              | some ps =>
                rw [hP0] at hRes
                cases res5? with
                | none => cases res6? with | none => exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5', rfl, hNoRk',
                    hFilt', hPre', hIrcAg', hWf' _ rfl rfl rfl, hSlotInv'⟩ | some _ => cases hRes
                | some v5 => rcases v5 with ⟨_, rk5, ck5, pt5⟩; cases res6? with
                  | none => cases hRes
                  | some v6 =>
                    rcases v6 with ⟨_, rk6, ck6, pt6⟩
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hRes; rcases hRes with ⟨rfl, rfl,
                        rfl⟩
                    dsimp only; cases ps.2.corrupted <;> exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5', rfl, hNoRk',
                        hFilt', hPre', hIrcAg', hWf' _ rfl rfl rfl, hSlotInv'⟩
      · simp only [Bool.eq_false_iff.mpr hHdr, Bool.not_false, ↓reduceIte]; exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
    | roRootQuery rk dh =>
      subst hR5; unfold pqxdhAuthImpl1KeyG; dsimp only
      rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      refine RelProbUpToBad.bind_rel
        (relProbUpToBad_evalRootKdfOrRo_m5 P rkStar rk dh c5 r6.mst.hyb.base.rootRoCache hFilt hNoRk6)
        (fun y6 hBad z6 hz6 => by simp at hz6; subst hz6; exact hBad)
        (fun ⟨⟨rk1, ck1_0⟩, c5'⟩ ⟨⟨rk1', ck1_0'⟩, c6'⟩ ⟨hOut, hFilt', hNoRk', hPre', hFindRk⟩ => by
          rcases Prod.mk.inj hOut with ⟨rfl, rfl⟩
          exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5, rfl, hNoRk', hFilt', fun h => hPre' (hPre h), hIrcAg,
            hWf6.withBase _ hWf6.spk_wf rfl hWf6.ideal_sender_hon,
            fun s hs hS => let ⟨e, he, hC⟩ := hSlotInv s hs hS; ⟨e, he, fun dh0 => by rw [hFindRk dh0]; exact hC dh0⟩⟩)
    | initPrin u =>
      subst hR5; unfold pqxdhAuthImpl1KeyG; dsimp only
      rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hA : (r6.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
      · simp only [hA, ↓reduceIte, StateT.run_pure, pure_bind]; exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
      · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        exact RelProbUpToBad.bind_same sampleScalar32 fun _ => RelProbUpToBad.of_pure ⟨rfl, c5, irc5, rfl, hNoRk6,
            hFilt, hPre, hIrcAg,
          hWf6.withBase _ hWf6.spk_wf rfl (fun s hs => let ⟨p, hp, hik⟩ := hWf6.ideal_sender_hon s hs; ⟨p,
              List.mem_cons_of_mem _ hp, hik⟩), hSlotInv⟩
    | corruptIK u =>
      subst hR5; unfold pqxdhAuthImpl1KeyG; dsimp only
      rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
      cases r6.mst.hyb.base.principals.find? (fun (i, _) => i == u.val) with
      | none => simp only [StateT.run_pure, pure_bind]; exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
      | some _ =>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        exact RelProbUpToBad.of_pure ⟨rfl, c5, irc5, rfl, hNoRk6, hFilt, hPre, hIrcAg,
          hWf6.withBase _ hWf6.spk_wf rfl (fun s hs => by
            obtain ⟨⟨i0, e0⟩, hp, hik⟩ := hWf6.ideal_sender_hon s hs
            refine ⟨_, List.mem_map.mpr ⟨(i0, e0), hp, rfl⟩, ?_⟩; dsimp only; split_ifs <;> exact hik), hSlotInv⟩
    | genSPK u j =>
      subst hR5; unfold pqxdhAuthImpl1KeyG; dsimp only
      rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hA : (r6.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
      · simp only [hA, ↓reduceIte, StateT.run_pure, pure_bind]; exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
      · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte]
        cases r6.mst.hyb.base.principals.find? (fun (i, _) => i == u.val) with
        | none => simp only [StateT.run_pure, pure_bind]; exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
        | some _ =>
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
              bind_assoc, pure_bind]
          refine relProbUpToBad_bind_same_support sampleScalar32 fun spkSk hSpk =>
            RelProbUpToBad.bind_same sampleRandom64 fun _ => RelProbUpToBad.bind_same (sampleKemKeyGen P) fun _ =>
            RelProbUpToBad.bind_same sampleRandom64 fun _ => ?_
          have hLen : spkSk.length = 32 := by
            unfold sampleScalar32 sampleBytes32 at hSpk
            simp only [map_eq_bind_pure_comp, MonadAttach.mem_support_bind, Function.comp_apply, support_pure,
                Set.mem_singleton_iff] at hSpk
            rcases hSpk with ⟨_, _, rfl⟩; unfold word256ToBytes; simp
          exact RelProbUpToBad.of_pure ⟨rfl, c5, irc5, rfl, hNoRk6, hFilt, hPre, hIrcAg,
            hWf6.withBase _ (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ⟨hLen, rfl⟩)
                (hWf6.spk_wf p)) rfl hWf6.ideal_sender_hon, hSlotInv⟩
    | genOPK u j o =>
      subst hR5; unfold pqxdhAuthImpl1KeyG; dsimp only
      rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hA : (r6.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = true
      · simp only [hA, ↓reduceIte, StateT.run_pure, pure_bind]; exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
      · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        exact RelProbUpToBad.bind_same sampleScalar32 fun _ => RelProbUpToBad.of_pure ⟨rfl, c5, irc5, rfl, hNoRk6,
            hFilt, hPre, hIrcAg, hWf6.withBase _ hWf6.spk_wf rfl hWf6.ideal_sender_hon, hSlotInv⟩
    | registerKey sk =>
      subst hR5; unfold pqxdhAuthImpl1KeyG; dsimp only
      rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
      cases registerAdvKey P r6.mst.hyb.base.advKeys sk with
      | none => simp only [StateT.run_pure, pure_bind]; exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
      | some _ =>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        exact RelProbUpToBad.of_pure ⟨rfl, c5, irc5, rfl, hNoRk6, hFilt, hPre, hIrcAg,
            hWf6.withBase _ hWf6.spk_wf rfl hWf6.ideal_sender_hon, hSlotInv⟩
    | roQuery x =>
      subst hR5; unfold pqxdhAuthImpl1KeyG; dsimp only
      rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      exact RelProbUpToBad.bind_same (evalHkdfOrRo true P r6.mst.hyb.base.roCache x) fun _ =>
        RelProbUpToBad.of_pure ⟨rfl, c5, irc5, rfl, hNoRk6, hFilt, hPre, hIrcAg,
            hWf6.withBase _ hWf6.spk_wf rfl hWf6.ideal_sender_hon, hSlotInv⟩
    | revealDhSecrets =>
      subst hR5; unfold pqxdhAuthImpl1KeyG; dsimp only
      rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
      simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩

private theorem evalDist_bind_true_eq_probExpect_gen {α : Type}
    (mx : ProbComp α) (f : α → ProbComp Bool) :
    𝒟[mx >>= f] {true} = probExpect mx (fun a => 𝒟[f a] {true}) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  unfold probExpect
  rw [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
        Measurable.of_discrete.aemeasurable]

private theorem finalizeAuthM5_congr_agreeOffRkM5 {S : Setup} (P : Primitives) (rkStar : Bytes)
    (idx : Nat) (secb b' : Bool) (r5 r6 : AuthM5SendRkState S)
    (hAg : AgreeOffRkM5 P rkStar idx r5 r6) :
    finalizeAuthM5 S P true secb b' r5.mst = finalizeAuthM5 S P true secb b' r6.mst := by
  rcases hAg with ⟨c5, irc5, rfl, _⟩
  rfl

private theorem authM5RkCutExp_step_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (idx : Nat) :
    |authM5RkCutAdv idx S P A.1 - authM5RkCutAdv (idx + 1) S P A.1| ≤
      2 * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256 := by
  have hBadBound : ∀ secb : Bool,
      let full6 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5SendRkState S) ProbComp) +
        authM5RkImpl S P (fun _ => sampleBytes32) (idx + 1)
      𝒟[sampleBytes32 >>= fun rkStar =>
          (simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fun x =>
            pure (cacheHasRkM5 rkStar x.2.mst.hyb.base.rootRoCache)] {true} ≤
        ENNReal.ofReal (((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) := by
    intro secb full6
    rw [OracleComp.evalDist_bind_bind_swap sampleBytes32]
    rw [evalDist_bind_true_eq_probExpect_gen]
    have hLenBd : ∀ x ∈ support ((simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb)),
        x.2.mst.hyb.base.rootRoCache.length ≤ b.q_roRoot + S.N_sess_tot := by
      intro x hx
      have h := simulateQ_authM5RkImpl_rootRoCache_length_le P (fun _ => sampleBytes32) (idx + 1)
        A.1.run S.N_send_tot S.N_recv_tot b.q_roRoot A.2.2.1 A.2.2.2.1 A.2.2.2.2.1
        (AuthM5SendRkState.empty S secb) x hx
      simp only [AuthM5SendRkState.empty, AuthM5State.empty, AuthHybridState.empty, AuthState.empty,
        Setup.N_sess_tot, List.length_nil] at h ⊢
      omega
    have hPt : ∀ x ∈ support ((simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb)),
        𝒟[sampleBytes32 >>= fun rkStar => pure (cacheHasRkM5 rkStar x.2.mst.hyb.base.rootRoCache)] {true} ≤
          ENNReal.ofReal (((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) := by
      intro x hx
      calc 𝒟[sampleBytes32 >>= fun rkStar => pure (cacheHasRkM5 rkStar x.2.mst.hyb.base.rootRoCache)] {true}
          ≤ (x.2.mst.hyb.base.rootRoCache.length : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) :=
            evalDist_sampleBytes32_cacheHasRkM5_le x.2.mst.hyb.base.rootRoCache
        _ ≤ ((b.q_roRoot + S.N_sess_tot : Nat) : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hLenBd x hx) zero_le
        _ = ENNReal.ofReal (((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) := by
            rw [Nat.cast_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _),
              ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
    exact probExpect_const_le_of_support _ _ _ hPt
  have hDiffSecb : ∀ secb : Bool,
      let full5 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5SendRkState S) ProbComp) +
        authM5RkImpl S P (fun _ => sampleBytes32) idx
      let full6 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5SendRkState S) ProbComp) +
        authM5RkImpl S P (fun _ => sampleBytes32) (idx + 1)
      let fin := fun x : Bool × AuthM5SendRkState S => finalizeAuthM5 S P true secb x.1 x.2.mst
      𝒟[(simulateQ full5 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin] {true} ≤
        𝒟[(simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin] {true} +
        ENNReal.ofReal (((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) ∧
      𝒟[(simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin] {true} ≤
        𝒟[(simulateQ full5 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin] {true} +
        ENNReal.ofReal (((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) := by
    intro secb full5 full6 fin
    have hPre := evalDist_preSample_rkStar_eq P idx idx A.1.run (AuthM5SendRkState.empty S secb) fin
    have hPerRk : ∀ rkStar,
        let full5p := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5SendRkState S) ProbComp) +
          authM5RkImpl S P (fun k => if k == idx then pure rkStar else sampleBytes32) idx
        𝒟[(simulateQ full5p A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin] {true} ≤
          𝒟[(simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin] {true} +
          𝒟[(simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fun x =>
            pure (cacheHasRkM5 rkStar x.2.mst.hyb.base.rootRoCache)] {true} ∧
        𝒟[(simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin] {true} ≤
          𝒟[(simulateQ full5p A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin] {true} +
          𝒟[(simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fun x =>
            pure (cacheHasRkM5 rkStar x.2.mst.hyb.base.rootRoCache)] {true} := by
      intro rkStar full5p
      have hSim := simulateQ_relProbUpToBad
        (authM5RkImpl S P (fun k => if k == idx then pure rkStar else sampleBytes32) idx)
        (authM5RkImpl S P (fun _ => sampleBytes32) (idx + 1))
        (AgreeOffRkM5 P rkStar idx)
        (fun rst => cacheHasRkM5 rkStar rst.mst.hyb.base.rootRoCache)
        (fun q s6 hBad y hy => by
          rcases authM5RkStep_rootRoCache_step P (fun _ => sampleBytes32) (idx + 1) q s6 y hy with hEq | ⟨_, e, hCons⟩
          · rw [hEq]; exact hBad
          · exact cacheHasRkM5_mono_step rkStar (Or.inr ⟨e, hCons⟩) hBad)
        (fun q s5 s6 hAg => relProbUpToBad_authM5RkStep P hP rkStar idx q s5 s6 hAg)
        A.1.run (AuthM5SendRkState.empty S secb) (AuthM5SendRkState.empty S secb)
        (AgreeOffRkM5.empty P rkStar idx secb)
      exact RelProbUpToBad.evalDist_bind_le hSim
        (fun _ x6 hR => by rcases hR.2 with ⟨_, _, _, hNoRk, _⟩; exact hNoRk)
        fin fin
        (fun x5 x6 hR => by
          rcases hR with ⟨hB, hAg⟩
          dsimp only [fin]
          rw [hB, finalizeAuthM5_congr_agreeOffRkM5 P rkStar idx secb x6.1 x5.2 x6.2 hAg])
    constructor
    · rw [← congrArg (fun μ => μ {true}) hPre, evalDist_bind_true_eq_probExpect_gen]
      calc probExpect sampleBytes32 _
          ≤ probExpect sampleBytes32 (fun _ =>
              𝒟[(simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin] {true}) +
            probExpect sampleBytes32 (fun rkStar =>
              𝒟[(simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fun x =>
                pure (cacheHasRkM5 rkStar x.2.mst.hyb.base.rootRoCache)] {true}) :=
            probExpect_add_le sampleBytes32 _ _ _ (fun rkStar => (hPerRk rkStar).1)
        _ = 𝒟[(simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin] {true} +
            𝒟[sampleBytes32 >>= fun rkStar =>
              (simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fun x =>
                pure (cacheHasRkM5 rkStar x.2.mst.hyb.base.rootRoCache)] {true} := by
            rw [probExpect_eq_const_of_support sampleBytes32 _ _ (fun _ _ => rfl),
              ← evalDist_bind_true_eq_probExpect_gen]
        _ ≤ _ := add_le_add le_rfl (hBadBound secb)
    · calc 𝒟[(simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin] {true}
          = probExpect sampleBytes32 (fun _ =>
              𝒟[(simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin] {true}) :=
            (probExpect_eq_const_of_support sampleBytes32 _ _ (fun _ _ => rfl)).symm
        _ ≤ probExpect sampleBytes32 (fun rkStar =>
              𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5SendRkState S) ProbComp) +
                  authM5RkImpl S P (fun k => if k == idx then pure rkStar else sampleBytes32) idx) A.1.run).run
                  (AuthM5SendRkState.empty S secb) >>= fin] {true}) +
            probExpect sampleBytes32 (fun rkStar =>
              𝒟[(simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fun x =>
                pure (cacheHasRkM5 rkStar x.2.mst.hyb.base.rootRoCache)] {true}) :=
            probExpect_add_le sampleBytes32 _ _ _ (fun rkStar => (hPerRk rkStar).2)
        _ = 𝒟[(simulateQ full5 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin] {true} +
            𝒟[sampleBytes32 >>= fun rkStar =>
              (simulateQ full6 A.1.run).run (AuthM5SendRkState.empty S secb) >>= fun x =>
                pure (cacheHasRkM5 rkStar x.2.mst.hyb.base.rootRoCache)] {true} := by
            rw [← evalDist_bind_true_eq_probExpect_gen, congrArg (fun μ => μ {true}) hPre,
              ← evalDist_bind_true_eq_probExpect_gen]
        _ ≤ _ := add_le_add le_rfl (hBadBound secb)
  have hExpLe :
      𝒟[authM5RkCutExp idx S P A.1] {true} ≤
        𝒟[authM5RkCutExp (idx + 1) S P A.1] {true} +
        ENNReal.ofReal (((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) ∧
      𝒟[authM5RkCutExp (idx + 1) S P A.1] {true} ≤
        𝒟[authM5RkCutExp idx S P A.1] {true} +
        ENNReal.ofReal (((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) := by
    unfold authM5RkCutExp
    constructor
    · rw [evalDist_bind_true_eq_probExpect_gen]
      calc probExpect ($ᵗ Bool) _
          ≤ probExpect ($ᵗ Bool) _ + probExpect ($ᵗ Bool) (fun _ =>
              ENNReal.ofReal (((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256)) :=
            probExpect_add_le ($ᵗ Bool) _ _ _ (fun secb => (hDiffSecb secb).1)
        _ = _ := by
            rw [← evalDist_bind_true_eq_probExpect_gen,
              probExpect_eq_const_of_support ($ᵗ Bool) _ _ (fun _ _ => rfl)]
    · rw [evalDist_bind_true_eq_probExpect_gen]
      calc probExpect ($ᵗ Bool) _
          ≤ probExpect ($ᵗ Bool) _ + probExpect ($ᵗ Bool) (fun _ =>
              ENNReal.ofReal (((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256)) :=
            probExpect_add_le ($ᵗ Bool) _ _ _ (fun secb => (hDiffSecb secb).2)
        _ = _ := by
            rw [← evalDist_bind_true_eq_probExpect_gen,
              probExpect_eq_const_of_support ($ᵗ Bool) _ _ (fun _ _ => rfl)]
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hExpLe.1
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hExpLe.2
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h1 h2
  have hAbs : |(𝒟[authM5RkCutExp idx S P A.1] {true}).toReal -
      (𝒟[authM5RkCutExp (idx + 1) S P A.1] {true}).toReal| ≤
      ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256 :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hBias := abs_sub_boolBias_toReal_le_two_mul_abs_sub
    (authM5RkCutExp idx S P A.1) (authM5RkCutExp (idx + 1) S P A.1)
  unfold authM5RkCutAdv
  linarith

/-- Audit M5 hop `G3.5_send → G3.6_send`: replacing `RootKdfRO` on ideal send sessions with
    fresh uniform `(rk1, ck1_0)` (and routing Type (b1) recvs to `idealRootCache`) loses at most
    `2 * N_send_tot * (q_roRoot + N_sess_tot) / 2^256`. -/
theorem authM5_hop_G3_5_G3_6_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    |authM5Adv .g3_5_send S P A.1 - authM5Adv .g3_6_send S P A.1| ≤
      2 * (S.N_send_tot : ℝ) * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256 := by
  have h0 : authM5Adv .g3_5_send S P A.1 = authM5RkCutAdv 0 S P A.1 := by
    unfold authM5Adv authM5RkCutAdv; rw [authM5RkCutExp_zero_eq]
  have hEnd : authM5Adv .g3_6_send S P A.1 = authM5RkCutAdv S.N_send_tot S P A.1 := by
    unfold authM5Adv authM5RkCutAdv; rw [authM5RkCutExp_end_eq S P hP b A]
  rw [h0, hEnd]
  have hTele : ∀ n : Nat,
      |authM5RkCutAdv 0 S P A.1 - authM5RkCutAdv n S P A.1| ≤
        (n : ℝ) * (2 * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hStep := authM5RkCutExp_step_le S P hP b A n
      have hTri : |authM5RkCutAdv 0 S P A.1 - authM5RkCutAdv (n + 1) S P A.1| ≤
          |authM5RkCutAdv 0 S P A.1 - authM5RkCutAdv n S P A.1| +
          |authM5RkCutAdv n S P A.1 - authM5RkCutAdv (n + 1) S P A.1| :=
        abs_sub_le _ _ _
      push_cast
      linarith
  have hN := hTele S.N_send_tot
  linarith

end Proofs.SignalPqxdh.Security
