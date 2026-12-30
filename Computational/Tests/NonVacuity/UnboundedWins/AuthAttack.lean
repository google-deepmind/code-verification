/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.KeyInd1KeyReal
public import Computational.Specifications.Assumptions.KeyInd1KeyRo
public import Computational.Specifications.Pqxdh.Security.Auth.Game
public import Computational.Specifications.Pqxdh.Security.HeadlineClean
public import Computational.Specifications.Assumptions.KemCorrect
import Computational.Tests.NonVacuity.UnboundedWins.ProbHelpers
import VCVio.CryptoFoundations.SecExp.Measure

/-!
# Unbounded-Adversary Non-Vacuity for PQXDH `KeyInd` and `Auth1Key` (Lemma 1)

**Checked by Lean.** Proves unbounded-adversary attacks against the live one-key PQXDH games used
by Lemma 1 (`PqxdhKeyIndReadable`, `PqxdhAuthReadable`) under only `WellFormedPrimitivesδ P` and
`KemDeltaCorrect P δ_kem` (no perfect KEM correctness required):
1. `keyInd1KeyReal_unbounded_attack_delta` / `keyInd1KeyRo_unbounded_attack_delta`: 6-query
   unpartnered-responder discrete-log attack sampling uniform encapsulation coins from `unifSpec`,
   achieving advantage `≥ 1 - (δ_kem + 2^-256)` on both `KeyInd1KeyRealAdvantage` and
   `KeyInd1KeyRoAdvantage`.
2. `auth1Key_unbounded_attack`: 6-query first-message forgery attack against `Auth1KeyAdvantage`
   (`QueryBounded A ⟨1, 1, 6, 4⟩`), recovering principal `0`'s identity scalar via
   `Classical.epsilon`, querying `.roQuery` and `.roRootQuery` on the forged secrets, and submitting
   a forged `PreKeyMsg` via `.recvNoOPK` to trigger `hasWonAuth = true`, achieving advantage
   `≥ 1 - δ_kem`.
-/

public section

set_option autoImplicit false

namespace CryptoVerification.Tests.NonVacuity.UnboundedWins.AuthAttack

open scoped ENNReal
open OracleComp OracleSpec MeasureTheory SignalPqxdh
open CryptoVerification.Tests.NonVacuity.UnboundedWins.ProbHelpers

/-! ## Shared attack primitives -/

/-- Fixed 32-byte string used as ephemeral X25519 scalar and SPQR init coins. -/
private def zero32 : Bytes := List.replicate 32 0

/-- Unbounded X25519 discrete logarithm: some scalar whose public key is `pk`, if one exists. -/
private noncomputable def dlog (P : Primitives) (pk : Bytes) : Bytes :=
  Classical.epsilon (fun s => P.x25519Base s = pk)

/-- KEM shared secret and ciphertext from encapsulating to `pk` with coins `r`. -/
private def encOut (P : Primitives) (pk r : Bytes) : Bytes × Bytes :=
  (P.kemEncaps pk r).getD ([], [])

/-- One-key principal entry for identity scalar `sk`. -/
private def prinEntry (P : Primitives) (sk : Bytes) : PrincipalEntry :=
  { secIKA0 := sk, ikAPk := P.x25519Base sk, secIKAsign := sk, ikSignPk := P.x25519Base sk,
    corrupted := false }

/-- Bundle entry produced by `genSPK` from its sampled values, for signing scalar `sigSk`. -/
private def bundleEntry (P : Primitives) (sigSk spkSk rSpk seed rPq : Bytes) : SpkBundleEntry :=
  { spkSk := spkSk, spkPk := P.x25519Base spkSk,
    spkSig := P.sigSign sigSk (encodeEC (P.x25519Base spkSk)) rSpk,
    pqspkSk := (P.kemKeyGen seed).2, pqspkPk := (P.kemKeyGen seed).1,
    pqspkSig := P.sigSign sigSk (encodeKEM (P.kemKeyGen seed).1) rPq }

/-- A principal that is in the list is found by `findHonestPrincipal` on its own key. -/
private theorem findHonestPrincipal_isSome_of_mem (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (u : Nat) (e : PrincipalEntry)
    (hmem : (u, e) ∈ principals) :
    (findHonestPrincipal P principals e.ikAPk).isSome = true := by
  unfold findHonestPrincipal
  rw [List.find?_isSome]
  exact ⟨(u, e), hmem, by simp⟩

/-- If every principal is uncorrupted, any key matched by `findHonestPrincipal` is an honest
uncorrupted peer. -/
private theorem isHonestUncorruptedPeer_isSome_of_all_uncorrupted (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes)
    (hFind : (findHonestPrincipal P principals ikB).isSome = true)
    (hUncorr : ∀ p ∈ principals, p.2.corrupted = false) :
    (isHonestUncorruptedPeer P principals ikB).isSome = true := by
  unfold isHonestUncorruptedPeer findHonestPrincipal
  unfold findHonestPrincipal at hFind
  cases h : principals.find? (fun (_, entry) => P.pow8 ikB == P.pow8 entry.ikAPk) with
  | none => simp [h] at hFind
  | some ke =>
    have hc : ke.2.corrupted = false := hUncorr ke (List.mem_of_find?_eq_some h)
    simp [hc]

/-- Re-evaluating the handshake key derivation on the cache it returned gives the same key and
leaves the cache unchanged. -/
private theorem evalHkdfOrRo_idem (useRo : Bool) (P : Primitives) (cache : List (Bytes × DRKey))
    (s : Bytes) (p : DRKey × List (Bytes × DRKey))
    (hp : p ∈ support (evalHkdfOrRo useRo P cache s)) :
    evalHkdfOrRo useRo P p.2 s = pure p := by
  unfold evalHkdfOrRo at hp ⊢
  cases useRo with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hp ⊢
    subst hp; rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    cases hc : cache.find? (fun (s', _) => s' == s) with
    | some e =>
      rcases e with ⟨s', dk⟩
      simp only [hc, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      simp [hc]
    | none =>
      simp only [hc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨dk, _, rfl⟩ := hp
      simp

/-- Re-evaluating `evalRootKdfOrRo true` on the cache it returned gives the same output and leaves
the cache unchanged. -/
private theorem evalRootKdfOrRo_true_idem (P : Primitives)
    (cache : List ((Bytes × Bytes) × (Bytes × Bytes))) (rk dh : Bytes)
    (p : (Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes)))
    (hp : p ∈ support (evalRootKdfOrRo true P cache rk dh)) :
    evalRootKdfOrRo true P p.2 rk dh = pure p := by
  unfold evalRootKdfOrRo at hp ⊢
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  cases hc : cache.find? (fun (inp, _) => inp == (rk, dh)) with
  | some e =>
    rcases e with ⟨inp, out⟩
    simp only [hc, support_pure, Set.mem_singleton_iff] at hp
    subst hp
    simp [hc]
  | none =>
    simp only [hc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨rk1, _, ck1, _, rfl⟩ := hp
    simp

/-! ## Part 1: δ-Correct `KeyInd` Attack (`KeyInd1KeyReal` and `KeyInd1KeyRo`) -/

private def kiQuery {S : Setup} (q : KeyIndQuery S) :
    OracleComp (unifSpec + keyIndSpec S) KeyIndResponse :=
  liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (Sum.inr q))

private def kiIkOf : KeyIndResponse → Bytes
  | .initPrinResp ik _ => ik
  | _ => []

private def kiBundleOf : KeyIndResponse → PreKeyBundleInput
  | .bundleResp b => b
  | _ => default

private def kiSameKey : KeyIndResponse → KeyIndResponse → Bool
  | .drKeyResp k₁, .drKeyResp k₂ => k₁ == k₂
  | _, _ => false

private def kiForgedHdr (P : Primitives) (ikA : Bytes) (b : PreKeyBundleInput) (r : Bytes) :
    HandshakeHdr :=
  { ikAPk := ikA, ekAPk := P.x25519Base zero32, spkId := b.spkId, opkId? := none,
    pqspkId := b.pqspkId, kemCt := (encOut P b.pqspkB r).2 }

private noncomputable def kiForgedSecrets (P : Primitives) (ikA : Bytes) (b : PreKeyBundleInput)
    (r : Bytes) : Bytes :=
  buildSecrets (P.x25519 (dlog P ikA) b.spkB) (P.x25519 zero32 b.ikB) (P.x25519 zero32 b.spkB)
    none (encOut P b.pqspkB r).1

/-- Unbounded `KeyInd` adversary sampling uniform encapsulation coins from `unifSpec` so that
decapsulation succeeds with probability `≥ 1 - δ_kem` under `KemDeltaCorrect P δ_kem`. -/
private noncomputable def kiDeltaAdv (S : Setup) (P : Primitives) (hId : 1 < S.N_id)
    (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) : KeyIndAdversary S where
  run := do
    let r₁ ← kiQuery (.initPrin ⟨0, by omega⟩)
    let _ ← kiQuery (.initPrin ⟨1, hId⟩)
    let r₃ ← kiQuery (.genSPK ⟨1, hId⟩ ⟨0, hR⟩)
    let kemCoins ← liftM sampleCoins32
    let _ ← kiQuery (.acceptNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩
      (kiForgedHdr P (kiIkOf r₁) (kiBundleOf r₃) kemCoins))
    let r₅ ← kiQuery (.testSession (.recvNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩))
    let r₆ ← kiQuery (.roQuery (kiForgedSecrets P (kiIkOf r₁) (kiBundleOf r₃) kemCoins))
    pure (kiSameKey r₅ r₆)

private theorem kiDeltaAdv_queryBounded (S : Setup) (P : Primitives) (hId : 1 < S.N_id)
    (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    QueryBounded (kiDeltaAdv S P hId hR hL) ⟨1, 0, 6, 5⟩ := by
  have hrecv : 0 < S.N_recv_tot := by
    unfold Setup.N_recv_tot Setup.N_opk_tot Setup.N_no_opk_tot Setup.N_spk_tot
    have : 0 < S.N_id * S.N_recv * S.N_no_opk := Nat.mul_pos (Nat.mul_pos (by omega) hR) hL
    omega
  refine (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨?_, ?_, ?_, ?_, ?_⟩) <;>
  · unfold kiDeltaAdv kiQuery
    dsimp only
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨?_, fun _ => ?_⟩
    · simp [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery, isKeyIndOnlineQuery,
        isGameQuery, hrecv]
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨?_, fun _ => ?_⟩
    · simp [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery, isKeyIndOnlineQuery,
        isGameQuery, hrecv]
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨?_, fun _ => ?_⟩
    · simp [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery, isKeyIndOnlineQuery,
        isGameQuery, hrecv]
    refine isQueryBoundP_bind_liftUnif sampleCoins32 _
      (by intro n; simp [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery,
        isKeyIndOnlineQuery, isGameQuery]) fun _ => ?_
    simp [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery, isKeyIndOnlineQuery,
      isGameQuery, hrecv]

private def kiAllTestedClean {S : Setup} (P : Primitives) (st : KeyIndState S) : Bool :=
  st.sessions.all (fun s =>
    !s.tested || isKeyIndInitStillFresh P true st.principals st.spkBundles st.respSessions s) &&
  st.respSessions.all (fun r =>
    !r.tested || isKeyIndRespStillFresh P true st.principals st.spkBundles st.sessions r)

private noncomputable def keyIndBranch (S : Setup) (P : Primitives)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (A : KeyIndAdversary S) (secb : Bool) : ProbComp Bool := do
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) + ki
  let (b', finalSt) ← (simulateQ impl A.run).run (KeyIndState.empty S secb)
  if !(kiAllTestedClean P finalSt) then $ᵗ Bool else pure b'

private theorem ki_boolBias_eq_boolDist (S : Setup) (P : Primitives)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp)) (A : KeyIndAdversary S) :
    𝒟[pqxdhKeyInd1KeyExpForHandshake S P ki A].boolBias =
      𝒟[keyIndBranch S P ki A true].boolDist 𝒟[keyIndBranch S P ki A false] := by
  have hExp :
      𝒟[pqxdhKeyInd1KeyExpForHandshake S P ki A] =
      𝒟[do
        let secb ← ($ᵗ Bool : ProbComp Bool)
        let z ← if secb then keyIndBranch S P ki A true else keyIndBranch S P ki A false
        return (secb == z)] := by
    unfold pqxdhKeyInd1KeyExpForHandshake keyIndBranch kiAllTestedClean
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun secb _ => ?_
    cases secb <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨b', finalSt⟩ _ => ?_
      split_ifs
      · exact (evalDist_uniformBool_beq _).symm
      · simp [Bool.beq_comm]
  rw [hExp, evalDist_boolBias_bind_uniformBool]

private theorem ki_initPrin_support (S : Setup) (P : Primitives) (u : Fin S.N_id)
    (st : KeyIndState S) (hfresh : st.principals.any (fun (idx, _) => idx == u.val) = false)
    (z : KeyIndResponse × KeyIndState S)
    (hz : z ∈ support ((pqxdhKeyIndImpl1KeyReal S P (.initPrin u)).run st)) :
    ∃ sk, sk.length = 32 ∧ z = (.initPrinResp (P.x25519Base sk) (P.x25519Base sk),
      { st with principals := (u.val, prinEntry P sk) :: st.principals }) := by
  unfold pqxdhKeyIndImpl1KeyReal at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hfresh, Bool.false_eq_true, ↓reduceIte,
    StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc,
    MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨sk, hsk, rfl⟩ := hz
  exact ⟨sk, mem_support_sampleScalar32_length hsk, rfl⟩

/-- Explicit distribution of `genSPK u j` on a fresh slot of an initialized principal. -/
private theorem ki_genSPK_run (useRo : Bool) (S : Setup) (P : Primitives) (u : Fin S.N_id)
    (j : Fin S.N_recv) (st : KeyIndState S) (e : PrincipalEntry)
    (hnew : st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false)
    (hfind : st.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, e)) :
    (pqxdhKeyIndImpl useRo S P (.genSPK u j)).run st =
      (sampleScalar32 >>= fun spkSk =>
       sampleRandom64 >>= fun rSpk =>
       sampleRandom64 >>= fun seed =>
       sampleRandom64 >>= fun rPq =>
       pure (.bundleResp
         { ikB := e.ikAPk, spkId := UInt32.ofNat j.val, spkB := P.x25519Base spkSk,
           spkSig := (bundleEntry P e.secIKAsign spkSk rSpk seed rPq).spkSig, opkB? := none,
           pqspkId := UInt32.ofNat j.val, pqspkB := (P.kemKeyGen seed).1,
           pqspkSig := (bundleEntry P e.secIKAsign spkSk rSpk seed rPq).pqspkSig },
         { st with spkBundles :=
             ((u.val, j.val), bundleEntry P e.secIKAsign spkSk rSpk seed rPq) :: st.spkBundles })) := by
  unfold pqxdhKeyIndImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hnew, Bool.false_eq_true, ↓reduceIte,
    hfind, sampleKemKeyGen, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
    bind_assoc, pure_bind, bundleEntry]

private theorem ki_acceptNoOPK_run (useRo : Bool) (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (st : KeyIndState S)
    (eK : PrincipalEntry) (bE : SpkBundleEntry) (hdr : HandshakeHdr) (ss : Bytes)
    (hhdr : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
      hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) = true)
    (hused : st.usedRecvNoOPK = []) (hseen : st.seenKyberBaseKeys = []) (hsess : st.sessions = [])
    (hhon : (findHonestPrincipal P st.principals hdr.ikAPk).isSome = true)
    (hfk : st.principals.find? (fun (idx, _) => idx == k.val) = some (k.val, eK))
    (hfb : st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) = some ((k.val, j.val), bE))
    (hacc : ∃ dk, Model.acceptKeys P
      { ikBSk := eK.secIKA0, ikBPk := eK.ikAPk, spkBSk := bE.spkSk, spkBPk := bE.spkPk,
        opkBSk? := none, pqspkBSk := bE.pqspkSk, pqspkBPk := bE.pqspkPk, trustedPeer := true,
        replayOk := true, hdr := hdr } = some dk)
    (hdec : P.kemDecaps bE.pqspkSk hdr.kemCt = some ss) :
    (pqxdhKeyIndImpl useRo S P (.acceptNoOPK k j l hdr)).run st =
      (evalHkdfOrRo useRo P st.roCache
        (buildSecrets (P.x25519 bE.spkSk hdr.ikAPk) (P.x25519 eK.secIKA0 hdr.ekAPk)
          (P.x25519 bE.spkSk hdr.ekAPk) none ss) >>= fun p =>
        sampleDRKey96 >>= fun rand =>
          pure (.acceptFreshResp,
            { st with
              usedRecvNoOPK := [(k.val, j.val, l.val)]
              seenKyberBaseKeys := [(k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)]
              roCache := p.2
              respSessions :=
                { sid := .recvNoOPK k j l, respIkPk := eK.ikAPk, spkPk := bE.spkPk,
                  opkPk? := none, pqspkPk := bE.pqspkPk, hdr := hdr, senderHonest := true,
                  drKeyReal := p.1, drKeyRand := rand } :: st.respSessions })) := by
  obtain ⟨dk, hdk⟩ := hacc
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hhon
  have hkosk : koskSenderOk P st.principals st.advKeys hdr.ikAPk = true := by
    simp [koskSenderOk, isGameIdKey, hx]
  unfold pqxdhKeyIndImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hhdr, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hused, List.contains_nil, hkosk, hfk, hfb, checkAndMarkKyberBaseKeySeen, hseen,
    hdk, hdec]
  simp only [hx, Option.isSome_some, recordKeyIndResp, hsess, List.find?_nil, StateT.run_bind,
    StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift, monadLift_self, liftM,
    bind_assoc, pure_bind]

/-- In both fixed-bit branches of `KeyInd`, the wrong-bit probability of `kiDeltaAdv` is bounded
by `δ_kem` (real branch) and `2^-256` (random branch) under `WellFormedPrimitivesδ` and
`KemDeltaCorrect`. -/
private theorem kiDelta_branch_bound (useRo : Bool) (S : Setup) (P : Primitives)
    (hP : WellFormedPrimitivesδ P) (δ_kem : ℝ≥0∞) (hKem : KemDeltaCorrect P δ_kem)
    (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (hInit : ∀ u, ki (.initPrin u) = pqxdhKeyIndImpl1KeyReal S P (.initPrin u))
    (hOther : ∀ q, (∀ u, q ≠ .initPrin u) → (∀ s, q ≠ .roQuery s) → q ≠ .revealDhSecrets →
      ki q = pqxdhKeyIndImpl useRo S P q)
    (hRo : ∀ s (st : KeyIndState S), (ki (.roQuery s)).run st =
      (evalHkdfOrRo useRo P st.roCache s >>= fun p =>
        pure (.drKeyResp p.1, { st with roCache := p.2 })))
    (secb : Bool) :
    𝒟[keyIndBranch S P ki (kiDeltaAdv S P hId hR hL) secb] {!secb} ≤
      if secb then δ_kem else ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
  unfold keyIndBranch kiDeltaAdv kiQuery
  dsimp only
  rw [simulateQ_run_query_inr, bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun z₁ h₁ => ?_
  rw [hInit] at h₁
  obtain ⟨sk₀, hsk₀, rfl⟩ := ki_initPrin_support S P ⟨0, by omega⟩ _ rfl _ h₁
  dsimp only
  rw [simulateQ_run_query_inr, bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun z₂ h₂ => ?_
  rw [hInit] at h₂
  obtain ⟨sk₁, hsk₁, rfl⟩ :=
    ki_initPrin_support S P ⟨1, hId⟩ _ (by simp [KeyIndState.empty]) _ h₂
  dsimp only
  rw [simulateQ_run_query_inr, bind_assoc,
    hOther _ (by intro u; exact nofun) (by intro s; exact nofun) (by exact nofun),
    ki_genSPK_run useRo S P ⟨1, hId⟩ ⟨0, hR⟩ _ (prinEntry P sk₁)
      (by simp [KeyIndState.empty]) (by simp [KeyIndState.empty])]
  simp only [bind_assoc, pure_bind]
  refine evalDist_bind_le_of_support _ _ _ fun spkSk hspkSk => ?_
  have hspkLen : spkSk.length = 32 := mem_support_sampleScalar32_length hspkSk
  refine evalDist_bind_le_of_support _ _ _ fun rSpk _ => ?_
  -- Swap `rPq` after `seed` so `(seed, kemCoins)` sit together for `KemDeltaCorrect`!
  -- First reduce `liftM sampleCoins32` inside the continuation.
  have hTail : ∀ seed rPq,
      (do
        let y ← (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) + ki)
          (do
            let kemCoins ← liftM sampleCoins32
            let _ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
              (Sum.inr (.acceptNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩
                (kiForgedHdr P (kiIkOf (.initPrinResp (P.x25519Base sk₀) (P.x25519Base sk₀)))
                  (kiBundleOf (.bundleResp
                    { ikB := (prinEntry P sk₁).ikAPk, spkId := UInt32.ofNat 0,
                      spkB := P.x25519Base spkSk,
                      spkSig := (bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq).spkSig,
                      opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
                      pqspkSig := (bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq).pqspkSig }))
                  kemCoins))))
            let r₅ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
              (Sum.inr (.testSession (.recvNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩))))
            let r₆ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
              (Sum.inr (.roQuery (kiForgedSecrets P
                (kiIkOf (.initPrinResp (P.x25519Base sk₀) (P.x25519Base sk₀)))
                (kiBundleOf (.bundleResp
                  { ikB := (prinEntry P sk₁).ikAPk, spkId := UInt32.ofNat 0,
                    spkB := P.x25519Base spkSk,
                    spkSig := (bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq).spkSig,
                    opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
                    pqspkSig := (bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq).pqspkSig }))
                kemCoins))))
            pure (kiSameKey r₅ r₆))).run
          { KeyIndState.empty S secb with
            principals := [(1, prinEntry P sk₁), (0, prinEntry P sk₀)]
            spkBundles := [((1, 0), bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq)] }
        if !kiAllTestedClean P y.2 then $ᵗ Bool else pure y.1) =
      (sampleCoins32 >>= fun kemCoins =>
        do
          let y ← (simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) + ki)
            (do
              let _ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
                (Sum.inr (.acceptNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩
                  (kiForgedHdr P (P.x25519Base sk₀)
                    { ikB := P.x25519Base sk₁, spkId := UInt32.ofNat 0,
                      spkB := P.x25519Base spkSk,
                      spkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).spkSig,
                      opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
                      pqspkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).pqspkSig }
                    kemCoins))))
              let r₅ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
                (Sum.inr (.testSession (.recvNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩))))
              let r₆ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
                (Sum.inr (.roQuery (kiForgedSecrets P (P.x25519Base sk₀)
                  { ikB := P.x25519Base sk₁, spkId := UInt32.ofNat 0,
                    spkB := P.x25519Base spkSk,
                    spkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).spkSig,
                    opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
                    pqspkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).pqspkSig }
                  kemCoins))))
              pure (kiSameKey r₅ r₆))).run
            { KeyIndState.empty S secb with
              principals := [(1, prinEntry P sk₁), (0, prinEntry P sk₀)]
              spkBundles := [((1, 0), bundleEntry P sk₁ spkSk rSpk seed rPq)] }
          if !kiAllTestedClean P y.2 then $ᵗ Bool else pure y.1) := by
    intro seed rPq
    rw [simulateQ_run_liftUnif, bind_assoc]
    rfl
  -- Prove a uniform bound for fixed `(seed, rPq, kemCoins)`:
  -- when `secb = true`, `≤ if kemHonestExchangeFails P seed kemCoins then 1 else 0`;
  -- when `secb = false`, `≤ 2^-256` unconditionally!
  have hStep : ∀ seed rPq kemCoins, kemCoins.length = 32 →
      𝒟[do
          let y ← (simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) + ki)
            (do
              let _ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
                (Sum.inr (.acceptNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩
                  (kiForgedHdr P (P.x25519Base sk₀)
                    { ikB := P.x25519Base sk₁, spkId := UInt32.ofNat 0,
                      spkB := P.x25519Base spkSk,
                      spkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).spkSig,
                      opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
                      pqspkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).pqspkSig }
                    kemCoins))))
              let r₅ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
                (Sum.inr (.testSession (.recvNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩))))
              let r₆ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
                (Sum.inr (.roQuery (kiForgedSecrets P (P.x25519Base sk₀)
                  { ikB := P.x25519Base sk₁, spkId := UInt32.ofNat 0,
                    spkB := P.x25519Base spkSk,
                    spkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).spkSig,
                    opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
                    pqspkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).pqspkSig }
                  kemCoins))))
              pure (kiSameKey r₅ r₆))).run
            { KeyIndState.empty S secb with
              principals := [(1, prinEntry P sk₁), (0, prinEntry P sk₀)]
              spkBundles := [((1, 0), bundleEntry P sk₁ spkSk rSpk seed rPq)] }
          if !kiAllTestedClean P y.2 then $ᵗ Bool else pure y.1] {!secb} ≤
        if secb then
          𝒟[(pure (kemHonestExchangeFails P seed kemCoins) : ProbComp Bool)] {true}
        else
          ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
    intro seed rPq kemCoins hkemLen
    have hpk : (P.kemKeyGen seed).1.length = 1568 := (hP.kemKeyGen_valid seed).1
    have hskKem : (P.kemKeyGen seed).2.length = 3168 := (hP.kemKeyGen_valid seed).2
    obtain ⟨⟨ssA, ct⟩, henc⟩ :=
      Option.isSome_iff_exists.mp (hP.kemEncaps_isSome _ kemCoins hpk hkemLen)
    have hct : ct.length = kyberCtLen := (hP.kemEncaps_len _ _ _ _ henc).2
    have hencOut : encOut P (P.kemKeyGen seed).1 kemCoins = (ssA, ct) := by simp [encOut, henc]
    obtain ⟨ssB, hdec⟩ := Option.isSome_iff_exists.mp (hP.kemDecaps_isSome _ ct hskKem hct)
    have hT : ki (.testSession (.recvNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩)) =
        pqxdhKeyIndImpl useRo S P (.testSession (.recvNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩)) :=
      hOther _ (by intro u; exact nofun) (by intro s; exact nofun) (by exact nofun)
    have hHon : (isHonestUncorruptedPeer P [(1, prinEntry P sk₁), (0, prinEntry P sk₀)]
        (P.x25519Base sk₀)).isSome = true := by
      refine isHonestUncorruptedPeer_isSome_of_all_uncorrupted P _ _ ?_ ?_
      · exact findHonestPrincipal_isSome_of_mem P _ 0 (prinEntry P sk₀) (by simp)
      · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl
    rw [simulateQ_run_query_inr, bind_assoc,
      hOther _ (by intro u; exact nofun) (by intro s; exact nofun) (by exact nofun),
      ki_acceptNoOPK_run useRo S P _ _ _ _ (prinEntry P sk₁)
        (bundleEntry P sk₁ spkSk rSpk seed rPq) _ ssB
        ?hhdr ?hused ?hseen ?hsess ?hhon ?hfk ?hfb ?hacc ?hdec]
    case hhdr => simp [kiForgedHdr, hP.x25519Base_len]
    case hused => rfl
    case hseen => rfl
    case hsess => rfl
    case hhon =>
      unfold findHonestPrincipal
      rw [List.find?_isSome]
      exact ⟨(0, prinEntry P sk₀), by simp, by simp [kiForgedHdr, prinEntry]⟩
    case hfk => simp
    case hfb => simp
    case hacc =>
      have hz1 : P.x25519 spkSk (P.x25519Base sk₀) ≠ List.replicate 32 0 :=
        hP.x25519_base_ne_zero spkSk sk₀ hspkLen hsk₀
      have hz2 : P.x25519 sk₁ (P.x25519Base zero32) ≠ List.replicate 32 0 :=
        hP.x25519_base_ne_zero sk₁ zero32 hsk₁ (by simp [zero32])
      have hz3 : P.x25519 spkSk (P.x25519Base zero32) ≠ List.replicate 32 0 :=
        hP.x25519_base_ne_zero spkSk zero32 hspkLen (by simp [zero32])
      unfold Model.acceptKeys
      simp only [kiForgedHdr, bundleEntry, prinEntry, hP.x25519Base_len, hP.canon_base,
        hencOut, hct, hdec, dhOptNonZero, bne_iff_ne, eq_true hz1, eq_true hz2, eq_true hz3,
        beq_self_eq_true, guard_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      exact ⟨_, rfl⟩
    case hdec => simp [bundleEntry, kiForgedHdr, hencOut, hdec]
    rw [bind_assoc]
    refine evalDist_bind_le_of_support _ _ _ fun p hp => ?_
    rw [bind_assoc]
    simp only [pure_bind]
    have hdl : P.x25519Base (dlog P (P.x25519Base sk₀)) = P.x25519Base sk₀ :=
      Classical.epsilon_spec (p := fun s => P.x25519Base s = P.x25519Base sk₀) ⟨sk₀, rfl⟩
    have hd1 : P.x25519 (dlog P (P.x25519Base sk₀)) (P.x25519Base spkSk) =
        P.x25519 spkSk (P.x25519Base sk₀) := by rw [hP.x25519_comm, hdl]
    have hd2 : P.x25519 zero32 (P.x25519Base sk₁) = P.x25519 sk₁ (P.x25519Base zero32) :=
      hP.x25519_comm _ _
    have hd3 : P.x25519 zero32 (P.x25519Base spkSk) = P.x25519 spkSk (P.x25519Base zero32) :=
      hP.x25519_comm _ _
    cases secb with
    | false =>
      -- In the random branch (`secb = false`), `r₅` is `sampleDRKey96` which is independent of `r₆`!
      -- Swap `sampleDRKey96` with `evalHkdfOrRo` (wait: `roQuery` does NOT depend on `rand`!).
      have hbody : ∀ x : DRKey,
          (do
            let y ← (simulateQ
              ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) + ki)
              (do
                let r₅ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
                  (Sum.inr (.testSession (.recvNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩))))
                let r₆ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
                  (Sum.inr (.roQuery (kiForgedSecrets P (P.x25519Base sk₀)
                    { ikB := P.x25519Base sk₁, spkId := UInt32.ofNat 0,
                      spkB := P.x25519Base spkSk,
                      spkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).spkSig,
                      opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
                      pqspkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).pqspkSig }
                    kemCoins))))
                pure (kiSameKey r₅ r₆))).run
              { KeyIndState.empty S false with
                principals := [(1, prinEntry P sk₁), (0, prinEntry P sk₀)]
                spkBundles := [((1, 0), bundleEntry P sk₁ spkSk rSpk seed rPq)]
                usedRecvNoOPK := [(1, 0, 0)]
                seenKyberBaseKeys := [(1, UInt32.ofNat 0, UInt32.ofNat 0, P.x25519Base zero32)]
                roCache := p.2
                respSessions :=
                  [{ sid := .recvNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩,
                     respIkPk := (prinEntry P sk₁).ikAPk,
                     spkPk := (bundleEntry P sk₁ spkSk rSpk seed rPq).spkPk,
                     opkPk? := none,
                     pqspkPk := (bundleEntry P sk₁ spkSk rSpk seed rPq).pqspkPk,
                     hdr := kiForgedHdr P (P.x25519Base sk₀)
                       { ikB := P.x25519Base sk₁, spkId := UInt32.ofNat 0,
                         spkB := P.x25519Base spkSk,
                         spkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).spkSig,
                         opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
                         pqspkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).pqspkSig }
                       kemCoins,
                     senderHonest := true, drKeyReal := p.1, drKeyRand := x }] }
            if !kiAllTestedClean P y.2 then $ᵗ Bool else pure y.1) =
          (evalHkdfOrRo useRo P p.2
            (kiForgedSecrets P (P.x25519Base sk₀)
              { ikB := P.x25519Base sk₁, spkId := UInt32.ofNat 0,
                spkB := P.x25519Base spkSk,
                spkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).spkSig,
                opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
                pqspkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).pqspkSig }
              kemCoins) >>= fun q => pure (x == q.1)) := by
        intro x
        rw [simulateQ_run_query_inr, hT]
        simp only [pqxdhKeyIndImpl, KeyIndState.empty, isKeyIndSessionTestable, StateT.run_bind,
          StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure, List.find?_nil,
          List.find?_cons, beq_self_eq_true, Bool.not_true, Bool.not_false, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
        rw [simulateQ_run_query_inr, hRo]
        simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
        congr 1; funext q
        simp only [prinEntry, bundleEntry, kiForgedHdr] at hHon ⊢
        simp only [kiAllTestedClean, isKeyIndRespStillFresh, isSpkRevealed, List.all_nil,
          List.all_cons, List.any_nil, List.any_cons, hHon, Bool.not_false, Bool.not_true,
          Bool.false_and, Bool.false_or, Bool.or_false, Bool.and_true, Bool.false_eq_true,
          ↓reduceIte, kiSameKey]
      have hcomm :
          𝒟[sampleDRKey96 >>= fun x =>
              evalHkdfOrRo useRo P p.2
                (kiForgedSecrets P (P.x25519Base sk₀)
                  { ikB := P.x25519Base sk₁, spkId := UInt32.ofNat 0,
                    spkB := P.x25519Base spkSk,
                    spkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).spkSig,
                    opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
                    pqspkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).pqspkSig }
                  kemCoins) >>= fun q => pure (x == q.1)] =
          𝒟[evalHkdfOrRo useRo P p.2
              (kiForgedSecrets P (P.x25519Base sk₀)
                { ikB := P.x25519Base sk₁, spkId := UInt32.ofNat 0,
                  spkB := P.x25519Base spkSk,
                  spkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).spkSig,
                  opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
                  pqspkSig := (bundleEntry P sk₁ spkSk rSpk seed rPq).pqspkSig }
                kemCoins) >>= fun q => sampleDRKey96 >>= fun x => pure (x == q.1)] :=
        OracleComp.evalDist_bind_bind_swap _ _ _
      simp only [kiForgedHdr, KeyIndState.empty] at hbody ⊢
      rw [OracleComp.evalDist_bind_congr_of_support _ _ _ (fun x _ => congrArg evalDist (hbody x))]
      rw [hcomm]
      exact evalDist_bind_le_of_support _ _ _ fun q _ => evalDist_sampleDRKey96_beq_le q.1
    | true =>
      by_cases hfail : ssB = ssA
      · -- No KEM failure: real branch outputs `true` with probability 1, so `false` has mass 0!
        rw [hfail] at hdec
        have hidem := evalHkdfOrRo_idem useRo P _ _ p (by rwa [hfail] at hp)
        simp only [KeyIndState.empty, kiForgedHdr, bundleEntry, prinEntry, hencOut] at hidem ⊢
        rw [OracleComp.evalDist_bind_congr_of_support _ _ (fun _ => (pure true : ProbComp Bool)) ?hx]
        · simp
        · intro x _
          rw [simulateQ_run_query_inr, hT]
          simp only [pqxdhKeyIndImpl, isKeyIndSessionTestable, StateT.run_bind,
            StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure, List.find?_nil,
            List.find?_cons, beq_self_eq_true, Bool.not_true, Bool.not_false, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
          rw [simulateQ_run_query_inr, hRo]
          simp only [kiForgedSecrets, hd1, hd2, hd3, hencOut, hidem, pure_bind, simulateQ_pure,
            StateT.run_pure]
          simp only [prinEntry] at hHon
          simp only [kiAllTestedClean, isKeyIndRespStillFresh, isSpkRevealed, List.all_nil,
            List.all_cons, List.any_nil, List.any_cons, hHon, Bool.not_false, Bool.not_true,
            Bool.false_and, Bool.false_or, Bool.or_false, Bool.and_true, Bool.false_eq_true,
            ↓reduceIte, kiSameKey, beq_self_eq_true]
      · -- KEM failure: `kemHonestExchangeFails P seed kemCoins = true`, so RHS is `1`.
        have hkf : kemHonestExchangeFails P seed kemCoins = true := by
          unfold kemHonestExchangeFails
          simp [henc, hdec, hfail]
        simp only [hkf, ↓reduceIte, evalDist_pure, Measure.dirac_apply' _ (MeasurableSet.singleton true),
          Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
        exact MeasureTheory.prob_le_one
  -- Now finish by integrating `hStep` over `seed ← sampleRandom64`, `rPq ← sampleRandom64`,
  -- `kemCoins ← sampleCoins32`.
  have hconv :
      𝒟[sampleRandom64 >>= fun seed => sampleRandom64 >>= fun rPq =>
        (do
          let y ← (simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) + ki)
            (do
              let kemCoins ← liftM sampleCoins32
              let _ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
                (Sum.inr (.acceptNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩
                  (kiForgedHdr P (kiIkOf (.initPrinResp (P.x25519Base sk₀) (P.x25519Base sk₀)))
                    (kiBundleOf (.bundleResp
                      { ikB := (prinEntry P sk₁).ikAPk, spkId := UInt32.ofNat 0,
                        spkB := P.x25519Base spkSk,
                        spkSig := (bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq).spkSig,
                        opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
                        pqspkSig := (bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq).pqspkSig }))
                    kemCoins))))
              let r₅ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
                (Sum.inr (.testSession (.recvNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩))))
              let r₆ ← liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S)
                (Sum.inr (.roQuery (kiForgedSecrets P
                  (kiIkOf (.initPrinResp (P.x25519Base sk₀) (P.x25519Base sk₀)))
                  (kiBundleOf (.bundleResp
                    { ikB := (prinEntry P sk₁).ikAPk, spkId := UInt32.ofNat 0,
                      spkB := P.x25519Base spkSk,
                      spkSig := (bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq).spkSig,
                      opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
                      pqspkSig := (bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq).pqspkSig }))
                  kemCoins))))
              pure (kiSameKey r₅ r₆))).run
            { KeyIndState.empty S secb with
              principals := [(1, prinEntry P sk₁), (0, prinEntry P sk₀)]
              spkBundles := [((1, 0), bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq)] }
          if !kiAllTestedClean P y.2 then $ᵗ Bool else pure y.1)] {!secb} ≤
      if secb then δ_kem else ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
    cases secb with
    | false =>
      refine evalDist_bind_le_of_support _ _ _ fun seed _ =>
        evalDist_bind_le_of_support _ _ _ fun rPq _ => ?_
      rw [hTail seed rPq]
      exact evalDist_bind_le_of_support _ _ _ fun kemCoins hkc =>
        hStep seed rPq kemCoins (mem_support_sampleCoins32_length hkc)
    | true =>
      refine le_trans ?_ hKem
      refine evalDist_bind_le_bind_of_support₂ sampleRandom64 _ _ false true fun seed _ => ?_
      have hconst : 𝒟[sampleRandom64 >>= fun _ =>
          sampleCoins32 >>= fun r => pure (kemHonestExchangeFails P seed r)] {true} =
          𝒟[sampleCoins32 >>= fun r => pure (kemHonestExchangeFails P seed r)] {true} := by
        rw [OracleComp.evalDist_bind_const]
      rw [← hconst]
      refine evalDist_bind_le_bind_of_support₂ sampleRandom64 _ _ false true fun rPq _ => ?_
      rw [hTail seed rPq]
      exact evalDist_bind_le_bind_of_support₂ sampleCoins32 _ _ false true fun kemCoins hkc =>
        hStep seed rPq kemCoins (mem_support_sampleCoins32_length hkc)
  exact hconv

private theorem kiDelta_bias (useRo : Bool) (S : Setup) (P : Primitives)
    (hP : WellFormedPrimitivesδ P) (δ_kem : ℝ≥0∞) (hKem : KemDeltaCorrect P δ_kem)
    (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk)
    (ki : QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp))
    (hInit : ∀ u, ki (.initPrin u) = pqxdhKeyIndImpl1KeyReal S P (.initPrin u))
    (hOther : ∀ q, (∀ u, q ≠ .initPrin u) → (∀ s, q ≠ .roQuery s) → q ≠ .revealDhSecrets →
      ki q = pqxdhKeyIndImpl useRo S P q)
    (hRo : ∀ s (st : KeyIndState S), (ki (.roQuery s)).run st =
      (evalHkdfOrRo useRo P st.roCache s >>= fun p =>
        pure (.drKeyResp p.1, { st with roCache := p.2 }))) :
    1 - (δ_kem + ENNReal.ofReal (1 / (2 : ℝ) ^ 256)) ≤
      𝒟[pqxdhKeyInd1KeyExpForHandshake S P ki (kiDeltaAdv S P hId hR hL)].boolBias := by
  rw [ki_boolBias_eq_boolDist]
  exact one_sub_le_boolDist_of_wrong _ _
    (by simpa using kiDelta_branch_bound useRo S P hP δ_kem hKem hId hR hL ki hInit hOther hRo true)
    (by simpa using kiDelta_branch_bound useRo S P hP δ_kem hKem hId hR hL ki hInit hOther hRo false)

/-- δ-correct unbounded-adversary attack on `KeyInd1KeyRealAdvantage`: under `WellFormedPrimitivesδ`
and `KemDeltaCorrect P δ_kem`, a 6-query adversary wins with advantage `≥ 1 - (δ_kem + 2^-256)`. -/
theorem keyInd1KeyReal_unbounded_attack_delta (S : Setup) (P : Primitives)
    (hP : WellFormedPrimitivesδ P) (δ_kem : ℝ≥0∞) (hKem : KemDeltaCorrect P δ_kem)
    (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    ∃ A : KeyIndAdversary S, QueryBounded A ⟨1, 0, 6, 5⟩ ∧
      1 - (δ_kem + ENNReal.ofReal (1 / (2 : ℝ) ^ 256)) ≤ KeyInd1KeyRealAdvantage S P A := by
  refine ⟨kiDeltaAdv S P hId hR hL, kiDeltaAdv_queryBounded S P hId hR hL, ?_⟩
  refine kiDelta_bias false S P hP δ_kem hKem hId hR hL _ (fun _ => rfl) ?_ ?_
  · intro q h1 h2 h3
    cases q with
    | initPrin u => exact absurd rfl (h1 u)
    | roQuery s => exact absurd rfl (h2 s)
    | revealDhSecrets => exact absurd rfl h3
    | _ => rfl
  · intro s st
    simp [pqxdhKeyIndImpl1KeyReal, StateT.run_bind, StateT.run_get, StateT.run_set]

/-- δ-correct unbounded-adversary attack on `KeyInd1KeyRoAdvantage` (Lemma 1a `PqxdhKeyIndReadable`):
under `WellFormedPrimitivesδ` and `KemDeltaCorrect P δ_kem`, a 6-query adversary wins with
advantage `≥ 1 - (δ_kem + 2^-256)`. -/
theorem keyInd1KeyRo_unbounded_attack_delta (S : Setup) (P : Primitives)
    (hP : WellFormedPrimitivesδ P) (δ_kem : ℝ≥0∞) (hKem : KemDeltaCorrect P δ_kem)
    (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    ∃ A : KeyIndAdversary S, QueryBounded A ⟨1, 0, 6, 5⟩ ∧
      1 - (δ_kem + ENNReal.ofReal (1 / (2 : ℝ) ^ 256)) ≤ KeyInd1KeyRoAdvantage S P A := by
  refine ⟨kiDeltaAdv S P hId hR hL, kiDeltaAdv_queryBounded S P hId hR hL, ?_⟩
  refine kiDelta_bias true S P hP δ_kem hKem hId hR hL _ (fun _ => rfl) ?_ ?_
  · intro q h1 _ _
    cases q with
    | initPrin u => exact absurd rfl (h1 u)
    | _ => rfl
  · intro s st
    simp [pqxdhKeyIndImpl1KeyRo, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, StateT.run_set]

/-- `PqxdhScenario` specialization of `keyInd1KeyRo_unbounded_attack_delta` (live Lemma 1a game). -/
theorem pqxdhScenario_keyIndRo_unbounded_attack (S : Setup)
    (sc : SignalPqxdh.Security.Abstract.PqxdhScenario S)
    (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    ∃ A : KeyIndAdversary S, QueryBounded A ⟨1, 0, 6, 5⟩ ∧
      1 - (sc.δ_kem + ENNReal.ofReal (1 / (2 : ℝ) ^ 256)) ≤ sc.keyIndRoAdvantage A :=
  keyInd1KeyRo_unbounded_attack_delta S sc.P sc.hWF.toWellFormedPrimitivesδ sc.δ_kem sc.hKem
    hId hR hL

/-! ## Part 2: `Auth1Key` Unbounded Forgery Attack (Lemma 1b `PqxdhAuthReadable`) -/

private def authQuery {S : Setup} (q : AuthQuery S) :
    OracleComp (unifSpec + authSpec S) AuthResponse :=
  liftM (OracleSpec.query (spec := unifSpec + authSpec S) (Sum.inr q))

private def authIkOf : AuthResponse → Bytes
  | .initPrinResp ik _ => ik
  | _ => []

private def authBundleOf : AuthResponse → PreKeyBundleInput
  | .bundleResp b => b
  | _ => default

private def authDrKeyOf : AuthResponse → DRKey
  | .drKeyResp dk => dk
  | _ => { rootKey := [], chainKey := [], pqrKey := [] }

private def authCkOf : AuthResponse → Bytes
  | .rootKdfResp _ ck => ck
  | _ => []

/-- Forged first message `PreKeyMsg` built by the unbounded adversary from principal `0`'s
public key `ikA`, principal `1`'s bundle `b`, sampled KEM coins `r`, and the RO outputs
`drKey` and `ck1_0`. -/
private def authForgedMsg (P : Primitives) (ikA : Bytes) (b : PreKeyBundleInput) (r : Bytes)
    (drKey : DRKey) (ck1_0 : Bytes) : PreKeyMsg :=
  let mkSeed := P.chainKdfSeed ck1_0
  let (_, spqrSalt?, pqRatchetMsg) := (P.spqrInitSend drKey.pqrKey zero32).getD ([], none, [])
  let mk := P.deriveMsgKeys mkSeed spqrSalt?
  let ephAPk := P.x25519Base zero32
  let ad := firstMsgAD ikA b.ikB ephAPk pqRatchetMsg
  let aeadCt := P.aeadEnc mk ad []
  { hdr := { ikAPk := ikA, ekAPk := ephAPk, spkId := b.spkId, opkId? := none,
             pqspkId := b.pqspkId, kemCt := (encOut P b.pqspkB r).2 }
    ephAPk := ephAPk
    pqRatchetMsg := pqRatchetMsg
    aeadCt := aeadCt }

/-- Unbounded `Auth1Key` adversary: recovers principal `0`'s identity scalar with `Classical.epsilon`,
queries `.roQuery` and `.roRootQuery` on the forged secrets, and forges an unpartnered
`recvNoOPK` message to principal `1` to win authentication (`hasWonAuth = true`). -/
private noncomputable def authUnboundedAdv (S : Setup) (P : Primitives) (hId : 1 < S.N_id)
    (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) : AuthAdversary S where
  run := do
    let r₁ ← authQuery (.initPrin ⟨0, by omega⟩)
    let _ ← authQuery (.initPrin ⟨1, hId⟩)
    let r₃ ← authQuery (.genSPK ⟨1, hId⟩ ⟨0, hR⟩)
    let kemCoins ← liftM sampleCoins32
    let ikA := authIkOf r₁
    let b := authBundleOf r₃
    let r₄ ← authQuery (.roQuery (kiForgedSecrets P ikA b kemCoins))
    let drKey := authDrKeyOf r₄
    let r₅ ← authQuery (.roRootQuery drKey.rootKey (P.x25519 zero32 b.spkB))
    let _ ← authQuery (.recvNoOPK ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩
      (authForgedMsg P ikA b kemCoins drKey (authCkOf r₅)))
    pure true

private theorem authUnboundedAdv_queryBounded (S : Setup) (P : Primitives) (hId : 1 < S.N_id)
    (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    QueryBounded (authUnboundedAdv S P hId hR hL) ⟨1, 1, 6, 4⟩ := by
  have hrecv : 0 < S.N_recv_tot := by
    unfold Setup.N_recv_tot Setup.N_opk_tot Setup.N_no_opk_tot Setup.N_spk_tot
    have : 0 < S.N_id * S.N_recv * S.N_no_opk := Nat.mul_pos (Nat.mul_pos (by omega) hR) hL
    omega
  refine (show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
  · unfold authUnboundedAdv authQuery
    dsimp only
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨?_, fun _ => ?_⟩
    · simp [isAuthRoQuery, isAuthSendQuery, isAuthRecvQuery, isAuthRoRootQuery,
        isAuthOnlineQuery, isGameQuery, hrecv]
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨?_, fun _ => ?_⟩
    · simp [isAuthRoQuery, isAuthSendQuery, isAuthRecvQuery, isAuthRoRootQuery,
        isAuthOnlineQuery, isGameQuery, hrecv]
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨?_, fun _ => ?_⟩
    · simp [isAuthRoQuery, isAuthSendQuery, isAuthRecvQuery, isAuthRoRootQuery,
        isAuthOnlineQuery, isGameQuery, hrecv]
    refine isQueryBoundP_bind_liftUnif sampleCoins32 _
      (by intro n; simp [isAuthRoQuery, isAuthSendQuery, isAuthRecvQuery, isAuthRoRootQuery,
        isAuthOnlineQuery, isGameQuery]) fun _ => ?_
    simp [isAuthRoQuery, isAuthSendQuery, isAuthRecvQuery, isAuthRoRootQuery,
      isAuthOnlineQuery, isGameQuery, hrecv]

private def authAllChallengedClean {S : Setup} (P : Primitives) (st : AuthState S) : Bool :=
  st.sessions.all (fun s => !s.challenged || authInitCorruptionClause P true st.principals s)

/-- Fixed-bit branch of `pqxdhAuth1KeyExp`: returns `secb` on forgery (`hasWonAuth = true`), a
uniform coin if any challenged session is dirty, and `b'` otherwise. -/
private noncomputable def authBranch (S : Setup) (P : Primitives) (A : AuthAdversary S)
    (secb : Bool) : ProbComp Bool := do
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthState S) ProbComp) +
    pqxdhAuthImpl1Key S P
  let (b', finalSt) ← (simulateQ impl A.run).run (AuthState.empty S secb)
  if finalSt.hasWonAuth then pure secb
  else if !(authAllChallengedClean P finalSt) then $ᵗ Bool
  else pure b'

private theorem auth_boolBias_eq_boolDist (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    Auth1KeyAdvantage S P A =
      𝒟[authBranch S P A true].boolDist 𝒟[authBranch S P A false] := by
  unfold Auth1KeyAdvantage pqxdhAuth1KeyExp
  have hExp :
      𝒟[pqxdhAuthExpCoreWith true true S P (pqxdhAuthImpl1Key S P) A] =
      𝒟[do
        let secb ← ($ᵗ Bool : ProbComp Bool)
        let z ← if secb then authBranch S P A true else authBranch S P A false
        return (secb == z)] := by
    unfold pqxdhAuthExpCoreWith authBranch authAllChallengedClean
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun secb _ => ?_
    cases secb <;>
    · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨b', finalSt⟩ _ => ?_
      split_ifs
      · simp
      · exact (evalDist_uniformBool_beq _).symm
      · simp [Bool.beq_comm]
  rw [hExp, evalDist_boolBias_bind_uniformBool]

private theorem auth_initPrin_support (S : Setup) (P : Primitives) (u : Fin S.N_id)
    (st : AuthState S) (hfresh : st.principals.any (fun (idx, _) => idx == u.val) = false)
    (z : AuthResponse × AuthState S)
    (hz : z ∈ support ((pqxdhAuthImpl1Key S P (.initPrin u)).run st)) :
    ∃ sk, sk.length = 32 ∧ z = (.initPrinResp (P.x25519Base sk) (P.x25519Base sk),
      { st with principals := (u.val, prinEntry P sk) :: st.principals }) := by
  unfold pqxdhAuthImpl1Key at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hfresh, Bool.false_eq_true, ↓reduceIte,
    StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc,
    MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨sk, hsk, rfl⟩ := hz
  exact ⟨sk, mem_support_sampleScalar32_length hsk, rfl⟩

private theorem auth_genSPK_run (S : Setup) (P : Primitives) (u : Fin S.N_id) (j : Fin S.N_recv)
    (st : AuthState S) (e : PrincipalEntry)
    (hnew : st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false)
    (hfind : st.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, e)) :
    (pqxdhAuthImpl1Key S P (.genSPK u j)).run st =
      (sampleScalar32 >>= fun spkSk =>
       sampleRandom64 >>= fun rSpk =>
       sampleRandom64 >>= fun seed =>
       sampleRandom64 >>= fun rPq =>
       pure (.bundleResp
         { ikB := e.ikAPk, spkId := UInt32.ofNat j.val, spkB := P.x25519Base spkSk,
           spkSig := (bundleEntry P e.secIKAsign spkSk rSpk seed rPq).spkSig, opkB? := none,
           pqspkId := UInt32.ofNat j.val, pqspkB := (P.kemKeyGen seed).1,
           pqspkSig := (bundleEntry P e.secIKAsign spkSk rSpk seed rPq).pqspkSig },
         { st with spkBundles :=
             ((u.val, j.val), bundleEntry P e.secIKAsign spkSk rSpk seed rPq) :: st.spkBundles })) := by
  unfold pqxdhAuthImpl1Key pqxdhAuthImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hnew, Bool.false_eq_true, ↓reduceIte,
    hfind, sampleKemKeyGen, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
    bind_assoc, pure_bind, bundleEntry]

private theorem auth_roQuery_run (S : Setup) (P : Primitives) (s : Bytes) (st : AuthState S) :
    (pqxdhAuthImpl1Key S P (.roQuery s)).run st =
      (evalHkdfOrRo true P st.roCache s >>= fun p =>
        pure (.drKeyResp p.1, { st with roCache := p.2 })) := by
  unfold pqxdhAuthImpl1Key pqxdhAuthImpl
  simp [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, monadLift_self]

private theorem auth_roRootQuery_run (S : Setup) (P : Primitives) (rk dh : Bytes)
    (st : AuthState S) :
    (pqxdhAuthImpl1Key S P (.roRootQuery rk dh)).run st =
      (evalRootKdfOrRo true P st.rootRoCache rk dh >>= fun p =>
        pure (.rootKdfResp p.1.1 p.1.2, { st with rootRoCache := p.2 })) := by
  unfold pqxdhAuthImpl1Key pqxdhAuthImpl
  simp [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, monadLift_self]

/-- `recvNoOPK` never modifies `st.sessions`. -/
private theorem auth_recvNoOPK_sessions (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (st : AuthState S) (z : AuthResponse × AuthState S)
    (hz : z ∈ support ((pqxdhAuthImpl1Key S P (.recvNoOPK k j l msg)).run st)) :
    z.2.sessions = st.sessions := by
  unfold pqxdhAuthImpl1Key pqxdhAuthImpl at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases h1 : st.principals.find? (fun (idx, _) => idx == k.val) with
  | none =>
    simp only [h1] at hz
    split_ifs at hz <;>
      (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl)
  | some ke =>
    cases h2 : st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none =>
      simp only [h1, h2] at hz
      split_ifs at hz <;>
        (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl)
    | some be =>
      simp only [h1, h2] at hz
      split_ifs at hz
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
      · cases h3 : P.kemDecaps be.2.pqspkSk msg.hdr.kemCt with
        | none =>
          simp only [h3, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; rfl
        | some ss =>
          simp only [h3, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
            pure_bind, MonadAttach.mem_support_bind] at hz
          obtain ⟨p1, _, p2, _, hz⟩ := hz
          simp only [StateT.run_set] at hz
          cases h4 : P.spqrInitRecv p1.1.pqrKey msg.pqRatchetMsg with
          | none =>
            simp only [h4, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
            obtain ⟨_, rfl, rfl⟩ := hz; rfl
          | some sp =>
            simp only [h4] at hz
            cases h5 : P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed p2.1.2) sp.2)
                (firstMsgAD msg.hdr.ikAPk ke.2.ikAPk msg.ephAPk msg.pqRatchetMsg)
                msg.aeadCt with
            | none =>
              simp only [h5, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
              obtain ⟨_, rfl, rfl⟩ := hz; rfl
            | some pt =>
              simp only [h5] at hz
              cases h6 : findHonestPrincipal P st.principals msg.hdr.ikAPk with
              | none =>
                simp only [h6, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                  support_pure, Set.mem_singleton_iff] at hz
                obtain ⟨_, rfl, rfl⟩ := hz; rfl
              | some se =>
                simp only [h6] at hz
                split_ifs at hz <;>
                · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                    support_pure, Set.mem_singleton_iff] at hz
                  obtain ⟨_, rfl, rfl⟩ := hz; rfl

/-- On `secb = true`, `authBranch` never outputs `false` (no session is challenged and the
adversary returns `true`). -/
private theorem auth_branch_true (S : Setup) (P : Primitives) (hId : 1 < S.N_id)
    (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    𝒟[authBranch S P (authUnboundedAdv S P hId hR hL) true] {false} ≤ 0 := by
  unfold authBranch authUnboundedAdv authQuery
  dsimp only
  rw [simulateQ_run_query_inr, bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun z₁ h₁ => ?_
  obtain ⟨sk₀, _, rfl⟩ := auth_initPrin_support S P ⟨0, by omega⟩ _ rfl _ h₁
  dsimp only
  rw [simulateQ_run_query_inr, bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun z₂ h₂ => ?_
  obtain ⟨sk₁, _, rfl⟩ :=
    auth_initPrin_support S P ⟨1, hId⟩ _ (by simp [AuthState.empty]) _ h₂
  dsimp only
  rw [simulateQ_run_query_inr, bind_assoc,
    auth_genSPK_run S P ⟨1, hId⟩ ⟨0, hR⟩ _ (prinEntry P sk₁)
      (by simp [AuthState.empty]) (by simp [AuthState.empty])]
  simp only [bind_assoc, pure_bind]
  refine evalDist_bind_le_of_support _ _ _ fun spkSk _ =>
    evalDist_bind_le_of_support _ _ _ fun rSpk _ =>
    evalDist_bind_le_of_support _ _ _ fun seed _ =>
    evalDist_bind_le_of_support _ _ _ fun rPq _ => ?_
  rw [simulateQ_run_liftUnif, bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun kemCoins _ => ?_
  rw [simulateQ_run_query_inr, auth_roQuery_run, bind_assoc, bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun p₁ _ => ?_
  simp only [pure_bind]
  rw [simulateQ_run_query_inr, auth_roRootQuery_run, bind_assoc, bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun p₂ _ => ?_
  simp only [pure_bind]
  rw [simulateQ_run_query_inr, bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun z₆ h₆ => ?_
  have hsess : z₆.2.sessions = [] := auth_recvNoOPK_sessions S P _ _ _ _ _ z₆ h₆
  simp only [simulateQ_pure, StateT.run_pure, pure_bind, authAllChallengedClean, hsess,
    List.all_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp

/-- Exact evaluation of `recvNoOPK` when the forged message decapsulates, decrypts, and has no
matching honest send event: sets `hasWonAuth = true`. -/
private theorem auth_recvNoOPK_wins (S : Setup) (P : Primitives)
    (hP : WellFormedPrimitivesδ P)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (st : AuthState S) (eK : PrincipalEntry) (bE : SpkBundleEntry)
    (msg : PreKeyMsg) (ss : Bytes) (drKey : DRKey) (rk1 ck1_0 : Bytes)
    (stA : Bytes) (salt? : Option Bytes) (pqMsg : Bytes)
    (hhdr : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 &&
      msg.ephAPk.length == 32) = true)
    (hused : st.usedRecvNoOPK = []) (hseen : st.seenKyberBaseKeys = [])
    (hsent : st.sentNoOPKEvents = [])
    (hfindSender : ∃ u eS, findHonestPrincipal P st.principals msg.hdr.ikAPk = some (u, eS) ∧
      eS.corrupted = false)
    (hfk : st.principals.find? (fun (idx, _) => idx == k.val) = some (k.val, eK))
    (hfb : st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) = some ((k.val, j.val), bE))
    (hcanEk : P.isCanonical msg.hdr.ekAPk = true)
    (hcanEph : P.isCanonical msg.ephAPk = true)
    (hctLen : msg.hdr.kemCt.length = kyberCtLen)
    (hdec : P.kemDecaps bE.pqspkSk msg.hdr.kemCt = some ss)
    (hro : evalHkdfOrRo true P st.roCache
      (buildSecrets (P.x25519 bE.spkSk msg.hdr.ikAPk) (P.x25519 eK.secIKA0 msg.hdr.ekAPk)
        (P.x25519 bE.spkSk msg.hdr.ekAPk) none ss) = pure (drKey, st.roCache))
    (hroot : evalRootKdfOrRo true P st.rootRoCache drKey.rootKey (P.x25519 bE.spkSk msg.ephAPk) =
      pure ((rk1, ck1_0), st.rootRoCache))
    (hspqr : P.spqrInitSend drKey.pqrKey zero32 = some (stA, salt?, pqMsg))
    (hpq : msg.pqRatchetMsg = pqMsg)
    (haead : msg.aeadCt =
      P.aeadEnc (P.deriveMsgKeys (P.chainKdfSeed ck1_0) salt?)
        (firstMsgAD msg.hdr.ikAPk eK.ikAPk msg.ephAPk pqMsg) []) :
    ∃ st', (pqxdhAuthImpl1Key S P (.recvNoOPK k j l msg)).run st = pure (.recvHonestResp, st') ∧
      st'.hasWonAuth = true := by
  obtain ⟨uS, eS, hfindS, hcorrS⟩ := hfindSender
  obtain ⟨stB, hspqrRecv⟩ := hP.spqr_corr drKey.pqrKey zero32 stA salt? pqMsg hspqr
  have hkosk : koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk = true := by
    simp [koskSenderOk, isGameIdKey, hfindS]
  let recvEv : RecvdNoOPKEvent := {
    bCorr := eK.corrupted, a0 := msg.hdr.ikAPk, b0 := eK.ikAPk,
    sb := bE.spkPk, a1 := msg.hdr.ekAPk,
    pk1 := bE.pqspkPk, ct := msg.hdr.kemCt, m := []
  }
  refine ⟨{ st with
      hasWonAuth := true
      usedRecvNoOPK := (k.val, j.val, l.val) :: st.usedRecvNoOPK
      seenKyberBaseKeys := (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: st.seenKyberBaseKeys
      sentNoOPKEvents := []
      recvdOPKEvents := st.recvdOPKEvents
      recvdNoOPKEvents := recvEv :: st.recvdNoOPKEvents }, ?_, rfl⟩
  unfold pqxdhAuthImpl1Key pqxdhAuthImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hhdr, Bool.not_true, Bool.false_eq_true,
    Bool.false_or, ↓reduceIte, hused, List.contains_nil, hkosk, hfk, hfb,
    checkAndMarkKyberBaseKeySeen, hseen, hcanEk, hcanEph, hctLen, bne_self_eq_false, hdec]
  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, hro, pure_bind, hroot,
    StateT.run_set, StateT.run_pure, hpq, hspqrRecv, haead, hP.aead_corr,
    hfindS, hcorrS, hsent, consumeMatchingSentNoOPK, Bool.not_false, Bool.and_true, Bool.or_true,
    ↓reduceIte, recvEv]

/-- On `secb = false`, `authBranch` outputs `true` with probability at most `δ_kem`. -/
private theorem auth_branch_false (S : Setup) (P : Primitives)
    (hP : WellFormedPrimitivesδ P) (δ_kem : ℝ≥0∞) (hKem : KemDeltaCorrect P δ_kem)
    (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    𝒟[authBranch S P (authUnboundedAdv S P hId hR hL) false] {true} ≤ δ_kem := by
  unfold authBranch authUnboundedAdv authQuery
  dsimp only
  rw [simulateQ_run_query_inr, bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun z₁ h₁ => ?_
  obtain ⟨sk₀, _, rfl⟩ := auth_initPrin_support S P ⟨0, by omega⟩ _ rfl _ h₁
  dsimp only
  rw [simulateQ_run_query_inr, bind_assoc]
  refine evalDist_bind_le_of_support _ _ _ fun z₂ h₂ => ?_
  obtain ⟨sk₁, _, rfl⟩ :=
    auth_initPrin_support S P ⟨1, hId⟩ _ (by simp [AuthState.empty]) _ h₂
  dsimp only
  rw [simulateQ_run_query_inr, bind_assoc,
    auth_genSPK_run S P ⟨1, hId⟩ ⟨0, hR⟩ _ (prinEntry P sk₁)
      (by simp [AuthState.empty]) (by simp [AuthState.empty])]
  simp only [bind_assoc, pure_bind]
  refine evalDist_bind_le_of_support _ _ _ fun spkSk _ =>
    evalDist_bind_le_of_support _ _ _ fun rSpk _ => ?_
  refine le_trans ?_ hKem
  refine evalDist_bind_le_bind_of_support sampleRandom64 _ _ _ fun seed _ => ?_
  have hconst : 𝒟[sampleRandom64 >>= fun _ =>
      sampleCoins32 >>= fun r => pure (kemHonestExchangeFails P seed r)] {true} =
      𝒟[sampleCoins32 >>= fun r => pure (kemHonestExchangeFails P seed r)] {true} := by
    rw [OracleComp.evalDist_bind_const]
  rw [← hconst]
  refine evalDist_bind_le_bind_of_support sampleRandom64 _ _ _ fun rPq _ => ?_
  rw [simulateQ_run_liftUnif, bind_assoc]
  refine evalDist_bind_le_bind_of_support sampleCoins32 _ _ _ fun kemCoins hkc => ?_
  have hkemLen : kemCoins.length = 32 := mem_support_sampleCoins32_length hkc
  have hpk : (P.kemKeyGen seed).1.length = 1568 := (hP.kemKeyGen_valid seed).1
  have hskKem : (P.kemKeyGen seed).2.length = 3168 := (hP.kemKeyGen_valid seed).2
  obtain ⟨⟨ssA, ct⟩, henc⟩ :=
    Option.isSome_iff_exists.mp (hP.kemEncaps_isSome _ kemCoins hpk hkemLen)
  have hct : ct.length = kyberCtLen := (hP.kemEncaps_len _ _ _ _ henc).2
  have hencOut : encOut P (P.kemKeyGen seed).1 kemCoins = (ssA, ct) := by simp [encOut, henc]
  obtain ⟨ssB, hdec⟩ := Option.isSome_iff_exists.mp (hP.kemDecaps_isSome _ ct hskKem hct)
  by_cases hfail : ssB = ssA
  · rw [hfail] at hdec
    rw [simulateQ_run_query_inr, auth_roQuery_run, bind_assoc, bind_assoc]
    refine evalDist_bind_le_of_support _ _ _ fun p₁ hp₁ => ?_
    simp only [pure_bind]
    rw [simulateQ_run_query_inr, auth_roRootQuery_run, bind_assoc, bind_assoc]
    refine evalDist_bind_le_of_support _ _ _ fun p₂ hp₂ => ?_
    simp only [pure_bind]
    have hdl : P.x25519Base (dlog P (P.x25519Base sk₀)) = P.x25519Base sk₀ :=
      Classical.epsilon_spec (p := fun s => P.x25519Base s = P.x25519Base sk₀) ⟨sk₀, rfl⟩
    have hd1 : P.x25519 spkSk (P.x25519Base sk₀) =
        P.x25519 (dlog P (P.x25519Base sk₀)) (P.x25519Base spkSk) := by
      calc P.x25519 spkSk (P.x25519Base sk₀)
          = P.x25519 spkSk (P.x25519Base (dlog P (P.x25519Base sk₀))) := by rw [hdl]
        _ = P.x25519 (dlog P (P.x25519Base sk₀)) (P.x25519Base spkSk) := hP.x25519_comm _ _
    have hd2 : P.x25519 sk₁ (P.x25519Base zero32) = P.x25519 zero32 (P.x25519Base sk₁) :=
      hP.x25519_comm _ _
    have hd3 : P.x25519 spkSk (P.x25519Base zero32) = P.x25519 zero32 (P.x25519Base spkSk) :=
      hP.x25519_comm _ _
    have hroIdem : evalHkdfOrRo true P p₁.2
        (buildSecrets (P.x25519 spkSk (P.x25519Base sk₀))
          (P.x25519 sk₁ (P.x25519Base zero32))
          (P.x25519 spkSk (P.x25519Base zero32)) none ssA) = pure (p₁.1, p₁.2) := by
      have hid := evalHkdfOrRo_idem true P [] _ p₁ hp₁
      simpa [authIkOf, authBundleOf, kiForgedSecrets, prinEntry, bundleEntry, hencOut, hd1, hd2,
        hd3] using hid
    have hrootIdem : evalRootKdfOrRo true P p₂.2 p₁.1.rootKey
        (P.x25519 spkSk (P.x25519Base zero32)) = pure ((p₂.1.1, p₂.1.2), p₂.2) := by
      have hid := evalRootKdfOrRo_true_idem P [] _ _ p₂ hp₂
      simpa [authDrKeyOf, authBundleOf, hd3] using hid
    obtain ⟨⟨stA, salt?, pqMsg⟩, hspqr⟩ :=
      Option.isSome_iff_exists.mp (hP.spqrInitSend_some p₁.1.pqrKey zero32)
    have hfindS : ∃ u eS,
        findHonestPrincipal P [(1, prinEntry P sk₁), (0, prinEntry P sk₀)]
          (P.x25519Base sk₀) = some (u, eS) ∧ eS.corrupted = false := by
      have hne : (findHonestPrincipal P [(1, prinEntry P sk₁), (0, prinEntry P sk₀)]
          (P.x25519Base sk₀)).isSome = true :=
        findHonestPrincipal_isSome_of_mem P _ 0 (prinEntry P sk₀) (by simp)
      obtain ⟨⟨u, eS⟩, hf⟩ := Option.isSome_iff_exists.mp hne
      have hmem : (u, eS) ∈ [(1, prinEntry P sk₁), (0, prinEntry P sk₀)] :=
        List.mem_of_find?_eq_some hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      refine ⟨u, eS, hf, ?_⟩
      rcases hmem with h | h <;> cases h <;> rfl
    let bOut : PreKeyBundleInput :=
      { ikB := (prinEntry P sk₁).ikAPk, spkId := UInt32.ofNat 0, spkB := P.x25519Base spkSk,
        spkSig := (bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq).spkSig,
        opkB? := none, pqspkId := UInt32.ofNat 0, pqspkB := (P.kemKeyGen seed).1,
        pqspkSig := (bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq).pqspkSig }
    let forged := authForgedMsg P (P.x25519Base sk₀) bOut kemCoins p₁.1 p₂.1.2
    let st5 : AuthState S :=
      { AuthState.empty S false with
        principals := [(1, prinEntry P sk₁), (0, prinEntry P sk₀)]
        spkBundles := [((1, 0), bundleEntry P (prinEntry P sk₁).secIKAsign spkSk rSpk seed rPq)]
        roCache := p₁.2
        rootRoCache := p₂.2 }
    obtain ⟨st', hrunRecv, hwon⟩ := auth_recvNoOPK_wins S P hP
      ⟨1, hId⟩ ⟨0, hR⟩ ⟨0, hL⟩ st5 (prinEntry P sk₁) (bundleEntry P sk₁ spkSk rSpk seed rPq)
      forged ssA p₁.1 p₂.1.1 p₂.1.2 stA salt? pqMsg
      (by simp [forged, authForgedMsg, bOut, hP.x25519Base_len])
      rfl rfl rfl
      (by simpa [forged, authForgedMsg, st5] using hfindS)
      (by simp [st5]) (by simp [st5, prinEntry])
      (by simp [forged, authForgedMsg, hP.canon_base])
      (by simp [forged, authForgedMsg, hP.canon_base])
      (by simp [forged, authForgedMsg, bOut, hencOut, hct])
      (by simp [forged, authForgedMsg, bOut, bundleEntry, hencOut, hdec])
      (by simpa [forged, authForgedMsg, st5, prinEntry, bundleEntry] using hroIdem)
      (by simpa [forged, authForgedMsg, st5, bundleEntry] using hrootIdem)
      hspqr
      (by simp [forged, authForgedMsg, hspqr])
      (by simp [forged, authForgedMsg, bOut, prinEntry, hspqr])
    rw [simulateQ_run_query_inr]
    dsimp only [authIkOf, authBundleOf, authDrKeyOf, authCkOf]
    rw [show authForgedMsg P (P.x25519Base sk₀) bOut kemCoins p₁.1 p₂.1.2 = forged from rfl]
    dsimp only [st5] at hrunRecv
    simp only [AuthState.empty] at hrunRecv ⊢
    rw [hrunRecv]
    simp [simulateQ_pure, StateT.run_pure, hwon]
  · have hkf : kemHonestExchangeFails P seed kemCoins = true := by
      unfold kemHonestExchangeFails
      simp [henc, hdec, hfail]
    simp only [hkf, evalDist_pure, Measure.dirac_apply' _ (MeasurableSet.singleton true),
      Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
    exact MeasureTheory.prob_le_one

/-- Unbounded-adversary forgery attack on `Auth1KeyAdvantage` (live Lemma 1b game):
under `WellFormedPrimitivesδ P` and `KemDeltaCorrect P δ_kem`, a 6-query adversary wins with
advantage `≥ 1 - δ_kem`. -/
theorem auth1Key_unbounded_attack (S : Setup) (P : Primitives)
    (hP : WellFormedPrimitivesδ P) (δ_kem : ℝ≥0∞) (hKem : KemDeltaCorrect P δ_kem)
    (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    ∃ A : AuthAdversary S, QueryBounded A ⟨1, 1, 6, 4⟩ ∧
      1 - δ_kem ≤ Auth1KeyAdvantage S P A := by
  refine ⟨authUnboundedAdv S P hId hR hL, authUnboundedAdv_queryBounded S P hId hR hL, ?_⟩
  rw [auth_boolBias_eq_boolDist]
  exact one_sub_le_boolDist _ _
    (auth_branch_true S P hId hR hL)
    (auth_branch_false S P hP δ_kem hKem hId hR hL)

/-- `PqxdhScenario` specialization of `auth1Key_unbounded_attack` (live Lemma 1b `PqxdhAuthReadable`). -/
theorem pqxdhScenario_auth1Key_unbounded_attack (S : Setup)
    (sc : SignalPqxdh.Security.Abstract.PqxdhScenario S)
    (hId : 1 < S.N_id) (hR : 0 < S.N_recv) (hL : 0 < S.N_no_opk) :
    ∃ A : AuthAdversary S, QueryBounded A ⟨1, 1, 6, 4⟩ ∧
      1 - sc.δ_kem ≤ sc.auth1KeyAdvantage A :=
  auth1Key_unbounded_attack S sc.P sc.hWF.toWellFormedPrimitivesδ sc.δ_kem sc.hKem hId hR hL

end CryptoVerification.Tests.NonVacuity.UnboundedWins.AuthAttack
