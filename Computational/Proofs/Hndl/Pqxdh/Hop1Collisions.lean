/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.Pqxdh.SamplingBase
public import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
import Computational.Proofs.GameHop.Rnd
import VCVio.EvalDist.Monad.Basic

/-!
# Hop 0 → Hop 1: Eager Table Pre-Sampling and Static Collision Bounds

Proves:
1. `evalDist_pqxdhKeyInd1KeyHndlExp_eq_core`: the real one-key HNDL PQXDH experiment
   (`pqxdhKeyInd1KeyHndlExp`, `useRo = false`, `.revealDhSecrets` enabled) has the exact same
   output distribution as the eagerly pre-sampled table game `hndlKemHybridExpCore S P 0 A`.
2. Static collision union bounds on `sampleHndlTables S P`:
   - `pr_hasPkCollision_le`: `≤ N_spk * (N_spk - 1) / 2^256`
   - `pr_hasEkCollision_le`: `≤ N_send * (N_send - 1) / 2^251`
   - `pr_hasCtCollision_le`: `≤ N_spk * (N_send * (N_send - 1) / 2) * (KemIndCca P ctCollAdv + 1 / 2^256) + (N_spk * N_send) * δ`
3. `hop1_hndl_bound`: bounds `KeyInd1KeyHndlAdvantage S P A` by `𝒟[hndlKemHybridExp S P 0 A].boolBias`
   plus the three static collision bounds.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Hndl.Pqxdh.Hop1Collisions

open OracleComp OracleSpec
open scoped ENNReal
open Computational.Proofs.GameHop.Rnd (evalDist_bind_congr_of_mem_support
  evalDistEq_bind_right_of_mem_support)
open Computational.Proofs.GameHop.Swap (SlotM)
open Computational.Proofs.GameHop.Swap.SlotM (SlotComp getSlot getSlot_run_some getSlot_run_none)
open SignalPqxdh (Bytes Primitives Setup SessionId PreKeyBundleInput HandshakeHdr
  AcceptKeysInput PrincipalEntry SpkBundleEntry KeyIndState KeyIndInitiatorEntry KeyIndRespEntry
  KeyIndQuery KeyIndResponse KeyIndAdversary keyIndSpec pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal
  runKeyIndInitiate recordKeyIndResp keyIndPartner keyIndPartnerRandKey? checkAndMarkKyberBaseKeySeen
  findHonestPrincipal resolveSigPk isHonestUncorruptedPeer checkBundleProvenance koskBundleOk
  koskSenderOk sampleScalar32 sampleRandom64 sampleCoins32 sampleBytes32 sampleDRKey96
  sampleKemKeyGen encodeEC encodeKEM buildSecrets kyberPkLen WellFormedKemδ
  CryptoWellFormedPrimitivesδ KemDeltaCorrect Model.acceptKeys)
open Computational.Proofs.Hndl.Pqxdh.Defs (pqxdhKeyIndImpl1KeyHndl allTestedCleanHndl
  pqxdhKeyInd1KeyHndlExp KeyInd1KeyHndlAdvantage KemIndCca spkFlatIdx spkFlatIdx_inj
  sendOpkFlatIdx sendNoOpkFlatIdx sendSlotIdx sendSlotIdx_inj pairFlatIdx pairFlatIdx_inj)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (evalDist_bind_true_eq_wp
  evalDist_pure_true_eq_ite boolBias_abort_or_le sampleFinVec sampleFinVec_support
  evalDist_sampleFinVec_eval evalDist_sampleFinVec_pair evalDist_sampleFinVec_split_at
  pr_exists_pair_lt_fin_le pr_exists_fin_le evalDist_slotComp_simulateQ_eager_eq_lazy
  ctCollAdv pr_kemCt_goodColl_le pr_kemCt_coll_le length_of_mem_support_sampleCoins32
  length_of_mem_support_sampleScalar32)
open SignalPqxdh (kemHonestExchangeFails)
open Computational.Proofs.Hndl.Pqxdh.HybridsDefs (pairUnflat pairUnflat_pairFlatIdx
  HndlTables sampleHndlTables kemEncAt kemCtAt hasPkCollision hasEkCollision hasCtCollision
  badHndlTable hasPkCollision_eq_true_iff hasEkCollision_eq_true_iff hasCtCollision_eq_true_iff
  acceptKeysPreChecks acceptKeys_isSome_eq_preChecks findHonestBundleIdx
  findHonestCtSlotBelow_zero hndlKemHybridInitiate hndlKemHybridImpl
  hndlKemHybridExpCoreAt hndlKemHybridExpCore hndlKemHybridExpAt hndlKemHybridExp)

/-! ## 1. General state-invariant congruence and eager-vector pre-sampling -/

private theorem evalDistEq_of_eq {α : Type} {a b : ProbComp α} (h : a = b) : a =ᵈ b :=
  h ▸ EvalDistEq.rfl

private theorem evalDistEq_bind_const {α β : Type} (mx : ProbComp α) (my : ProbComp β) :
    (mx >>= fun _ => my) =ᵈ my := by
  let : MeasurableSpace β := ⊤
  let : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const mx my)

private theorem evalDistEq_bind_bind_swap {α β γ : Type}
    (mx : ProbComp α) (my : ProbComp β) (f : α → β → ProbComp γ) :
    (mx >>= fun a => my >>= fun b => f a b) =ᵈ (my >>= fun b => mx >>= fun a => f a b) := by
  let : MeasurableSpace γ := ⊤
  let : DiscreteMeasurableSpace γ := ⟨fun _ => trivial⟩
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap mx my f)

/-- Two `StateT σ ProbComp` oracle implementations with identical step distributions on states
satisfying a preserved invariant `Inv` induce identical simulation distributions. -/
theorem evalDistEq_simulateQ_stateT_congr_of_inv {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {σ α : Type} (Inv : σ → Prop)
    (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp))
    (hstep : ∀ t s, Inv s → (impl₁ t).run s =ᵈ (impl₂ t).run s)
    (hpres : ∀ t s, Inv s → ∀ p ∈ support ((impl₁ t).run s), Inv p.2)
    (oa : OracleComp spec α) (s₀ : σ) (hs₀ : Inv s₀) :
    (simulateQ impl₁ oa).run s₀ =ᵈ (simulateQ impl₂ oa).run s₀ := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure a =>
    simp [simulateQ_pure, StateT.run_pure]
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind]
    exact (evalDistEq_bind_right_of_mem_support _ fun p hp =>
      ih p.1 p.2 (hpres t s₀ hs₀ p hp)).trans ((hstep t s₀ hs₀).bind_left _)

/-- Eager (`some x`) simulation of a `StateT σ (SlotM κ)` handler equals `stepEager` whenever
each step preserves `Inv`, preserves `some x`, and matches `stepEager` on the first projection. -/
private theorem evalDistEq_simulateQ_slot_some_eq {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {κ σ α : Type} (Inv : σ → Prop) (x : κ)
    (stepSlot : QueryImpl spec (StateT σ (SlotM κ)))
    (stepEager : QueryImpl spec (StateT σ ProbComp))
    (hstep : ∀ t s, Inv s →
      ((stepSlot t).run s).run (some x) =ᵈ (fun p => (p, some x)) <$> ((stepEager t).run s))
    (hpres : ∀ t s, Inv s → ∀ p ∈ support ((stepEager t).run s), Inv p.2)
    (oa : OracleComp spec α) (s₀ : σ) (hs₀ : Inv s₀) :
    ((simulateQ stepSlot oa).run s₀).run' (some x) =ᵈ (simulateQ stepEager oa).run s₀ := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure a =>
    simp [simulateQ_pure, StateT.run_pure, StateT.run'_eq]
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, StateT.run'_eq, map_bind]
    change (((stepSlot t).run s₀).run (some x) >>= fun a =>
        ((simulateQ stepSlot (k a.1.1)).run a.1.2).run' a.2) =ᵈ
      ((stepEager t).run s₀ >>= fun p => (simulateQ stepEager (k p.1)).run p.2)
    refine ((hstep t s₀ hs₀).bind_left _).trans ?_
    rw [bind_map_left]
    exact evalDistEq_bind_right_of_mem_support _ fun p hp =>
      ih p.1 p.2 (hpres t s₀ hs₀ p hp)

/-- Lazy simulation of a `StateT σ (SlotM κ)` handler equals `stepLazy` under a preserved
invariant `Good s slot`. -/
private theorem evalDistEq_simulateQ_slot_lazy_eq {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {κ σ α : Type} (Good : σ → Option κ → Prop)
    (stepSlot : QueryImpl spec (StateT σ (SlotM κ)))
    (stepLazy : QueryImpl spec (StateT σ ProbComp))
    (hstep : ∀ t s slot, Good s slot →
      Prod.fst <$> (((stepSlot t).run s).run slot) =ᵈ (stepLazy t).run s)
    (hpres : ∀ t s slot, Good s slot →
      ∀ y ∈ support (((stepSlot t).run s).run slot), Good y.1.2 y.2)
    (oa : OracleComp spec α) (s₀ : σ) (slot₀ : Option κ) (hGood₀ : Good s₀ slot₀) :
    ((simulateQ stepSlot oa).run s₀).run' slot₀ =ᵈ (simulateQ stepLazy oa).run s₀ := by
  induction oa using OracleComp.inductionOn generalizing s₀ slot₀ with
  | pure a =>
    simp [simulateQ_pure, StateT.run_pure, StateT.run'_eq]
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, StateT.run'_eq, map_bind]
    change ((((stepSlot t).run s₀).run slot₀) >>= fun y =>
        ((simulateQ stepSlot (k y.1.1)).run y.1.2).run' y.2) =ᵈ
      ((stepLazy t).run s₀ >>= fun p => (simulateQ stepLazy (k p.1)).run p.2)
    refine (evalDistEq_bind_right_of_mem_support _ fun y hy =>
      ih y.1.1 y.1.2 y.2 (hpres t s₀ slot₀ hGood₀ y hy)).trans ?_
    have hmap :
        ((((stepSlot t).run s₀).run slot₀) >>= fun y =>
            (simulateQ stepLazy (k y.1.1)).run y.1.2) =
          ((Prod.fst <$> (((stepSlot t).run s₀).run slot₀)) >>= fun p =>
            (simulateQ stepLazy (k p.1)).run p.2) := by
      rw [bind_map_left]
    rw [hmap]
    exact (hstep t s₀ slot₀ hGood₀).bind_left _

/-- General finite-vector eager-vs-lazy pre-sampling equivalence over `sampleFinVec n samp`. -/
private theorem evalDist_eagerVec_eq_lazy {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {κ σ α β : Type} [MeasurableSpace β] {n : ℕ}
    (samp : ProbComp κ) (PVal : κ → Prop) (hSampVal : ∀ x ∈ support samp, PVal x)
    (Inv : σ → Prop) (used : σ → Fin n → Bool)
    (stepWith : ℕ → (Fin n → κ) → QueryImpl spec (StateT σ ProbComp))
    (stepSlot : (m : ℕ) → m < n → (Fin n → κ) → QueryImpl spec (StateT σ (SlotM κ)))
    (hSlotComp : ∀ m (hm : m < n) f t s,
      (∀ i, PVal (f i)) → SlotComp samp ((stepSlot m hm f t).run s))
    (hEagerStep : ∀ m (hm : m < n) f x t s,
      (∀ i, PVal (f i)) → PVal x → Inv s →
      ((stepSlot m hm f t).run s).run (some x) =ᵈ
        (fun p => (p, some x)) <$>
          ((stepWith (m + 1) (Function.update f ⟨m, hm⟩ x) t).run s))
    (hEagerPres : ∀ m f t s,
      (∀ i, PVal (f i)) → Inv s → ∀ p ∈ support ((stepWith m f t).run s), Inv p.2)
    (hLazyStep : ∀ m (hm : m < n) f t s slot,
      (∀ i, PVal (f i)) → Inv s → (used s ⟨m, hm⟩ = false → slot = none) →
      Prod.fst <$> (((stepSlot m hm f t).run s).run slot) =ᵈ (stepWith m f t).run s)
    (hLazyPres : ∀ m (hm : m < n) f t s slot,
      (∀ i, PVal (f i)) → Inv s → (used s ⟨m, hm⟩ = false → slot = none) →
      ∀ y ∈ support (((stepSlot m hm f t).run s).run slot),
        Inv y.1.2 ∧ (used y.1.2 ⟨m, hm⟩ = false → y.2 = none))
    (oa : OracleComp spec α) (s₀ : σ) (hs₀ : Inv s₀) (g : α × σ → ProbComp β) :
    ∀ m, m ≤ n →
      𝒟[sampleFinVec n samp >>= fun f => (simulateQ (stepWith m f) oa).run s₀ >>= g] =
        𝒟[sampleFinVec n samp >>= fun f => (simulateQ (stepWith 0 f) oa).run s₀ >>= g] := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt : m < n := Nat.lt_of_succ_le hm
    let i₀ : Fin n := ⟨m, hlt⟩
    have hstep1 :
        𝒟[sampleFinVec n samp >>= fun f => (simulateQ (stepWith (m + 1) f) oa).run s₀ >>= g] =
          𝒟[sampleFinVec n samp >>= fun f => samp >>= fun x =>
            (simulateQ (stepWith (m + 1) (Function.update f i₀ x)) oa).run s₀ >>= g] := by
      have hs := ((evalDist_sampleFinVec_split_at samp i₀).bind_left
        (fun f => (simulateQ (stepWith (m + 1) f) oa).run s₀ >>= g)).evalDist_eq
      rw [hs]
      simp only [bind_assoc, pure_bind]
      exact OracleComp.evalDist_bind_bind_swap samp (sampleFinVec n samp) _
    rw [hstep1]
    have hstep2 :
        𝒟[sampleFinVec n samp >>= fun f => samp >>= fun x =>
            (simulateQ (stepWith (m + 1) (Function.update f i₀ x)) oa).run s₀ >>= g] =
          𝒟[sampleFinVec n samp >>= fun f => (simulateQ (stepWith m f) oa).run s₀ >>= g] := by
      refine evalDist_bind_congr_of_mem_support _ _ _ fun f hf => ?_
      have hfVal : ∀ i, PVal (f i) := sampleFinVec_support hSampVal f hf
      have heager :
          𝒟[samp >>= fun x =>
              (simulateQ (stepWith (m + 1) (Function.update f i₀ x)) oa).run s₀ >>= g] =
            𝒟[samp >>= fun x =>
              ((simulateQ (stepSlot m hlt f) oa).run s₀).run' (some x) >>= g] := by
        refine evalDist_bind_congr_of_mem_support _ _ _ fun x hx => ?_
        have hxVal : PVal x := hSampVal x hx
        have hupdVal : ∀ i, PVal (Function.update f i₀ x i) := fun i => by
          by_cases hi : i = i₀
          · subst hi; simpa using hxVal
          · simpa [Function.update, hi] using hfVal i
        have hsim := evalDistEq_simulateQ_slot_some_eq Inv x (stepSlot m hlt f)
          (stepWith (m + 1) (Function.update f i₀ x))
          (fun t s hs => hEagerStep m hlt f x t s hfVal hxVal hs)
          (fun t s hs => hEagerPres (m + 1) (Function.update f i₀ x) t s hupdVal hs)
          oa s₀ hs₀
        exact (hsim.bind_left g).symm.evalDist_eq
      rw [heager]
      rw [evalDist_slotComp_simulateQ_eager_eq_lazy samp (stepSlot m hlt f)
        (fun t s => hSlotComp m hlt f t s hfVal) oa s₀ g]
      have hlazy := evalDistEq_simulateQ_slot_lazy_eq
        (fun s slot => Inv s ∧ (used s i₀ = false → slot = none))
        (stepSlot m hlt f) (stepWith m f)
        (fun t s slot hg => hLazyStep m hlt f t s slot hfVal hg.1 hg.2)
        (fun t s slot hg => hLazyPres m hlt f t s slot hfVal hg.1 hg.2)
        oa s₀ none ⟨hs₀, fun _ => rfl⟩
      exact (hlazy.bind_left g).evalDist_eq
    rw [hstep2]
    exact ih (Nat.le_of_succ_le hm)

/-! ## 2. Basic state invariant and staged pre-sampling handlers -/

/-- Basic well-formedness invariant on `st.spkBundles`: valid `(u, j)` bounds and Kyber-1024
key lengths (`kyberPkLen = 1568`, `3168`). -/
@[expose] def BasicHndlInv (S : Setup) (st : KeyIndState S) : Prop :=
  ∀ p ∈ st.spkBundles, p.1.1 < S.N_id ∧ p.1.2 < S.N_recv ∧
    p.2.pqspkPk.length = kyberPkLen ∧ p.2.pqspkSk.length = 3168

private theorem basicHndlInv_empty (S : Setup) (secb : Bool) :
    BasicHndlInv S (KeyIndState.empty S secb) := by
  intro p hp; cases hp

private theorem stateT_run_ite {m : Type → Type} {σ α : Type} (c : Prop) [Decidable c]
    (a b : StateT σ m α) (st : σ) :
    (if c then a else b).run st = if c then a.run st else b.run st := by
  split_ifs <;> rfl

private theorem pqspkPk_len_of_findHonestBundleIdx {S : Setup} {st : KeyIndState S}
    (hInv : BasicHndlInv S st) {pk : Bytes} {b : Fin S.N_spk_tot}
    (hf : findHonestBundleIdx S st.spkBundles pk = some b) :
    pk.length = kyberPkLen := by
  unfold findHonestBundleIdx at hf
  cases hfind : st.spkBundles.find? (fun (_, e) => e.pqspkPk == pk) with
  | none => simp [hfind] at hf
  | some p =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    have heq : p.2.pqspkPk = pk := beq_iff_eq.mp hpred
    rw [← heq]
    exact (hInv p hmem).2.2.1

private theorem spkBundles_any_flat_iff {S : Setup} {st : KeyIndState S}
    (hInv : BasicHndlInv S st) (u : Fin S.N_id) (j : Fin S.N_recv) :
    st.spkBundles.any (fun ((u', j'), _) => u' * S.N_recv + j' == (spkFlatIdx S u j).val) =
      st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨u', j'⟩, b⟩, hmem, hflat⟩
    have ⟨hu', hj', _, _⟩ := hInv ((u', j'), b) hmem
    have ⟨huEq, hjEq⟩ := spkFlatIdx_inj S ⟨u', hu'⟩ u ⟨j', hj'⟩ j (Fin.ext hflat)
    exact ⟨((u', j'), b), hmem, Prod.ext (congrArg Fin.val huEq) (congrArg Fin.val hjEq)⟩
  · rintro ⟨⟨⟨u', j'⟩, b⟩, hmem, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact ⟨((u.val, j.val), b), hmem, rfl⟩

private theorem sessions_any_slot_iff {S : Setup} (st : KeyIndState S)
    {sid : SessionId S} {sSlot : Fin S.N_send_tot} (hs : sendSlotIdx sid = some sSlot) :
    st.sessions.any (fun e => sendSlotIdx e.sid == some sSlot) =
      st.sessions.any (fun e => e.sid == sid) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, hmem, hslot⟩
    exact ⟨e, hmem, sendSlotIdx_inj hslot hs⟩
  · rintro ⟨e, hmem, heq⟩
    exact ⟨e, hmem, heq ▸ hs⟩

/-- Shared continuation of a successful handshake initiation once `(ekASk, ss, kemCt)` have been
determined. Extracting this tail avoids `do`-elaboration duplication across branches. -/
private def finishInitiate (S : Setup) (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk ss kemCt : Bytes) (st : KeyIndState S) : ProbComp (KeyIndResponse × KeyIndState S) := do
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let drKeyReal := P.hkdfDerive96 secrets
  let hdr : HandshakeHdr := {
    ikAPk   := uEntry.ikAPk
    ekAPk   := ekAPk
    spkId   := bundle.spkId
    opkId?  := bundle.opkB?.map Prod.fst
    pqspkId := bundle.pqspkId
    kemCt   := kemCt
  }
  let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : KeyIndInitiatorEntry S := {
    sid         := sid
    honestPeer  := honestPeer
    peerIkPk    := bundle.ikB
    peerSpkPk   := bundle.spkB
    peerOpkPk?  := bundle.opkB?.map Prod.snd
    peerPqspkPk := bundle.pqspkB
    spkHonest   := spkHon
    opkHonest   := opkHon
    pqspkHonest := pqspkHon
    ekASk       := ekASk
    fresh       := honestPeer.isSome
    drKeyReal   := drKeyReal
    drKeyRand   := drKeyReal
    hdr         := hdr
    tested      := false
  }
  (match keyIndPartnerRandKey? P st.respSessions sessEntry with
    | some dk => pure dk
    | none    => sampleDRKey96) >>= fun drKeyRand =>
  let st' := { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
  match findHonestPrincipal P st.principals bundle.ikB with
  | some _ => pure (.hdrResp hdr, st')
  | none   => pure (.initUnfreshResp drKeyReal hdr, st')

private theorem finishInitiate_state_props {S : Setup} {P : Primitives}
    {sid uEntry bundle ekASk ss kemCt} {st : KeyIndState S}
    {p : KeyIndResponse × KeyIndState S}
    (hp : p ∈ support (finishInitiate S P sid uEntry bundle ekASk ss kemCt st)) :
    p.2.spkBundles = st.spkBundles ∧
      (∃ e₀, p.2.sessions = e₀ :: st.sessions ∧ e₀.sid = sid) := by
  rcases p with ⟨resp, st'⟩
  dsimp only
  unfold finishInitiate at hp
  simp only [mem_support_bind_iff] at hp
  rcases hp with ⟨drKeyRand, _, hp⟩
  cases hf : findHonestPrincipal P st.principals bundle.ikB <;>
    simp only [hf, mem_support_pure_iff, Prod.mk.injEq] at hp <;>
    rcases hp with ⟨_, rfl⟩ <;>
    exact ⟨rfl, _, rfl, rfl⟩

private theorem finishInitiate_eq_stateT {S : Setup} {P : Primitives}
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk ss kemCt : Bytes) (st : KeyIndState S) :
    (let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
     let dh2 := P.x25519 ekASk bundle.ikB
     let dh3 := P.x25519 ekASk bundle.spkB
     let dh4? := bundle.opkB?.map (fun (_, pk) => P.x25519 ekASk pk)
     let drKeyReal := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)
     let ekAPk := P.x25519Base ekASk
     let hdr : HandshakeHdr := {
       ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
       opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
     let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
     let (spkHon, opkHon, pqspkHon) :=
       checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
     let sessEntry : KeyIndInitiatorEntry S := {
       sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
       peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
       peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
       pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
       drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
     (do
       let drKeyRand ← match keyIndPartnerRandKey? P st.respSessions sessEntry with
         | some dk => pure dk
         | none    => liftM sampleDRKey96
       set { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
       match findHonestPrincipal P st.principals bundle.ikB with
       | some _ => return .hdrResp hdr
       | none   => return .initUnfreshResp drKeyReal hdr : StateT (KeyIndState S) ProbComp KeyIndResponse).run st) =
    finishInitiate S P sid uEntry bundle ekASk ss kemCt st := by
  dsimp only [finishInitiate]
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, pk) => P.x25519 ekASk pk)
  let drKeyReal := P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)
  let ekAPk := P.x25519Base ekASk
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
  let prov := checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : KeyIndInitiatorEntry S := {
    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
    peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
    peerPqspkPk := bundle.pqspkB, spkHonest := prov.1, opkHonest := prov.2.1,
    pqspkHonest := prov.2.2, ekASk := ekASk, fresh := honestPeer.isSome,
    drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
  cases keyIndPartnerRandKey? P st.respSessions sessEntry with
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      bind_assoc, pure_bind]
    refine bind_congr fun _ => ?_
    cases findHonestPrincipal P st.principals bundle.ikB <;> simp only [StateT.run_pure]
  | some _ =>
    simp only [StateT.run_bind, StateT.run_set, pure_bind]
    cases findHonestPrincipal P st.principals bundle.ikB <;> simp only [StateT.run_pure]

private theorem recordKeyIndResp_state_props {S : Setup} {P : Primitives}
    {r : KeyIndRespEntry S} {st : KeyIndState S} {p : Unit × KeyIndState S}
    (hp : p ∈ support ((recordKeyIndResp S P r).run st)) :
    p.2.spkBundles = st.spkBundles ∧ p.2.sessions = st.sessions := by
  unfold recordKeyIndResp at hp
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
  cases hfp : st.sessions.find? (fun s => keyIndPartner P s r)
  · simp only [hfp, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, mem_support_bind_iff, mem_support_pure_iff] at hp
    rcases hp with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
  · simp only [hfp, StateT.run_set, mem_support_pure_iff] at hp
    rcases hp with rfl; exact ⟨rfl, rfl⟩

/-- Staged initiator step parameterized by pre-sampling cutoffs `(mEk, mCoins)` for `ekSks` and
honest-bundle `kemCoins`. -/
private def stagedInitiate (S : Setup) (P : Primitives)
    (mEk : ℕ) (ekSks : Fin S.N_send_tot → Bytes)
    (mCoins : ℕ) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) :
    StateT (KeyIndState S) ProbComp KeyIndResponse :=
  fun st =>
    if st.sessions.any (fun e => e.sid == sid) then
      pure (.noneResp, st)
    else
      match st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => pure (.noneResp, st)
      | some (_, uEntry) =>
        if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
          pure (.noneResp, st)
        else
          let sigPkB := resolveSigPk P st.principals bundle.ikB
          if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
               P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
            pure (.noneResp, st)
          else
            (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
              | some b =>
                let idx := pairFlatIdx S b sSlot
                if idx.val < mCoins then pure (kemCoins idx) else sampleCoins32
              | none => sampleCoins32) >>= fun coins =>
            match P.kemEncaps bundle.pqspkB coins with
            | none => pure (.noneResp, st)
            | some (ss, kemCt) =>
              (if sSlot.val < mEk then pure (ekSks sSlot) else sampleScalar32) >>= fun ekASk =>
              finishInitiate S P sid uEntry bundle ekASk ss kemCt st

private theorem stagedInitiate_run (S : Setup) (P : Primitives)
    (mEk : ℕ) (ekSks : Fin S.N_send_tot → Bytes)
    (mCoins : ℕ) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    (stagedInitiate S P mEk ekSks mCoins kemCoins sid u sSlot bundle).run st =
      if st.sessions.any (fun e => e.sid == sid) then
        pure (.noneResp, st)
      else
        match st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => pure (.noneResp, st)
        | some (_, uEntry) =>
          if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
            pure (.noneResp, st)
          else
            let sigPkB := resolveSigPk P st.principals bundle.ikB
            if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
                 P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
              pure (.noneResp, st)
            else
              (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
                | some b =>
                  let idx := pairFlatIdx S b sSlot
                  if idx.val < mCoins then pure (kemCoins idx) else sampleCoins32
                | none => sampleCoins32) >>= fun coins =>
              match P.kemEncaps bundle.pqspkB coins with
              | none => pure (.noneResp, st)
              | some (ss, kemCt) =>
                (if sSlot.val < mEk then pure (ekSks sSlot) else sampleScalar32) >>= fun ekASk =>
                finishInitiate S P sid uEntry bundle ekASk ss kemCt st := rfl

/-- Unified staged handler interpolating from `pqxdhKeyIndImpl1KeyHndl` (`0, 0, 0`) to
`hndlKemHybridImpl S P 0 tbl` (`N_spk_tot, N_send_tot, N_spk_tot * N_send_tot`). -/
private def stagedImpl (S : Setup) (P : Primitives)
    (mKem : ℕ) (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (mEk : ℕ) (ekSks : Fin S.N_send_tot → Bytes)
    (mCoins : ℕ) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndState S) ProbComp) := fun q => do
  let st ← get
  match q with
  | .initPrin u => pqxdhKeyIndImpl1KeyReal S P (.initPrin u)
  | .genSPK u j =>
    fun st =>
      if st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val)) then
        pure (.noneResp, st)
      else
        match st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => pure (.noneResp, st)
        | some (_, uEntry) =>
          sampleScalar32 >>= fun spkSk =>
          let spkPk := P.x25519Base spkSk
          sampleRandom64 >>= fun rSpk =>
          let spkSig := P.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk
          let bIdx := spkFlatIdx S u j
          (if bIdx.val < mKem then pure (kemKeys bIdx) else sampleKemKeyGen P) >>= fun pqPair =>
          let pqspkPk := pqPair.1
          let pqspkSk := pqPair.2
          sampleRandom64 >>= fun rPq =>
          let pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq
          let bEntry : SpkBundleEntry := {
            spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
            pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
          let bundleOut : PreKeyBundleInput := {
            ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk,
            spkSig := spkSig, opkB? := none, pqspkId := UInt32.ofNat j.val,
            pqspkB := pqspkPk, pqspkSig := pqspkSig }
          pure (.bundleResp bundleOut,
            { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles })
  | .initiateOPK u i bundle =>
    if bundle.opkB?.isNone then return .noneResp
    stagedInitiate S P mEk ekSks mCoins kemCoins (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle
  | .initiateNoOPK u i bundle =>
    if bundle.opkB?.isSome then return .noneResp
    stagedInitiate S P mEk ekSks mCoins kemCoins (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle
  | .acceptOPK kB j o hdr =>
    if !(hdr.spkId == UInt32.ofNat j.val &&
         hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == some (UInt32.ofNat o.val) &&
         hdr.ikAPk.length == 32 &&
         hdr.ekAPk.length == 32) then
      return .noneResp
    if st.usedRecvOPK.contains (kB.val, j.val, o.val) then return .noneResp
    if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == kB.val)
      | return .noneResp
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val))
      | return .noneResp
    let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val))
      | return .noneResp
    if oEntry.consumed then return .noneResp
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
    let accInp : AcceptKeysInput := {
      ikBSk       := kEntry.secIKA0
      ikBPk       := kEntry.ikAPk
      spkBSk      := bEntry.spkSk
      spkBPk      := bEntry.spkPk
      opkBSk?     := some oEntry.opkSk
      pqspkBSk    := bEntry.pqspkSk
      pqspkBPk    := bEntry.pqspkPk
      trustedPeer := true
      replayOk    := replayOk
      hdr         := hdr
    }
    if !acceptKeysPreChecks P accInp then return .noneResp
    let some ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return .noneResp
    let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
    let dh4 := P.x25519 oEntry.opkSk hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 (some dh4) ss
    let drKey := P.hkdfDerive96 secrets
    let opkEntries' := st.opkEntries.map (fun (idx, e) =>
      if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
    set { st with
      opkEntries       := opkEntries'
      usedRecvOPK      := (kB.val, j.val, o.val) :: st.usedRecvOPK
      seenKyberBaseKeys := usedTriples' }
    let senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome
    recordKeyIndResp S P {
      sid := .recvOPK kB j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }
    match findHonestPrincipal P st.principals hdr.ikAPk with
    | some _ => return .acceptFreshResp
    | none   => return .drKeyResp drKey
  | .acceptNoOPK kB j l hdr =>
    if !(hdr.spkId == UInt32.ofNat j.val &&
         hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == none &&
         hdr.ikAPk.length == 32 &&
         hdr.ekAPk.length == 32) then
      return .noneResp
    if st.usedRecvNoOPK.contains (kB.val, j.val, l.val) then return .noneResp
    if !koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == kB.val)
      | return .noneResp
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val))
      | return .noneResp
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
    let accInp : AcceptKeysInput := {
      ikBSk       := kEntry.secIKA0
      ikBPk       := kEntry.ikAPk
      spkBSk      := bEntry.spkSk
      spkBPk      := bEntry.spkPk
      opkBSk?     := none
      pqspkBSk    := bEntry.pqspkSk
      pqspkBPk    := bEntry.pqspkPk
      trustedPeer := true
      replayOk    := replayOk
      hdr         := hdr
    }
    if !acceptKeysPreChecks P accInp then return .noneResp
    let some ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return .noneResp
    let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 none ss
    let drKey := P.hkdfDerive96 secrets
    set { st with
      usedRecvNoOPK    := (kB.val, j.val, l.val) :: st.usedRecvNoOPK
      seenKyberBaseKeys := usedTriples' }
    let senderHonest := (findHonestPrincipal P st.principals hdr.ikAPk).isSome
    recordKeyIndResp S P {
      sid := .recvNoOPK kB j l, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }
    match findHonestPrincipal P st.principals hdr.ikAPk with
    | some _ => return .acceptFreshResp
    | none   => return .drKeyResp drKey
  | q => pqxdhKeyIndImpl false S P q

private theorem stagedImpl_genSPK_run (S : Setup) (P : Primitives)
    (mKem : ℕ) (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (mEk : ℕ) (ekSks : Fin S.N_send_tot → Bytes)
    (mCoins : ℕ) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (u : Fin S.N_id) (j : Fin S.N_recv) (st : KeyIndState S) :
    (stagedImpl S P mKem kemKeys mEk ekSks mCoins kemCoins (.genSPK u j)).run st =
      if st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val)) then
        pure (.noneResp, st)
      else
        match st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => pure (.noneResp, st)
        | some (_, uEntry) =>
          sampleScalar32 >>= fun spkSk =>
          let spkPk := P.x25519Base spkSk
          sampleRandom64 >>= fun rSpk =>
          let spkSig := P.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk
          let bIdx := spkFlatIdx S u j
          (if bIdx.val < mKem then pure (kemKeys bIdx) else sampleKemKeyGen P) >>= fun pqPair =>
          let pqspkPk := pqPair.1
          let pqspkSk := pqPair.2
          sampleRandom64 >>= fun rPq =>
          let pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq
          let bEntry : SpkBundleEntry := {
            spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
            pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
          let bundleOut : PreKeyBundleInput := {
            ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk,
            spkSig := spkSig, opkB? := none, pqspkId := UInt32.ofNat j.val,
            pqspkB := pqspkPk, pqspkSig := pqspkSig }
          pure (.bundleResp bundleOut,
            { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles }) := by
  simp [stagedImpl]
  rfl

private theorem stagedInitiate_state_props {S : Setup} {P : Primitives}
    {mEk mCoins : ℕ} {ekSks kemCoins sid u sSlot bundle} {st : KeyIndState S}
    {p : KeyIndResponse × KeyIndState S}
    (hp : p ∈ support ((stagedInitiate S P mEk ekSks mCoins kemCoins sid u sSlot bundle).run st)) :
    p.2.spkBundles = st.spkBundles ∧
      (∀ e ∈ st.sessions, ∃ e' ∈ p.2.sessions, e'.sid = e.sid) := by
  rcases p with ⟨resp, st'⟩
  dsimp only
  rw [stagedInitiate_run] at hp
  cases hAny : st.sessions.any (fun e => e.sid == sid)
  · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hp
    cases hpr : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      simp only [hpr, mem_support_pure_iff, Prod.mk.injEq] at hp
      rcases hp with ⟨_, rfl⟩; exact ⟨rfl, fun e he => ⟨e, he, rfl⟩⟩
    | some pr =>
      simp only [hpr] at hp
      cases hK : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
      · simp only [hK, Bool.not_false, ↓reduceIte, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact ⟨rfl, fun e he => ⟨e, he, rfl⟩⟩
      · simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        cases hS : (P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
        · simp only [hS, Bool.not_false, ↓reduceIte, mem_support_pure_iff, Prod.mk.injEq] at hp
          rcases hp with ⟨_, rfl⟩; exact ⟨rfl, fun e he => ⟨e, he, rfl⟩⟩
        · simp only [hS, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hp
          rcases hp with ⟨coins, _, hp⟩
          cases hEnc : P.kemEncaps bundle.pqspkB coins with
          | none =>
            simp only [hEnc, mem_support_pure_iff, Prod.mk.injEq] at hp
            rcases hp with ⟨_, rfl⟩; exact ⟨rfl, fun e he => ⟨e, he, rfl⟩⟩
          | some pair =>
            simp only [hEnc, mem_support_bind_iff] at hp
            rcases hp with ⟨ekASk, _, hFin⟩
            obtain ⟨hSpk, e₀, hSess, _⟩ := finishInitiate_state_props hFin
            exact ⟨hSpk, fun e he => ⟨e, hSess ▸ List.mem_cons_of_mem _ he, rfl⟩⟩
  · simp only [hAny, ↓reduceIte, mem_support_pure_iff, Prod.mk.injEq] at hp
    rcases hp with ⟨_, rfl⟩; exact ⟨rfl, fun e he => ⟨e, he, rfl⟩⟩

private theorem stagedImpl_step_invariants {S : Setup} {P : Primitives}
    (hKem : WellFormedKemδ P)
    (mKem : ℕ) (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (hKemVal : ∀ b, (kemKeys b).1.length = kyberPkLen ∧ (kemKeys b).2.length = 3168)
    (mEk : ℕ) (ekSks : Fin S.N_send_tot → Bytes)
    (mCoins : ℕ) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (q : ℕ ⊕ KeyIndQuery S) (st : KeyIndState S) (hInv : BasicHndlInv S st)
    (p : (unifSpec + keyIndSpec S) q × KeyIndState S)
    (hp : p ∈ support (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
      stagedImpl S P mKem kemKeys mEk ekSks mCoins kemCoins) q |>.run st)) :
    BasicHndlInv S p.2 ∧
      (∀ e ∈ st.spkBundles, ∃ e' ∈ p.2.spkBundles, e'.1 = e.1) ∧
      (∀ e ∈ st.sessions, ∃ e' ∈ p.2.sessions, e'.sid = e.sid) := by
  have hRefl : BasicHndlInv S st ∧
      (∀ e ∈ st.spkBundles, ∃ e' ∈ st.spkBundles, e'.1 = e.1) ∧
      (∀ e ∈ st.sessions, ∃ e' ∈ st.sessions, e'.sid = e.sid) :=
    ⟨hInv, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩
  rcases p with ⟨resp, st'⟩
  dsimp only
  rcases q with n | q
  · simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
      StateT.run_monadLift, monadLift_self, mem_support_bind_iff, mem_support_pure_iff,
      Prod.mk.injEq] at hp
    rcases hp with ⟨_, _, _, rfl⟩
    exact hRefl
  · simp only [QueryImpl.add_apply_inr] at hp
    cases q with
    | initPrin u =>
      simp only [stagedImpl, pqxdhKeyIndImpl1KeyReal, StateT.run_bind, StateT.run_get,
        pure_bind, stateT_run_ite] at hp
      split_ifs at hp
      · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact hRefl
      · simp only [StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
          pure_bind, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, _, _, rfl⟩; exact hRefl
    | corruptIK u =>
      simp only [stagedImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind] at hp
      cases hf : st.principals.find? (fun (idx, _) => idx == u.val) <;>
        simp only [hf, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff, Prod.mk.injEq] at hp <;>
        rcases hp with ⟨_, rfl⟩ <;> exact hRefl
    | genSPK u j =>
      rw [stagedImpl_genSPK_run] at hp
      cases hAny : st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
      · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hp
        cases hpr : st.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
          simp only [hpr, mem_support_pure_iff, Prod.mk.injEq] at hp
          rcases hp with ⟨_, rfl⟩; exact hRefl
        | some pr =>
          simp only [hpr, mem_support_bind_iff] at hp
          rcases hp with ⟨spkSk, _, rSpk, _, ⟨pk, sk⟩, hK, rPq, _, hp⟩
          have hK' : pk.length = kyberPkLen ∧ sk.length = 3168 := by
            split_ifs at hK
            · simp only [mem_support_pure_iff] at hK
              have hlen := hKemVal (spkFlatIdx S u j)
              rw [← hK] at hlen; exact hlen
            · unfold sampleKemKeyGen at hK
              simp only [mem_support_bind_iff, mem_support_pure_iff] at hK
              rcases hK with ⟨seed, _, heq⟩
              have hlen := hKem.kemKeyGen_valid seed
              rw [← heq] at hlen; exact hlen
          simp only [mem_support_pure_iff, Prod.mk.injEq] at hp
          rcases hp with ⟨_, rfl⟩
          refine ⟨?_, fun e he => ⟨e, List.mem_cons_of_mem _ he, rfl⟩,
            fun e he => ⟨e, he, rfl⟩⟩
          intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨u.isLt, j.isLt, hK'⟩
          · exact hInv e he
      · simp only [hAny, ↓reduceIte, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact hRefl
    | genOPK u j o =>
      simp only [stagedImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind,
        stateT_run_ite] at hp
      split_ifs at hp
      · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact hRefl
      · simp only [StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
          pure_bind, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, _, _, rfl⟩; exact hRefl
    | initiateOPK u i bundle =>
      simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite] at hp
      split_ifs at hp
      · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact hRefl
      · obtain ⟨hSpk, hSess⟩ := stagedInitiate_state_props hp
        exact ⟨fun e he => hInv e (hSpk ▸ he), fun e he => ⟨e, hSpk.symm ▸ he, rfl⟩, hSess⟩
    | initiateNoOPK u i bundle =>
      simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite] at hp
      split_ifs at hp
      · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact hRefl
      · obtain ⟨hSpk, hSess⟩ := stagedInitiate_state_props hp
        exact ⟨fun e he => hInv e (hSpk ▸ he), fun e he => ⟨e, hSpk.symm ▸ he, rfl⟩, hSess⟩
    | acceptOPK kB j o hdr =>
      simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite] at hp
      split_ifs at hp
      · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact hRefl
      · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact hRefl
      · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact hRefl
      · cases h1 : st.principals.find? (fun (idx, _) => idx == kB.val) with
        | none =>
          simp only [h1, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
          rcases hp with ⟨_, rfl⟩; exact hRefl
        | some kP =>
          simp only [h1] at hp
          cases h2 : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
          | none =>
            simp only [h2, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
            rcases hp with ⟨_, rfl⟩; exact hRefl
          | some bP =>
            simp only [h2] at hp
            cases h3 : st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
            | none =>
              simp only [h3, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
              rcases hp with ⟨_, rfl⟩; exact hRefl
            | some oP =>
              simp only [h3, stateT_run_ite] at hp
              split_ifs at hp
              · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
                rcases hp with ⟨_, rfl⟩; exact hRefl
              · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
                rcases hp with ⟨_, rfl⟩; exact hRefl
              · cases hdec : P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                | none =>
                  simp only [hdec, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
                  rcases hp with ⟨_, rfl⟩; exact hRefl
                | some ss =>
                  simp only [hdec, StateT.run_bind, StateT.run_set, pure_bind,
                    mem_support_bind_iff] at hp
                  rcases hp with ⟨p1, hp1, hp2⟩
                  obtain ⟨hSpk, hSess⟩ := recordKeyIndResp_state_props hp1
                  cases hf : findHonestPrincipal P st.principals hdr.ikAPk <;>
                    simp only [hf, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp2 <;>
                    rcases hp2 with ⟨_, rfl⟩ <;>
                    exact ⟨fun e he => hInv e (hSpk ▸ he),
                      fun e he => ⟨e, hSpk.symm ▸ he, rfl⟩,
                      fun e he => ⟨e, hSess.symm ▸ he, rfl⟩⟩
    | acceptNoOPK kB j l hdr =>
      simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite] at hp
      split_ifs at hp
      · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact hRefl
      · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact hRefl
      · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact hRefl
      · cases h1 : st.principals.find? (fun (idx, _) => idx == kB.val) with
        | none =>
          simp only [h1, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
          rcases hp with ⟨_, rfl⟩; exact hRefl
        | some kP =>
          simp only [h1] at hp
          cases h2 : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
          | none =>
            simp only [h2, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
            rcases hp with ⟨_, rfl⟩; exact hRefl
          | some bP =>
            simp only [h2, stateT_run_ite] at hp
            split_ifs at hp
            · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
              rcases hp with ⟨_, rfl⟩; exact hRefl
            · cases hdec : P.kemDecaps bP.2.pqspkSk hdr.kemCt with
              | none =>
                simp only [hdec, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
                rcases hp with ⟨_, rfl⟩; exact hRefl
              | some ss =>
                simp only [hdec, StateT.run_bind, StateT.run_set, pure_bind,
                  mem_support_bind_iff] at hp
                rcases hp with ⟨p1, hp1, hp2⟩
                obtain ⟨hSpk, hSess⟩ := recordKeyIndResp_state_props hp1
                cases hf : findHonestPrincipal P st.principals hdr.ikAPk <;>
                  simp only [hf, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp2 <;>
                  rcases hp2 with ⟨_, rfl⟩ <;>
                  exact ⟨fun e he => hInv e (hSpk ▸ he),
                    fun e he => ⟨e, hSpk.symm ▸ he, rfl⟩,
                    fun e he => ⟨e, hSess.symm ▸ he, rfl⟩⟩
    | testSession sid =>
      simp only [stagedImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind,
        stateT_run_ite] at hp
      cases hTest : SignalPqxdh.isKeyIndSessionTestable st sid
      · simp only [hTest, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff,
          Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact hRefl
      · simp only [hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        cases hf1 : st.sessions.find? (fun e => e.sid == sid) with
        | some _ =>
          simp only [hf1, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff, Prod.mk.injEq] at hp
          rcases hp with ⟨_, rfl⟩
          refine ⟨hInv, fun e he => ⟨e, he, rfl⟩, fun e he => ?_⟩
          refine ⟨if e.sid == sid then { e with tested := true } else e,
            List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
          split_ifs <;> rfl
        | none =>
          simp only [hf1] at hp
          cases hf2 : st.respSessions.find? (fun r => r.sid == sid) <;>
            simp only [hf2, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              mem_support_pure_iff, Prod.mk.injEq] at hp <;>
            rcases hp with ⟨_, rfl⟩ <;> exact hRefl
    | roQuery secrets =>
      simp only [stagedImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, Bool.not_false,
        ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff, Prod.mk.injEq] at hp
      rcases hp with ⟨_, rfl⟩; exact hRefl
    | revealDhSecrets =>
      simp only [stagedImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, Bool.false_eq_true,
        ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff, Prod.mk.injEq] at hp
      rcases hp with ⟨_, rfl⟩; exact hRefl
    | revealSessionKey sid =>
      simp only [stagedImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind] at hp
      cases hf1 : st.sessions.find? (fun e => e.sid == sid) with
      | some e =>
        simp only [hf1, stateT_run_ite] at hp
        split_ifs at hp
        · simp only [StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
          rcases hp with ⟨_, rfl⟩; exact hRefl
        · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff, Prod.mk.injEq] at hp
          rcases hp with ⟨_, rfl⟩
          refine ⟨hInv, fun e he => ⟨e, he, rfl⟩, fun x hx => ?_⟩
          refine ⟨if x.sid == sid then { x with revealed := true } else x,
            List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
          split_ifs <;> rfl
      | none =>
        simp only [hf1] at hp
        cases hf2 : st.respSessions.find? (fun r => r.sid == sid) with
        | none =>
          simp only [hf2, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
          rcases hp with ⟨_, rfl⟩; exact hRefl
        | some r =>
          simp only [hf2, stateT_run_ite] at hp
          split_ifs at hp <;>
            simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              mem_support_pure_iff, Prod.mk.injEq] at hp <;>
            rcases hp with ⟨_, rfl⟩ <;> exact hRefl
    | registerKey sk =>
      simp only [stagedImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind] at hp
      cases hr : SignalPqxdh.registerAdvKey P st.advKeys sk <;>
        simp only [hr, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff, Prod.mk.injEq] at hp <;>
        rcases hp with ⟨_, rfl⟩ <;> exact hRefl
    | revealSpkSk u j =>
      simp only [stagedImpl, pqxdhKeyIndImpl, StateT.run_bind, StateT.run_get, pure_bind] at hp
      cases hf : st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
      | none =>
        simp only [hf, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩; exact hRefl
      | some _ =>
        simp only [hf, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩
        refine ⟨?_, ?_, fun e he => ⟨e, he, rfl⟩⟩
        · intro e he
          simp only [List.mem_map] at he
          rcases he with ⟨e₀, he₀, rfl⟩
          split_ifs <;> exact hInv e₀ he₀
        · intro e he
          refine ⟨if e.1 == (u.val, j.val) then (e.1, { e.2 with revealed := true }) else e,
            List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
          split_ifs <;> rfl

/-! ## 3. Step A0: `pqxdhKeyIndImpl1KeyHndl` equals `stagedImpl 0 0 0` on `BasicHndlInv` -/

private theorem evalDistEq_runKeyIndInitiate_eq_staged0 {S : Setup} (P : Primitives)
    (ekSks : Fin S.N_send_tot → Bytes) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    (runKeyIndInitiate false S P sid u bundle).run st =ᵈ
      (stagedInitiate S P 0 ekSks 0 kemCoins sid u sSlot bundle).run st := by
  rw [stagedInitiate_run]
  unfold runKeyIndInitiate
  simp only [StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
  cases hAny : (st.sessions.any fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpr : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp only [StateT.run_pure]; rfl
    | some pr =>
      simp only [stateT_run_ite]
      cases hKosk : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure]; rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hSig : (P.sigVerify (resolveSigPk P st.principals bundle.ikB)
            (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P st.principals bundle.ikB)
            (encodeKEM bundle.pqspkB) bundle.pqspkSig)
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, StateT.run_pure, bind_assoc, pure_bind]
          exact (evalDistEq_bind_right_of_mem_support sampleScalar32 fun _ _ =>
            evalDistEq_bind_const sampleCoins32 _).trans (evalDistEq_bind_const sampleScalar32 _)
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            SignalPqxdh.evalHkdfOrRo, Bool.not_false, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, pure_bind, Nat.not_lt_zero, bind_assoc]
          have hR :
              ((match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
                  | some _ => sampleCoins32
                  | none => sampleCoins32) >>= fun coins =>
                match P.kemEncaps bundle.pqspkB coins with
                | none => pure (KeyIndResponse.noneResp, st)
                | some (ss, kemCt) =>
                  sampleScalar32 >>= fun ekASk =>
                    finishInitiate S P sid pr.2 bundle ekASk ss kemCt st) =
              (sampleCoins32 >>= fun coins =>
                match P.kemEncaps bundle.pqspkB coins with
                | none => pure (KeyIndResponse.noneResp, st)
                | some (ss, kemCt) =>
                  sampleScalar32 >>= fun ekASk =>
                    finishInitiate S P sid pr.2 bundle ekASk ss kemCt st) := by
            cases findHonestBundleIdx S st.spkBundles bundle.pqspkB <;> rfl
          rw [hR]
          refine (evalDistEq_bind_bind_swap sampleScalar32 sampleCoins32 _).trans ?_
          refine evalDistEq_bind_right_of_mem_support sampleCoins32 fun coins _ => ?_
          cases P.kemEncaps bundle.pqspkB coins with
          | none => exact evalDistEq_bind_const sampleScalar32 _
          | some p =>
            apply evalDistEq_of_eq
            refine bind_congr fun ekASk => ?_
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, pure_bind]
            exact finishInitiate_eq_stateT sid pr.2 bundle ekASk p.1 p.2 st
  · simp only [↓reduceIte]; rfl

private theorem evalDistEq_pqxdhImpl_eq_staged0 {S : Setup} (P : Primitives) (hKem : WellFormedKemδ P)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks : Fin S.N_send_tot → Bytes)
    (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (q : ℕ ⊕ KeyIndQuery S) (st : KeyIndState S) (hInv : BasicHndlInv S st) :
    (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        pqxdhKeyIndImpl1KeyHndl S P) q).run st =ᵈ
      (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        stagedImpl S P 0 kemKeys 0 ekSks 0 kemCoins) q).run st := by
  rcases q with n | q
  · rfl
  · simp only [QueryImpl.add_apply_inr]
    cases q with
    | initPrin u => rfl
    | corruptIK u => rfl
    | genSPK u j =>
      rw [stagedImpl_genSPK_run]
      simp only [pqxdhKeyIndImpl1KeyHndl, pqxdhKeyIndImpl, StateT.run_bind,
        StateT.run_get, pure_bind, stateT_run_ite]
      cases st.spkBundles.any (fun (k, _) => k == (u.val, j.val))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp only [StateT.run_pure]; rfl
        | some _ =>
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, Nat.not_lt_zero, ↓reduceIte, bind_assoc, pure_bind]
          rfl
      · simp only [↓reduceIte, StateT.run_pure]; rfl
    | genOPK u j o => rfl
    | initiateOPK u i bundle =>
      simp only [pqxdhKeyIndImpl1KeyHndl, pqxdhKeyIndImpl, stagedImpl, StateT.run_bind,
        StateT.run_get, pure_bind, stateT_run_ite]
      cases bundle.opkB?.isNone
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact evalDistEq_runKeyIndInitiate_eq_staged0 P ekSks kemCoins
          (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle st
      · simp only [↓reduceIte]; rfl
    | initiateNoOPK u i bundle =>
      simp only [pqxdhKeyIndImpl1KeyHndl, pqxdhKeyIndImpl, stagedImpl, StateT.run_bind,
        StateT.run_get, pure_bind, stateT_run_ite]
      cases bundle.opkB?.isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact evalDistEq_runKeyIndInitiate_eq_staged0 P ekSks kemCoins
          (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle st
      · simp only [↓reduceIte]; rfl
    | acceptOPK kB j o hdr =>
      simp only [pqxdhKeyIndImpl1KeyHndl, pqxdhKeyIndImpl, stagedImpl, StateT.run_bind,
        StateT.run_get, pure_bind, stateT_run_ite]
      cases (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
          hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 &&
          hdr.ekAPk.length == 32)
      · simp only [Bool.not_false, ↓reduceIte]; rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases st.usedRecvOPK.contains (kB.val, j.val, o.val)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases koskSenderOk P st.principals st.advKeys hdr.ikAPk
          · simp only [Bool.not_false, ↓reduceIte]; rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases h1 : st.principals.find? (fun (idx, _) => idx == kB.val) with
            | none => rfl
            | some kP =>
              cases h2 : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
              | none => rfl
              | some bP =>
                have hbSkLen : bP.2.pqspkSk.length = 3168 :=
                  (hInv bP (List.mem_of_find?_eq_some h2)).2.2.2
                cases h3 : st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
                | none => rfl
                | some oP =>
                  simp only [stateT_run_ite]
                  cases oP.2.consumed
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    let accInp : AcceptKeysInput :=
                      { ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk, spkBSk := bP.2.spkSk,
                        spkBPk := bP.2.spkPk, opkBSk? := some oP.2.opkSk, pqspkBSk := bP.2.pqspkSk,
                        pqspkBPk := bP.2.pqspkPk, trustedPeer := true,
                        replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).1,
                        hdr := hdr }
                    have hAcc := acceptKeys_isSome_eq_preChecks P hKem accInp hbSkLen
                    cases hMA : Model.acceptKeys P accInp with
                    | none =>
                      have hPreF : acceptKeysPreChecks P accInp = false := by
                        simpa [hMA] using hAcc.symm
                      simp only [accInp] at hMA hPreF
                      simp only [hPreF, Bool.not_false, ↓reduceIte]; rfl
                    | some _ =>
                      have hPreT : acceptKeysPreChecks P accInp = true := by
                        simpa [hMA] using hAcc.symm
                      simp only [accInp] at hMA hPreT
                      simp only [hPreT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      cases P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                      | none => rfl
                      | some _ =>
                        simp only [SignalPqxdh.evalHkdfOrRo, Bool.not_false, ↓reduceIte,
                          StateT.run_bind, StateT.run_monadLift, monadLift_self, pure_bind]
                        rfl
                  · simp only [↓reduceIte]; rfl
        · simp only [↓reduceIte]; rfl
    | acceptNoOPK kB j l hdr =>
      simp only [pqxdhKeyIndImpl1KeyHndl, pqxdhKeyIndImpl, stagedImpl, StateT.run_bind,
        StateT.run_get, pure_bind, stateT_run_ite]
      cases (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
          hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)
      · simp only [Bool.not_false, ↓reduceIte]; rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases st.usedRecvNoOPK.contains (kB.val, j.val, l.val)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases koskSenderOk P st.principals st.advKeys hdr.ikAPk
          · simp only [Bool.not_false, ↓reduceIte]; rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases h1 : st.principals.find? (fun (idx, _) => idx == kB.val) with
            | none => rfl
            | some kP =>
              cases h2 : st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
              | none => rfl
              | some bP =>
                have hbSkLen : bP.2.pqspkSk.length = 3168 :=
                  (hInv bP (List.mem_of_find?_eq_some h2)).2.2.2
                simp only [stateT_run_ite]
                let accInp : AcceptKeysInput :=
                  { ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk, spkBSk := bP.2.spkSk,
                    spkBPk := bP.2.spkPk, opkBSk? := none, pqspkBSk := bP.2.pqspkSk,
                    pqspkBPk := bP.2.pqspkPk, trustedPeer := true,
                    replayOk := (checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).1,
                    hdr := hdr }
                have hAcc := acceptKeys_isSome_eq_preChecks P hKem accInp hbSkLen
                cases hMA : Model.acceptKeys P accInp with
                | none =>
                  have hPreF : acceptKeysPreChecks P accInp = false := by
                    simpa [hMA] using hAcc.symm
                  simp only [accInp] at hMA hPreF
                  simp only [hPreF, Bool.not_false, ↓reduceIte]; rfl
                | some _ =>
                  have hPreT : acceptKeysPreChecks P accInp = true := by
                    simpa [hMA] using hAcc.symm
                  simp only [accInp] at hMA hPreT
                  simp only [hPreT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                  | none => rfl
                  | some _ =>
                    simp only [SignalPqxdh.evalHkdfOrRo, Bool.not_false, ↓reduceIte,
                      StateT.run_bind, StateT.run_monadLift, monadLift_self, pure_bind]
                    rfl
        · simp only [↓reduceIte]; rfl
    | testSession _ => rfl
    | roQuery _ => rfl
    | revealDhSecrets => rfl
    | revealSessionKey _ => rfl
    | registerKey _ => rfl
    | revealSpkSk _ _ => rfl

/-! ## 4. Steps A1–A3: Eager pre-sampling of `kemKeys`, `ekSks`, and `kemCoins` -/

/-- Lifts a `StateT (KeyIndState S) ProbComp` step into `StateT (KeyIndState S) (SlotM κ)` without
touching the slot. -/
private def liftToSlot {S : Setup} {κ α : Type}
    (c : StateT (KeyIndState S) ProbComp α) : StateT (KeyIndState S) (SlotM κ) α :=
  fun st => liftM (c.run st)

private theorem liftToSlot_run_outer {S : Setup} {κ α : Type}
    (c : StateT (KeyIndState S) ProbComp α) (st : KeyIndState S) :
    (liftToSlot (κ := κ) c).run st = liftM (m := ProbComp) (n := SlotM κ) (c.run st) := rfl

private theorem slotComp_liftToSlot {S : Setup} {κ α : Type} (samp : ProbComp κ)
    (c : StateT (KeyIndState S) ProbComp α) (st : KeyIndState S) :
    SlotComp samp ((liftToSlot c).run st) :=
  SlotComp.liftComp samp (c.run st)

private theorem liftToSlot_run {S : Setup} {κ α : Type}
    (c : StateT (KeyIndState S) ProbComp α) (st : KeyIndState S) (slot : Option κ) :
    ((liftToSlot c).run st).run slot = (fun p => (p, slot)) <$> (c.run st) := by
  rw [liftToSlot_run_outer, StateT.run_monadLift, monadLift_self, map_eq_bind_pure_comp]
  rfl

private theorem fst_map_liftToSlot_run {S : Setup} {κ α : Type}
    (c : StateT (KeyIndState S) ProbComp α) (st : KeyIndState S) (slot : Option κ) :
    Prod.fst <$> (((liftToSlot c).run st).run slot) = c.run st := by
  rw [liftToSlot_run, Functor.map_map]
  simp

private theorem fst_map_run_liftM {κ α : Type} (mx : ProbComp α) (slot : Option κ) :
    Prod.fst <$> ((liftM (m := ProbComp) (n := SlotM κ) mx).run slot) = mx := by
  rw [StateT.run_monadLift, monadLift_self, map_bind]
  simp

/-- Single-slot handler for pre-sampling `kemKeys` coordinate `m`. -/
private def kemKeySlotImpl (S : Setup) (P : Primitives)
    (m : ℕ) (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks : Fin S.N_send_tot → Bytes) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S) (SlotM (Bytes × Bytes))) :=
  fun q =>
    match q with
    | .inr (.genSPK u j) =>
      fun st =>
        if st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val)) then
          pure (.noneResp, st)
        else
          match st.principals.find? (fun (idx, _) => idx == u.val) with
          | none => pure (.noneResp, st)
          | some (_, uEntry) =>
            (liftM sampleScalar32) >>= fun spkSk =>
            let spkPk := P.x25519Base spkSk
            (liftM sampleRandom64) >>= fun rSpk =>
            let spkSig := P.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk
            let bIdx := spkFlatIdx S u j
            (if bIdx.val < m then pure (kemKeys bIdx)
             else if bIdx.val == m then getSlot (sampleKemKeyGen P)
             else liftM (sampleKemKeyGen P)) >>= fun pqPair =>
            let pqspkPk := pqPair.1
            let pqspkSk := pqPair.2
            (liftM sampleRandom64) >>= fun rPq =>
            let pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq
            let bEntry : SpkBundleEntry := {
              spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
              pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
            let bundleOut : PreKeyBundleInput := {
              ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk,
              spkSig := spkSig, opkB? := none, pqspkId := UInt32.ofNat j.val,
              pqspkB := pqspkPk, pqspkSig := pqspkSig }
            pure (.bundleResp bundleOut,
              { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles })
    | q =>
      liftToSlot (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        stagedImpl S P m kemKeys 0 ekSks 0 kemCoins) q)

private theorem kemKeySlotImpl_genSPK_run (S : Setup) (P : Primitives)
    (m : ℕ) (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks : Fin S.N_send_tot → Bytes) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (u : Fin S.N_id) (j : Fin S.N_recv) (st : KeyIndState S) :
    (kemKeySlotImpl S P m kemKeys ekSks kemCoins (.inr (.genSPK u j))).run st =
      if st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val)) then
        pure (.noneResp, st)
      else
        match st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => pure (.noneResp, st)
        | some (_, uEntry) =>
          (liftM sampleScalar32) >>= fun spkSk =>
          let spkPk := P.x25519Base spkSk
          (liftM sampleRandom64) >>= fun rSpk =>
          let spkSig := P.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk
          let bIdx := spkFlatIdx S u j
          (if bIdx.val < m then pure (kemKeys bIdx)
           else if bIdx.val == m then getSlot (sampleKemKeyGen P)
           else liftM (sampleKemKeyGen P)) >>= fun pqPair =>
          let pqspkPk := pqPair.1
          let pqspkSk := pqPair.2
          (liftM sampleRandom64) >>= fun rPq =>
          let pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq
          let bEntry : SpkBundleEntry := {
            spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
            pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
          let bundleOut : PreKeyBundleInput := {
            ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk,
            spkSig := spkSig, opkB? := none, pqspkId := UInt32.ofNat j.val,
            pqspkB := pqspkPk, pqspkSig := pqspkSig }
          pure (.bundleResp bundleOut,
            { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles }) := rfl

private theorem evalDist_stage_kemKeys (S : Setup) (P : Primitives) (hKem : WellFormedKemδ P)
    (ekSks : Fin S.N_send_tot → Bytes) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (A : KeyIndAdversary S) (secb : Bool)
    (g : Bool × KeyIndState S → ProbComp Bool) :
    𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
        (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
            stagedImpl S P S.N_spk_tot kemKeys 0 ekSks 0 kemCoins)
          A.run).run (KeyIndState.empty S secb) >>= g] =
      𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
        (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
            stagedImpl S P 0 kemKeys 0 ekSks 0 kemCoins)
          A.run).run (KeyIndState.empty S secb) >>= g] := by
  let PVal : Bytes × Bytes → Prop := fun x => x.1.length = kyberPkLen ∧ x.2.length = 3168
  have hSampVal : ∀ x ∈ support (sampleKemKeyGen P), PVal x := by
    intro x hx
    unfold sampleKemKeyGen at hx
    simp only [mem_support_bind_iff, mem_support_pure_iff] at hx
    rcases hx with ⟨seed, _, rfl⟩
    exact hKem.kemKeyGen_valid seed
  let used : KeyIndState S → Fin S.N_spk_tot → Bool :=
    fun st b => st.spkBundles.any (fun ((u, j), _) => u * S.N_recv + j == b.val)
  let stepWith : ℕ → (Fin S.N_spk_tot → Bytes × Bytes) →
      QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S) ProbComp) :=
    fun m f => (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
      stagedImpl S P m f 0 ekSks 0 kemCoins
  refine evalDist_eagerVec_eq_lazy (sampleKemKeyGen P) PVal hSampVal (BasicHndlInv S) used
    stepWith (fun m _ f => kemKeySlotImpl S P m f ekSks kemCoins)
    ?_ ?_ ?_ ?_ ?_ A.run (KeyIndState.empty S secb) (basicHndlInv_empty S secb) g
    S.N_spk_tot le_rfl
  · intro m _ f q st _
    rcases q with n | q
    · exact slotComp_liftToSlot _ _ _
    · cases q with
      | genSPK u j =>
        dsimp only [kemKeySlotImpl]
        refine SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ => ?_
        cases st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => exact SlotComp.pure _ _
        | some _ =>
          refine (SlotComp.liftComp _ _).bind fun _ => (SlotComp.liftComp _ _).bind fun _ => ?_
          refine SlotComp.bind ?_ fun _ => (SlotComp.liftComp _ _).bind fun _ => SlotComp.pure _ _
          refine SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ =>
            SlotComp.ite _ (fun _ => SlotComp.getSlot _) fun _ => SlotComp.liftComp _ _
      | _ => exact slotComp_liftToSlot _ _ _
  · intro m hm f x q st _ _ _
    rcases q with n | q
    · simp only [kemKeySlotImpl, liftToSlot_run]; rfl
    · cases q with
      | genSPK u j =>
        dsimp only [stepWith, QueryImpl.add_apply_inr]
        rw [kemKeySlotImpl_genSPK_run, stagedImpl_genSPK_run]
        cases st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases st.principals.find? (fun (idx, _) => idx == u.val) with
          | none => simp
          | some _ =>
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind, map_pure,
              bind_assoc, pure_bind]
            apply evalDistEq_of_eq; refine bind_congr fun _ => bind_congr fun _ => ?_
            have hcmp :
                (if (spkFlatIdx S u j).val < m then pure (f (spkFlatIdx S u j))
                 else if ((spkFlatIdx S u j).val == m) = true then getSlot (sampleKemKeyGen P)
                 else liftM (sampleKemKeyGen P)).run (some x) =
                ((if (spkFlatIdx S u j).val < m + 1 then
                    pure (Function.update f ⟨m, hm⟩ x (spkFlatIdx S u j))
                  else sampleKemKeyGen P) >>= fun k => pure (k, some x)) := by
              by_cases hlt : (spkFlatIdx S u j).val < m
              · have hlt' : (spkFlatIdx S u j).val < m + 1 := Nat.lt_succ_of_lt hlt
                have hne : spkFlatIdx S u j ≠ ⟨m, hm⟩ := fun h => by
                  have hval := congrArg Fin.val h; dsimp at hval; omega
                simp [hlt, hlt', Function.update, hne]
              · by_cases heq : (spkFlatIdx S u j).val = m
                · have hfin : spkFlatIdx S u j = ⟨m, hm⟩ := Fin.ext heq
                  simp [hfin, getSlot_run_some]
                · have hlt' : ¬ ((spkFlatIdx S u j).val < m + 1) := by omega
                  simp [hlt, heq, hlt']
            rw [hcmp]
            simp only [StateT.run_pure, bind_assoc, pure_bind]
        · simp
      | _ =>
        have hstepEq :
            ∀ q', (∀ u j, q' ≠ KeyIndQuery.genSPK u j) →
              stagedImpl S P m f 0 ekSks 0 kemCoins q' =
                stagedImpl S P (m + 1) (Function.update f ⟨m, hm⟩ x) 0 ekSks 0 kemCoins q' := by
          intro q' hne; cases q' <;> first | rfl | exact absurd rfl (hne _ _)
        simp only [kemKeySlotImpl, liftToSlot_run, stepWith, QueryImpl.add_apply_inr]
        rw [hstepEq _ (by intro u j h; cases h)]
  · intro m f q st hfVal hInv p hp
    exact (stagedImpl_step_invariants hKem m f hfVal 0 ekSks 0 kemCoins q st hInv p hp).1
  · intro m hm f q st slot _ hInv hSlotNone
    rcases q with n | q
    · simp only [kemKeySlotImpl, fst_map_liftToSlot_run]; rfl
    · cases q with
      | genSPK u j =>
        dsimp only [stepWith, QueryImpl.add_apply_inr]
        rw [kemKeySlotImpl_genSPK_run, stagedImpl_genSPK_run]
        cases hAny : st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases st.principals.find? (fun (idx, _) => idx == u.val) with
          | none => simp
          | some _ =>
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind,
              bind_assoc, pure_bind]
            apply evalDistEq_of_eq; refine bind_congr fun _ => bind_congr fun _ => ?_
            by_cases hlt : (spkFlatIdx S u j).val < m
            · simp [hlt]
            · by_cases heq : (spkFlatIdx S u j).val = m
              · have hfin : spkFlatIdx S u j = ⟨m, hm⟩ := Fin.ext heq
                have hUnused : used st ⟨m, hm⟩ = false := by
                  unfold used
                  rw [← hfin, spkBundles_any_flat_iff hInv u j]
                  exact hAny
                have hNone : slot = none := hSlotNone hUnused
                subst hNone
                simp [heq, getSlot_run_none]
              · simp [hlt, heq]
        · simp
      | _ => simp only [kemKeySlotImpl, fst_map_liftToSlot_run]; rfl
  · intro m hm f q st slot hfVal hInv hSlotNone y hy
    have hNonGen : ∀ (q0 : ℕ ⊕ KeyIndQuery S)
        (y0 : ((unifSpec + keyIndSpec S).Range q0 × KeyIndState S) × Option (Bytes × Bytes)),
        y0 ∈ support (((liftToSlot (stepWith m f q0)).run st).run slot) →
          BasicHndlInv S y0.1.2 ∧ (used y0.1.2 ⟨m, hm⟩ = false → y0.2 = none) := by
      intro q0 y0 hy0
      rw [liftToSlot_run, map_eq_bind_pure_comp, mem_support_bind_iff] at hy0
      rcases hy0 with ⟨p, hp, heq⟩
      simp only [Function.comp_def, mem_support_pure_iff] at heq
      subst heq
      obtain ⟨hInv', hSpkMono, _⟩ :=
        stagedImpl_step_invariants hKem m f hfVal 0 ekSks 0 kemCoins q0 st hInv p hp
      refine ⟨hInv', fun huNew => hSlotNone ?_⟩
      by_contra hTrue
      have hT : used st ⟨m, hm⟩ = true := Bool.eq_true_of_not_eq_false hTrue
      unfold used at hT huNew
      rw [List.any_eq_true] at hT
      rcases hT with ⟨⟨⟨u0, j0⟩, b0⟩, heMem, hePred⟩
      obtain ⟨⟨⟨u1, j1⟩, b1⟩, he'Mem, he'Eq⟩ := hSpkMono ((u0, j0), b0) heMem
      simp only [Prod.mk.injEq] at he'Eq
      rcases he'Eq with ⟨rfl, rfl⟩
      have hNewT : p.2.spkBundles.any (fun ((u, j), _) => u * S.N_recv + j == m) = true := by
        rw [List.any_eq_true]
        exact ⟨((u1, j1), b1), he'Mem, hePred⟩
      rw [huNew] at hNewT
      exact Bool.false_ne_true hNewT
    rcases q with n | q
    · exact hNonGen (.inl n) y hy
    · cases q with
      | genSPK u j =>
        rw [kemKeySlotImpl_genSPK_run] at hy
        cases hAny : st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
        · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hy
          cases hpr : st.principals.find? (fun (idx, _) => idx == u.val) with
          | none =>
            simp only [hpr, StateT.run_pure, mem_support_pure_iff] at hy
            rcases hy with rfl; exact ⟨hInv, hSlotNone⟩
          | some _ =>
            simp only [hpr, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
              pure_bind, mem_support_bind_iff] at hy
            rcases hy with ⟨_, _, _, _, ⟨⟨pk, sk⟩, slot1⟩, hK, _, _, rfl⟩
            have hK' : (pk.length = kyberPkLen ∧ sk.length = 3168) ∧
                ((spkFlatIdx S u j).val = m ∨ slot1 = slot) := by
              by_cases hlt : (spkFlatIdx S u j).val < m
              · simp only [hlt, ↓reduceIte, StateT.run_pure, mem_support_pure_iff,
                  Prod.mk.injEq] at hK
                rcases hK with ⟨hpair, rfl⟩
                have hlen := hfVal (spkFlatIdx S u j)
                rw [← hpair] at hlen
                exact ⟨hlen, Or.inr rfl⟩
              · by_cases heq : (spkFlatIdx S u j).val = m
                · simp only [hlt, ↓reduceIte] at hK
                  simp only [heq, beq_self_eq_true, ↓reduceIte] at hK
                  have hfin : spkFlatIdx S u j = ⟨m, hm⟩ := Fin.ext heq
                  have hUnused : used st ⟨m, hm⟩ = false := by
                    unfold used
                    rw [← hfin, spkBundles_any_flat_iff hInv u j]
                    exact hAny
                  have hNone : slot = none := hSlotNone hUnused
                  subst hNone
                  simp only [getSlot_run_none, mem_support_bind_iff, mem_support_pure_iff,
                    Prod.mk.injEq] at hK
                  rcases hK with ⟨pair, hpairMem, hpairEq, _⟩
                  have hlen := hSampVal pair hpairMem
                  rw [← hpairEq] at hlen
                  exact ⟨hlen, Or.inl heq⟩
                · simp only [hlt, ↓reduceIte, beq_false_of_ne heq, Bool.false_eq_true,
                    StateT.run_monadLift, monadLift_self, mem_support_bind_iff,
                    mem_support_pure_iff, Prod.mk.injEq] at hK
                  rcases hK with ⟨pair, hpairMem, hpairEq, rfl⟩
                  have hlen := hSampVal pair hpairMem
                  rw [← hpairEq] at hlen
                  exact ⟨hlen, Or.inr rfl⟩
            refine ⟨?_, ?_⟩
            · intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | he
              · exact ⟨u.isLt, j.isLt, hK'.1⟩
              · exact hInv e he
            · intro huNew
              unfold used at huNew
              simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at huNew
              rcases hK'.2 with heq | rfl
              · exact absurd heq huNew.1
              · exact hSlotNone huNew.2
        · simp only [hAny, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hy
          rcases hy with rfl; exact ⟨hInv, hSlotNone⟩
      | _ => exact hNonGen (.inr _) y hy

/-- Single-slot initiator step for pre-sampling `ekSks` coordinate `m`. -/
private def ekSlotInitiate (S : Setup) (P : Primitives)
    (m : ℕ) (ekSks : Fin S.N_send_tot → Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) :
    StateT (KeyIndState S) (SlotM Bytes) KeyIndResponse :=
  fun st =>
    if st.sessions.any (fun e => e.sid == sid) then
      pure (.noneResp, st)
    else
      match st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => pure (.noneResp, st)
      | some (_, uEntry) =>
        if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
          pure (.noneResp, st)
        else
          let sigPkB := resolveSigPk P st.principals bundle.ikB
          if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
               P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
            pure (.noneResp, st)
          else
            (liftM sampleCoins32) >>= fun coins =>
            match P.kemEncaps bundle.pqspkB coins with
            | none => pure (.noneResp, st)
            | some (ss, kemCt) =>
              (if sSlot.val < m then pure (ekSks sSlot)
               else if sSlot.val == m then getSlot sampleScalar32
               else liftM sampleScalar32) >>= fun ekASk =>
              liftM (finishInitiate S P sid uEntry bundle ekASk ss kemCt st)

private def ekSlotImpl (S : Setup) (P : Primitives)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (m : ℕ) (ekSks : Fin S.N_send_tot → Bytes)
    (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S) (SlotM Bytes)) :=
  fun q =>
    match q with
    | .inr (.initiateOPK u i bundle) =>
      fun st =>
        if bundle.opkB?.isNone then pure (.noneResp, st)
        else (ekSlotInitiate S P m ekSks (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle).run st
    | .inr (.initiateNoOPK u i bundle) =>
      fun st =>
        if bundle.opkB?.isSome then pure (.noneResp, st)
        else (ekSlotInitiate S P m ekSks (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle).run st
    | q =>
      liftToSlot (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        stagedImpl S P S.N_spk_tot kemKeys m ekSks 0 kemCoins) q)

private theorem ekSlotInitiate_run (S : Setup) (P : Primitives)
    (m : ℕ) (ekSks : Fin S.N_send_tot → Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    (ekSlotInitiate S P m ekSks sid u sSlot bundle).run st =
      if st.sessions.any (fun e => e.sid == sid) then
        pure (.noneResp, st)
      else
        match st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => pure (.noneResp, st)
        | some (_, uEntry) =>
          if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
            pure (.noneResp, st)
          else
            let sigPkB := resolveSigPk P st.principals bundle.ikB
            if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
                 P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
              pure (.noneResp, st)
            else
              (liftM sampleCoins32) >>= fun coins =>
              match P.kemEncaps bundle.pqspkB coins with
              | none => pure (.noneResp, st)
              | some (ss, kemCt) =>
                (if sSlot.val < m then pure (ekSks sSlot)
                 else if sSlot.val == m then getSlot sampleScalar32
                 else liftM sampleScalar32) >>= fun ekASk =>
                liftM (finishInitiate S P sid uEntry bundle ekASk ss kemCt st) := rfl

private theorem ekSlotImpl_initiateOPK_run (S : Setup) (P : Primitives)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (m : ℕ) (ekSks : Fin S.N_send_tot → Bytes)
    (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    (ekSlotImpl S P kemKeys m ekSks kemCoins (.inr (.initiateOPK u i bundle))).run st =
      if bundle.opkB?.isNone then pure (.noneResp, st)
      else (ekSlotInitiate S P m ekSks (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle).run st := rfl

private theorem ekSlotImpl_initiateNoOPK_run (S : Setup) (P : Primitives)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (m : ℕ) (ekSks : Fin S.N_send_tot → Bytes)
    (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    (ekSlotImpl S P kemKeys m ekSks kemCoins (.inr (.initiateNoOPK u i bundle))).run st =
      if bundle.opkB?.isSome then pure (.noneResp, st)
      else (ekSlotInitiate S P m ekSks (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle).run st := rfl

private theorem slotComp_ekSlotInitiate (S : Setup) (P : Primitives)
    (m : ℕ) (ekSks : Fin S.N_send_tot → Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    SlotComp sampleScalar32 ((ekSlotInitiate S P m ekSks sid u sSlot bundle).run st) := by
  rw [ekSlotInitiate_run]
  refine SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ => ?_
  cases st.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact SlotComp.pure _ _
  | some _ =>
    refine SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ =>
      SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ =>
        (SlotComp.liftComp _ _).bind fun coins => ?_
    cases P.kemEncaps bundle.pqspkB coins with
    | none => exact SlotComp.pure _ _
    | some _ =>
      refine SlotComp.bind ?_ fun _ => SlotComp.liftComp _ _
      refine SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ =>
        SlotComp.ite _ (fun _ => SlotComp.getSlot _) fun _ => SlotComp.liftComp _ _

private theorem ekSlotInitiate_eager {S : Setup} (P : Primitives)
    (m : ℕ) (hm : m < S.N_send_tot) (f : Fin S.N_send_tot → Bytes) (x : Bytes)
    (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    ((ekSlotInitiate S P m f sid u sSlot bundle).run st).run (some x) =ᵈ
      (fun p => (p, some x)) <$>
        ((stagedInitiate S P (m + 1) (Function.update f ⟨m, hm⟩ x) 0 kemCoins sid u sSlot bundle).run st) := by
  rw [ekSlotInitiate_run, stagedInitiate_run]
  cases st.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp
    | some pr =>
      cases koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases (P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.not_lt_zero]
          have hfb :
              (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
                | some _ => sampleCoins32
                | none => sampleCoins32) = sampleCoins32 := by
            cases findHonestBundleIdx S st.spkBundles bundle.pqspkB <;> rfl
          rw [hfb]
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind,
            bind_assoc, pure_bind]
          apply evalDistEq_of_eq; refine bind_congr fun coins => ?_
          cases P.kemEncaps bundle.pqspkB coins with
          | none => simp
          | some pair =>
            have hcmp :
                (if sSlot.val < m then pure (f sSlot)
                 else if (sSlot.val == m) = true then getSlot sampleScalar32
                 else liftM sampleScalar32).run (some x) =
                ((if sSlot.val < m + 1 then pure (Function.update f ⟨m, hm⟩ x sSlot)
                  else sampleScalar32) >>= fun ek => pure (ek, some x)) := by
              by_cases hlt : sSlot.val < m
              · have hlt' : sSlot.val < m + 1 := Nat.lt_succ_of_lt hlt
                have hne : sSlot ≠ ⟨m, hm⟩ := fun h => by
                  have hval := congrArg Fin.val h; dsimp at hval; omega
                simp [hlt, hlt', Function.update, hne]
              · by_cases heq : sSlot.val = m
                · have hfin : sSlot = ⟨m, hm⟩ := Fin.ext heq
                  simp [hfin, getSlot_run_some]
                · have hlt' : ¬ (sSlot.val < m + 1) := by omega
                  simp [hlt, heq, hlt']
            rw [StateT.run_bind, hcmp]
            simp only [StateT.run_monadLift, monadLift_self, map_eq_bind_pure_comp, bind_assoc,
              pure_bind, Function.comp_def]
  · simp

private theorem ekSlotInitiate_lazy {S : Setup} (P : Primitives)
    (m : ℕ) (hm : m < S.N_send_tot) (f : Fin S.N_send_tot → Bytes)
    (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (hSid : sendSlotIdx sid = some sSlot) (bundle : PreKeyBundleInput)
    (st : KeyIndState S) (slot : Option Bytes)
    (hSlotNone : st.sessions.any (fun e => sendSlotIdx e.sid == some ⟨m, hm⟩) = false → slot = none) :
    Prod.fst <$> (((ekSlotInitiate S P m f sid u sSlot bundle).run st).run slot) =ᵈ
      (stagedInitiate S P m f 0 kemCoins sid u sSlot bundle).run st ∧
    ∀ y ∈ support (((ekSlotInitiate S P m f sid u sSlot bundle).run st).run slot),
      y.1.2.spkBundles = st.spkBundles ∧
      (y.1.2.sessions.any (fun e => sendSlotIdx e.sid == some ⟨m, hm⟩) = false → y.2 = none) := by
  rw [ekSlotInitiate_run, stagedInitiate_run]
  cases hAny : st.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpr : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      refine ⟨by simp, fun y hy => ?_⟩
      simp only [StateT.run_pure, mem_support_pure_iff] at hy
      rcases hy with rfl; exact ⟨rfl, hSlotNone⟩
    | some pr =>
      cases koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
      · refine ⟨by simp, fun y hy => ?_⟩
        simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hy
        rcases hy with rfl; exact ⟨rfl, hSlotNone⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases (P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
        · refine ⟨by simp, fun y hy => ?_⟩
          simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hy
          rcases hy with rfl; exact ⟨rfl, hSlotNone⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.not_lt_zero]
          have hfb :
              (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
                | some _ => sampleCoins32
                | none => sampleCoins32) = sampleCoins32 := by
            cases findHonestBundleIdx S st.spkBundles bundle.pqspkB <;> rfl
          rw [hfb]
          constructor
          · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind,
              bind_assoc, pure_bind]
            apply evalDistEq_of_eq; refine bind_congr fun coins => ?_
            cases P.kemEncaps bundle.pqspkB coins with
            | none => simp
            | some pair =>
              by_cases hlt : sSlot.val < m
              · simp only [hlt, ↓reduceIte, pure_bind, fst_map_run_liftM]
              · by_cases heq : sSlot.val = m
                · have hfin : sSlot = ⟨m, hm⟩ := Fin.ext heq
                  have hUnused : st.sessions.any (fun e => sendSlotIdx e.sid == some ⟨m, hm⟩) = false := by
                    rw [← hfin, sessions_any_slot_iff st hSid]; exact hAny
                  have hNone : slot = none := hSlotNone hUnused
                  subst hNone
                  simp only [hlt, ↓reduceIte]
                  simp only [heq, beq_self_eq_true, ↓reduceIte, StateT.run_bind, getSlot_run_none,
                    map_bind, bind_assoc, pure_bind, fst_map_run_liftM]
                · simp only [hlt, ↓reduceIte, beq_false_of_ne heq, Bool.false_eq_true,
                    StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind, map_pure,
                    bind_assoc, pure_bind, bind_pure]
          · intro y hy
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
              mem_support_bind_iff] at hy
            rcases hy with ⟨coins, _, hy⟩
            cases hEnc : P.kemEncaps bundle.pqspkB coins with
            | none =>
              simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hy
              rcases hy with rfl; exact ⟨rfl, hSlotNone⟩
            | some pair =>
              simp only [hEnc, StateT.run_bind, mem_support_bind_iff] at hy
              rcases hy with ⟨⟨ekASk, slot1⟩, hEk, hFin⟩
              simp only [StateT.run_monadLift, monadLift_self, mem_support_bind_iff,
                mem_support_pure_iff] at hFin
              rcases hFin with ⟨p, hpFin, rfl⟩
              obtain ⟨hSpk, e₀, hSess, hSidEq⟩ := finishInitiate_state_props hpFin
              have hSlot1 : sSlot.val = m ∨ slot1 = slot := by
                by_cases hlt : sSlot.val < m
                · simp only [hlt, ↓reduceIte, StateT.run_pure, mem_support_pure_iff,
                    Prod.mk.injEq] at hEk
                  exact Or.inr hEk.2
                · by_cases heq : sSlot.val = m
                  · exact Or.inl heq
                  · simp only [hlt, ↓reduceIte, beq_false_of_ne heq, Bool.false_eq_true,
                      StateT.run_monadLift, monadLift_self, mem_support_bind_iff,
                      mem_support_pure_iff, Prod.mk.injEq] at hEk
                    rcases hEk with ⟨_, _, _, h1⟩; exact Or.inr h1
              refine ⟨hSpk, fun huNew => ?_⟩
              rw [hSess, List.any_cons, Bool.or_eq_false_iff, hSidEq, hSid] at huNew
              rcases hSlot1 with heq | rfl
              · have hfin : sSlot = ⟨m, hm⟩ := Fin.ext heq
                simp [hfin] at huNew
              · exact hSlotNone huNew.2
  · refine ⟨by simp, fun y hy => ?_⟩
    simp only [↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hy
    rcases hy with rfl; exact ⟨rfl, hSlotNone⟩

private theorem evalDist_stage_ekSks (S : Setup) (P : Primitives) (hKem : WellFormedKemδ P)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (hKemVal : ∀ b, (kemKeys b).1.length = kyberPkLen ∧ (kemKeys b).2.length = 3168)
    (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (A : KeyIndAdversary S) (secb : Bool)
    (g : Bool × KeyIndState S → ProbComp Bool) :
    𝒟[sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
        (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
            stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks 0 kemCoins)
          A.run).run (KeyIndState.empty S secb) >>= g] =
      𝒟[sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
        (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
            stagedImpl S P S.N_spk_tot kemKeys 0 ekSks 0 kemCoins)
          A.run).run (KeyIndState.empty S secb) >>= g] := by
  let PVal : Bytes → Prop := fun x => x.length = 32
  have hSampVal : ∀ x ∈ support sampleScalar32, PVal x :=
    fun _ hx => length_of_mem_support_sampleScalar32 hx
  let used : KeyIndState S → Fin S.N_send_tot → Bool :=
    fun st s => st.sessions.any (fun e => sendSlotIdx e.sid == some s)
  let stepWith : ℕ → (Fin S.N_send_tot → Bytes) →
      QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S) ProbComp) :=
    fun m f => (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
      stagedImpl S P S.N_spk_tot kemKeys m f 0 kemCoins
  refine evalDist_eagerVec_eq_lazy sampleScalar32 PVal hSampVal (BasicHndlInv S) used
    stepWith (fun m _ f => ekSlotImpl S P kemKeys m f kemCoins)
    ?_ ?_ ?_ ?_ ?_ A.run (KeyIndState.empty S secb) (basicHndlInv_empty S secb) g
    S.N_send_tot le_rfl
  · intro m _ f q st _
    rcases q with n | q
    · exact slotComp_liftToSlot _ _ _
    · cases q with
      | initiateOPK u i bundle =>
        exact SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ =>
          slotComp_ekSlotInitiate S P m f (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle st
      | initiateNoOPK u i bundle =>
        exact SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ =>
          slotComp_ekSlotInitiate S P m f (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle st
      | _ => exact slotComp_liftToSlot _ _ _
  · intro m hm f x q st _ _ _
    rcases q with n | q
    · simp only [ekSlotImpl, liftToSlot_run]; rfl
    · cases q with
      | initiateOPK u i bundle =>
        dsimp only [stepWith, QueryImpl.add_apply_inr]
        rw [ekSlotImpl_initiateOPK_run]
        simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
        cases bundle.opkB?.isNone
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ekSlotInitiate_eager P m hm f x kemCoins (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle st
        · simp
      | initiateNoOPK u i bundle =>
        dsimp only [stepWith, QueryImpl.add_apply_inr]
        rw [ekSlotImpl_initiateNoOPK_run]
        simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
        cases bundle.opkB?.isSome
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ekSlotInitiate_eager P m hm f x kemCoins (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle st
        · simp
      | _ =>
        have hstepEq :
            ∀ q', (∀ u i b, q' ≠ KeyIndQuery.initiateOPK u i b) →
              (∀ u i b, q' ≠ KeyIndQuery.initiateNoOPK u i b) →
              stagedImpl S P S.N_spk_tot kemKeys m f 0 kemCoins q' =
                stagedImpl S P S.N_spk_tot kemKeys (m + 1) (Function.update f ⟨m, hm⟩ x) 0 kemCoins q' := by
          intro q' h1 h2; cases q' <;> first | rfl | exact absurd rfl (h1 _ _ _) | exact absurd rfl (h2 _ _ _)
        simp only [ekSlotImpl, liftToSlot_run, stepWith, QueryImpl.add_apply_inr]
        rw [hstepEq _ (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h)]
  · intro m f q st _ hInv p hp
    exact (stagedImpl_step_invariants hKem S.N_spk_tot kemKeys hKemVal m f 0 kemCoins q st hInv p hp).1
  · intro m hm f q st slot _ _ hSlotNone
    rcases q with n | q
    · simp only [ekSlotImpl, fst_map_liftToSlot_run]; rfl
    · cases q with
      | initiateOPK u i bundle =>
        dsimp only [stepWith, QueryImpl.add_apply_inr]
        rw [ekSlotImpl_initiateOPK_run]
        simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
        cases bundle.opkB?.isNone
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (ekSlotInitiate_lazy P m hm f kemCoins (.sendOPK u i) u (sendOpkFlatIdx S u i) rfl
            bundle st slot hSlotNone).1
        · simp
      | initiateNoOPK u i bundle =>
        dsimp only [stepWith, QueryImpl.add_apply_inr]
        rw [ekSlotImpl_initiateNoOPK_run]
        simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
        cases bundle.opkB?.isSome
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (ekSlotInitiate_lazy P m hm f kemCoins (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) rfl
            bundle st slot hSlotNone).1
        · simp
      | _ => simp only [ekSlotImpl, fst_map_liftToSlot_run]; rfl
  · intro m hm f q st slot _ hInv hSlotNone y hy
    have hNonInit : ∀ (q0 : ℕ ⊕ KeyIndQuery S)
        (y0 : ((unifSpec + keyIndSpec S).Range q0 × KeyIndState S) × Option Bytes),
        y0 ∈ support (((liftToSlot (stepWith m f q0)).run st).run slot) →
          BasicHndlInv S y0.1.2 ∧ (used y0.1.2 ⟨m, hm⟩ = false → y0.2 = none) := by
      intro q0 y0 hy0
      rw [liftToSlot_run, map_eq_bind_pure_comp, mem_support_bind_iff] at hy0
      rcases hy0 with ⟨p, hp, heq⟩
      simp only [Function.comp_def, mem_support_pure_iff] at heq
      subst heq
      obtain ⟨hInv', _, hSessMono⟩ :=
        stagedImpl_step_invariants hKem S.N_spk_tot kemKeys hKemVal m f 0 kemCoins q0 st hInv p hp
      refine ⟨hInv', fun huNew => hSlotNone ?_⟩
      by_contra hTrue
      have hT : used st ⟨m, hm⟩ = true := Bool.eq_true_of_not_eq_false hTrue
      unfold used at hT huNew
      rw [List.any_eq_true] at hT
      rcases hT with ⟨e, heMem, hePred⟩
      obtain ⟨e', he'Mem, he'Eq⟩ := hSessMono e heMem
      have hNewT : p.2.sessions.any (fun e => sendSlotIdx e.sid == some ⟨m, hm⟩) = true := by
        rw [List.any_eq_true]
        refine ⟨e', he'Mem, ?_⟩
        rw [he'Eq]; exact hePred
      rw [huNew] at hNewT
      exact Bool.false_ne_true hNewT
    rcases q with n | q
    · exact hNonInit (.inl n) y hy
    · cases q with
      | initiateOPK u i bundle =>
        rw [ekSlotImpl_initiateOPK_run] at hy
        cases hNone : bundle.opkB?.isNone
        · simp only [hNone, Bool.false_eq_true, ↓reduceIte] at hy
          obtain ⟨hSpk, hMon⟩ := (ekSlotInitiate_lazy P m hm f kemCoins (.sendOPK u i) u
            (sendOpkFlatIdx S u i) rfl bundle st slot hSlotNone).2 y hy
          exact ⟨fun e he => hInv e (hSpk ▸ he), hMon⟩
        · simp only [hNone, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hy
          rcases hy with rfl; exact ⟨hInv, hSlotNone⟩
      | initiateNoOPK u i bundle =>
        rw [ekSlotImpl_initiateNoOPK_run] at hy
        cases hSome : bundle.opkB?.isSome
        · simp only [hSome, Bool.false_eq_true, ↓reduceIte] at hy
          obtain ⟨hSpk, hMon⟩ := (ekSlotInitiate_lazy P m hm f kemCoins (.sendNoOPK u i) u
            (sendNoOpkFlatIdx S u i) rfl bundle st slot hSlotNone).2 y hy
          exact ⟨fun e he => hInv e (hSpk ▸ he), hMon⟩
        · simp only [hSome, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hy
          rcases hy with rfl; exact ⟨hInv, hSlotNone⟩
      | _ => exact hNonInit (.inr _) y hy

/-- Single-slot initiator step for pre-sampling honest-bundle `kemCoins` coordinate `m`. -/
private def coinsSlotInitiate (S : Setup) (P : Primitives)
    (ekSks : Fin S.N_send_tot → Bytes)
    (m : ℕ) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) :
    StateT (KeyIndState S) (SlotM Bytes) KeyIndResponse :=
  fun st =>
    if st.sessions.any (fun e => e.sid == sid) then
      pure (.noneResp, st)
    else
      match st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => pure (.noneResp, st)
      | some (_, uEntry) =>
        if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
          pure (.noneResp, st)
        else
          let sigPkB := resolveSigPk P st.principals bundle.ikB
          if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
               P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
            pure (.noneResp, st)
          else
            (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
              | some b =>
                let idx := pairFlatIdx S b sSlot
                if idx.val < m then pure (kemCoins idx)
                else if idx.val == m then getSlot sampleCoins32
                else liftM sampleCoins32
              | none => liftM sampleCoins32) >>= fun coins =>
            match P.kemEncaps bundle.pqspkB coins with
            | none => pure (.noneResp, st)
            | some (ss, kemCt) =>
              liftM (finishInitiate S P sid uEntry bundle (ekSks sSlot) ss kemCt st)

private def coinsSlotImpl (S : Setup) (P : Primitives)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks : Fin S.N_send_tot → Bytes)
    (m : ℕ) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S) (SlotM Bytes)) :=
  fun q =>
    match q with
    | .inr (.initiateOPK u i bundle) =>
      fun st =>
        if bundle.opkB?.isNone then pure (.noneResp, st)
        else (coinsSlotInitiate S P ekSks m kemCoins (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle).run st
    | .inr (.initiateNoOPK u i bundle) =>
      fun st =>
        if bundle.opkB?.isSome then pure (.noneResp, st)
        else (coinsSlotInitiate S P ekSks m kemCoins (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle).run st
    | q =>
      liftToSlot (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks m kemCoins) q)

private theorem coinsSlotInitiate_run (S : Setup) (P : Primitives)
    (ekSks : Fin S.N_send_tot → Bytes)
    (m : ℕ) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    (coinsSlotInitiate S P ekSks m kemCoins sid u sSlot bundle).run st =
      if st.sessions.any (fun e => e.sid == sid) then
        pure (.noneResp, st)
      else
        match st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => pure (.noneResp, st)
        | some (_, uEntry) =>
          if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
            pure (.noneResp, st)
          else
            let sigPkB := resolveSigPk P st.principals bundle.ikB
            if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
                 P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
              pure (.noneResp, st)
            else
              (match findHonestBundleIdx S st.spkBundles bundle.pqspkB with
                | some b =>
                  let idx := pairFlatIdx S b sSlot
                  if idx.val < m then pure (kemCoins idx)
                  else if idx.val == m then getSlot sampleCoins32
                  else liftM sampleCoins32
                | none => liftM sampleCoins32) >>= fun coins =>
              match P.kemEncaps bundle.pqspkB coins with
              | none => pure (.noneResp, st)
              | some (ss, kemCt) =>
                liftM (finishInitiate S P sid uEntry bundle (ekSks sSlot) ss kemCt st) := rfl

private theorem coinsSlotImpl_initiateOPK_run (S : Setup) (P : Primitives)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks : Fin S.N_send_tot → Bytes)
    (m : ℕ) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    (coinsSlotImpl S P kemKeys ekSks m kemCoins (.inr (.initiateOPK u i bundle))).run st =
      if bundle.opkB?.isNone then pure (.noneResp, st)
      else (coinsSlotInitiate S P ekSks m kemCoins (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle).run st := rfl

private theorem coinsSlotImpl_initiateNoOPK_run (S : Setup) (P : Primitives)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekSks : Fin S.N_send_tot → Bytes)
    (m : ℕ) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    (coinsSlotImpl S P kemKeys ekSks m kemCoins (.inr (.initiateNoOPK u i bundle))).run st =
      if bundle.opkB?.isSome then pure (.noneResp, st)
      else (coinsSlotInitiate S P ekSks m kemCoins (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle).run st := rfl

private theorem slotComp_coinsSlotInitiate (S : Setup) (P : Primitives)
    (ekSks : Fin S.N_send_tot → Bytes)
    (m : ℕ) (kemCoins : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    SlotComp sampleCoins32 ((coinsSlotInitiate S P ekSks m kemCoins sid u sSlot bundle).run st) := by
  rw [coinsSlotInitiate_run]
  refine SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ => ?_
  cases st.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact SlotComp.pure _ _
  | some _ =>
    refine SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ =>
      SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ =>
        SlotComp.bind ?_ fun coins => ?_
    · cases findHonestBundleIdx S st.spkBundles bundle.pqspkB with
      | none => exact SlotComp.liftComp _ _
      | some b =>
        refine SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ =>
          SlotComp.ite _ (fun _ => SlotComp.getSlot _) fun _ => SlotComp.liftComp _ _
    · cases P.kemEncaps bundle.pqspkB coins with
      | none => exact SlotComp.pure _ _
      | some _ => exact SlotComp.liftComp _ _

private theorem coinsSlotInitiate_eager {S : Setup} (P : Primitives)
    (ekSks : Fin S.N_send_tot → Bytes)
    (m : ℕ) (hm : m < S.N_spk_tot * S.N_send_tot)
    (f : Fin (S.N_spk_tot * S.N_send_tot) → Bytes) (x : Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    ((coinsSlotInitiate S P ekSks m f sid u sSlot bundle).run st).run (some x) =ᵈ
      (fun p => (p, some x)) <$>
        ((stagedInitiate S P S.N_send_tot ekSks (m + 1) (Function.update f ⟨m, hm⟩ x)
            sid u sSlot bundle).run st) := by
  rw [coinsSlotInitiate_run, stagedInitiate_run]
  cases st.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp
    | some pr =>
      cases koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases (P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, sSlot.isLt]
          cases hfb : findHonestBundleIdx S st.spkBundles bundle.pqspkB with
          | none =>
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind,
              bind_assoc, pure_bind]
            apply evalDistEq_of_eq; refine bind_congr fun coins => ?_
            cases P.kemEncaps bundle.pqspkB coins with
            | none => simp
            | some _ =>
              simp only [StateT.run_monadLift, monadLift_self, map_eq_bind_pure_comp,
                Function.comp_def]
          | some b =>
            have hcmp :
                (if (pairFlatIdx S b sSlot).val < m then pure (f (pairFlatIdx S b sSlot))
                 else if ((pairFlatIdx S b sSlot).val == m) = true then getSlot sampleCoins32
                 else liftM sampleCoins32).run (some x) =
                ((if (pairFlatIdx S b sSlot).val < m + 1 then
                    pure (Function.update f ⟨m, hm⟩ x (pairFlatIdx S b sSlot))
                  else sampleCoins32) >>= fun c => pure (c, some x)) := by
              by_cases hlt : (pairFlatIdx S b sSlot).val < m
              · have hlt' : (pairFlatIdx S b sSlot).val < m + 1 := Nat.lt_succ_of_lt hlt
                have hne : pairFlatIdx S b sSlot ≠ ⟨m, hm⟩ := fun h => by
                  have hval := congrArg Fin.val h; dsimp at hval; omega
                simp [hlt, hlt', Function.update, hne]
              · by_cases heq : (pairFlatIdx S b sSlot).val = m
                · have hfin : pairFlatIdx S b sSlot = ⟨m, hm⟩ := Fin.ext heq
                  simp [hfin, getSlot_run_some]
                · have hlt' : ¬ ((pairFlatIdx S b sSlot).val < m + 1) := by omega
                  simp [hlt, heq, hlt']
            rw [StateT.run_bind, hcmp]
            simp only [map_bind, bind_assoc, pure_bind]
            apply evalDistEq_of_eq; refine bind_congr fun coins => ?_
            cases P.kemEncaps bundle.pqspkB coins with
            | none => simp
            | some _ =>
              simp only [StateT.run_monadLift, monadLift_self, map_eq_bind_pure_comp,
                Function.comp_def]
  · simp

private theorem coinsSlotInitiate_lazy {S : Setup} (P : Primitives) (hKem : WellFormedKemδ P)
    (ekSks : Fin S.N_send_tot → Bytes)
    (m : ℕ) (hm : m < S.N_spk_tot * S.N_send_tot)
    (f : Fin (S.N_spk_tot * S.N_send_tot) → Bytes)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (hSid : sendSlotIdx sid = some sSlot) (bundle : PreKeyBundleInput)
    (st : KeyIndState S) (hInv : BasicHndlInv S st) (slot : Option Bytes)
    (hSlotNone : st.sessions.any (fun e => sendSlotIdx e.sid == some (pairUnflat S ⟨m, hm⟩).2) = false →
      slot = none) :
    Prod.fst <$> (((coinsSlotInitiate S P ekSks m f sid u sSlot bundle).run st).run slot) =ᵈ
      (stagedInitiate S P S.N_send_tot ekSks m f sid u sSlot bundle).run st ∧
    ∀ y ∈ support (((coinsSlotInitiate S P ekSks m f sid u sSlot bundle).run st).run slot),
      y.1.2.spkBundles = st.spkBundles ∧
      (y.1.2.sessions.any (fun e => sendSlotIdx e.sid == some (pairUnflat S ⟨m, hm⟩).2) = false →
        y.2 = none) := by
  rw [coinsSlotInitiate_run, stagedInitiate_run]
  cases hAny : st.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpr : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      refine ⟨by simp, fun y hy => ?_⟩
      simp only [StateT.run_pure, mem_support_pure_iff] at hy
      rcases hy with rfl; exact ⟨rfl, hSlotNone⟩
    | some pr =>
      cases koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
      · refine ⟨by simp, fun y hy => ?_⟩
        simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hy
        rcases hy with rfl; exact ⟨rfl, hSlotNone⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases (P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
        · refine ⟨by simp, fun y hy => ?_⟩
          simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hy
          rcases hy with rfl; exact ⟨rfl, hSlotNone⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, sSlot.isLt]
          cases hfb : findHonestBundleIdx S st.spkBundles bundle.pqspkB with
          | none =>
            constructor
            · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, map_bind,
                bind_assoc, pure_bind]
              apply evalDistEq_of_eq; refine bind_congr fun coins => ?_
              cases P.kemEncaps bundle.pqspkB coins with
              | none => simp
              | some _ => exact fst_map_run_liftM _ _
            · intro y hy
              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
                pure_bind, mem_support_bind_iff] at hy
              rcases hy with ⟨coins, _, hy⟩
              cases hEnc : P.kemEncaps bundle.pqspkB coins with
              | none =>
                simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hy
                rcases hy with rfl; exact ⟨rfl, hSlotNone⟩
              | some _ =>
                simp only [hEnc, StateT.run_monadLift, monadLift_self, mem_support_bind_iff,
                  mem_support_pure_iff] at hy
                rcases hy with ⟨p, hpFin, rfl⟩
                obtain ⟨hSpk, e₀, hSess, _⟩ := finishInitiate_state_props hpFin
                refine ⟨hSpk, fun huNew => ?_⟩
                rw [hSess, List.any_cons, Bool.or_eq_false_iff] at huNew
                exact hSlotNone huNew.2
          | some b =>
            have hPkLen : bundle.pqspkB.length = kyberPkLen :=
              pqspkPk_len_of_findHonestBundleIdx hInv hfb
            constructor
            · simp only [StateT.run_bind, map_bind, pure_bind]
              have hcmp :
                  (if (pairFlatIdx S b sSlot).val < m then pure (f (pairFlatIdx S b sSlot))
                   else if ((pairFlatIdx S b sSlot).val == m) = true then getSlot sampleCoins32
                   else liftM sampleCoins32).run slot =
                  (if (pairFlatIdx S b sSlot).val < m then pure (f (pairFlatIdx S b sSlot), slot)
                   else if (pairFlatIdx S b sSlot).val = m then
                     sampleCoins32 >>= fun c => pure (c, some c)
                   else sampleCoins32 >>= fun c => pure (c, slot)) := by
                by_cases hlt : (pairFlatIdx S b sSlot).val < m
                · simp [hlt]
                · by_cases heq : (pairFlatIdx S b sSlot).val = m
                  · have hfin : pairFlatIdx S b sSlot = ⟨m, hm⟩ := Fin.ext heq
                    have hsEq : (pairUnflat S ⟨m, hm⟩).2 = sSlot := by
                      rw [← hfin, pairUnflat_pairFlatIdx]
                    have hUnused : st.sessions.any (fun e => sendSlotIdx e.sid == some (pairUnflat S ⟨m, hm⟩).2) = false := by
                      rw [hsEq, sessions_any_slot_iff st hSid]; exact hAny
                    have hNone : slot = none := hSlotNone hUnused
                    subst hNone
                    simp [heq, getSlot_run_none]
                  · simp [hlt, heq, beq_false_of_ne heq]
              rw [hcmp]
              by_cases hlt : (pairFlatIdx S b sSlot).val < m
              · simp only [hlt, ↓reduceIte, pure_bind]
                cases P.kemEncaps bundle.pqspkB (f (pairFlatIdx S b sSlot)) with
                | none => simp
                | some _ => exact evalDistEq_of_eq (fst_map_run_liftM _ _)
              · by_cases heq : (pairFlatIdx S b sSlot).val = m
                · simp only [hlt, ↓reduceIte]
                  simp only [heq, ↓reduceIte, bind_assoc, pure_bind]
                  apply evalDistEq_of_eq; refine bind_congr fun coins => ?_
                  cases P.kemEncaps bundle.pqspkB coins with
                  | none => simp
                  | some _ => exact fst_map_run_liftM _ _
                · simp only [hlt, heq, ↓reduceIte, bind_assoc, pure_bind]
                  apply evalDistEq_of_eq; refine bind_congr fun coins => ?_
                  cases P.kemEncaps bundle.pqspkB coins with
                  | none => simp
                  | some _ => exact fst_map_run_liftM _ _
            · intro y hy
              simp only [StateT.run_bind, mem_support_bind_iff] at hy
              rcases hy with ⟨⟨coins, slot1⟩, hC, hy⟩
              have hC' : ((pairFlatIdx S b sSlot).val = m ∧ coins.length = 32) ∨ slot1 = slot := by
                by_cases hlt : (pairFlatIdx S b sSlot).val < m
                · simp only [hlt, ↓reduceIte, StateT.run_pure, mem_support_pure_iff,
                    Prod.mk.injEq] at hC
                  exact Or.inr hC.2
                · by_cases heq : (pairFlatIdx S b sSlot).val = m
                  · have hfin : pairFlatIdx S b sSlot = ⟨m, hm⟩ := Fin.ext heq
                    have hsEq : (pairUnflat S ⟨m, hm⟩).2 = sSlot := by
                      rw [← hfin, pairUnflat_pairFlatIdx]
                    have hUnused : st.sessions.any (fun e => sendSlotIdx e.sid == some (pairUnflat S ⟨m, hm⟩).2) = false := by
                      rw [hsEq, sessions_any_slot_iff st hSid]; exact hAny
                    have hNone : slot = none := hSlotNone hUnused
                    subst hNone
                    simp only [hlt, ↓reduceIte] at hC
                    simp only [heq, beq_self_eq_true, ↓reduceIte, getSlot_run_none,
                      mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at hC
                    rcases hC with ⟨c, hcMem, rfl, _⟩
                    exact Or.inl ⟨heq, length_of_mem_support_sampleCoins32 hcMem⟩
                  · simp only [hlt, ↓reduceIte, beq_false_of_ne heq, Bool.false_eq_true,
                      StateT.run_monadLift, monadLift_self, mem_support_bind_iff,
                      mem_support_pure_iff, Prod.mk.injEq] at hC
                    rcases hC with ⟨_, _, _, h1⟩; exact Or.inr h1
              cases hEnc : P.kemEncaps bundle.pqspkB coins with
              | none =>
                simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hy
                rcases hy with rfl
                rcases hC' with ⟨_, hcLen⟩ | rfl
                · have hSome := hKem.kemEncaps_isSome bundle.pqspkB coins
                    (by simpa [kyberPkLen] using hPkLen) hcLen
                  simp [hEnc] at hSome
                · exact ⟨rfl, hSlotNone⟩
              | some _ =>
                simp only [hEnc, StateT.run_monadLift, monadLift_self, mem_support_bind_iff,
                  mem_support_pure_iff] at hy
                rcases hy with ⟨p, hpFin, rfl⟩
                obtain ⟨hSpk, e₀, hSess, hSidEq⟩ := finishInitiate_state_props hpFin
                refine ⟨hSpk, fun huNew => ?_⟩
                rw [hSess, List.any_cons, Bool.or_eq_false_iff, hSidEq, hSid] at huNew
                rcases hC' with ⟨heq, _⟩ | rfl
                · have hfin : pairFlatIdx S b sSlot = ⟨m, hm⟩ := Fin.ext heq
                  have hsEq : (pairUnflat S ⟨m, hm⟩).2 = sSlot := by
                    rw [← hfin, pairUnflat_pairFlatIdx]
                  rw [hsEq] at huNew; simp at huNew
                · exact hSlotNone huNew.2
  · refine ⟨by simp, fun y hy => ?_⟩
    simp only [↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hy
    rcases hy with rfl; exact ⟨rfl, hSlotNone⟩

private theorem evalDist_stage_kemCoins (S : Setup) (P : Primitives) (hKem : WellFormedKemδ P)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (hKemVal : ∀ b, (kemKeys b).1.length = kyberPkLen ∧ (kemKeys b).2.length = 3168)
    (ekSks : Fin S.N_send_tot → Bytes)
    (A : KeyIndAdversary S) (secb : Bool)
    (g : Bool × KeyIndState S → ProbComp Bool) :
    𝒟[sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
        (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
            stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks
              (S.N_spk_tot * S.N_send_tot) kemCoins)
          A.run).run (KeyIndState.empty S secb) >>= g] =
      𝒟[sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
        (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
            stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks 0 kemCoins)
          A.run).run (KeyIndState.empty S secb) >>= g] := by
  let PVal : Bytes → Prop := fun x => x.length = 32
  have hSampVal : ∀ x ∈ support sampleCoins32, PVal x :=
    fun _ hx => length_of_mem_support_sampleCoins32 hx
  let used : KeyIndState S → Fin (S.N_spk_tot * S.N_send_tot) → Bool :=
    fun st idx => st.sessions.any (fun e => sendSlotIdx e.sid == some (pairUnflat S idx).2)
  let stepWith : ℕ → (Fin (S.N_spk_tot * S.N_send_tot) → Bytes) →
      QueryImpl (unifSpec + keyIndSpec S) (StateT (KeyIndState S) ProbComp) :=
    fun m f => (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
      stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks m f
  refine evalDist_eagerVec_eq_lazy sampleCoins32 PVal hSampVal (BasicHndlInv S) used
    stepWith (fun m _ f => coinsSlotImpl S P kemKeys ekSks m f)
    ?_ ?_ ?_ ?_ ?_ A.run (KeyIndState.empty S secb) (basicHndlInv_empty S secb) g
    (S.N_spk_tot * S.N_send_tot) le_rfl
  · intro m _ f q st _
    rcases q with n | q
    · exact slotComp_liftToSlot _ _ _
    · cases q with
      | initiateOPK u i bundle =>
        exact SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ =>
          slotComp_coinsSlotInitiate S P ekSks m f (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle st
      | initiateNoOPK u i bundle =>
        exact SlotComp.ite _ (fun _ => SlotComp.pure _ _) fun _ =>
          slotComp_coinsSlotInitiate S P ekSks m f (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle st
      | _ => exact slotComp_liftToSlot _ _ _
  · intro m hm f x q st _ _ _
    rcases q with n | q
    · simp only [coinsSlotImpl, liftToSlot_run]; rfl
    · cases q with
      | initiateOPK u i bundle =>
        dsimp only [stepWith, QueryImpl.add_apply_inr]
        rw [coinsSlotImpl_initiateOPK_run]
        simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
        cases bundle.opkB?.isNone
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact coinsSlotInitiate_eager P ekSks m hm f x (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle st
        · simp
      | initiateNoOPK u i bundle =>
        dsimp only [stepWith, QueryImpl.add_apply_inr]
        rw [coinsSlotImpl_initiateNoOPK_run]
        simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
        cases bundle.opkB?.isSome
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact coinsSlotInitiate_eager P ekSks m hm f x (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle st
        · simp
      | _ =>
        have hstepEq :
            ∀ q', (∀ u i b, q' ≠ KeyIndQuery.initiateOPK u i b) →
              (∀ u i b, q' ≠ KeyIndQuery.initiateNoOPK u i b) →
              stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks m f q' =
                stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks
                  (m + 1) (Function.update f ⟨m, hm⟩ x) q' := by
          intro q' h1 h2; cases q' <;> first | rfl | exact absurd rfl (h1 _ _ _) | exact absurd rfl (h2 _ _ _)
        simp only [coinsSlotImpl, liftToSlot_run, stepWith, QueryImpl.add_apply_inr]
        rw [hstepEq _ (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h)]
  · intro m f q st _ hInv p hp
    exact (stagedImpl_step_invariants hKem S.N_spk_tot kemKeys hKemVal S.N_send_tot ekSks m f q st hInv p hp).1
  · intro m hm f q st slot _ hInv hSlotNone
    rcases q with n | q
    · simp only [coinsSlotImpl, fst_map_liftToSlot_run]; rfl
    · cases q with
      | initiateOPK u i bundle =>
        dsimp only [stepWith, QueryImpl.add_apply_inr]
        rw [coinsSlotImpl_initiateOPK_run]
        simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
        cases bundle.opkB?.isNone
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (coinsSlotInitiate_lazy P hKem ekSks m hm f (.sendOPK u i) u (sendOpkFlatIdx S u i) rfl
            bundle st hInv slot hSlotNone).1
        · simp
      | initiateNoOPK u i bundle =>
        dsimp only [stepWith, QueryImpl.add_apply_inr]
        rw [coinsSlotImpl_initiateNoOPK_run]
        simp only [stagedImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
        cases bundle.opkB?.isSome
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (coinsSlotInitiate_lazy P hKem ekSks m hm f (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) rfl
            bundle st hInv slot hSlotNone).1
        · simp
      | _ => simp only [coinsSlotImpl, fst_map_liftToSlot_run]; rfl
  · intro m hm f q st slot _ hInv hSlotNone y hy
    have hNonInit : ∀ (q0 : ℕ ⊕ KeyIndQuery S)
        (y0 : ((unifSpec + keyIndSpec S).Range q0 × KeyIndState S) × Option Bytes),
        y0 ∈ support (((liftToSlot (stepWith m f q0)).run st).run slot) →
          BasicHndlInv S y0.1.2 ∧ (used y0.1.2 ⟨m, hm⟩ = false → y0.2 = none) := by
      intro q0 y0 hy0
      rw [liftToSlot_run, map_eq_bind_pure_comp, mem_support_bind_iff] at hy0
      rcases hy0 with ⟨p, hp, heq⟩
      simp only [Function.comp_def, mem_support_pure_iff] at heq
      subst heq
      obtain ⟨hInv', _, hSessMono⟩ :=
        stagedImpl_step_invariants hKem S.N_spk_tot kemKeys hKemVal S.N_send_tot ekSks m f q0 st hInv p hp
      refine ⟨hInv', fun huNew => hSlotNone ?_⟩
      by_contra hTrue
      have hT : used st ⟨m, hm⟩ = true := Bool.eq_true_of_not_eq_false hTrue
      unfold used at hT huNew
      rw [List.any_eq_true] at hT
      rcases hT with ⟨e, heMem, hePred⟩
      obtain ⟨e', he'Mem, he'Eq⟩ := hSessMono e heMem
      have hNewT : p.2.sessions.any (fun e => sendSlotIdx e.sid == some (pairUnflat S ⟨m, hm⟩).2) = true := by
        rw [List.any_eq_true]
        refine ⟨e', he'Mem, ?_⟩
        rw [he'Eq]; exact hePred
      rw [huNew] at hNewT
      exact Bool.false_ne_true hNewT
    rcases q with n | q
    · exact hNonInit (.inl n) y hy
    · cases q with
      | initiateOPK u i bundle =>
        rw [coinsSlotImpl_initiateOPK_run] at hy
        cases hNone : bundle.opkB?.isNone
        · simp only [hNone, Bool.false_eq_true, ↓reduceIte] at hy
          obtain ⟨hSpk, hMon⟩ := (coinsSlotInitiate_lazy P hKem ekSks m hm f (.sendOPK u i) u
            (sendOpkFlatIdx S u i) rfl bundle st hInv slot hSlotNone).2 y hy
          exact ⟨fun e he => hInv e (hSpk ▸ he), hMon⟩
        · simp only [hNone, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hy
          rcases hy with rfl; exact ⟨hInv, hSlotNone⟩
      | initiateNoOPK u i bundle =>
        rw [coinsSlotImpl_initiateNoOPK_run] at hy
        cases hSome : bundle.opkB?.isSome
        · simp only [hSome, Bool.false_eq_true, ↓reduceIte] at hy
          obtain ⟨hSpk, hMon⟩ := (coinsSlotInitiate_lazy P hKem ekSks m hm f (.sendNoOPK u i) u
            (sendNoOpkFlatIdx S u i) rfl bundle st hInv slot hSlotNone).2 y hy
          exact ⟨fun e he => hInv e (hSpk ▸ he), hMon⟩
        · simp only [hSome, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hy
          rcases hy with rfl; exact ⟨hInv, hSlotNone⟩
      | _ => exact hNonInit (.inr _) y hy

/-! ## 5. Step A4: Full eager-table equivalence `pqxdhKeyInd1KeyHndlExp =ᵈ hndlKemHybridExpCore 0` -/

private theorem stagedFull_eq_hndlKemHybridImpl0 (S : Setup) (P : Primitives) (tbl : HndlTables S) :
    stagedImpl S P S.N_spk_tot tbl.kemKeys S.N_send_tot tbl.ekSks
      (S.N_spk_tot * S.N_send_tot) tbl.kemCoins =
    hndlKemHybridImpl S P 0 tbl := by
  funext q
  cases q with
  | genSPK u j =>
    ext st
    change (stagedImpl S P S.N_spk_tot tbl.kemKeys S.N_send_tot tbl.ekSks
      (S.N_spk_tot * S.N_send_tot) tbl.kemCoins (.genSPK u j)).run st =
      (hndlKemHybridImpl S P 0 tbl (.genSPK u j)).run st
    rw [stagedImpl_genSPK_run]
    simp only [hndlKemHybridImpl, StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
    cases st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [StateT.run_pure]
      | some _ =>
        simp only [(spkFlatIdx S u j).isLt, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    · simp only [↓reduceIte, StateT.run_pure]
  | initiateOPK u i bundle =>
    ext st
    change (stagedImpl S P S.N_spk_tot tbl.kemKeys S.N_send_tot tbl.ekSks
      (S.N_spk_tot * S.N_send_tot) tbl.kemCoins (.initiateOPK u i bundle)).run st =
      (hndlKemHybridImpl S P 0 tbl (.initiateOPK u i bundle)).run st
    simp only [stagedImpl, hndlKemHybridImpl, StateT.run_bind, StateT.run_get, pure_bind,
      stateT_run_ite]
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [stagedInitiate_run]
      unfold hndlKemHybridInitiate
      simp only [StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
      cases st.sessions.any (fun e => e.sid == .sendOPK u i)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp only [StateT.run_pure]
        | some pr =>
          simp only [stateT_run_ite]
          cases koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases (P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
                P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
            · simp
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                (sendOpkFlatIdx S u i).isLt, Nat.not_lt_zero, pure_bind]
              cases findHonestBundleIdx S st.spkBundles bundle.pqspkB with
              | none =>
                dsimp only
                simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
                  pure_bind]
                refine bind_congr fun coins => ?_
                cases P.kemEncaps bundle.pqspkB coins with
                | none => simp only [StateT.run_pure]
                | some p =>
                  exact (finishInitiate_eq_stateT (.sendOPK u i) pr.2 bundle
                    (tbl.ekSks (sendOpkFlatIdx S u i)) p.1 p.2 st).symm
              | some b =>
                dsimp only
                simp only [(pairFlatIdx S b (sendOpkFlatIdx S u i)).isLt, ↓reduceIte, pure_bind]
                cases P.kemEncaps bundle.pqspkB (tbl.kemCoins (pairFlatIdx S b (sendOpkFlatIdx S u i))) with
                | none => simp only [StateT.run_pure]
                | some p =>
                  exact (finishInitiate_eq_stateT (.sendOPK u i) pr.2 bundle
                    (tbl.ekSks (sendOpkFlatIdx S u i)) p.1 p.2 st).symm
      · simp only [↓reduceIte, StateT.run_pure]
    · simp only [↓reduceIte]
  | initiateNoOPK u i bundle =>
    ext st
    change (stagedImpl S P S.N_spk_tot tbl.kemKeys S.N_send_tot tbl.ekSks
      (S.N_spk_tot * S.N_send_tot) tbl.kemCoins (.initiateNoOPK u i bundle)).run st =
      (hndlKemHybridImpl S P 0 tbl (.initiateNoOPK u i bundle)).run st
    simp only [stagedImpl, hndlKemHybridImpl, StateT.run_bind, StateT.run_get, pure_bind,
      stateT_run_ite]
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [stagedInitiate_run]
      unfold hndlKemHybridInitiate
      simp only [StateT.run_bind, StateT.run_get, pure_bind, stateT_run_ite]
      cases st.sessions.any (fun e => e.sid == .sendNoOPK u i)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp only [StateT.run_pure]
        | some pr =>
          simp only [stateT_run_ite]
          cases koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases (P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
                P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
            · simp
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                (sendNoOpkFlatIdx S u i).isLt, Nat.not_lt_zero, pure_bind]
              cases findHonestBundleIdx S st.spkBundles bundle.pqspkB with
              | none =>
                dsimp only
                simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
                  pure_bind]
                refine bind_congr fun coins => ?_
                cases P.kemEncaps bundle.pqspkB coins with
                | none => simp only [StateT.run_pure]
                | some p =>
                  exact (finishInitiate_eq_stateT (.sendNoOPK u i) pr.2 bundle
                    (tbl.ekSks (sendNoOpkFlatIdx S u i)) p.1 p.2 st).symm
              | some b =>
                dsimp only
                simp only [(pairFlatIdx S b (sendNoOpkFlatIdx S u i)).isLt, ↓reduceIte, pure_bind]
                cases P.kemEncaps bundle.pqspkB (tbl.kemCoins (pairFlatIdx S b (sendNoOpkFlatIdx S u i))) with
                | none => simp only [StateT.run_pure]
                | some p =>
                  exact (finishInitiate_eq_stateT (.sendNoOPK u i) pr.2 bundle
                    (tbl.ekSks (sendNoOpkFlatIdx S u i)) p.1 p.2 st).symm
      · simp only [↓reduceIte, StateT.run_pure]
    · simp only [↓reduceIte]
  | acceptOPK kB j o hdr =>
    ext st
    change (stagedImpl S P S.N_spk_tot tbl.kemKeys S.N_send_tot tbl.ekSks
      (S.N_spk_tot * S.N_send_tot) tbl.kemCoins (.acceptOPK kB j o hdr)).run st =
      (hndlKemHybridImpl S P 0 tbl (.acceptOPK kB j o hdr)).run st
    simp only [stagedImpl, hndlKemHybridImpl, findHonestCtSlotBelow_zero, StateT.run_bind,
      StateT.run_get, pure_bind, stateT_run_ite]
    split_ifs <;> try rfl
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with
    | none => rfl
    | some kP =>
      cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
      | none => rfl
      | some bP =>
        cases st.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
        | none => rfl
        | some oP =>
          simp only [stateT_run_ite]
          split_ifs <;> try rfl
          cases P.kemDecaps bP.2.pqspkSk hdr.kemCt with
          | none => rfl
          | some ss => simp only [StateT.run_bind]; rfl
  | acceptNoOPK kB j l hdr =>
    ext st
    change (stagedImpl S P S.N_spk_tot tbl.kemKeys S.N_send_tot tbl.ekSks
      (S.N_spk_tot * S.N_send_tot) tbl.kemCoins (.acceptNoOPK kB j l hdr)).run st =
      (hndlKemHybridImpl S P 0 tbl (.acceptNoOPK kB j l hdr)).run st
    simp only [stagedImpl, hndlKemHybridImpl, findHonestCtSlotBelow_zero, StateT.run_bind,
      StateT.run_get, pure_bind, stateT_run_ite]
    split_ifs <;> try rfl
    cases st.principals.find? (fun (idx, _) => idx == kB.val) with
    | none => rfl
    | some kP =>
      cases st.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
      | none => rfl
      | some bP =>
        simp only [stateT_run_ite]
        split_ifs <;> try rfl
        cases P.kemDecaps bP.2.pqspkSk hdr.kemCt with
        | none => rfl
        | some ss => simp only [StateT.run_bind]; rfl
  | _ => rfl

/-- Exact distributional equivalence between the real one-key HNDL PQXDH experiment and the
eager-table core game `hndlKemHybridExpCore S P 0 A`. -/
theorem evalDist_pqxdhKeyInd1KeyHndlExp_eq_core (S : Setup) (P : Primitives)
    (hKem : WellFormedKemδ P) (A : KeyIndAdversary S) :
    𝒟[pqxdhKeyInd1KeyHndlExp S P A] = 𝒟[hndlKemHybridExpCore S P 0 A] := by
  let finish : Bool → Bool × KeyIndState S → ProbComp Bool :=
    fun secb p => if !allTestedCleanHndl P p.2 then $ᵗ Bool else pure (p.1 == secb)
  have hCoreSwap :
      𝒟[hndlKemHybridExpCore S P 0 A] =
        𝒟[($ᵗ Bool : ProbComp Bool) >>= fun secb =>
            sampleHndlTables S P >>= fun tbl =>
              (simulateQ
                ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                  hndlKemHybridImpl S P 0 tbl)
                A.run).run (KeyIndState.empty S secb) >>= finish secb] := by
    unfold hndlKemHybridExpCore hndlKemHybridExpCoreAt
    exact OracleComp.evalDist_bind_bind_swap (sampleHndlTables S P) ($ᵗ Bool) _
  rw [hCoreSwap]
  unfold pqxdhKeyInd1KeyHndlExp
  refine evalDist_bind_congr_of_mem_support ($ᵗ Bool) _ _ fun secb _ => ?_
  unfold sampleHndlTables
  simp only [bind_assoc, pure_bind]
  have hDropRand :
      𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
          sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
            sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
              sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSs =>
                (simulateQ
                  ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                    hndlKemHybridImpl S P 0 { kemKeys, ekSks, kemCoins, randSs })
                  A.run).run (KeyIndState.empty S secb) >>= finish secb] =
      𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
          sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
            sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
              (simulateQ
                ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                  stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks
                    (S.N_spk_tot * S.N_send_tot) kemCoins)
                A.run).run (KeyIndState.empty S secb) >>= finish secb] := by
    refine evalDist_bind_congr_of_mem_support _ _ _ fun kemKeys _ =>
      evalDist_bind_congr_of_mem_support _ _ _ fun ekSks _ =>
        evalDist_bind_congr_of_mem_support _ _ _ fun kemCoins _ => ?_
    have hEqImpl : ∀ randSs,
        hndlKemHybridImpl S P 0 { kemKeys, ekSks, kemCoins, randSs } =
          stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks
            (S.N_spk_tot * S.N_send_tot) kemCoins :=
      fun randSs => (stagedFull_eq_hndlKemHybridImpl0 S P { kemKeys, ekSks, kemCoins, randSs }).symm
    simp_rw [hEqImpl]
    exact OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32) _
  rw [hDropRand]
  have hUndoCoins :
      𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
          sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
            sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
              (simulateQ
                ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                  stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks
                    (S.N_spk_tot * S.N_send_tot) kemCoins)
                A.run).run (KeyIndState.empty S secb) >>= finish secb] =
      𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
          sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
            sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
              (simulateQ
                ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                  stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks 0 kemCoins)
                A.run).run (KeyIndState.empty S secb) >>= finish secb] := by
    refine evalDist_bind_congr_of_mem_support _ _ _ fun kemKeys hK =>
      evalDist_bind_congr_of_mem_support _ _ _ fun ekSks _ => ?_
    have hKemVal : ∀ b, (kemKeys b).1.length = kyberPkLen ∧ (kemKeys b).2.length = 3168 :=
      sampleFinVec_support (P := fun x : Bytes × Bytes => x.1.length = kyberPkLen ∧ x.2.length = 3168)
        (fun x hx => by
          unfold sampleKemKeyGen at hx
          simp only [mem_support_bind_iff, mem_support_pure_iff] at hx
          rcases hx with ⟨seed, _, rfl⟩
          exact hKem.kemKeyGen_valid seed) kemKeys hK
    exact evalDist_stage_kemCoins S P hKem kemKeys hKemVal ekSks A secb (finish secb)
  rw [hUndoCoins]
  have hUndoEk :
      𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
          sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
            sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
              (simulateQ
                ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                  stagedImpl S P S.N_spk_tot kemKeys S.N_send_tot ekSks 0 kemCoins)
                A.run).run (KeyIndState.empty S secb) >>= finish secb] =
      𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
          sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
            sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
              (simulateQ
                ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                  stagedImpl S P S.N_spk_tot kemKeys 0 ekSks 0 kemCoins)
                A.run).run (KeyIndState.empty S secb) >>= finish secb] := by
    refine evalDist_bind_congr_of_mem_support _ _ _ fun kemKeys hK => ?_
    have hKemVal : ∀ b, (kemKeys b).1.length = kyberPkLen ∧ (kemKeys b).2.length = 3168 :=
      sampleFinVec_support (P := fun x : Bytes × Bytes => x.1.length = kyberPkLen ∧ x.2.length = 3168)
        (fun x hx => by
          unfold sampleKemKeyGen at hx
          simp only [mem_support_bind_iff, mem_support_pure_iff] at hx
          rcases hx with ⟨seed, _, rfl⟩
          exact hKem.kemKeyGen_valid seed) kemKeys hK
    rw [OracleComp.evalDist_bind_bind_swap (sampleFinVec S.N_send_tot sampleScalar32)
          (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32)]
    rw [OracleComp.evalDist_bind_bind_swap (sampleFinVec S.N_send_tot sampleScalar32)
          (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32)]
    refine evalDist_bind_congr_of_mem_support _ _ _ fun kemCoins _ =>
      evalDist_stage_ekSks S P hKem kemKeys hKemVal kemCoins A secb (finish secb)
  rw [hUndoEk]
  have hUndoKem :
      𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
          sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
            sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
              (simulateQ
                ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                  stagedImpl S P S.N_spk_tot kemKeys 0 ekSks 0 kemCoins)
                A.run).run (KeyIndState.empty S secb) >>= finish secb] =
      𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
          sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
            sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
              (simulateQ
                ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                  stagedImpl S P 0 kemKeys 0 ekSks 0 kemCoins)
                A.run).run (KeyIndState.empty S secb) >>= finish secb] := by
    rw [OracleComp.evalDist_bind_bind_swap (sampleFinVec S.N_spk_tot (sampleKemKeyGen P))
          (sampleFinVec S.N_send_tot sampleScalar32)]
    rw [OracleComp.evalDist_bind_bind_swap (sampleFinVec S.N_spk_tot (sampleKemKeyGen P))
          (sampleFinVec S.N_send_tot sampleScalar32)]
    refine evalDist_bind_congr_of_mem_support _ _ _ fun ekSks _ => ?_
    rw [OracleComp.evalDist_bind_bind_swap (sampleFinVec S.N_spk_tot (sampleKemKeyGen P))
          (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32)]
    rw [OracleComp.evalDist_bind_bind_swap (sampleFinVec S.N_spk_tot (sampleKemKeyGen P))
          (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32)]
    refine evalDist_bind_congr_of_mem_support _ _ _ fun kemCoins _ =>
      evalDist_stage_kemKeys S P hKem ekSks kemCoins A secb (finish secb)
  rw [hUndoKem]
  have hStep0 :
      ∀ kemKeys ekSks kemCoins,
        (∀ b, (kemKeys b).1.length = kyberPkLen ∧ (kemKeys b).2.length = 3168) →
        𝒟[(simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
              stagedImpl S P 0 kemKeys 0 ekSks 0 kemCoins)
            A.run).run (KeyIndState.empty S secb) >>= finish secb] =
        𝒟[(simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
              pqxdhKeyIndImpl1KeyHndl S P)
            A.run).run (KeyIndState.empty S secb) >>= finish secb] := by
    intro kemKeys ekSks kemCoins hKemVal
    have hSim := evalDistEq_simulateQ_stateT_congr_of_inv (BasicHndlInv S)
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        stagedImpl S P 0 kemKeys 0 ekSks 0 kemCoins)
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        pqxdhKeyIndImpl1KeyHndl S P)
      (fun q st hInv => (evalDistEq_pqxdhImpl_eq_staged0 P hKem kemKeys ekSks kemCoins q st hInv).symm)
      (fun q st hInv p hp =>
        (stagedImpl_step_invariants hKem 0 kemKeys hKemVal 0 ekSks 0 kemCoins q st hInv p hp).1)
      A.run (KeyIndState.empty S secb) (basicHndlInv_empty S secb)
    exact (hSim.bind_left (finish secb)).evalDist_eq
  symm
  calc 𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
          sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
            sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
              (simulateQ
                ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                  stagedImpl S P 0 kemKeys 0 ekSks 0 kemCoins)
                A.run).run (KeyIndState.empty S secb) >>= finish secb]
      = 𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun _ =>
          sampleFinVec S.N_send_tot sampleScalar32 >>= fun _ =>
            sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun _ =>
              (simulateQ
                ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
                  pqxdhKeyIndImpl1KeyHndl S P)
                A.run).run (KeyIndState.empty S secb) >>= finish secb] := by
        refine evalDist_bind_congr_of_mem_support _ _ _ fun kemKeys hK =>
          evalDist_bind_congr_of_mem_support _ _ _ fun ekSks _ =>
            evalDist_bind_congr_of_mem_support _ _ _ fun kemCoins _ =>
              hStep0 kemKeys ekSks kemCoins (sampleFinVec_support
                (P := fun x : Bytes × Bytes => x.1.length = kyberPkLen ∧ x.2.length = 3168)
                (fun x hx => by
                  unfold sampleKemKeyGen at hx
                  simp only [mem_support_bind_iff, mem_support_pure_iff] at hx
                  rcases hx with ⟨seed, _, rfl⟩
                  exact hKem.kemKeyGen_valid seed) kemKeys hK)
    _ = 𝒟[(simulateQ
            ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
              pqxdhKeyIndImpl1KeyHndl S P)
            A.run).run (KeyIndState.empty S secb) >>= finish secb] := by
        rw [OracleComp.evalDist_bind_const (sampleFinVec S.N_spk_tot (sampleKemKeyGen P))]
        rw [OracleComp.evalDist_bind_const (sampleFinVec S.N_send_tot sampleScalar32)]
        rw [OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32)]

/-! ## 6. Static collision probability bounds -/

private theorem div_two_mul_inv_pow_eq (n k : ℕ) :
    ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ k) =
      ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (k + 1) := by
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨m * (m + m - 1), ?_⟩; ring
    · refine ⟨(2 * m + 1) * m, ?_⟩
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub]; ring
  have hcast : ((n * (n - 1) : ℕ) : ℝ≥0∞) = 2 * ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (Nat.mul_div_cancel' heven).symm
  rw [hcast, pow_succ, mul_comm ((2 : ℝ≥0∞) ^ k) 2, ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
  simp [div_eq_mul_inv]

theorem pr_hasPkCollision_le (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) :
    𝒟[sampleHndlTables S P >>= fun tbl => pure (hasPkCollision tbl)] {true} ≤
      ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 := by
  have hEqPred :
      (sampleHndlTables S P >>= fun tbl => pure (hasPkCollision tbl)) =
      (sampleHndlTables S P >>= fun tbl =>
        pure (decide (∃ b₁ b₂ : Fin S.N_spk_tot, b₁ < b₂ ∧
          ((tbl.kemKeys b₁).1 == (tbl.kemKeys b₂).1) = true))) := by
    refine bind_congr fun tbl => congrArg pure ?_
    apply Bool.eq_iff_iff.mpr
    rw [hasPkCollision_eq_true_iff]
    simp only [decide_eq_true_eq, beq_iff_eq, Fin.lt_def]
  rw [hEqPred]
  refine (pr_exists_pair_lt_fin_le (sampleHndlTables S P)
    (fun b₁ b₂ tbl => (tbl.kemKeys b₁).1 == (tbl.kemKeys b₂).1)
    (1 / (2 : ℝ≥0∞) ^ 255) ?_).trans_eq (div_two_mul_inv_pow_eq S.N_spk_tot 255)
  intro b₁ b₂ hlt
  have hMarg :
      𝒟[sampleHndlTables S P >>= fun tbl => pure ((tbl.kemKeys b₁).1 == (tbl.kemKeys b₂).1)] =
      𝒟[(do let p₁ ← sampleKemKeyGen P; let p₂ ← sampleKemKeyGen P; pure (p₂.1 == p₁.1))] := by
    unfold sampleHndlTables
    simp only [bind_assoc, pure_bind]
    have hDrop :
        𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
            sampleFinVec S.N_send_tot sampleScalar32 >>= fun _ =>
              sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun _ =>
                sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun _ =>
                  pure ((kemKeys b₁).1 == (kemKeys b₂).1)] =
        𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
            pure ((kemKeys b₁).1 == (kemKeys b₂).1)] := by
      refine evalDist_bind_congr_of_mem_support _ _ _ fun kemKeys _ => ?_
      rw [OracleComp.evalDist_bind_const (sampleFinVec S.N_send_tot sampleScalar32)]
      rw [OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32)]
      rw [OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32)]
    rw [hDrop]
    have hPair := ((evalDist_sampleFinVec_pair (sampleKemKeyGen P) hlt).bind_left
      (fun (p : (Bytes × Bytes) × (Bytes × Bytes)) => pure (p.2.1 == p.1.1))).evalDist_eq
    have hSymm :
        (sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
          pure ((kemKeys b₁).1 == (kemKeys b₂).1)) =
        (((fun f : Fin S.N_spk_tot → Bytes × Bytes => (f b₁, f b₂)) <$>
            sampleFinVec S.N_spk_tot (sampleKemKeyGen P)) >>= fun p => pure (p.2.1 == p.1.1)) := by
      rw [bind_map_left]
      refine bind_congr fun f => congrArg pure ?_
      by_cases h : (f b₁).1 = (f b₂).1 <;> simp [h, eq_comm]
    rw [hSymm, hPair]
    simp only [bind_assoc, pure_bind]
  rw [hMarg, evalDist_bind_true_eq_wp]
  refine OracleComp.ProgramLogic.wp_le_const_of_support (sampleKemKeyGen P) fun p₁ _ => ?_
  exact hP.kem_coll_bound p₁.1

theorem pr_hasEkCollision_le (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) :
    𝒟[sampleHndlTables S P >>= fun tbl => pure (hasEkCollision P tbl)] {true} ≤
      ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 := by
  have hEqPred :
      (sampleHndlTables S P >>= fun tbl => pure (hasEkCollision P tbl)) =
      (sampleHndlTables S P >>= fun tbl =>
        pure (decide (∃ s₁ s₂ : Fin S.N_send_tot, s₁ < s₂ ∧
          (P.x25519Base (tbl.ekSks s₁) == P.x25519Base (tbl.ekSks s₂)) = true))) := by
    refine bind_congr fun tbl => congrArg pure ?_
    apply Bool.eq_iff_iff.mpr
    rw [hasEkCollision_eq_true_iff]
    simp only [decide_eq_true_eq, beq_iff_eq, Fin.lt_def]
  rw [hEqPred]
  refine (pr_exists_pair_lt_fin_le (sampleHndlTables S P)
    (fun s₁ s₂ tbl => P.x25519Base (tbl.ekSks s₁) == P.x25519Base (tbl.ekSks s₂))
    (1 / (2 : ℝ≥0∞) ^ 250) ?_).trans_eq (div_two_mul_inv_pow_eq S.N_send_tot 250)
  intro s₁ s₂ hlt
  have hMarg :
      𝒟[sampleHndlTables S P >>= fun tbl =>
          pure (P.x25519Base (tbl.ekSks s₁) == P.x25519Base (tbl.ekSks s₂))] =
      𝒟[(do let sk₁ ← sampleScalar32; let sk₂ ← sampleScalar32;
            pure (P.x25519Base sk₂ == P.x25519Base sk₁))] := by
    unfold sampleHndlTables
    simp only [bind_assoc, pure_bind]
    rw [OracleComp.evalDist_bind_const (sampleFinVec S.N_spk_tot (sampleKemKeyGen P))]
    have hDrop :
        𝒟[sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
            sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun _ =>
              sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun _ =>
                pure (P.x25519Base (ekSks s₁) == P.x25519Base (ekSks s₂))] =
        𝒟[sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
            pure (P.x25519Base (ekSks s₁) == P.x25519Base (ekSks s₂))] := by
      refine evalDist_bind_congr_of_mem_support _ _ _ fun ekSks _ => ?_
      rw [OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32)]
      rw [OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32)]
    rw [hDrop]
    have hPair := ((evalDist_sampleFinVec_pair sampleScalar32 hlt).bind_left
      (fun (p : Bytes × Bytes) => pure (P.x25519Base p.2 == P.x25519Base p.1))).evalDist_eq
    have hSymm :
        (sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
          pure (P.x25519Base (ekSks s₁) == P.x25519Base (ekSks s₂))) =
        (((fun f : Fin S.N_send_tot → Bytes => (f s₁, f s₂)) <$>
            sampleFinVec S.N_send_tot sampleScalar32) >>= fun p =>
            pure (P.x25519Base p.2 == P.x25519Base p.1)) := by
      rw [bind_map_left]
      refine bind_congr fun f => congrArg pure ?_
      by_cases h : P.x25519Base (f s₁) = P.x25519Base (f s₂) <;> simp [h, eq_comm]
    rw [hSymm, hPair]
    simp only [bind_assoc, pure_bind]
  rw [hMarg, evalDist_bind_true_eq_wp]
  refine OracleComp.ProgramLogic.wp_le_const_of_support sampleScalar32 fun sk₁ _ => ?_
  have hImp :
      𝒟[sampleScalar32 >>= fun sk₂ => pure (P.x25519Base sk₂ == P.x25519Base sk₁)] {true} ≤
      𝒟[sampleScalar32 >>= fun sk₂ =>
          pure (P.pow8 (P.x25519Base sk₂) == P.pow8 (P.x25519Base sk₁))] {true} := by
    simp only [evalDist_bind_true_eq_wp, evalDist_pure_true_eq_ite]
    refine OracleComp.ProgramLogic.wp_mono sampleScalar32 fun sk₂ => ?_
    by_cases h : P.x25519Base sk₂ = P.x25519Base sk₁
    · simp [h]
    · simp [beq_false_of_ne h]
  exact hImp.trans (hP.ec_coll_bound (P.x25519Base sk₁))

theorem pr_hasCtCollision_le (S : Setup) (P : Primitives) (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ) :
    𝒟[sampleHndlTables S P >>= fun tbl => pure (hasCtCollision P tbl)] {true} ≤
      ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
        (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) +
      ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * δ := by
  let pairGoodCt : Fin S.N_spk_tot → Fin S.N_send_tot → Fin S.N_send_tot → HndlTables S → Bool :=
    fun b s₁ s₂ tbl =>
      match kemEncAt P tbl b s₁, kemEncAt P tbl b s₂ with
      | some (ss₁, ct₁), some (ss₂, ct₂) => ct₁ == ct₂ && ss₁ == ss₂
      | _, _ => false
  let hasGoodCtColl : HndlTables S → Bool := fun tbl =>
    decide (∃ b : Fin S.N_spk_tot,
      decide (∃ s₁ s₂ : Fin S.N_send_tot, s₁ < s₂ ∧ pairGoodCt b s₁ s₂ tbl = true) = true)
  let slotFail : Fin (S.N_spk_tot * S.N_send_tot) → HndlTables S → Bool := fun k tbl =>
    let p := pairUnflat S k
    match kemEncAt P tbl p.1 p.2 with
    | none => false
    | some (ss, ct) => decide (P.kemDecaps (tbl.kemKeys p.1).2 ct ≠ some ss)
  let hasSlotFail : HndlTables S → Bool := fun tbl =>
    decide (∃ k : Fin (S.N_spk_tot * S.N_send_tot), slotFail k tbl = true)
  have hImp : ∀ tbl, hasCtCollision P tbl = true →
      hasGoodCtColl tbl = true ∨ hasSlotFail tbl = true := by
    intro tbl hct
    rw [hasCtCollision_eq_true_iff] at hct
    rcases hct with ⟨b, s₁, s₂, hlt, ct, hc1, hc2⟩
    unfold kemCtAt at hc1 hc2
    cases h1 : kemEncAt P tbl b s₁ with
    | none => simp [h1] at hc1
    | some p₁ =>
      rcases p₁ with ⟨ss₁, ct₁⟩
      cases h2 : kemEncAt P tbl b s₂ with
      | none => simp [h2] at hc2
      | some p₂ =>
        rcases p₂ with ⟨ss₂, ct₂⟩
        simp only [h1, Option.map_some, Option.some.injEq] at hc1
        simp only [h2, Option.map_some, Option.some.injEq] at hc2
        subst hc1 hc2
        by_cases hss : ss₁ = ss₂
        · left
          subst hss
          simp only [hasGoodCtColl, decide_eq_true_eq, Fin.lt_def, pairGoodCt]
          exact ⟨b, s₁, s₂, hlt, by simp [h1, h2]⟩
        · right
          simp only [hasSlotFail, decide_eq_true_eq]
          by_cases hd1 : P.kemDecaps (tbl.kemKeys b).2 ct₂ = some ss₁
          · refine ⟨pairFlatIdx S b s₂, ?_⟩
            dsimp only [slotFail]
            rw [pairUnflat_pairFlatIdx, h2]
            simp only [decide_eq_true_eq, ne_eq]
            intro hd2
            exact hss (Option.some.inj (hd1.symm.trans hd2))
          · refine ⟨pairFlatIdx S b s₁, ?_⟩
            dsimp only [slotFail]
            rw [pairUnflat_pairFlatIdx, h1]
            simp [hd1]
  have hSplit :
      𝒟[sampleHndlTables S P >>= fun tbl => pure (hasCtCollision P tbl)] {true} ≤
        𝒟[sampleHndlTables S P >>= fun tbl => pure (hasGoodCtColl tbl)] {true} +
        𝒟[sampleHndlTables S P >>= fun tbl => pure (hasSlotFail tbl)] {true} := by
    simp only [evalDist_bind_true_eq_wp, evalDist_pure_true_eq_ite,
      ← OracleComp.ProgramLogic.wp_add]
    refine OracleComp.ProgramLogic.wp_mono (sampleHndlTables S P) fun tbl => ?_
    cases hc : hasCtCollision P tbl
    · simp
    · rcases hImp tbl hc with hg | hf
      · simp [hg]
      · simp [hf]
  have hGood :
      𝒟[sampleHndlTables S P >>= fun tbl => pure (hasGoodCtColl tbl)] {true} ≤
        ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
          (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) := by
    have hOuter := pr_exists_fin_le (sampleHndlTables S P)
      (fun b tbl => decide (∃ s₁ s₂ : Fin S.N_send_tot, s₁ < s₂ ∧ pairGoodCt b s₁ s₂ tbl = true))
      (((S.N_send_tot * (S.N_send_tot - 1) / 2 : ℕ) : ℝ≥0∞) *
        (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256))
      (fun b => by
        refine pr_exists_pair_lt_fin_le (sampleHndlTables S P) (pairGoodCt b)
          (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) fun s₁ s₂ hlt => ?_
        have hIdxLt : pairFlatIdx S b s₁ < pairFlatIdx S b s₂ := by
          simp only [Fin.lt_def, pairFlatIdx]
          exact Nat.add_lt_add_left (Fin.lt_def.mp hlt) _
        have hMarg :
            𝒟[sampleHndlTables S P >>= fun tbl => pure (pairGoodCt b s₁ s₂ tbl)] =
            𝒟[do
                let (pk, _) ← sampleKemKeyGen P
                let r₁ ← sampleCoins32
                let r₂ ← sampleCoins32
                match P.kemEncaps pk r₁, P.kemEncaps pk r₂ with
                | some (ss₁, ct₁), some (ss₂, ct₂) => pure (ct₁ == ct₂ && ss₁ == ss₂)
                | _, _ => pure false] := by
          unfold sampleHndlTables
          simp only [bind_assoc, pure_bind]
          have hDrop :
              𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
                  sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
                    sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
                      sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSs =>
                        pure (pairGoodCt b s₁ s₂ { kemKeys, ekSks, kemCoins, randSs })] =
              𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
                  sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
                    match P.kemEncaps (kemKeys b).1 (kemCoins (pairFlatIdx S b s₁)),
                          P.kemEncaps (kemKeys b).1 (kemCoins (pairFlatIdx S b s₂)) with
                    | some (ss₁, ct₁), some (ss₂, ct₂) => pure (ct₁ == ct₂ && ss₁ == ss₂)
                    | _, _ => pure false] := by
            refine evalDist_bind_congr_of_mem_support _ _ _ fun kemKeys _ => ?_
            dsimp only [pairGoodCt, kemEncAt]
            rw [OracleComp.evalDist_bind_const (sampleFinVec S.N_send_tot sampleScalar32)]
            refine evalDist_bind_congr_of_mem_support _ _ _ fun kemCoins _ => ?_
            rw [OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32)]
            congr 1
            cases P.kemEncaps (kemKeys b).1 (kemCoins (pairFlatIdx S b s₁)) <;>
              cases P.kemEncaps (kemKeys b).1 (kemCoins (pairFlatIdx S b s₂)) <;> rfl
          rw [hDrop]
          have hK := (evalDist_sampleFinVec_eval (sampleKemKeyGen P) b).bind_left
            (fun kPair : Bytes × Bytes =>
              sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
                match P.kemEncaps kPair.1 (kemCoins (pairFlatIdx S b s₁)),
                      P.kemEncaps kPair.1 (kemCoins (pairFlatIdx S b s₂)) with
                | some (ss₁, ct₁), some (ss₂, ct₂) => pure (ct₁ == ct₂ && ss₁ == ss₂)
                | _, _ => pure false)
          have hStep1 :
              𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
                  sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
                    match P.kemEncaps (kemKeys b).1 (kemCoins (pairFlatIdx S b s₁)),
                          P.kemEncaps (kemKeys b).1 (kemCoins (pairFlatIdx S b s₂)) with
                    | some (ss₁, ct₁), some (ss₂, ct₂) => pure (ct₁ == ct₂ && ss₁ == ss₂)
                    | _, _ => pure false] =
              𝒟[sampleKemKeyGen P >>= fun kPair =>
                  sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
                    match P.kemEncaps kPair.1 (kemCoins (pairFlatIdx S b s₁)),
                          P.kemEncaps kPair.1 (kemCoins (pairFlatIdx S b s₂)) with
                    | some (ss₁, ct₁), some (ss₂, ct₂) => pure (ct₁ == ct₂ && ss₁ == ss₂)
                    | _, _ => pure false] := by
            simpa only [bind_map_left, Function.comp_def] using hK.evalDist_eq
          rw [hStep1]
          refine evalDist_bind_congr_of_mem_support (sampleKemKeyGen P) _ _ fun kPair _ => ?_
          have hC := (evalDist_sampleFinVec_pair sampleCoins32 hIdxLt).bind_left
            (fun rPair : Bytes × Bytes =>
              match P.kemEncaps kPair.1 rPair.1, P.kemEncaps kPair.1 rPair.2 with
              | some (ss₁, ct₁), some (ss₂, ct₂) => pure (ct₁ == ct₂ && ss₁ == ss₂)
              | _, _ => pure false)
          simpa only [bind_map_left, Function.comp_def, bind_assoc, pure_bind] using hC.evalDist_eq
        rw [hMarg]
        exact pr_kemCt_goodColl_le P)
    refine hOuter.trans_eq ?_
    rw [Nat.cast_mul, mul_assoc]
  have hFail :
      𝒟[sampleHndlTables S P >>= fun tbl => pure (hasSlotFail tbl)] {true} ≤
        ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * δ := by
    refine pr_exists_fin_le (sampleHndlTables S P) slotFail δ fun k => ?_
    let b := (pairUnflat S k).1
    let s := (pairUnflat S k).2
    have hkFlat : pairFlatIdx S b s = k :=
      Computational.Proofs.Hndl.Pqxdh.HybridsDefs.pairFlatIdx_pairUnflat S k
    have hMarg :
        𝒟[sampleHndlTables S P >>= fun tbl => pure (slotFail k tbl)] =
        𝒟[do
            let seed ← sampleRandom64
            let r ← sampleCoins32
            pure (kemHonestExchangeFails P seed r)] := by
      unfold sampleHndlTables
      simp only [bind_assoc, pure_bind]
      have hDrop :
          𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
              sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
                sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
                  sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSs =>
                    pure (slotFail k { kemKeys, ekSks, kemCoins, randSs })] =
          𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
              sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
                pure (match P.kemEncaps (kemKeys b).1 (kemCoins k) with
                  | none => false
                  | some (ss, ct) => decide (P.kemDecaps (kemKeys b).2 ct ≠ some ss))] := by
        refine evalDist_bind_congr_of_mem_support _ _ _ fun kemKeys _ => ?_
        dsimp only [slotFail, kemEncAt]
        change 𝒟[sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
            sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
              sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSs =>
                pure (match P.kemEncaps (kemKeys b).1 (kemCoins (pairFlatIdx S b s)) with
                  | none => false
                  | some (ss, ct) => decide (P.kemDecaps (kemKeys b).2 ct ≠ some ss))] = _
        rw [hkFlat, OracleComp.evalDist_bind_const (sampleFinVec S.N_send_tot sampleScalar32)]
        refine evalDist_bind_congr_of_mem_support _ _ _ fun kemCoins _ => ?_
        rw [OracleComp.evalDist_bind_const (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32)]
      rw [hDrop]
      have hK := (evalDist_sampleFinVec_eval (sampleKemKeyGen P) b).bind_left
        (fun kPair : Bytes × Bytes =>
          sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
            pure (match P.kemEncaps kPair.1 (kemCoins k) with
              | none => false
              | some (ss, ct) => decide (P.kemDecaps kPair.2 ct ≠ some ss)))
      have hStep1 :
          𝒟[sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeys =>
              sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
                pure (match P.kemEncaps (kemKeys b).1 (kemCoins k) with
                  | none => false
                  | some (ss, ct) => decide (P.kemDecaps (kemKeys b).2 ct ≠ some ss))] =
          𝒟[sampleKemKeyGen P >>= fun kPair =>
              sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
                pure (match P.kemEncaps kPair.1 (kemCoins k) with
                  | none => false
                  | some (ss, ct) => decide (P.kemDecaps kPair.2 ct ≠ some ss))] := by
        simpa only [bind_map_left, Function.comp_def] using hK.evalDist_eq
      rw [hStep1]
      unfold sampleKemKeyGen kemHonestExchangeFails
      simp only [bind_assoc, pure_bind]
      refine evalDist_bind_congr_of_mem_support sampleRandom64 _ _ fun seed _ => ?_
      have hC := (evalDist_sampleFinVec_eval sampleCoins32 k).bind_left
        (fun r : Bytes =>
          pure (match P.kemEncaps (P.kemKeyGen seed).1 r with
            | none => false
            | some (ss, ct) => decide (P.kemDecaps (P.kemKeyGen seed).2 ct ≠ some ss)))
      have hC' := hC.evalDist_eq
      rw [bind_map_left] at hC'
      exact hC'
    rw [hMarg]
    exact hδ
  exact hSplit.trans (add_le_add hGood hFail)

theorem pr_badHndlTable_le (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ) :
    𝒟[sampleHndlTables S P >>= fun tbl => pure (badHndlTable P tbl)] {true} ≤
      ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
      ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
      ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
        (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) +
      ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * δ := by
  have hor : ∀ {α : Type} (mx : ProbComp α) (p q : α → Bool),
      𝒟[mx >>= fun a => pure (p a || q a)] {true} ≤
        𝒟[mx >>= fun a => pure (p a)] {true} + 𝒟[mx >>= fun a => pure (q a)] {true} := by
    intro α mx p q
    simp only [evalDist_bind_true_eq_wp, evalDist_pure_true_eq_ite,
      ← OracleComp.ProgramLogic.wp_add]
    refine OracleComp.ProgramLogic.wp_mono mx fun a => ?_
    cases p a <;> cases q a <;> simp
  calc 𝒟[sampleHndlTables S P >>= fun tbl => pure (badHndlTable P tbl)] {true}
      ≤ 𝒟[sampleHndlTables S P >>= fun tbl =>
            pure (hasPkCollision tbl || hasEkCollision P tbl)] {true} +
        𝒟[sampleHndlTables S P >>= fun tbl => pure (hasCtCollision P tbl)] {true} :=
        hor _ (fun tbl => hasPkCollision tbl || hasEkCollision P tbl) (hasCtCollision P)
    _ ≤ (𝒟[sampleHndlTables S P >>= fun tbl => pure (hasPkCollision tbl)] {true} +
         𝒟[sampleHndlTables S P >>= fun tbl => pure (hasEkCollision P tbl)] {true}) +
        𝒟[sampleHndlTables S P >>= fun tbl => pure (hasCtCollision P tbl)] {true} := by
        gcongr
        exact hor _ hasPkCollision (hasEkCollision P)
    _ ≤ ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
        (((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
          (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) +
         ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * δ) := by
        gcongr
        · exact pr_hasPkCollision_le S P hP
        · exact pr_hasEkCollision_le S P hP
        · exact pr_hasCtCollision_le S P δ hδ
    _ = ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
        ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
          (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) +
        ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * δ := by
        simp only [add_assoc]

/-! ## 7. Hop 0 → Hop 1 headline inequality -/

/-- Hop 0 → Hop 1 bound: transports `KeyInd1KeyHndlAdvantage S P A` to the static-collision-free
KEM hybrid `hndlKemHybridExp S P 0 A` at the cost of PQSPK PK, ephemeral EC, and honest KEM
ciphertext collision probabilities (with linear `(N_spk * N_send) * δ` correctness slack). -/
theorem hop1_hndl_bound (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (δ : ℝ≥0∞) (hδ : KemDeltaCorrect P δ) (A : KeyIndAdversary S) :
    KeyInd1KeyHndlAdvantage S P A ≤
      𝒟[hndlKemHybridExp S P 0 A].boolBias +
        ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
        ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
          (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) +
        ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * δ := by
  unfold KeyInd1KeyHndlAdvantage
  rw [evalDist_pqxdhKeyInd1KeyHndlExp_eq_core S P hP.toWellFormedKemδ A]
  have habort := boolBias_abort_or_le (sampleHndlTables S P) (fun _ => false) (badHndlTable P)
    (hndlKemHybridExpCoreAt S P 0 A)
  have h1 : (sampleHndlTables S P >>= fun tbl =>
      if false then ($ᵗ Bool : ProbComp Bool) else hndlKemHybridExpCoreAt S P 0 A tbl) =
      hndlKemHybridExpCore S P 0 A := rfl
  have h2 : (sampleHndlTables S P >>= fun tbl =>
      if false || badHndlTable P tbl then ($ᵗ Bool : ProbComp Bool)
      else hndlKemHybridExpCoreAt S P 0 A tbl) =
      hndlKemHybridExp S P 0 A := rfl
  rw [h1, h2] at habort
  calc 𝒟[hndlKemHybridExpCore S P 0 A].boolBias
      ≤ 𝒟[hndlKemHybridExp S P 0 A].boolBias +
          𝒟[sampleHndlTables S P >>= fun tbl => pure (badHndlTable P tbl)] {true} := habort
    _ ≤ 𝒟[hndlKemHybridExp S P 0 A].boolBias +
          (((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
           ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
           ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
             (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) +
           ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * δ) := by
        gcongr
        exact pr_badHndlTable_le S P hP δ hδ
    _ = 𝒟[hndlKemHybridExp S P 0 A].boolBias +
          ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
          ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
          ((S.N_spk_tot * (S.N_send_tot * (S.N_send_tot - 1) / 2) : ℕ) : ℝ≥0∞) *
            (KemIndCca P ctCollAdv + 1 / (2 : ℝ≥0∞) ^ 256) +
          ((S.N_spk_tot * S.N_send_tot : ℕ) : ℝ≥0∞) * δ := by
        simp only [add_assoc]

end Computational.Proofs.Hndl.Pqxdh.Hop1Collisions
