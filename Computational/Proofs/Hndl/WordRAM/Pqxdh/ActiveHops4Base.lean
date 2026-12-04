/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops23  -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.Hndl.Pqxdh.Hop4Base
import Computational.Proofs.Hndl.Pqxdh.SamplingBase
import VCVio.EvalDist.Monad.Basic

/-!
# Active Creation-Order HNDL Security: Hop 4 Base Infrastructure (`ActiveHops4Base`)

Untrusted, proof-side only (`std3` axioms only). Provides:
1. Ghost-instrumented full-PRF game `activePrfRichImpl` / `activePrfRichExp` (exact `evalDist`
   equality with `activePrfHybridExp ... M` for any bounded adversary `A`), tracking `badPk`
   (duplicate honest PQSPK public keys), `badDh2` (duplicate initiator `dh2` values), and per-session
   PRF tags `(bIdx, sMin, dhTuple)` directly through `activeDispatch`.
2. Dynamic telescoping collision bounds (`pr_rich_badPk_le`: `≤ M_spk*(M_spk-1) / 2^256` and
   `pr_rich_badDh2_le`: `≤ M_send*(M_send-1) / 2^251`) using `CryptoWellFormedPrimitivesδ P` —
   zero `badCt` / zero `InSecKemShCr` needed.
3. Unconditionally monotone early-abort predicate `isDeadRich`, full structural invariant
   `RichInv`, and the 4 algebraic partner-tag lemmas (`forward_partner_tag`, `backward_partner_tag`,
   `init_tag_inj`, `resp_tag_inj`) plus `isDeadRich_imp_bad_or_unclean`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4Base

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open MeasureTheory (Measure measure_ne_top)
open OracleComp.ProgramLogic (wp wp_pure wp_bind wp_add wp_mono wp_mono_of_support)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey HandshakeHdr
  KeyIndAdversary KeyIndQuery KeyIndResponse PreKeyBundleInput Primitives QueryBudget SessionId
  Setup buildSecrets isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery isKeyIndSendQuery keyIndSpec
  kyberCtLen kyberPkLen sampleBytes32 sampleDRKey96 sampleKemKeyGen sampleRandom64 sampleScalar32)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (evalDist_bind_true_eq_wp evalDist_pure_true_eq_ite
  length_of_mem_support_sampleBytes32)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (activeMOn activeMSend activeMSpk)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval (ActiveCoreState ActiveInitSess ActiveKemSlot
  ActivePKeys ActivePrfEntry ActivePrin ActiveRespSess ActiveSpk DhTuple activeAcceptCore
  activeAllTestedClean activeAllTestedCleanMode activeCheckBundleProv activeDispatch
  activeFindHonestPrin activeFindPrfCache activeFirstSlot activeInitiateCore
  activeIsHonestUncorrupted activeIsSpkRevealed activeKoskBundleOk genNormalSlotsLean)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops0 (activePrfHybridExp activePrfHybridImpl
  activePrfHybridStep)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops23 (genNormalSlotsLean_order)

private theorem stateT_run_ite {σ : Type} {m : Type → Type} {α : Type} (c : Prop) [Decidable c]
    (a b : StateT σ m α) (s : σ) :
    (if c then a else b).run s = if c then a.run s else b.run s := by
  split_ifs <;> rfl

private theorem wp_const_le {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) :
    wp mx (fun _ => c) ≤ c :=
  (OracleComp.ProgramLogic.wp_const mx c).le

private theorem evalDist_le_one_true (mx : ProbComp Bool) :
    𝒟[mx] {true} ≤ 1 :=
  (MeasureTheory.measure_mono (Set.subset_univ {true})).trans (evalDist_apply_univ_le_one mx)

private theorem ite_bind_evalDist_le {α : Type} {c : Prop} [Decidable c]
    {a b : ProbComp α} {k : α → ProbComp Bool} {bound : ℝ≥0∞}
    (ht : c → 𝒟[a >>= k] {true} ≤ bound) (hf : ¬ c → 𝒟[b >>= k] {true} ≤ bound) :
    𝒟[(if c then a else b) >>= k] {true} ≤ bound := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using ht hc
  · simpa only [hc, ↓reduceIte] using hf hc

private theorem ite_bind_eq {α₁ α₂ β : Type} {c : Prop} [Decidable c]
    {a₁ b₁ : ProbComp α₁} {a₂ b₂ : ProbComp α₂} {k₁ : α₁ → ProbComp β} {k₂ : α₂ → ProbComp β}
    (ht : c → (a₁ >>= k₁) = (a₂ >>= k₂)) (hf : ¬ c → (b₁ >>= k₁) = (b₂ >>= k₂)) :
    ((if c then a₁ else b₁) >>= k₁) = ((if c then a₂ else b₂) >>= k₂) := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using ht hc
  · simpa only [hc, ↓reduceIte] using hf hc

private theorem mem_support_ite_cases {α : Type} {c : Prop} [Decidable c]
    {a b : ProbComp α} {p : α}
    (h : p ∈ support (if c then a else b)) :
    (c ∧ p ∈ support a) ∨ (¬ c ∧ p ∈ support b) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr ⟨hc, h⟩

private theorem eq_true_of_not_not_eq_true {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b <;> simp_all

/-! ## §1. Ghost-Instrumented Full-PRF Game `activePrfRichImpl` -/

/-- Creation-order PRF cache tag `((bIdx, sMin), dhTuple)`. -/
abbrev ActiveTag := (Nat × Nat) × DhTuple

/-- Deterministic ghost metadata tracked alongside `ActiveCoreState S` in Hop 4.
Never influences any oracle response. -/
structure Hop4Meta (S : Setup) where
  initMeta : List (SessionId S × Bytes × Option ActiveTag)
  respMeta : List (SessionId S × Option ActiveTag)
  badPk    : Bool
  badDh2   : Bool

@[expose] def Hop4Meta.empty (S : Setup) : Hop4Meta S :=
  { initMeta := [], respMeta := [], badPk := false, badDh2 := false }

@[expose] def Hop4Meta.findInitTag {S : Setup} (m : Hop4Meta S) (sid : SessionId S) :
    Option ActiveTag :=
  (m.initMeta.find? fun p => p.1 == sid).bind fun p => p.2.2

@[expose] def Hop4Meta.findRespTag {S : Setup} (m : Hop4Meta S) (sid : SessionId S) :
    Option ActiveTag :=
  (m.respMeta.find? fun p => p.1 == sid).bind fun p => p.2

/-- Session ID extracted from an `initiate`/`accept` query (`none` for other queries). -/
@[expose] def querySid? {S : Setup} : KeyIndQuery S → Option (SessionId S)
  | .initiateOPK u i _ => some (.sendOPK u i)
  | .initiateNoOPK u i _ => some (.sendNoOPK u i)
  | .acceptOPK k j o _ => some (.recvOPK k j o)
  | .acceptNoOPK k j l _ => some (.recvNoOPK k j l)
  | _ => none

/-- Full-PRF cache evaluation (always lazy uniform `DRKey`, no cutoff check). -/
@[expose] def richEvalSlot {S : Setup} (st : ActiveCoreState S) (tag : ActiveTag) :
    StateT (Hop4Meta S) ProbComp (DRKey × List ActivePrfEntry) :=
  match activeFindPrfCache st.prfCache tag.1.1 tag.1.2 tag.2 with
  | some dk => pure (dk, st.prfCache)
  | none => do
      let dk ← StateT.lift sampleDRKey96
      pure (dk, (tag.1, (tag.2, dk)) :: st.prfCache)

private theorem richEvalSlot_state_eq {S : Setup} {st : ActiveCoreState S} {tag : ActiveTag}
    {m m' : Hop4Meta S} {res : DRKey × List ActivePrfEntry}
    (h : (res, m') ∈ support ((richEvalSlot st tag).run m)) : m' = m := by
  unfold richEvalSlot at h
  cases hFC : activeFindPrfCache st.prfCache tag.1.1 tag.1.2 tag.2 with
  | some _ =>
      simp only [hFC, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at h
      exact h.2
  | none =>
      simp only [hFC, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
        mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, _, _, rfl⟩; rfl

/-- Single step of the ghost-instrumented full-PRF game `F_M^{rich}`. -/
@[expose] def activePrfRichStep {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (q : KeyIndQuery S) (st : ActiveCoreState S) :
    StateT (Hop4Meta S) ProbComp (KeyIndResponse × ActiveCoreState S) :=
  let genKem : ActiveCoreState S → StateT (Hop4Meta S) ProbComp (Bytes × Bytes × List ActiveKemSlot) :=
    fun st' => do
      let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
      let slots ← StateT.lift (genNormalSlotsLean P M_send pqPk)
      let m ← get
      let dupPk := st'.spkBundles.any fun p => p.2.pqPk == pqPk
      set { m with badPk := m.badPk || dupPk }
      return (pqPk, pqSk, slots)
  let initPlug : ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
      StateT (Hop4Meta S) ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)) :=
    fun st' bu dh1 dh2 dh3 dh4? => do
      match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
      | none =>
          let coins ← StateT.lift sampleBytes32
          match P.kemEncaps bu.pqspkB coins with
          | none => return none
          | some (ss, ct) =>
              let m ← get
              let dupDh2 := m.initMeta.any fun p => p.2.1 == dh2
              let initMeta' := match querySid? q with
                | some sid => (sid, dh2, none) :: m.initMeta
                | none => m.initMeta
              set { m with
                initMeta := initMeta',
                badDh2 := m.badDh2 || dupDh2 }
              return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
      | some (_, bE) =>
          match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
          | none => return none
          | some slot =>
              match activeFirstSlot bE.revSlots slot.ct with
              | none => return none
              | some slotMin =>
                  let tag : ActiveTag := ((bE.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
                  let (dk, cache') ← richEvalSlot st' tag
                  let m ← get
                  let dupDh2 := m.initMeta.any fun p => p.2.1 == dh2
                  let initMeta' := match querySid? q with
                    | some sid => (sid, dh2, some tag) :: m.initMeta
                    | none => m.initMeta
                  set { m with
                    initMeta := initMeta',
                    badDh2 := m.badDh2 || dupDh2 }
                  return some (slot.ct, dk, cache')
  let decPlug : ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
      Option Bytes → StateT (Hop4Meta S) ProbComp (Option DRKey × List ActivePrfEntry) :=
    fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
      match activeFirstSlot bEntry.revSlots hdr.kemCt with
      | none =>
          match P.kemDecaps bEntry.pqSk hdr.kemCt with
          | none => return (none, st'.prfCache)
          | some ss =>
              let m ← get
              let respMeta' := match querySid? q with
                | some sid => (sid, none) :: m.respMeta
                | none => m.respMeta
              set { m with respMeta := respMeta' }
              return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
      | some slotMin =>
          let tag : ActiveTag := ((bEntry.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
          let (dk, cache') ← richEvalSlot st' tag
          let m ← get
          let respMeta' := match querySid? q with
            | some sid => (sid, some tag) :: m.respMeta
            | none => m.respMeta
          set { m with respMeta := respMeta' }
          return (some dk, cache')
  activeDispatch P roMode allowRevealDh genKem initPlug decPlug q st

/-- Full `QueryImpl` for `activePrfRichStep`. -/
@[expose] def activePrfRichImpl {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (ActiveCoreState S × Hop4Meta S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S × Hop4Meta S) ProbComp) +
    (fun q => StateT.mk fun (st, m) => do
      let ((r, st'), m') ← (activePrfRichStep P M_send roMode allowRevealDh q st).run m
      pure (r, (st', m')) : QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S × Hop4Meta S) ProbComp))

/-- Runs `A` against `activePrfRichImpl` returning `(secb, b', finalSt, finalMeta)`. -/
@[expose] def activePrfRichRun {S : Setup} (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh : Bool) (A : KeyIndAdversary S) :
    ProbComp (Bool × Bool × ActiveCoreState S × Hop4Meta S) := do
  let secb ← $ᵗ Bool
  let (b', finalSt, finalMeta) ←
    (simulateQ (activePrfRichImpl P (activeMSend S b) roMode allowRevealDh) A.run).run
      (ActiveCoreState.empty S secb, Hop4Meta.empty S)
  pure (secb, b', finalSt, finalMeta)

set_option maxHeartbeats 800000 in
/-- Exact equality between `activePrfHybridExp ... M` and `activePrfRichRun` post-processed by
cleanliness check (ghost metadata has zero effect on the observable distribution). -/
theorem evalDist_activePrfHybridM_eq_rich {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    let M := activeMSpk S b * activeMSend S b
    activePrfHybridExp S P b roMode allowRevealDh hybridCheck A.1 M =ᵈ
      (activePrfRichRun P b roMode allowRevealDh A.1 >>= fun (secb, b', finalSt, _) =>
        if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool) := by
  set M_spk := activeMSpk S b
  set M_send := activeMSend S b
  set M := M_spk * M_send
  let SpkGood (st : ActiveCoreState S) : Prop :=
    st.spkCnt = st.spkBundles.length ∧
    (∀ p ∈ st.spkBundles, p.1.1 < S.N_id ∧ p.1.2 < S.N_recv ∧
      p.2.bIdx < M_spk ∧ p.2.revSlots.map (·.sIdx) = (List.range M_send).reverse) ∧
    (st.spkBundles.map Prod.fst).Nodup
  have hStepEq : ∀ (q : KeyIndQuery S) (st : ActiveCoreState S) (m : Hop4Meta S)
      (qOn qTot : Nat)
      (hGood : SpkGood st) (hOnB : st.spkCnt + min qOn qTot ≤ activeMOn S b)
      (hQOn : isKeyIndOnlineQuery (.inr q) → 0 < qOn) (hQTot : 0 < qTot)
      {α : Type} (k : KeyIndResponse × ActiveCoreState S → ProbComp α),
      (activePrfHybridStep P M_send roMode allowRevealDh M q st >>= k) =
      ((activePrfRichStep P M_send roMode allowRevealDh q st).run m >>= fun p => k p.1) := by
    intro q st m qOn qTot hGood hOnB hQOn hQTot α k
    unfold activePrfHybridStep activePrfRichStep
    simp only [bind_assoc, pure_bind]
    cases q with
    | initPrin u =>
        simp only [activeDispatch, stateT_run_ite]
        refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => by
          simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind])
    | corruptIK u =>
        simp only [activeDispatch]
        cases st.principals.find? fun p => p.1 == u.val <;> simp only [StateT.run_pure, pure_bind]
    | genSPK u j =>
        simp only [activeDispatch, stateT_run_ite]
        refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
        cases st.principals.find? fun p => p.1 == u.val with
        | none => simp only [StateT.run_pure, pure_bind]
        | some _ =>
            simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, StateT.run_get,
              StateT.run_set, bind_assoc, pure_bind]
    | genOPK u j o =>
        simp only [activeDispatch, stateT_run_ite]
        refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => by
          simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind])
    | initiateOPK u i bu | initiateNoOPK u i bu =>
        unfold activeDispatch activeInitiateCore
        simp only [stateT_run_ite]
        refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
        cases st.principals.find? fun p => p.1 == u.val with
        | none => simp only [StateT.run_pure, pure_bind]
        | some uPair =>
            dsimp only; simp only [stateT_run_ite]
            refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
            refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
            simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
            refine bind_congr fun ekASk => ?_
            cases hFB : st.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
            | none =>
                simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
                refine bind_congr fun coins => ?_
                cases P.kemEncaps bu.pqspkB coins with
                | none => simp only [StateT.run_pure, pure_bind]
                | some _ =>
                    simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, StateT.run_get,
                      StateT.run_set, bind_assoc, pure_bind]
                    refine bind_congr fun _ => ?_
                    cases activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
                      simp only [StateT.run_pure, pure_bind]
            | some bPair =>
                rcases bPair with ⟨bKey, bE⟩
                have hbInfo := hGood.2.1 (bKey, bE) (List.mem_of_find?_eq_some hFB)
                cases hFSl : bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
                | none => simp only [hFSl, StateT.run_pure, pure_bind]
                | some slot =>
                    simp only [hFSl]
                    cases hFirst : activeFirstSlot bE.revSlots slot.ct with
                    | none => simp only [StateT.run_pure, pure_bind]
                    | some slotMin =>
                        have hsMin : slotMin.sIdx < M_send := by
                          have hM : slotMin.sIdx ∈ bE.revSlots.map (·.sIdx) :=
                            List.mem_map_of_mem (List.mem_reverse.mp (List.mem_of_find?_eq_some hFirst))
                          rw [hbInfo.2.2.2, List.mem_reverse, List.mem_range] at hM; exact hM
                        have hLtM : bE.bIdx * M_send + slotMin.sIdx < M := by
                          have h1 : (bE.bIdx + 1) * M_send ≤ M_spk * M_send :=
                            Nat.mul_le_mul_right M_send hbInfo.2.2.1
                          rw [Nat.add_mul, Nat.one_mul] at h1; omega
                        simp only [hLtM, ↓reduceIte, richEvalSlot]
                        cases activeFindPrfCache st.prfCache bE.bIdx slotMin.sIdx
                            (P.x25519 uPair.2.secIKA0 bu.spkB, P.x25519 ekASk bu.ikB,
                             P.x25519 ekASk bu.spkB, bu.opkB?.map fun x => P.x25519 ekASk x.2) with
                        | some _ =>
                            simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
                              StateT.run_pure, bind_assoc, pure_bind]
                            refine bind_congr fun _ => ?_
                            cases activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
                              simp only [StateT.run_pure, pure_bind]
                        | none =>
                            simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
                              StateT.run_pure, bind_assoc, pure_bind]
                            refine bind_congr fun _ => bind_congr fun _ => ?_
                            cases activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
                              simp only [StateT.run_pure, pure_bind]
    | acceptOPK kB j o hdr | acceptNoOPK kB j l hdr =>
        unfold activeDispatch activeAcceptCore
        simp only [stateT_run_ite]
        refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
        refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
        cases st.principals.find? fun p => p.1 == kB.val with
        | none => simp only [StateT.run_pure, pure_bind]
        | some kPair =>
            dsimp only
            cases hFB : st.spkBundles.find? fun p => p.1 == (kB.val, j.val) with
            | none => simp only [StateT.run_pure, pure_bind]
            | some bPair =>
                rcases bPair with ⟨bKey, bE⟩
                have hbInfo := hGood.2.1 (bKey, bE) (List.mem_of_find?_eq_some hFB)
                dsimp only
                split
                · rename_i oEntry _
                  simp only [stateT_run_ite]
                  refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
                  refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
                  refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
                  simp only [StateT.run_bind, bind_assoc]
                  cases hFirst : activeFirstSlot bE.revSlots hdr.kemCt with
                  | none =>
                      cases P.kemDecaps bE.pqSk hdr.kemCt with
                      | none => simp only [StateT.run_pure, pure_bind]
                      | some _ =>
                          simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure,
                            StateT.run_get, StateT.run_set, bind_assoc, pure_bind]
                  | some slotMin =>
                      have hsMin : slotMin.sIdx < M_send := by
                        have hM : slotMin.sIdx ∈ bE.revSlots.map (·.sIdx) :=
                          List.mem_map_of_mem (List.mem_reverse.mp (List.mem_of_find?_eq_some hFirst))
                        rw [hbInfo.2.2.2, List.mem_reverse, List.mem_range] at hM; exact hM
                      have hLtM : bE.bIdx * M_send + slotMin.sIdx < M := by
                        have h1 : (bE.bIdx + 1) * M_send ≤ M_spk * M_send :=
                          Nat.mul_le_mul_right M_send hbInfo.2.2.1
                        rw [Nat.add_mul, Nat.one_mul] at h1; omega
                      simp only [hLtM, ↓reduceIte, richEvalSlot]
                      cases activeFindPrfCache st.prfCache bE.bIdx slotMin.sIdx _ with
                      | some _ =>
                          simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
                            StateT.run_pure, bind_assoc, pure_bind]
                      | none =>
                          simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
                            StateT.run_pure, bind_assoc, pure_bind]
                · simp only [StateT.run_pure, pure_bind]
    | testSession sid =>
        simp only [activeDispatch]
        cases st.sessions.find? fun s => s.sid == sid with
        | some e =>
            simp only [stateT_run_ite]
            refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind])
              (fun _ => by simp only [StateT.run_pure, pure_bind])
        | none =>
            cases st.respSessions.find? fun r => r.sid == sid with
            | none => simp only [StateT.run_pure, pure_bind]
            | some r =>
                simp only [stateT_run_ite]
                refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind])
                  (fun _ => by simp only [StateT.run_pure, pure_bind])
    | roQuery sec =>
        cases roMode <;> simp only [activeDispatch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
    | revealDhSecrets =>
        cases allowRevealDh <;> simp only [activeDispatch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
    | revealSessionKey sid =>
        simp only [activeDispatch]
        cases st.sessions.find? fun s => s.sid == sid with
        | some e =>
            simp only [stateT_run_ite]
            refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind])
              (fun _ => by simp only [StateT.run_pure, pure_bind])
        | none =>
            cases st.respSessions.find? fun r => r.sid == sid with
            | none => simp only [StateT.run_pure, pure_bind]
            | some r =>
                simp only [stateT_run_ite]
                refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind])
                  (fun _ => by simp only [StateT.run_pure, pure_bind])
    | registerKey sk =>
        simp only [activeDispatch, stateT_run_ite]
        refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind])
          (fun _ => by simp only [StateT.run_pure, pure_bind])
    | revealSpkSk u j =>
        simp only [activeDispatch]
        cases st.spkBundles.find? fun p => p.1 == (u.val, j.val) <;> simp only [StateT.run_pure, pure_bind]
  -- Preservation of `SpkGood` and `st.spkCnt + min qOn qTot ≤ activeMOn S b` across `activePrfRichStep`
  have hRichPres : ∀ (q : KeyIndQuery S) (st : ActiveCoreState S) (m : Hop4Meta S)
      (qOn qTot : Nat)
      (hGood : SpkGood st) (hOnB : st.spkCnt + min qOn qTot ≤ activeMOn S b)
      (hQOn : isKeyIndOnlineQuery (.inr q) → 0 < qOn) (hQTot : 0 < qTot)
      (p : (KeyIndResponse × ActiveCoreState S) × Hop4Meta S),
      p ∈ support ((activePrfRichStep P M_send roMode allowRevealDh q st).run m) →
      SpkGood p.1.2 ∧
        p.1.2.spkCnt + min (if isKeyIndOnlineQuery (.inr q) then qOn - 1 else qOn) (qTot - 1) ≤ activeMOn S b := by
    intro q st m qOn qTot hGood hOnB hQOn hQTot p hp
    have hSameSpk : ∀ (st' : ActiveCoreState S),
        st'.spkCnt = st.spkCnt → st'.spkBundles = st.spkBundles →
        SpkGood st' ∧ st'.spkCnt + min (if isKeyIndOnlineQuery (.inr q) then qOn - 1 else qOn) (qTot - 1) ≤ activeMOn S b := by
      intro st' h1 h2
      refine ⟨⟨h1.trans (hGood.1.trans (congrArg List.length h2.symm)),
        fun x hx => hGood.2.1 x (h2 ▸ hx), h2 ▸ hGood.2.2⟩, ?_⟩
      by_cases hO : isKeyIndOnlineQuery (.inr q) <;> simp only [hO, ↓reduceIte] <;> omega
    unfold activePrfRichStep at hp
    cases q with
    | initPrin u =>
        simp only [activeDispatch, stateT_run_ite] at hp
        rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
        · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
            mem_support_bind_iff, mem_support_pure_iff] at hp
          rcases hp with ⟨_, _, hp⟩; rw [hp]; exact hSameSpk _ rfl rfl
    | corruptIK u =>
        simp only [activeDispatch] at hp
        cases hF : st.principals.find? fun x => x.1 == u.val <;>
          (simp only [hF, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl)
    | genSPK u j =>
        simp only [activeDispatch] at hp
        cases hDup : st.spkBundles.any fun x => x.1 == (u.val, j.val) with
        | true =>
            simp only [hDup, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
            rw [hp]; exact hSameSpk _ rfl rfl
        | false =>
            simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hp
            cases hFU : st.principals.find? fun x => x.1 == u.val with
            | none =>
                simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp
                rw [hp]; exact hSameSpk _ rfl rfl
            | some uPair =>
                simp only [hFU, StateT.run_bind, StateT.run_lift, StateT.run_pure,
                  StateT.run_get, StateT.run_set, bind_assoc, pure_bind,
                  mem_support_bind_iff, mem_support_pure_iff] at hp
                rcases hp with ⟨_, _, _, _, ⟨pqPk, pqSk⟩, hPkSk, slots, hSl, _, _, hp⟩
                have hPkLen : pqPk.length = kyberPkLen := by
                  simp only [sampleKemKeyGen, mem_support_bind_iff, mem_support_pure_iff] at hPkSk
                  rcases hPkSk with ⟨seed, _, hEq⟩
                  have h1 := congrArg Prod.fst hEq; dsimp only at h1; rw [h1]; exact (hP.kemKeyGen_valid seed).1
                have hOrd := genNormalSlotsLean_order hP hPkLen hSl
                have hNm : (u.val, j.val) ∉ st.spkBundles.map Prod.fst := by
                  intro hM; rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩
                  have hA : (st.spkBundles.any fun y => y.1 == (u.val, j.val)) = true :=
                    List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩
                  rw [hDup] at hA; cases hA
                have hNd : ((u.val, j.val) :: st.spkBundles.map Prod.fst).Nodup :=
                  List.nodup_cons.mpr ⟨hNm, hGood.2.2⟩
                have hSub : ((u.val, j.val) :: st.spkBundles.map Prod.fst).toFinset ⊆
                    Finset.range S.N_id ×ˢ Finset.range S.N_recv := by
                  intro x hx; rw [List.mem_toFinset, List.mem_cons] at hx
                  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
                  rcases hx with rfl | hM
                  · exact ⟨u.isLt, j.isLt⟩
                  · rcases List.mem_map.mp hM with ⟨y, hy, rfl⟩; exact ⟨(hGood.2.1 y hy).1, (hGood.2.1 y hy).2.1⟩
                have hCard := Finset.card_le_card hSub
                rw [List.toFinset_card_of_nodup hNd, List.length_cons, List.length_map,
                  Finset.card_product, Finset.card_range, Finset.card_range] at hCard
                have hOnPos : 0 < qOn := hQOn (by simp [isKeyIndOnlineQuery])
                have hLtTot : st.spkCnt < S.N_spk_tot := by
                  have hTot : S.N_spk_tot = S.N_id * S.N_recv := rfl
                  have := hGood.1; omega
                have hLtMSpk : st.spkCnt < M_spk := Nat.lt_min.mpr ⟨by omega, hLtTot⟩
                rw [hp]
                refine ⟨⟨by simp [hGood.1], fun x hx => ?_, hNd⟩, by simp [isKeyIndOnlineQuery]; omega⟩
                rcases List.mem_cons.mp hx with rfl | hM
                · exact ⟨u.isLt, j.isLt, hLtMSpk, hOrd⟩
                · exact hGood.2.1 x hM
    | genOPK u j o =>
        simp only [activeDispatch, stateT_run_ite] at hp
        rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
        · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
            mem_support_bind_iff, mem_support_pure_iff] at hp
          rcases hp with ⟨_, _, hp⟩; rw [hp]; exact hSameSpk _ rfl rfl
    | initiateOPK u i bu | initiateNoOPK u i bu =>
        unfold activeDispatch activeInitiateCore at hp
        simp only [stateT_run_ite] at hp
        rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
        · cases hFU : st.principals.find? fun x => x.1 == u.val with
          | none => simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
          | some uPair =>
              simp only [hFU, stateT_run_ite] at hp
              rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
              · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
                · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hp
                  rcases hp with ⟨_, _, ⟨res, _⟩, _, hp⟩
                  cases res with
                  | none => simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
                  | some _ =>
                      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
                        mem_support_bind_iff] at hp
                      rcases hp with ⟨_, _, hp⟩
                      cases hHon : activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
                        (simp only [hHon, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl)
    | acceptOPK kB j o hdr | acceptNoOPK kB j l hdr =>
        unfold activeDispatch activeAcceptCore at hp
        simp only [stateT_run_ite] at hp
        rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
        · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
          · cases hFK : st.principals.find? fun x => x.1 == kB.val with
            | none => simp only [hFK, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
            | some _ =>
                simp only [hFK] at hp
                cases hFB : st.spkBundles.find? fun x => x.1 == (kB.val, j.val) with
                | none => simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
                | some _ =>
                    simp only [hFB] at hp
                    split at hp
                    · simp only [stateT_run_ite] at hp
                      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
                      · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
                        · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
                          · simp only [StateT.run_bind, mem_support_bind_iff] at hp
                            rcases hp with ⟨⟨⟨dk?, _⟩, _⟩, _, hp⟩
                            cases dk? with
                            | none => simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
                            | some _ =>
                                simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
                                  mem_support_bind_iff, mem_support_pure_iff] at hp
                                rcases hp with ⟨_, _, hp⟩; rw [hp]; exact hSameSpk _ rfl rfl
                    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
    | testSession sid =>
        simp only [activeDispatch] at hp
        cases hFS : st.sessions.find? fun s => s.sid == sid with
        | some e =>
            simp only [hFS, stateT_run_ite] at hp
            rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
              (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl)
        | none =>
            simp only [hFS] at hp
            cases hFR : st.respSessions.find? fun r => r.sid == sid with
            | none => simp only [hFR, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
            | some r =>
                simp only [hFR, stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                  (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl)
    | roQuery sec =>
        simp only [activeDispatch, stateT_run_ite] at hp
        rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
          (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl)
    | revealDhSecrets =>
        simp only [activeDispatch, stateT_run_ite] at hp
        rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
          (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl)
    | revealSessionKey sid =>
        simp only [activeDispatch] at hp
        cases hFS : st.sessions.find? fun s => s.sid == sid with
        | some e =>
            simp only [hFS, stateT_run_ite] at hp
            rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
              (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl)
        | none =>
            simp only [hFS] at hp
            cases hFR : st.respSessions.find? fun r => r.sid == sid with
            | none => simp only [hFR, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
            | some r =>
                simp only [hFR, stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                  (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl)
    | registerKey sk =>
        simp only [activeDispatch, stateT_run_ite] at hp
        rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
          (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl)
    | revealSpkSk u j =>
        simp only [activeDispatch] at hp
        cases hFB : st.spkBundles.find? fun x => x.1 == (u.val, j.val) with
        | none => simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSameSpk _ rfl rfl
        | some hit =>
            simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
            have hMapFst : (st.spkBundles.map fun (idx, b) =>
                if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)).map Prod.fst =
                st.spkBundles.map Prod.fst := by
              rw [List.map_map]; congr 1; funext ⟨idx, b⟩; dsimp only [Function.comp_apply]; split_ifs <;> rfl
            refine ⟨⟨by simp [hGood.1], fun x hx => ?_, hMapFst ▸ hGood.2.2⟩,
              by simp [isKeyIndOnlineQuery]; omega⟩
            rcases List.mem_map.mp hx with ⟨⟨idx, b⟩, hM, rfl⟩
            split_ifs <;> exact hGood.2.1 (idx, b) hM
  -- Induction on `oa`
  have hSim : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (qOn qTot : Nat)
      (hBOn : oa.IsQueryBoundP isKeyIndOnlineQuery qOn)
      (hBTot : oa.IsQueryBoundP (fun q => isGameQuery q = true) qTot)
      (st : ActiveCoreState S) (m : Hop4Meta S) (secb : Bool),
      SpkGood st → st.spkCnt + min qOn qTot ≤ activeMOn S b →
      ((simulateQ (activePrfHybridImpl P M_send roMode allowRevealDh M) oa).run st >>=
        fun (b', finalSt) => if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool) =
      ((simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) oa).run (st, m) >>=
        fun (b', finalSt, _) => if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro _ _ _ _ st m secb _ _; simp [simulateQ_pure, StateT.run_pure]
    | query_bind q k ih =>
        intro qOn qTot hBOn hBTot st m secb hGood hOnB
        rw [isQueryBoundP_query_bind_iff] at hBOn hBTot
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, StateT.run_bind, bind_assoc]
        cases q with
        | inl u =>
            have hU1 : (activePrfHybridImpl P M_send roMode allowRevealDh M (.inl u)).run st =
                ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => pure (v, st)) := rfl
            have hU2 : (activePrfRichImpl P M_send roMode allowRevealDh (.inl u)).run (st, m) =
                ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => pure (v, (st, m))) := rfl
            rw [hU1, hU2]; simp only [bind_assoc, pure_bind]
            exact bind_congr fun v => ih v qOn qTot
              (by have h := hBOn.2 v; simp only [isKeyIndOnlineQuery, ↓reduceIte] at h; exact h)
              (by have h := hBTot.2 v; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at h; exact h)
              st m secb hGood hOnB
        | inr kq =>
            have hQOn : isKeyIndOnlineQuery (.inr kq) → 0 < qOn := fun hO => hBOn.1.resolve_left (not_not.mpr hO)
            have hQTot : 0 < qTot := hBTot.1.resolve_left (by simp [isGameQuery])
            have hS1 : (activePrfHybridImpl P M_send roMode allowRevealDh M (.inr kq)).run st =
                activePrfHybridStep P M_send roMode allowRevealDh M kq st := rfl
            have hS2 : (activePrfRichImpl P M_send roMode allowRevealDh (.inr kq)).run (st, m) =
                ((activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>=
                  fun p => pure (p.1.1, (p.1.2, p.2))) := rfl
            rw [hS1, hS2]; simp only [bind_assoc, pure_bind]
            refine Eq.trans (hStepEq kq st m qOn qTot hGood hOnB hQOn hQTot _) ?_
            refine OracleComp.bind_congr_of_forall_mem_support _ fun ((r, st'), m') hp => ?_
            obtain ⟨hGood', hOnB'⟩ := hRichPres kq st m qOn qTot hGood hOnB hQOn hQTot ((r, st'), m') hp
            exact ih r _ _ (hBOn.2 r) (hBTot.2 r) st' m' secb hGood' hOnB'
  unfold activePrfHybridExp activePrfRichRun
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right ($ᵗ Bool) fun secb => ?_
  have hEq := hSim A.1.run b.q_on b.q_total A.2.2.2.2.2 A.2.2.2.2.1 (ActiveCoreState.empty S secb)
    (Hop4Meta.empty S) secb ⟨rfl, fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩
    (by simp [ActiveCoreState.empty, activeMOn])
  rw [hEq]

/-! ## §2. Dynamic Telescoping Collision Bounds (`badPk` & `badDh2`) -/

private theorem wp_list_any_le {α β : Type} (mx : ProbComp α) (l : List β) (p : β → α → Bool)
    (ε : ℝ≥0∞) (hEach : ∀ y ∈ l, 𝒟[mx >>= fun a => pure (p y a)] {true} ≤ ε) :
    𝒟[mx >>= fun a => pure (l.any fun y => p y a)] {true} ≤ (l.length : ℝ≥0∞) * ε := by
  induction l with
  | nil => simp
  | cons y ys ih =>
      have hOr : 𝒟[mx >>= fun a => pure ((y :: ys).any fun z => p z a)] {true} ≤
          𝒟[mx >>= fun a => pure (p y a)] {true} +
          𝒟[mx >>= fun a => pure (ys.any fun z => p z a)] {true} := by
        simp only [evalDist_bind_true_eq_wp, ← wp_add]
        refine wp_mono mx fun a => ?_
        simp only [List.any_cons, evalDist_pure_true_eq_ite]
        cases p y a <;> cases ys.any (fun z => p z a) <;> simp
      calc 𝒟[mx >>= fun a => pure ((y :: ys).any fun z => p z a)] {true}
          ≤ 𝒟[mx >>= fun a => pure (p y a)] {true} +
            𝒟[mx >>= fun a => pure (ys.any fun z => p z a)] {true} := hOr
        _ ≤ ε + (ys.length : ℝ≥0∞) * ε :=
            add_le_add (hEach y List.mem_cons_self)
              (ih fun z hz => hEach z (List.mem_cons_of_mem _ hz))
        _ = ((y :: ys).length : ℝ≥0∞) * ε := by
            simp only [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]

private theorem pr_x25519_eq_le {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {skB : Bytes} (hSkB : skB.length = 32) (target : Bytes) :
    𝒟[sampleBytes32 >>= fun ekASk => pure (P.x25519 skB (P.x25519Base ekASk) == target)] {true} ≤
      1 / (2 : ℝ≥0∞) ^ 250 := by
  by_cases hEx : ∃ targetPk : Bytes, targetPk.length = 32 ∧ P.x25519 skB targetPk = target
  · rcases hEx with ⟨targetPk, hTLen, hTEq⟩
    have hImp : 𝒟[sampleBytes32 >>= fun ekASk => pure (P.x25519 skB (P.x25519Base ekASk) == target)] {true} ≤
        𝒟[sampleScalar32 >>= fun ekASk => pure (P.pow8 (P.x25519Base ekASk) == P.pow8 targetPk)] {true} := by
      change 𝒟[sampleScalar32 >>= fun ekASk => pure (P.x25519 skB (P.x25519Base ekASk) == target)] {true} ≤ _
      simp only [evalDist_bind_true_eq_wp]
      refine wp_mono sampleScalar32 fun ekASk => ?_
      simp only [evalDist_pure_true_eq_ite]
      cases hEq : (P.x25519 skB (P.x25519Base ekASk) == target) with
      | false => simp
      | true =>
          have hE := beq_iff_eq.mp hEq
          have hP8 : P.pow8 (P.x25519Base ekASk) = P.pow8 targetPk :=
            hP.x25519_inj_pow8 skB (P.x25519Base ekASk) targetPk hSkB (hP.x25519Base_len ekASk) hTLen
              (hE.trans hTEq.symm)
          simp [hP8]
    exact hImp.trans (hP.ec_coll_bound targetPk)
  · have hZero : 𝒟[sampleBytes32 >>= fun ekASk => pure (P.x25519 skB (P.x25519Base ekASk) == target)] {true} = 0 := by
      simp only [evalDist_bind_true_eq_wp]
      have hZ : (fun ekASk => 𝒟[(pure (P.x25519 skB (P.x25519Base ekASk) == target) : ProbComp Bool)] {true}) =
          fun _ => 0 := by
        funext ekASk
        have hNe : P.x25519 skB (P.x25519Base ekASk) ≠ target :=
          fun hEq => hEx ⟨P.x25519Base ekASk, hP.x25519Base_len ekASk, hEq⟩
        simp [beq_false_of_ne hNe]
      rw [hZ, OracleComp.ProgramLogic.wp_const]
    rw [hZero]; exact bot_le

private theorem choose2_step (k M : Nat) (hLt : k < M) :
    k + (M * (M - 1) / 2 - (k + 1) * k / 2) = M * (M - 1) / 2 - k * (k - 1) / 2 := by
  have hStep : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
    cases k with
    | zero => simp
    | succ m =>
        have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.succ_sub_one, h1, Nat.add_mul_div_left _ _ (by decide)]
  have hLe : (k + 1) * k / 2 ≤ M * (M - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hLt (Nat.sub_le_sub_right hLt 1))
  omega

private theorem nat_choose2_div_pow (n p : Nat) :
    ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ p) =
      ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (p + 1) := by
  have hEven : 2 ∣ n * (n - 1) := by
    cases Nat.even_or_odd n with
    | inl hE => rcases hE with ⟨m, rfl⟩; exact ⟨m * (m + m - 1), by ring⟩
    | inr hO => rcases hO with ⟨m, rfl⟩; exact ⟨(2 * m + 1) * m, by rw [Nat.add_sub_cancel]; ring⟩
  rcases hEven with ⟨c, hc⟩
  rw [hc, Nat.mul_div_right _ (by decide), Nat.cast_mul, Nat.cast_ofNat, pow_succ,
    mul_one_div, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
  have h2 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
  calc ((2 : ℝ≥0∞) ^ p)⁻¹ * (c : ℝ≥0∞)
      = ((2 : ℝ≥0∞) ^ p)⁻¹ * (((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)) * (c : ℝ≥0∞)) := by rw [h2, one_mul]
    _ = ((2 : ℝ≥0∞) ^ p)⁻¹ * (2 : ℝ≥0∞)⁻¹ * (2 * (c : ℝ≥0∞)) := by ring

/-- Dynamic PQSPK public-key collision bound on `activePrfRichRun`:
`Pr[finalMeta.badPk] ≤ (M_spk * (M_spk - 1)) / 2^256`. -/
theorem pr_rich_badPk_le {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P)
    (roMode allowRevealDh : Bool) (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[activePrfRichRun P b roMode allowRevealDh A.1 >>= fun (_, _, _, m) => pure m.badPk] {true} ≤
      ((activeMSpk S b * (activeMSpk S b - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 := by
  set M_spk := activeMSpk S b
  set M_send := activeMSend S b
  let SpkCap (st : ActiveCoreState S) : Prop :=
    st.spkCnt = st.spkBundles.length ∧
    (∀ p ∈ st.spkBundles, p.1.1 < S.N_id ∧ p.1.2 < S.N_recv) ∧
    (st.spkBundles.map Prod.fst).Nodup
  have hInd : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (qOn qTot : Nat),
      oa.IsQueryBoundP isKeyIndOnlineQuery qOn →
      oa.IsQueryBoundP (fun q => isGameQuery q = true) qTot →
      ∀ (st : ActiveCoreState S) (m : Hop4Meta S),
        SpkCap st → st.spkCnt + min qOn qTot ≤ activeMOn S b → m.badPk = false →
        𝒟[(simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) oa).run (st, m) >>=
          fun (_, _, m') => pure m'.badPk] {true} ≤
          ((M_spk * (M_spk - 1) / 2 - st.spkCnt * (st.spkCnt - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 255) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro _ _ _ _ st m _ _ hF; simp [simulateQ_pure, StateT.run_pure, hF]
    | query_bind q k ih =>
        intro qOn qTot hBOn hBTot st m hCap hOnB hF
        rw [isQueryBoundP_query_bind_iff] at hBOn hBTot
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, StateT.run_bind, bind_assoc]
        cases q with
        | inl u =>
            have hUnif : (activePrfRichImpl P M_send roMode allowRevealDh (.inl u)).run (st, m) =
                ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => pure (v, (st, m))) := rfl
            rw [hUnif]; simp only [bind_assoc, pure_bind]
            rw [evalDist_bind_true_eq_wp]
            refine (wp_mono_of_support _ fun v _ =>
              ih v qOn qTot (by have h := hBOn.2 v; simp only [isKeyIndOnlineQuery, ↓reduceIte] at h; exact h)
                (by have h := hBTot.2 v; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at h; exact h)
                st m hCap hOnB hF).trans (wp_const_le _ _)
        | inr kq =>
            let qOn' := if isKeyIndOnlineQuery (.inr kq) then qOn - 1 else qOn
            let qTot' := qTot - 1
            have hQTot : 0 < qTot := hBTot.1.resolve_left (by simp [isGameQuery])
            -- Generic helper when `q` does not touch `spkCnt`, `spkBundles`, or `badPk`
            have hNoSpkStep :
                (∀ p ∈ support ((activePrfRichStep P M_send roMode allowRevealDh kq st).run m),
                  SpkCap p.1.2 ∧ p.1.2.spkCnt = st.spkCnt ∧ p.2.badPk = false) →
                𝒟[(activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>= fun ((r, st'), m') =>
                    (simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) (k r)).run (st', m') >>=
                      fun (_, _, m'') => pure m''.badPk] {true} ≤
                  ((M_spk * (M_spk - 1) / 2 - st.spkCnt * (st.spkCnt - 1) / 2 : ℕ) : ℝ≥0∞) *
                    (1 / (2 : ℝ≥0∞) ^ 255) := by
              intro hPres
              rw [evalDist_bind_true_eq_wp]
              refine (wp_mono_of_support _ fun ((r, st'), m') hp => ?_).trans (wp_const_le _ _)
              obtain ⟨hCap', hCnt', hBad'⟩ := hPres ((r, st'), m') hp
              have hOnB' : st'.spkCnt + min qOn' qTot' ≤ activeMOn S b := by
                rw [hCnt']; dsimp only [qOn', qTot']; split_ifs <;> omega
              rw [← hCnt']
              exact ih r qOn' qTot' (hBOn.2 r) (hBTot.2 r) st' m' hCap' hOnB' hBad'
            have hStepUnfold :
                (activePrfRichImpl P M_send roMode allowRevealDh (.inr kq)).run (st, m) =
                ((activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>=
                  fun ((r, st'), m') => pure (r, (st', m'))) := rfl
            rw [hStepUnfold]; simp only [bind_assoc, pure_bind]
            cases kq with
            | genSPK u j =>
                unfold activePrfRichStep activeDispatch
                cases hDup : st.spkBundles.any fun x => x.1 == (u.val, j.val) with
                | true =>
                    simp only [hDup, ↓reduceIte, StateT.run_pure, pure_bind]
                    have hOnB' : st.spkCnt + min qOn' qTot' ≤ activeMOn S b := by
                      dsimp only [qOn', qTot']; split_ifs <;> omega
                    exact ih .noneResp qOn' qTot' (hBOn.2 _) (hBTot.2 _) st m hCap hOnB' hF
                | false =>
                    cases hFU : st.principals.find? fun x => x.1 == u.val with
                    | none =>
                        simp only [hDup, Bool.false_eq_true, ↓reduceIte, hFU, StateT.run_pure, pure_bind]
                        have hOnB' : st.spkCnt + min qOn' qTot' ≤ activeMOn S b := by
                          dsimp only [qOn', qTot']; split_ifs <;> omega
                        exact ih .noneResp qOn' qTot' (hBOn.2 _) (hBTot.2 _) st m hCap hOnB' hF
                    | some uPair =>
                        have hOnPos : 0 < qOn := hBOn.1.resolve_left (by simp [isKeyIndOnlineQuery])
                        have hNm : (u.val, j.val) ∉ st.spkBundles.map Prod.fst := by
                          intro hM; rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩
                          have hA : (st.spkBundles.any fun y => y.1 == (u.val, j.val)) = true :=
                            List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩
                          rw [hDup] at hA; cases hA
                        have hNd' : ((u.val, j.val) :: st.spkBundles.map Prod.fst).Nodup :=
                          List.nodup_cons.mpr ⟨hNm, hCap.2.2⟩
                        have hSub : ((u.val, j.val) :: st.spkBundles.map Prod.fst).toFinset ⊆
                            Finset.range S.N_id ×ˢ Finset.range S.N_recv := by
                          intro x hx; rw [List.mem_toFinset, List.mem_cons] at hx
                          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
                          rcases hx with rfl | hM
                          · exact ⟨u.isLt, j.isLt⟩
                          · rcases List.mem_map.mp hM with ⟨y, hy, rfl⟩; exact hCap.2.1 y hy
                        have hCard := Finset.card_le_card hSub
                        rw [List.toFinset_card_of_nodup hNd', List.length_cons, List.length_map,
                          Finset.card_product, Finset.card_range, Finset.card_range] at hCard
                        have hLtTot : st.spkCnt < S.N_spk_tot := by
                          have hTot : S.N_spk_tot = S.N_id * S.N_recv := rfl; have := hCap.1; omega
                        have hLtMSpk : st.spkCnt < M_spk := Nat.lt_min.mpr ⟨by omega, hLtTot⟩
                        simp only [hDup, Bool.false_eq_true, ↓reduceIte, hFU, StateT.run_bind,
                          StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
                          bind_assoc, pure_bind, hF, Bool.false_or]
                        rw [evalDist_bind_true_eq_wp]
                        refine (wp_mono sampleBytes32 fun spkSk => ?_).trans (wp_const_le _ _)
                        rw [evalDist_bind_true_eq_wp]
                        refine (wp_mono sampleRandom64 fun rSpk => ?_).trans (wp_const_le _ _)
                        -- Now split on `dupPk := st.spkBundles.any (·.2.pqPk == pqPk)`!
                        set restBound : ℝ≥0∞ :=
                          ((M_spk * (M_spk - 1) / 2 - (st.spkCnt + 1) * st.spkCnt / 2 : ℕ) : ℝ≥0∞) *
                            (1 / (2 : ℝ≥0∞) ^ 255)
                        rw [evalDist_bind_true_eq_wp]
                        refine (wp_mono (sampleKemKeyGen P)
                          (post' := fun (pqPk, _) =>
                            (if st.spkBundles.any fun p => p.2.pqPk == pqPk then 1 else 0) + restBound)
                          fun (pqPk, pqSk) => ?_).trans ?_
                        · cases hD : st.spkBundles.any fun p => p.2.pqPk == pqPk with
                          | true =>
                              simp only [hD, ↓reduceIte]
                              exact (evalDist_le_one_true _).trans le_self_add
                          | false =>
                              simp only [hD, Bool.false_eq_true, ↓reduceIte, zero_add]
                              rw [evalDist_bind_true_eq_wp]
                              refine (wp_mono _ fun slots => ?_).trans (wp_const_le _ _)
                              rw [evalDist_bind_true_eq_wp]
                              refine (wp_mono _ fun rPq => ?_).trans (wp_const_le _ _)
                              let bEntry : ActiveSpk :=
                                { bIdx := st.spkCnt, spkSk := spkSk,
                                  spkPk := P.x25519Base spkSk, spkPkP8 := P.pow8 (P.x25519Base spkSk),
                                  pqSk := pqSk, pqPk := pqPk, revealed := false, revSlots := slots }
                              have hCap' : SpkCap { st with
                                spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles,
                                spkCnt := st.spkCnt + 1 } :=
                                ⟨by simp [hCap.1], fun x hx => by
                                    rcases List.mem_cons.mp hx with rfl | hM
                                    · exact ⟨u.isLt, j.isLt⟩
                                    · exact hCap.2.1 x hM, hNd'⟩
                              have hOnB' : st.spkCnt + 1 + min qOn' qTot' ≤ activeMOn S b := by
                                dsimp only [qOn', qTot']; simp [isKeyIndOnlineQuery]; omega
                              simpa only [restBound, Nat.add_sub_cancel] using
                                ih _ qOn' qTot' (hBOn.2 _) (hBTot.2 _) _ { m with badPk := false } hCap' hOnB' rfl
                        · rw [wp_add]
                          have hDupLe : wp (sampleKemKeyGen P) (fun (pqPk, _) =>
                                if st.spkBundles.any fun p => p.2.pqPk == pqPk then 1 else 0) ≤
                              (st.spkCnt : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 255) := by
                            rw [hCap.1]
                            have hEqWp : wp (sampleKemKeyGen P) (fun (pqPk, _) =>
                                  if st.spkBundles.any fun p => p.2.pqPk == pqPk then 1 else 0) =
                                𝒟[sampleKemKeyGen P >>= fun (pqPk, _) =>
                                  pure (st.spkBundles.any fun p => p.2.pqPk == pqPk)] {true} := by
                              simp only [evalDist_bind_true_eq_wp, evalDist_pure_true_eq_ite]
                            rw [hEqWp]
                            refine wp_list_any_le (sampleKemKeyGen P) st.spkBundles
                              (fun p kp => p.2.pqPk == kp.1) (1 / (2 : ℝ≥0∞) ^ 255) fun p _ => ?_
                            have hSym : (fun kp : Bytes × Bytes => (pure (p.2.pqPk == kp.1) : ProbComp Bool)) =
                                (fun kp : Bytes × Bytes => (pure (kp.1 == p.2.pqPk) : ProbComp Bool)) := by
                              funext kp; by_cases h : p.2.pqPk = kp.1 <;> simp [h, Ne.symm]
                            rw [hSym]; exact hP.kem_coll_bound p.2.pqPk
                          calc (wp (sampleKemKeyGen P) fun (pqPk, _) =>
                                  if st.spkBundles.any fun p => p.2.pqPk == pqPk then 1 else 0) +
                                wp (sampleKemKeyGen P) (fun _ => restBound)
                              ≤ (st.spkCnt : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 255) + restBound :=
                                  add_le_add hDupLe (wp_const_le _ _)
                            _ = ((st.spkCnt + (M_spk * (M_spk - 1) / 2 - (st.spkCnt + 1) * st.spkCnt / 2) : ℕ) : ℝ≥0∞) *
                                  (1 / (2 : ℝ≥0∞) ^ 255) := by
                                simp only [restBound, Nat.cast_add, add_mul]
                            _ = ((M_spk * (M_spk - 1) / 2 - st.spkCnt * (st.spkCnt - 1) / 2 : ℕ) : ℝ≥0∞) *
                                  (1 / (2 : ℝ≥0∞) ^ 255) := by
                                rw [choose2_step st.spkCnt M_spk hLtMSpk]
            | revealSpkSk u j =>
                refine hNoSpkStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                cases hFB : st.spkBundles.find? fun x => x.1 == (u.val, j.val) with
                | none => simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                | some hit =>
                    simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
                    have hMapFst : (st.spkBundles.map fun (idx, b) =>
                        if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)).map Prod.fst =
                        st.spkBundles.map Prod.fst := by
                      rw [List.map_map]; congr 1; funext ⟨idx, b⟩; dsimp only [Function.comp_apply]; split_ifs <;> rfl
                    refine ⟨⟨by simp [hCap.1], fun x hx => ?_, hMapFst ▸ hCap.2.2⟩, rfl, hF⟩
                    rcases List.mem_map.mp hx with ⟨⟨idx, b⟩, hM, rfl⟩
                    split_ifs <;> exact hCap.2.1 (idx, b) hM
            | initPrin u =>
                refine hNoSpkStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                · simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind,
                    mem_support_bind_iff, mem_support_pure_iff] at hp
                  rcases hp with ⟨_, _, hp⟩; rw [hp]; exact ⟨hCap, rfl, hF⟩
            | corruptIK u =>
                refine hNoSpkStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                cases hFU : st.principals.find? fun x => x.1 == u.val <;>
                  (simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩)
            | genOPK u j o =>
                refine hNoSpkStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                · simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind,
                    mem_support_bind_iff, mem_support_pure_iff] at hp
                  rcases hp with ⟨_, _, hp⟩; rw [hp]; exact ⟨hCap, rfl, hF⟩
            | initiateOPK u i bu | initiateNoOPK u i bu =>
                refine hNoSpkStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch activeInitiateCore at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                · cases hFU : st.principals.find? fun x => x.1 == u.val with
                  | none => simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                  | some _ =>
                      simp only [hFU, stateT_run_ite] at hp
                      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                      · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                        · simp only [StateT.run_bind, StateT.run_lift, bind_assoc,
                            pure_bind, mem_support_bind_iff] at hp
                          rcases hp with ⟨ekASk, _, ⟨res, m1⟩, hPlug, hp⟩
                          have hm1Bad : m1.badPk = false := by
                            cases hFB : st.spkBundles.find? fun x => bu.pqspkB == x.2.pqPk with
                            | none =>
                                simp only [hFB, StateT.run_bind, StateT.run_lift,
                                  bind_assoc, pure_bind, mem_support_bind_iff] at hPlug
                                rcases hPlug with ⟨coins, _, hPlug⟩
                                cases hEnc : P.kemEncaps bu.pqspkB coins with
                                | none =>
                                    simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hPlug
                                    cases hPlug; exact hF
                                | some _ =>
                                    simp only [hEnc, StateT.run_bind, StateT.run_get, StateT.run_set,
                                      StateT.run_pure, pure_bind, mem_support_pure_iff] at hPlug
                                    cases hPlug; exact hF
                            | some bPair =>
                                simp only [hFB] at hPlug
                                cases hFSl : bPair.2.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
                                | none => simp only [hFSl, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug; exact hF
                                | some slot =>
                                    simp only [hFSl] at hPlug
                                    cases hFirst : activeFirstSlot bPair.2.revSlots slot.ct with
                                    | none => simp only [hFirst, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug; exact hF
                                    | some slotMin =>
                                        simp only [hFirst, StateT.run_bind, StateT.run_get,
                                          StateT.run_set, StateT.run_pure, pure_bind,
                                          mem_support_bind_iff, mem_support_pure_iff] at hPlug
                                        rcases hPlug with ⟨⟨_, m0⟩, hRich, hEq⟩
                                        have hm0 : m0 = m := richEvalSlot_state_eq hRich
                                        cases hEq; subst hm0; exact hF
                          cases res with
                          | none => simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hm1Bad⟩
                          | some _ =>
                              simp only [StateT.run_bind, StateT.run_lift, bind_assoc,
                                pure_bind, mem_support_bind_iff] at hp
                              rcases hp with ⟨_, _, hp⟩
                              cases hHon : activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
                                (simp only [hHon, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hm1Bad⟩)
            | acceptOPK kB j o hdr | acceptNoOPK kB j l hdr =>
                refine hNoSpkStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch activeAcceptCore at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                  · cases hFK : st.principals.find? fun x => x.1 == kB.val with
                    | none => simp only [hFK, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                    | some _ =>
                        simp only [hFK] at hp
                        cases hFB : st.spkBundles.find? fun x => x.1 == (kB.val, j.val) with
                        | none => simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                        | some bPair =>
                            simp only [hFB] at hp
                            split at hp
                            · simp only [stateT_run_ite] at hp
                              rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                              · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                                · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                                  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                                  · simp only [StateT.run_bind, mem_support_bind_iff] at hp
                                    rcases hp with ⟨⟨⟨dk?, _⟩, m1⟩, hPlug, hp⟩
                                    have hm1Bad : m1.badPk = false := by
                                      cases hFirst : activeFirstSlot bPair.2.revSlots hdr.kemCt with
                                      | none =>
                                          simp only [hFirst] at hPlug
                                          cases hDec : P.kemDecaps bPair.2.pqSk hdr.kemCt with
                                          | none =>
                                              simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hPlug
                                              cases hPlug; exact hF
                                          | some _ =>
                                              simp only [hDec, StateT.run_bind, StateT.run_get, StateT.run_set,
                                                StateT.run_pure, pure_bind, mem_support_pure_iff] at hPlug
                                              cases hPlug; exact hF
                                      | some slotMin =>
                                          simp only [hFirst, StateT.run_bind, StateT.run_get,
                                            StateT.run_set, StateT.run_pure, pure_bind,
                                            mem_support_bind_iff, mem_support_pure_iff] at hPlug
                                          rcases hPlug with ⟨⟨_, m0⟩, hRich, hEq⟩
                                          have hm0 : m0 = m := richEvalSlot_state_eq hRich
                                          cases hEq; subst hm0; exact hF
                                    cases dk? with
                                    | none => simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hm1Bad⟩
                                    | some _ =>
                                        simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
                                          pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
                                        rcases hp with ⟨_, _, hp⟩; rw [hp]; exact ⟨hCap, rfl, hm1Bad⟩
                            · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
            | testSession sid =>
                refine hNoSpkStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                cases hFS : st.sessions.find? fun s => s.sid == sid with
                | some e =>
                    simp only [hFS, stateT_run_ite] at hp
                    rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                      (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩)
                | none =>
                    simp only [hFS] at hp
                    cases hFR : st.respSessions.find? fun r => r.sid == sid with
                    | none => simp only [hFR, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                    | some r =>
                        simp only [hFR, stateT_run_ite] at hp
                        rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                          (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩)
            | roQuery sec =>
                refine hNoSpkStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                  (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩)
            | revealDhSecrets =>
                refine hNoSpkStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                  (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩)
            | revealSessionKey sid =>
                refine hNoSpkStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                cases hFS : st.sessions.find? fun s => s.sid == sid with
                | some e =>
                    simp only [hFS, stateT_run_ite] at hp
                    rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                      (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩)
                | none =>
                    simp only [hFS] at hp
                    cases hFR : st.respSessions.find? fun r => r.sid == sid with
                    | none => simp only [hFR, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩
                    | some r =>
                        simp only [hFR, stateT_run_ite] at hp
                        rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                          (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩)
            | registerKey sk =>
                refine hNoSpkStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                  (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hCap, rfl, hF⟩)
  unfold activePrfRichRun
  simp only [bind_assoc, pure_bind]
  rw [evalDist_bind_true_eq_wp]
  refine (wp_mono ($ᵗ Bool) fun secb => ?_).trans (wp_const_le _ _)
  have h0 := hInd A.1.run b.q_on b.q_total A.2.2.2.2.2 A.2.2.2.2.1 (ActiveCoreState.empty S secb)
    (Hop4Meta.empty S) ⟨rfl, fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩
    (by simp [ActiveCoreState.empty, activeMOn]) rfl
  simpa only [ActiveCoreState.empty, Nat.zero_mul, Nat.zero_div, Nat.sub_zero, nat_choose2_div_pow] using h0

/-- Dynamic initiator `dh2` collision bound on `activePrfRichRun`:
`Pr[finalMeta.badDh2] ≤ (M_send * (M_send - 1)) / 2^251`. -/
theorem pr_rich_badDh2_le {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P)
    (roMode allowRevealDh : Bool) (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[activePrfRichRun P b roMode allowRevealDh A.1 >>= fun (_, _, _, m) => pure m.badDh2] {true} ≤
      ((activeMSend S b * (activeMSend S b - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 := by
  set M_send := activeMSend S b
  let SendInv (st : ActiveCoreState S) (m : Hop4Meta S) : Prop :=
    st.sendCnt = m.initMeta.length ∧
    (∀ p ∈ st.principals, p.2.secIKA0.length = 32 ∧ p.2.ikAPk = P.x25519Base p.2.secIKA0 ∧
      p.2.ikAPkP8 = P.pow8 p.2.ikAPk) ∧
    (∀ p8 ∈ st.advKeysP8, ∃ sk, sk.length = 32 ∧ p8 = P.pow8 (P.x25519Base sk)) ∧
    (∀ p ∈ st.spkBundles, p.2.revSlots.map (·.sIdx) = (List.range M_send).reverse)
  have hKoskSk : ∀ {st : ActiveCoreState S} {m : Hop4Meta S}, SendInv st m →
      ∀ {ikB spkB : Bytes} {opkB? : Option Bytes},
      activeKoskBundleOk st.principals st.spkBundles st.opkEntries st.advKeysP8
        (P.pow8 ikB) spkB opkB? = true →
      ∃ skB, skB.length = 32 ∧ P.pow8 ikB = P.pow8 (P.x25519Base skB) := by
    intro st m hInv ikB spkB opkB? hKosk
    unfold activeKoskBundleOk at hKosk
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hKosk
    rcases hKosk.1.1 with hHon | hAdv
    · cases hF : activeFindHonestPrin st.principals (P.pow8 ikB) with
      | none => simp [hF] at hHon
      | some p =>
          unfold activeFindHonestPrin at hF
          have hMem := List.mem_of_find?_eq_some hF
          have hEqB := List.find?_some hF; dsimp only at hEqB
          have hEq := beq_iff_eq.mp hEqB
          obtain ⟨hLen, hBase, hP8⟩ := hInv.2.1 p hMem
          exact ⟨p.2.secIKA0, hLen, hEq.trans (hP8.trans (congrArg P.pow8 hBase))⟩
    · simp only [ActiveEval.activeIsAdvReg, List.any_eq_true, beq_iff_eq] at hAdv
      rcases hAdv with ⟨p8, hMem, hEq⟩
      obtain ⟨sk, hLen, hP8⟩ := hInv.2.2.1 p8 hMem
      exact ⟨sk, hLen, hEq.trans hP8⟩
  have hInd : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (qOn qTot qSend : Nat),
      oa.IsQueryBoundP isKeyIndOnlineQuery qOn →
      oa.IsQueryBoundP (fun q => isGameQuery q = true) qTot →
      oa.IsQueryBoundP isKeyIndSendQuery qSend →
      ∀ (st : ActiveCoreState S) (m : Hop4Meta S),
        SendInv st m →
        st.sendCnt + min (min qOn qTot) qSend ≤ M_send →
        m.badDh2 = false →
        𝒟[(simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) oa).run (st, m) >>=
          fun (_, _, m') => pure m'.badDh2] {true} ≤
          ((M_send * (M_send - 1) / 2 - st.sendCnt * (st.sendCnt - 1) / 2 : ℕ) : ℝ≥0∞) *
            (1 / (2 : ℝ≥0∞) ^ 250) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro _ _ _ _ _ _ st m _ _ hF; simp [simulateQ_pure, StateT.run_pure, hF]
    | query_bind q k ih =>
        intro qOn qTot qSend hBOn hBTot hBSend st m hInv hSendB hF
        rw [isQueryBoundP_query_bind_iff] at hBOn hBTot hBSend
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, StateT.run_bind, bind_assoc]
        cases q with
        | inl u =>
            have hUnif : (activePrfRichImpl P M_send roMode allowRevealDh (.inl u)).run (st, m) =
                ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => pure (v, (st, m))) := rfl
            rw [hUnif]; simp only [bind_assoc, pure_bind]
            rw [evalDist_bind_true_eq_wp]
            refine (wp_mono_of_support _ fun v _ =>
              ih v qOn qTot qSend
                (by have h := hBOn.2 v; simp only [isKeyIndOnlineQuery, ↓reduceIte] at h; exact h)
                (by have h := hBTot.2 v; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at h; exact h)
                (by have h := hBSend.2 v; simp only [isKeyIndSendQuery, ↓reduceIte] at h; exact h)
                st m hInv hSendB hF).trans
              (wp_const_le _ _)
        | inr kq =>
            let qOn' := if isKeyIndOnlineQuery (.inr kq) then qOn - 1 else qOn
            let qTot' := qTot - 1
            let qSend' := if isKeyIndSendQuery (.inr kq) then qSend - 1 else qSend
            have hQTot : 0 < qTot := hBTot.1.resolve_left (by simp [isGameQuery])
            have hNoSendStep :
                (∀ p ∈ support ((activePrfRichStep P M_send roMode allowRevealDh kq st).run m),
                  SendInv p.1.2 p.2 ∧ p.1.2.sendCnt = st.sendCnt ∧ p.2.badDh2 = false) →
                𝒟[(activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>= fun ((r, st'), m') =>
                    (simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) (k r)).run (st', m') >>=
                      fun (_, _, m'') => pure m''.badDh2] {true} ≤
                  ((M_send * (M_send - 1) / 2 - st.sendCnt * (st.sendCnt - 1) / 2 : ℕ) : ℝ≥0∞) *
                    (1 / (2 : ℝ≥0∞) ^ 250) := by
              intro hPres
              rw [evalDist_bind_true_eq_wp]
              refine (wp_mono_of_support _ fun ((r, st'), m') hp => ?_).trans (wp_const_le _ _)
              obtain ⟨hInv', hCnt', hBad'⟩ := hPres ((r, st'), m') hp
              have hSendB' : st'.sendCnt + min (min qOn' qTot') qSend' ≤ M_send := by
                rw [hCnt']; dsimp only [qOn', qTot', qSend']; split_ifs <;> omega
              rw [← hCnt']
              exact ih r qOn' qTot' qSend' (hBOn.2 r) (hBTot.2 r) (hBSend.2 r) st' m' hInv' hSendB' hBad'
            have hInitArm : ∀ (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput),
                isKeyIndOnlineQuery (.inr kq) → isKeyIndSendQuery (.inr kq) →
                querySid? kq = some sid →
                (activePrfRichStep P M_send roMode allowRevealDh kq st).run m =
                  (activeInitiateCore P isOpk sid u bu
                    (fun st' bu dh1 dh2 dh3 dh4? => do
                      match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
                      | none =>
                          let coins ← StateT.lift sampleBytes32
                          match P.kemEncaps bu.pqspkB coins with
                          | none => return none
                          | some (ss, ct) =>
                              let m0 ← get
                              let dupDh2 := m0.initMeta.any fun p => p.2.1 == dh2
                              let initMeta' := match querySid? kq with
                                | some sid0 => (sid0, dh2, none) :: m0.initMeta
                                | none => m0.initMeta
                              set { m0 with initMeta := initMeta', badDh2 := m0.badDh2 || dupDh2 }
                              return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
                      | some (_, bE) =>
                          match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
                          | none => return none
                          | some slot =>
                              match activeFirstSlot bE.revSlots slot.ct with
                              | none => return none
                              | some slotMin =>
                                  let tag : ActiveTag := ((bE.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
                                  let (dk, cache') ← richEvalSlot st' tag
                                  let m0 ← get
                                  let dupDh2 := m0.initMeta.any fun p => p.2.1 == dh2
                                  let initMeta' := match querySid? kq with
                                    | some sid0 => (sid0, dh2, some tag) :: m0.initMeta
                                    | none => m0.initMeta
                                  set { m0 with initMeta := initMeta', badDh2 := m0.badDh2 || dupDh2 }
                                  return some (slot.ct, dk, cache'))
                    st).run m →
                𝒟[(activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>= fun ((r, st'), m') =>
                    (simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) (k r)).run (st', m') >>=
                      fun (_, _, m'') => pure m''.badDh2] {true} ≤
                  ((M_send * (M_send - 1) / 2 - st.sendCnt * (st.sendCnt - 1) / 2 : ℕ) : ℝ≥0∞) *
                    (1 / (2 : ℝ≥0∞) ^ 250) := by
              intro isOpk sid u bu hIsOn hIsSend hQSid hStepDef
              rw [hStepDef, hQSid]
              have hOnPos : 0 < qOn := hBOn.1.resolve_left (not_not.mpr hIsOn)
              have hSendPos : 0 < qSend := hBSend.1.resolve_left (not_not.mpr hIsSend)
              have hLtMSend : st.sendCnt < M_send := by omega
              have hSendBNext : st.sendCnt + 1 + min (min qOn' qTot') qSend' ≤ M_send := by
                dsimp only [qOn', qTot', qSend']; simp only [hIsOn, hIsSend, ↓reduceIte]; omega
              have hSendBSame : st.sendCnt + min (min qOn' qTot') qSend' ≤ M_send := by omega
              unfold activeInitiateCore
              simp only [stateT_run_ite]
              refine ite_bind_evalDist_le (fun _ => ?_) (fun hPre => ?_)
              · simp only [StateT.run_pure, pure_bind]
                exact ih .noneResp qOn' qTot' qSend' (hBOn.2 _) (hBTot.2 _) (hBSend.2 _) st m hInv hSendBSame hF
              · have hPre' := eq_true_of_not_not_eq_true hPre
                simp only [Bool.and_eq_true, beq_iff_eq] at hPre'
                have hIkLen : bu.ikB.length = 32 := hPre'.1.2.1.1.1
                have hPqLen : bu.pqspkB.length = kyberPkLen := hPre'.1.2.1.2
                cases st.principals.find? fun p => p.1 == u.val with
                | none =>
                    simp only [StateT.run_pure, pure_bind]
                    exact ih .noneResp qOn' qTot' qSend' (hBOn.2 _) (hBTot.2 _) (hBSend.2 _) st m hInv hSendBSame hF
                | some uPair =>
                    dsimp only
                    simp only [stateT_run_ite]
                    refine ite_bind_evalDist_le (fun _ => ?_) (fun hKoskNeg => ?_)
                    · simp only [StateT.run_pure, pure_bind]
                      exact ih .noneResp qOn' qTot' qSend' (hBOn.2 _) (hBTot.2 _) (hBSend.2 _) st m hInv hSendBSame hF
                    · have hKosk := eq_true_of_not_not_eq_true hKoskNeg
                      obtain ⟨skB, hSkBLen, hIkP8⟩ := hKoskSk hInv hKosk
                      refine ite_bind_evalDist_le (fun _ => ?_) (fun _ => ?_)
                      · simp only [StateT.run_pure, pure_bind]
                        exact ih .noneResp qOn' qTot' qSend' (hBOn.2 _) (hBTot.2 _) (hBSend.2 _) st m hInv hSendBSame hF
                      · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
                        set restBound : ℝ≥0∞ :=
                          ((M_send * (M_send - 1) / 2 - (st.sendCnt + 1) * st.sendCnt / 2 : ℕ) : ℝ≥0∞) *
                            (1 / (2 : ℝ≥0∞) ^ 250)
                        rw [evalDist_bind_true_eq_wp]
                        refine (wp_mono sampleBytes32
                          (post' := fun ekASk =>
                            (if m.initMeta.any fun p => p.2.1 == P.x25519 ekASk bu.ikB then 1 else 0) + restBound)
                          fun ekASk => ?_).trans ?_
                        · cases hDup : m.initMeta.any fun p => p.2.1 == P.x25519 ekASk bu.ikB with
                          | true =>
                              simp only [↓reduceIte]
                              exact (evalDist_le_one_true _).trans le_self_add
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                              rw [evalDist_bind_true_eq_wp]
                              refine (wp_mono_of_support _ fun ⟨res, m1⟩ hPlug => ?_).trans (wp_const_le _ _)
                              cases res with
                              | none =>
                                  exfalso
                                  cases hFB : st.spkBundles.find? fun x => bu.pqspkB == x.2.pqPk with
                                  | none =>
                                      simp only [hFB, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
                                        mem_support_bind_iff] at hPlug
                                      rcases hPlug with ⟨coins, hC, hPlug⟩
                                      have hSome := hP.kemEncaps_isSome bu.pqspkB coins hPqLen
                                        (length_of_mem_support_sampleBytes32 hC)
                                      cases hEnc : P.kemEncaps bu.pqspkB coins with
                                      | none => simp [hEnc] at hSome
                                      | some pair =>
                                          simp only [hEnc, StateT.run_bind, StateT.run_get, StateT.run_set,
                                            StateT.run_pure, pure_bind, mem_support_pure_iff] at hPlug
                                          cases hPlug
                                  | some bPair =>
                                      have hOrd := hInv.2.2.2 bPair (List.mem_of_find?_eq_some hFB)
                                      have hMemCnt : st.sendCnt ∈ bPair.2.revSlots.map (·.sIdx) := by
                                        rw [hOrd, List.mem_reverse, List.mem_range]; exact hLtMSend
                                      rcases List.mem_map.mp hMemCnt with ⟨sl0, hSl0, hSl0Eq⟩
                                      simp only [hFB] at hPlug
                                      cases hFSl : bPair.2.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
                                      | none =>
                                          exact absurd (beq_iff_eq.mpr hSl0Eq)
                                            (by simpa using List.find?_eq_none.mp hFSl sl0 hSl0)
                                      | some slot =>
                                          have hSlotMem : slot ∈ bPair.2.revSlots.reverse :=
                                            List.mem_reverse.mpr (List.mem_of_find?_eq_some hFSl)
                                          simp only [hFSl] at hPlug
                                          cases hFirst : activeFirstSlot bPair.2.revSlots slot.ct with
                                          | none =>
                                              unfold activeFirstSlot at hFirst
                                              exact absurd (beq_self_eq_true slot.ct)
                                                (by simpa using List.find?_eq_none.mp hFirst slot hSlotMem)
                                          | some slotMin =>
                                              simp only [hFirst, StateT.run_bind, StateT.run_get,
                                                StateT.run_set, StateT.run_pure, pure_bind,
                                                mem_support_bind_iff, mem_support_pure_iff] at hPlug
                                              rcases hPlug with ⟨⟨_, _⟩, _, hEq⟩
                                              cases hEq
                              | some triple =>
                                  have hm1 : m1.initMeta.length = m.initMeta.length + 1 ∧ m1.badDh2 = false := by
                                    cases hFB : st.spkBundles.find? fun x => bu.pqspkB == x.2.pqPk with
                                    | none =>
                                        simp only [hFB, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
                                          mem_support_bind_iff] at hPlug
                                        rcases hPlug with ⟨coins, _, hPlug⟩
                                        cases hEnc : P.kemEncaps bu.pqspkB coins with
                                        | none =>
                                            simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
                                        | some _ =>
                                            simp only [hEnc, StateT.run_bind, StateT.run_get, StateT.run_set,
                                              StateT.run_pure, pure_bind, mem_support_pure_iff,
                                              Prod.mk.injEq] at hPlug
                                            rcases hPlug with ⟨_, rfl⟩; simp [hF, hDup]
                                    | some bPair =>
                                        simp only [hFB] at hPlug
                                        cases hFSl : bPair.2.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
                                        | none => simp only [hFSl, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
                                        | some slot =>
                                            simp only [hFSl] at hPlug
                                            cases hFirst : activeFirstSlot bPair.2.revSlots slot.ct with
                                            | none => simp only [hFirst, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
                                            | some slotMin =>
                                                simp only [hFirst, StateT.run_bind, StateT.run_get,
                                                  StateT.run_set, StateT.run_pure, pure_bind,
                                                  mem_support_bind_iff, mem_support_pure_iff] at hPlug
                                                rcases hPlug with ⟨⟨_, m0⟩, hRich, hEq⟩
                                                have hm0 : m0 = m := richEvalSlot_state_eq hRich
                                                cases hEq; subst hm0; simp [hF, hDup]
                                  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
                                  rw [evalDist_bind_true_eq_wp]
                                  refine (wp_mono _ fun drKeyRand => ?_).trans (wp_const_le _ _)
                                  cases activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
                                    (simp only [StateT.run_pure, pure_bind]
                                     refine le_trans (ih _ qOn' qTot' qSend' (hBOn.2 _) (hBTot.2 _) (hBSend.2 _) _ m1
                                       ⟨by rw [hm1.1, hInv.1], hInv.2.1, hInv.2.2⟩ hSendBNext hm1.2)
                                       (le_of_eq (by simp only [restBound, Nat.add_sub_cancel])))
                        · rw [wp_add]
                          have hDh2Eq : ∀ ekASk : Bytes, P.x25519 ekASk bu.ikB = P.x25519 skB (P.x25519Base ekASk) := fun ekASk => by
                            rw [hP.x25519_pow8_congr ekASk bu.ikB (P.x25519Base skB) hIkLen (hP.x25519Base_len skB) hIkP8,
                              hP.x25519_comm]
                          have hDupLe : wp sampleBytes32 (fun ekASk =>
                                if m.initMeta.any fun p => p.2.1 == P.x25519 ekASk bu.ikB then 1 else 0) ≤
                              (st.sendCnt : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) := by
                            rw [hInv.1]
                            have hEqWp : wp sampleBytes32 (fun ekASk =>
                                  if m.initMeta.any fun p => p.2.1 == P.x25519 ekASk bu.ikB then 1 else 0) =
                                𝒟[sampleBytes32 >>= fun ekASk =>
                                  pure (m.initMeta.any fun p => p.2.1 == P.x25519 ekASk bu.ikB)] {true} := by
                              simp only [evalDist_bind_true_eq_wp, evalDist_pure_true_eq_ite]
                            rw [hEqWp]
                            refine wp_list_any_le sampleBytes32 m.initMeta
                              (fun p ekASk => p.2.1 == P.x25519 ekASk bu.ikB) (1 / (2 : ℝ≥0∞) ^ 250) fun p _ => ?_
                            have hSym : (fun ekASk : Bytes => (pure (p.2.1 == P.x25519 ekASk bu.ikB) : ProbComp Bool)) =
                                (fun ekASk : Bytes => (pure (P.x25519 skB (P.x25519Base ekASk) == p.2.1) : ProbComp Bool)) := by
                              funext ekASk; rw [hDh2Eq ekASk]
                              by_cases h : p.2.1 = P.x25519 skB (P.x25519Base ekASk) <;> simp [h, Ne.symm]
                            rw [hSym]; exact pr_x25519_eq_le hP hSkBLen p.2.1
                          calc wp sampleBytes32 (fun ekASk =>
                                  if m.initMeta.any fun p => p.2.1 == P.x25519 ekASk bu.ikB then 1 else 0) +
                                wp sampleBytes32 (fun _ => restBound)
                              ≤ (st.sendCnt : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) + restBound :=
                                add_le_add hDupLe (wp_const_le _ _)
                            _ = ((st.sendCnt + (M_send * (M_send - 1) / 2 - (st.sendCnt + 1) * st.sendCnt / 2) : ℕ) : ℝ≥0∞) *
                                  (1 / (2 : ℝ≥0∞) ^ 250) := by
                                simp only [restBound, Nat.cast_add, add_mul]
                            _ = ((M_send * (M_send - 1) / 2 - st.sendCnt * (st.sendCnt - 1) / 2 : ℕ) : ℝ≥0∞) *
                                  (1 / (2 : ℝ≥0∞) ^ 250) := by
                                rw [choose2_step st.sendCnt M_send hLtMSend]
            have hStepUnfold :
                (activePrfRichImpl P M_send roMode allowRevealDh (.inr kq)).run (st, m) =
                ((activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>=
                  fun ((r, st'), m') => pure (r, (st', m'))) := rfl
            rw [hStepUnfold]; simp only [bind_assoc, pure_bind]
            cases kq with
            | initiateOPK u i bu => exact hInitArm true (.sendOPK u i) u bu trivial trivial rfl rfl
            | initiateNoOPK u i bu => exact hInitArm false (.sendNoOPK u i) u bu trivial trivial rfl rfl
            | initPrin u =>
                refine hNoSendStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                · simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind,
                    mem_support_bind_iff, mem_support_pure_iff] at hp
                  rcases hp with ⟨sk, hSk, hp⟩; rw [hp]
                  refine ⟨⟨hInv.1, fun x hx => ?_, hInv.2.2.1, hInv.2.2.2⟩, rfl, hF⟩
                  rcases List.mem_cons.mp hx with rfl | hM
                  · exact ⟨length_of_mem_support_sampleBytes32 hSk, rfl, rfl⟩
                  · exact hInv.2.1 x hM
            | corruptIK u =>
                refine hNoSendStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                cases hFU : st.principals.find? fun x => x.1 == u.val with
                | none => simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                | some _ =>
                    simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
                    refine ⟨⟨hInv.1, fun x hx => ?_, hInv.2.2.1, hInv.2.2.2⟩, rfl, hF⟩
                    rcases List.mem_map.mp hx with ⟨⟨idx, e⟩, hM, rfl⟩
                    split_ifs <;> exact hInv.2.1 (idx, e) hM
            | genSPK u j =>
                refine hNoSendStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                · cases hFU : st.principals.find? fun x => x.1 == u.val with
                  | none => simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                  | some _ =>
                      simp only [hFU, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
                        StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
                      rcases hp with ⟨_, _, _, _, ⟨pqPk, pqSk⟩, hPkSk, slots, hSl, _, _, hp⟩
                      have hPkLen : pqPk.length = kyberPkLen := by
                        simp only [sampleKemKeyGen, mem_support_bind_iff, mem_support_pure_iff] at hPkSk
                        rcases hPkSk with ⟨seed, _, hEq⟩
                        have h1 := congrArg Prod.fst hEq; dsimp only at h1; rw [h1]; exact (hP.kemKeyGen_valid seed).1
                      have hOrd := genNormalSlotsLean_order hP hPkLen hSl
                      rw [hp]
                      refine ⟨⟨hInv.1, hInv.2.1, hInv.2.2.1, fun x hx => ?_⟩, rfl, hF⟩
                      rcases List.mem_cons.mp hx with rfl | hM
                      · exact hOrd
                      · exact hInv.2.2.2 x hM
            | genOPK u j o =>
                refine hNoSendStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                · simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind,
                    mem_support_bind_iff, mem_support_pure_iff] at hp
                  rcases hp with ⟨_, _, hp⟩; rw [hp]; exact ⟨hInv, rfl, hF⟩
            | acceptOPK kB j o hdr | acceptNoOPK kB j l hdr =>
                refine hNoSendStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch activeAcceptCore at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                  · cases hFK : st.principals.find? fun x => x.1 == kB.val with
                    | none => simp only [hFK, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                    | some _ =>
                        simp only [hFK] at hp
                        cases hFB : st.spkBundles.find? fun x => x.1 == (kB.val, j.val) with
                        | none => simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                        | some bPair =>
                            simp only [hFB] at hp
                            split at hp
                            · simp only [stateT_run_ite] at hp
                              rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                              · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                                · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                                  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                                  · simp only [StateT.run_bind, mem_support_bind_iff] at hp
                                    rcases hp with ⟨⟨⟨dk?, _⟩, m1⟩, hPlug, hp⟩
                                    have hm1 : m1.initMeta = m.initMeta ∧ m1.badDh2 = false := by
                                      cases hFirst : activeFirstSlot bPair.2.revSlots hdr.kemCt with
                                      | none =>
                                          simp only [hFirst] at hPlug
                                          cases hDec : P.kemDecaps bPair.2.pqSk hdr.kemCt with
                                          | none =>
                                              simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hPlug
                                              cases hPlug; exact ⟨rfl, hF⟩
                                          | some _ =>
                                              simp only [hDec, StateT.run_bind, StateT.run_get, StateT.run_set,
                                                StateT.run_pure, pure_bind, mem_support_pure_iff] at hPlug
                                              cases hPlug; exact ⟨rfl, hF⟩
                                      | some slotMin =>
                                          simp only [hFirst, StateT.run_bind, StateT.run_get,
                                            StateT.run_set, StateT.run_pure, pure_bind,
                                            mem_support_bind_iff, mem_support_pure_iff] at hPlug
                                          rcases hPlug with ⟨⟨_, m0⟩, hRich, hEq⟩
                                          have hm0 : m0 = m := richEvalSlot_state_eq hRich
                                          cases hEq; subst hm0; exact ⟨rfl, hF⟩
                                    cases dk? with
                                    | none =>
                                        simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
                                        exact ⟨⟨hm1.1.symm ▸ hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩, rfl, hm1.2⟩
                                    | some _ =>
                                        simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
                                          pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
                                        rcases hp with ⟨_, _, hp⟩; rw [hp]
                                        exact ⟨⟨hm1.1.symm ▸ hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩, rfl, hm1.2⟩
                            · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
            | testSession sid =>
                refine hNoSendStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                cases hFS : st.sessions.find? fun s => s.sid == sid with
                | some e =>
                    simp only [hFS, stateT_run_ite] at hp
                    rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                      (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩)
                | none =>
                    simp only [hFS] at hp
                    cases hFR : st.respSessions.find? fun r => r.sid == sid with
                    | none => simp only [hFR, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                    | some r =>
                        simp only [hFR, stateT_run_ite] at hp
                        rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                          (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩)
            | roQuery sec =>
                refine hNoSendStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                  (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩)
            | revealDhSecrets =>
                refine hNoSendStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                  (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩)
            | revealSessionKey sid =>
                refine hNoSendStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                cases hFS : st.sessions.find? fun s => s.sid == sid with
                | some e =>
                    simp only [hFS, stateT_run_ite] at hp
                    rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                      (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩)
                | none =>
                    simp only [hFS] at hp
                    cases hFR : st.respSessions.find? fun r => r.sid == sid with
                    | none => simp only [hFR, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                    | some r =>
                        simp only [hFR, stateT_run_ite] at hp
                        rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
                          (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩)
            | registerKey sk =>
                refine hNoSendStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                simp only [stateT_run_ite] at hp
                rcases mem_support_ite_cases hp with ⟨hLen, hp⟩ | ⟨_, hp⟩
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
                  refine ⟨⟨hInv.1, hInv.2.1, fun p8 hp8 => ?_, hInv.2.2.2⟩, rfl, hF⟩
                  rcases List.mem_cons.mp hp8 with rfl | hM
                  · exact ⟨sk, beq_iff_eq.mp hLen, rfl⟩
                  · exact hInv.2.2.1 p8 hM
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
            | revealSpkSk u j =>
                refine hNoSendStep fun p hp => ?_
                unfold activePrfRichStep activeDispatch at hp
                cases hFB : st.spkBundles.find? fun x => x.1 == (u.val, j.val) with
                | none => simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, rfl, hF⟩
                | some _ =>
                    simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
                    refine ⟨⟨hInv.1, hInv.2.1, hInv.2.2.1, fun x hx => ?_⟩, rfl, hF⟩
                    rcases List.mem_map.mp hx with ⟨⟨idx, b⟩, hM, rfl⟩
                    split_ifs <;> exact hInv.2.2.2 (idx, b) hM
  unfold activePrfRichRun
  simp only [bind_assoc, pure_bind]
  rw [evalDist_bind_true_eq_wp]
  refine (wp_mono ($ᵗ Bool) fun secb => ?_).trans (wp_const_le _ _)
  have h0 := hInd A.1.run b.q_on b.q_total S.N_send_tot A.2.2.2.2.2 A.2.2.2.2.1 A.2.2.1
    (ActiveCoreState.empty S secb) (Hop4Meta.empty S)
    ⟨rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
    (by simp only [ActiveCoreState.empty, Nat.zero_add]; exact le_rfl) rfl
  simpa only [ActiveCoreState.empty, Nat.zero_mul, Nat.zero_div, Nat.sub_zero, nat_choose2_div_pow] using h0

/-! ## §3. Structural Invariant `RichInv`, Algebraic Partner-Tag Lemmas, and `isDeadRich` -/

theorem mem_unique_of_map_nodup {α β : Type} {f : α → β} {l : List α}
    (hNd : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hEq : f a = f b) :
    a = b := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at hNd
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (hEq ▸ List.mem_map_of_mem hb') hNd.1
      · exact absurd (hEq.symm ▸ List.mem_map_of_mem ha') hNd.1
      · exact ih hNd.2 ha' hb'

theorem find?_eq_some_of_mem_map_nodup {α β : Type} [BEq β] [LawfulBEq β] {f : α → β} {l : List α}
    (hNd : (l.map f).Nodup) {a : α} (ha : a ∈ l) :
    l.find? (fun x => f x == f a) = some a := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at hNd
      rcases List.mem_cons.mp ha with rfl | ha'
      · simp
      · have hNe : f x ≠ f a := fun h => hNd.1 (h ▸ List.mem_map_of_mem ha')
        simp [beq_false_of_ne hNe, ih hNd.2 ha']

theorem richEvalSlot_support {S : Setup} {st : ActiveCoreState S} {tag : ActiveTag}
    {m : Hop4Meta S} {res : (DRKey × List ActivePrfEntry) × Hop4Meta S}
    (hSup : res ∈ support ((richEvalSlot st tag).run m)) :
    res.2 = m ∧
    activeFindPrfCache res.1.2 tag.1.1 tag.1.2 tag.2 = some res.1.1 ∧
    (∀ b s d v, activeFindPrfCache st.prfCache b s d = some v →
      activeFindPrfCache res.1.2 b s d = some v) ∧
    ((st.prfCache.map fun e => (e.1, e.2.1)).Nodup →
      (res.1.2.map fun e => (e.1, e.2.1)).Nodup) ∧
    ((res.1.2 = st.prfCache ∧ activeFindPrfCache st.prfCache tag.1.1 tag.1.2 tag.2 = some res.1.1) ∨
     (res.1.2 = (tag.1, (tag.2, res.1.1)) :: st.prfCache ∧
      activeFindPrfCache st.prfCache tag.1.1 tag.1.2 tag.2 = none)) := by
  unfold richEvalSlot at hSup
  cases hF : activeFindPrfCache st.prfCache tag.1.1 tag.1.2 tag.2 with
  | some dk =>
      simp only [hF, StateT.run_pure, mem_support_pure_iff] at hSup
      subst hSup
      exact ⟨rfl, hF, fun _ _ _ _ h => h, id, Or.inl ⟨rfl, rfl⟩⟩
  | none =>
      simp only [hF, StateT.run_bind, StateT.run_lift, StateT.run_pure,
        mem_support_bind_iff, mem_support_pure_iff] at hSup
      rcases hSup with ⟨⟨dk, m0⟩, ⟨dk', _, hPair⟩, rfl⟩
      rcases hPair with ⟨rfl, rfl⟩
      refine ⟨rfl, ?_, ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
      · simp [activeFindPrfCache]
      · intro b s d v hv
        have hNe : ¬ (tag.1 == (b, s) && tag.2 == d) = true := by
          intro hEq
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          rcases hEq with ⟨h1, h2⟩
          have hb : b = tag.1.1 := (congrArg Prod.fst h1).symm
          have hs : s = tag.1.2 := (congrArg Prod.snd h1).symm
          rw [hb, hs, ← h2, hF] at hv; cases hv
        have hFalse : (tag.1 == (b, s) && tag.2 == d) = false := Bool.eq_false_iff.mpr hNe
        simp only [activeFindPrfCache, List.find?_cons, hFalse]
        exact hv
      · intro hNd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hNd⟩
        intro hMem
        rcases List.mem_map.mp hMem with ⟨e, he, hEq⟩
        have hNone := Option.map_eq_none_iff.mp hF
        have hP := List.find?_eq_none.mp hNone e he
        have h1 : e.1 = tag.1 := congrArg Prod.fst hEq
        have h2 : e.2.1 = tag.2 := congrArg Prod.snd hEq
        have hT : (e.1 == (tag.1.1, tag.1.2) && e.2.1 == tag.2) = true := by
          simp [h1, h2]
        exact hP hT

/-- Full structural & algebraic provenance invariant for `activePrfRichStep`. -/
structure RichInv {S : Setup} (P : Primitives) (M_send : Nat)
    (st : ActiveCoreState S) (m : Hop4Meta S) : Prop where
  prinsNodup : (st.principals.map Prod.fst).Nodup
  prinsWf : ∀ p ∈ st.principals,
    p.2.secIKA0.length = 32 ∧ p.2.ikAPk = P.x25519Base p.2.secIKA0 ∧
    p.2.ikAPkP8 = P.pow8 p.2.ikAPk
  advWf : ∀ p8 ∈ st.advKeysP8, ∃ sk, sk.length = 32 ∧ p8 = P.pow8 (P.x25519Base sk)
  spksNodup : (st.spkBundles.map Prod.fst).Nodup
  spkCntEq : st.spkCnt = st.spkBundles.length
  spksWf : ∀ p ∈ st.spkBundles,
    p.2.bIdx < st.spkCnt ∧
    p.2.spkSk.length = 32 ∧ p.2.spkPk = P.x25519Base p.2.spkSk ∧
    p.2.spkPkP8 = P.pow8 p.2.spkPk ∧
    p.2.revSlots.map (·.sIdx) = (List.range M_send).reverse ∧
    (∃ e, (p.1.1, e) ∈ st.principals)
  spksBIdxNodup : (st.spkBundles.map fun p => p.2.bIdx).Nodup
  spksPqPkNodup : m.badPk = false → (st.spkBundles.map fun p => p.2.pqPk).Nodup
  opksNodup : (st.opkEntries.map Prod.fst).Nodup
  opksWf : ∀ p ∈ st.opkEntries,
    p.2.opkSk.length = 32 ∧ p.2.opkPk = P.x25519Base p.2.opkSk ∧
    p.2.opkPkP8 = P.pow8 p.2.opkPk
  prfCacheNodup : (st.prfCache.map fun e => (e.1, e.2.1)).Nodup
  initSidNodup : (st.sessions.map (·.sid)).Nodup
  initMetaMapSid : m.initMeta.map Prod.fst = st.sessions.map (·.sid)
  initDh2Nodup : m.badDh2 = false → (m.initMeta.map fun p => p.2.1).Nodup
  initWf : ∀ s ∈ st.sessions,
    ∃ (ikASk ikB spkB : Bytes) (opkB? : Option Bytes) (tag? : Option ActiveTag),
      let dh1 := P.x25519 ikASk spkB
      let dh2 := P.x25519 s.ekASk ikB
      let dh3 := P.x25519 s.ekASk spkB
      let dh4? := opkB?.map (P.x25519 s.ekASk)
      (s.sid, dh2, tag?) ∈ m.initMeta ∧
      s.ekASk.length = 32 ∧ s.pKeys.ekAPk = P.x25519Base s.ekASk ∧
      ikASk.length = 32 ∧ s.pKeys.ikAP8 = P.pow8 (P.x25519Base ikASk) ∧
      ikB.length = 32 ∧ s.pKeys.peerIkP8 = P.pow8 ikB ∧
      (∃ skB, skB.length = 32 ∧ s.pKeys.peerIkP8 = P.pow8 (P.x25519Base skB)) ∧
      spkB.length = 32 ∧ s.pKeys.peerSpkP8 = P.pow8 spkB ∧
      s.pKeys.peerOpkP8? = opkB?.map P.pow8 ∧
      (∀ opk, opkB? = some opk → opk.length = 32) ∧
      (s.pqspkHon = true →
        ∃ (k j : Nat) (e : ActivePrin) (b : ActiveSpk),
          (k, e) ∈ st.principals ∧ s.pKeys.peerIkP8 = e.ikAPkP8 ∧
          ((k, j), b) ∈ st.spkBundles ∧ s.pKeys.peerPqspk = b.pqPk ∧
          tag?.isSome = true) ∧
      (∀ t, tag? = some t →
        t.2 = (dh1, dh2, dh3, dh4?) ∧
        (∃ kj b slMin, (kj, b) ∈ st.spkBundles ∧ b.bIdx = t.1.1 ∧
          s.pKeys.peerPqspk = b.pqPk ∧
          activeFirstSlot b.revSlots s.pKeys.kemCt = some slMin ∧ slMin.sIdx = t.1.2) ∧
        activeFindPrfCache st.prfCache t.1.1 t.1.2 t.2 = some s.drKeyReal)
  respSidNodup : (st.respSessions.map (·.sid)).Nodup
  respMetaMapSid : m.respMeta.map Prod.fst = st.respSessions.map (·.sid)
  respUsed : ∀ r ∈ st.respSessions,
    (∀ k j o, r.sid = .recvOPK k j o → (k.val, j.val, o.val) ∈ st.usedRecvOPK) ∧
    (∀ k j l, r.sid = .recvNoOPK k j l → (k.val, j.val, l.val) ∈ st.usedRecvNoOPK)
  seenTriplesNodup : st.seenTriples.Nodup
  seenTriplesLen : st.seenTriples.length = st.respSessions.length
  respWf : ∀ i (hi : i < st.respSessions.length),
    let r := st.respSessions[i]
    ∃ (k j : Nat) (e : ActivePrin) (b : ActiveSpk) (ikAPk : Bytes) (opkSk? : Option Bytes)
      (tag? : Option ActiveTag),
      let dh1 := P.x25519 b.spkSk ikAPk
      let dh2 := P.x25519 e.secIKA0 r.pKeys.ekAPk
      let dh3 := P.x25519 b.spkSk r.pKeys.ekAPk
      let dh4? := opkSk?.map fun sk => P.x25519 sk r.pKeys.ekAPk
      (r.sid, tag?) ∈ m.respMeta ∧
      st.seenTriples[i]'(by omega) = (k, UInt32.ofNat j, UInt32.ofNat j, r.pKeys.ekAPk) ∧
      (k, e) ∈ st.principals ∧ r.pKeys.peerIkP8 = e.ikAPkP8 ∧
      ((k, j), b) ∈ st.spkBundles ∧ r.pKeys.peerSpkP8 = b.spkPkP8 ∧ r.pKeys.peerPqspk = b.pqPk ∧
      r.pKeys.ekAPk.length = 32 ∧ P.isCanonical r.pKeys.ekAPk = true ∧
      ikAPk.length = 32 ∧ r.pKeys.ikAP8 = P.pow8 ikAPk ∧
      r.pKeys.peerOpkP8? = opkSk?.map (fun sk => P.pow8 (P.x25519Base sk)) ∧
      (∀ sk, opkSk? = some sk → sk.length = 32) ∧
      (match activeFirstSlot b.revSlots r.pKeys.kemCt with
       | none => tag? = none
       | some slMin =>
           tag? = some ((b.bIdx, slMin.sIdx), (dh1, dh2, dh3, dh4?)) ∧
           activeFindPrfCache st.prfCache b.bIdx slMin.sIdx (dh1, dh2, dh3, dh4?) = some r.drKeyReal)

theorem richInv_empty {S : Setup} (P : Primitives) (M_send : Nat) (secb : Bool) :
    RichInv P M_send (ActiveCoreState.empty S secb) (Hop4Meta.empty S) :=
  { prinsNodup := List.nodup_nil,
    prinsWf := fun _ h => absurd h List.not_mem_nil,
    advWf := fun _ h => absurd h List.not_mem_nil,
    spksNodup := List.nodup_nil,
    spkCntEq := rfl,
    spksWf := fun _ h => absurd h List.not_mem_nil,
    spksBIdxNodup := List.nodup_nil,
    spksPqPkNodup := fun _ => List.nodup_nil,
    opksNodup := List.nodup_nil,
    opksWf := fun _ h => absurd h List.not_mem_nil,
    prfCacheNodup := List.nodup_nil,
    initSidNodup := List.nodup_nil,
    initMetaMapSid := rfl,
    initDh2Nodup := fun _ => List.nodup_nil,
    initWf := fun _ h => absurd h List.not_mem_nil,
    respSidNodup := List.nodup_nil,
    respMetaMapSid := rfl,
    respUsed := fun _ h => absurd h List.not_mem_nil,
    seenTriplesNodup := List.nodup_nil,
    seenTriplesLen := rfl,
    respWf := fun _ hi => absurd hi (Nat.not_lt_zero _) }

theorem RichInv.initMetaNodup {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m) :
    (m.initMeta.map Prod.fst).Nodup :=
  hInv.initMetaMapSid ▸ hInv.initSidNodup

theorem RichInv.respMetaNodup {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m) :
    (m.respMeta.map Prod.fst).Nodup :=
  hInv.respMetaMapSid ▸ hInv.respSidNodup

theorem RichInv.findInitTag_eq {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    {sid : SessionId S} {dh2 : Bytes} {tag? : Option ActiveTag}
    (hMem : (sid, dh2, tag?) ∈ m.initMeta) :
    m.findInitTag sid = tag? := by
  unfold Hop4Meta.findInitTag
  have hF := find?_eq_some_of_mem_map_nodup hInv.initMetaNodup hMem
  simp [hF]

theorem RichInv.findRespTag_eq {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    {sid : SessionId S} {tag? : Option ActiveTag}
    (hMem : (sid, tag?) ∈ m.respMeta) :
    m.findRespTag sid = tag? := by
  unfold Hop4Meta.findRespTag
  have hF := find?_eq_some_of_mem_map_nodup hInv.respMetaNodup hMem
  simp [hF]

private theorem richInv_koskSk {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    {ikB spkB : Bytes} {opkB? : Option Bytes}
    (hKosk : activeKoskBundleOk st.principals st.spkBundles st.opkEntries st.advKeysP8
      (P.pow8 ikB) spkB opkB? = true) :
    ∃ skB, skB.length = 32 ∧ P.pow8 ikB = P.pow8 (P.x25519Base skB) := by
  unfold activeKoskBundleOk at hKosk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hKosk
  rcases hKosk.1.1 with hHon | hAdv
  · cases hF : activeFindHonestPrin st.principals (P.pow8 ikB) with
    | none => simp [hF] at hHon
    | some p =>
        unfold activeFindHonestPrin at hF
        have hMem := List.mem_of_find?_eq_some hF
        have hEqB := List.find?_some hF; dsimp only at hEqB
        have hEq := beq_iff_eq.mp hEqB
        obtain ⟨hLen, hBase, hP8⟩ := hInv.prinsWf p hMem
        exact ⟨p.2.secIKA0, hLen, hEq.trans (hP8.trans (congrArg P.pow8 hBase))⟩
  · simp only [ActiveEval.activeIsAdvReg, List.any_eq_true, beq_iff_eq] at hAdv
    rcases hAdv with ⟨p8, hMem, hEq⟩
    obtain ⟨sk, hLen, hP8⟩ := hInv.advWf p8 hMem
    exact ⟨sk, hLen, hEq.trans hP8⟩

set_option maxHeartbeats 1200000 in
/-- Preservation of `RichInv` across every arm of `activePrfRichStep`. -/
theorem activePrfRichStep_preserves_richInv {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh : Bool)
    (q : KeyIndQuery S) (st : ActiveCoreState S) (m : Hop4Meta S)
    (hInv : RichInv P M_send st m)
    (p : (KeyIndResponse × ActiveCoreState S) × Hop4Meta S)
    (hp : p ∈ support ((activePrfRichStep P M_send roMode allowRevealDh q st).run m)) :
    RichInv P M_send p.1.2 p.2 := by
  -- Helper for `initiateOPK` / `initiateNoOPK`
  have hInitCase : ∀ (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput),
      querySid? q = some sid →
      (activePrfRichStep P M_send roMode allowRevealDh q st).run m =
        (activeInitiateCore P isOpk sid u bu
          (fun st' bu dh1 dh2 dh3 dh4? => do
            match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
            | none =>
                let coins ← StateT.lift sampleBytes32
                match P.kemEncaps bu.pqspkB coins with
                | none => return none
                | some (ss, ct) =>
                    let m0 ← get
                    let dupDh2 := m0.initMeta.any fun p => p.2.1 == dh2
                    set { m0 with initMeta := (sid, dh2, none) :: m0.initMeta, badDh2 := m0.badDh2 || dupDh2 }
                    return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
            | some (_, bE) =>
                match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
                | none => return none
                | some slot =>
                    match activeFirstSlot bE.revSlots slot.ct with
                    | none => return none
                    | some slotMin =>
                        let tag : ActiveTag := ((bE.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
                        let (dk, cache') ← richEvalSlot st' tag
                        let m0 ← get
                        let dupDh2 := m0.initMeta.any fun p => p.2.1 == dh2
                        set { m0 with initMeta := (sid, dh2, some tag) :: m0.initMeta, badDh2 := m0.badDh2 || dupDh2 }
                        return some (slot.ct, dk, cache'))
          st).run m →
      RichInv P M_send p.1.2 p.2 := by
    intro isOpk sid u bu _ hStepDef
    rw [hStepDef] at hp
    unfold activeInitiateCore at hp
    simp only [stateT_run_ite] at hp
    rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨hPre, hp⟩
    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
    · have hPreT : (bu.ikB.length = 32 ∧ bu.spkB.length = 32 ∧ bu.pqspkB.length = kyberPkLen) ∧
          (∀ p, bu.opkB? = some p → p.2.length = 32) ∧
          (¬ st.sessions.any fun s => s.sid == sid) := by
        have hPre' := eq_true_of_not_not_eq_true hPre
        simp only [Bool.and_eq_true, beq_iff_eq] at hPre'
        refine ⟨⟨hPre'.1.2.1.1.1, hPre'.1.2.1.1.2, hPre'.1.2.1.2⟩, ?_, by simpa using hPre'.2⟩
        intro pr hpr
        have hO := hPre'.1.2.2
        rw [hpr] at hO; simpa using hO
      cases hFU : st.principals.find? fun x => x.1 == u.val with
      | none => simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
      | some uPair =>
          rcases uPair with ⟨uIdx, uEntry⟩
          have huWf := hInv.prinsWf (uIdx, uEntry) (List.mem_of_find?_eq_some hFU)
          simp only [hFU, stateT_run_ite] at hp
          rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨hKoskNeg, hp⟩
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
          · have hKosk := eq_true_of_not_not_eq_true hKoskNeg
            have hSkB := richInv_koskSk hInv hKosk
            rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
            · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
            · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
                mem_support_bind_iff] at hp
              rcases hp with ⟨ekASk, hEk, ⟨res, m1⟩, hPlug, hp⟩
              have hEkLen : ekASk.length = 32 := length_of_mem_support_sampleBytes32 hEk
              cases res with
              | none =>
                  have hm1Eq : m1 = m := by
                    cases hFB : st.spkBundles.find? fun x => bu.pqspkB == x.2.pqPk with
                    | none =>
                        simp only [hFB, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hPlug
                        rcases hPlug with ⟨coins, _, hPlug⟩
                        cases hEnc : P.kemEncaps bu.pqspkB coins with
                        | none =>
                            simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hPlug
                            cases hPlug; rfl
                        | some _ =>
                            simp only [hEnc, StateT.run_bind, StateT.run_get, StateT.run_set,
                              StateT.run_pure, pure_bind, mem_support_pure_iff] at hPlug
                            cases hPlug
                    | some bPair =>
                        simp only [hFB] at hPlug
                        cases hFSl : bPair.2.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
                        | none => simp only [hFSl, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug; rfl
                        | some slot =>
                            simp only [hFSl] at hPlug
                            cases hFirst : activeFirstSlot bPair.2.revSlots slot.ct with
                            | none => simp only [hFirst, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug; rfl
                            | some slotMin =>
                                simp only [hFirst, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
                                  pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hPlug
                                rcases hPlug with ⟨_, _, hPlug⟩; cases hPlug
                  simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp, hm1Eq]; exact hInv
              | some triple =>
                  rcases triple with ⟨kemCt, drKeyReal, prfCache'⟩
                  let dh1 := P.x25519 uEntry.secIKA0 bu.spkB
                  let dh2 := P.x25519 ekASk bu.ikB
                  let dh3 := P.x25519 ekASk bu.spkB
                  let dh4? := bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk
                  -- Extract postconditions from `hPlug`
                  have hPlugInfo :
                      ∃ tag? : Option ActiveTag,
                        m1 = { m with initMeta := (sid, dh2, tag?) :: m.initMeta,
                                      badDh2 := m.badDh2 || m.initMeta.any fun x => x.2.1 == dh2 } ∧
                        (∀ b s d v, activeFindPrfCache st.prfCache b s d = some v →
                          activeFindPrfCache prfCache' b s d = some v) ∧
                        (prfCache'.map fun e => (e.1, e.2.1)).Nodup ∧
                        ((∃ p ∈ st.spkBundles, bu.pqspkB = p.2.pqPk) → tag?.isSome = true) ∧
                        (∀ t, tag? = some t →
                          t.2 = (dh1, dh2, dh3, dh4?) ∧
                          (∃ kj b slMin, (kj, b) ∈ st.spkBundles ∧ b.bIdx = t.1.1 ∧
                            bu.pqspkB = b.pqPk ∧
                            activeFirstSlot b.revSlots kemCt = some slMin ∧ slMin.sIdx = t.1.2) ∧
                          activeFindPrfCache prfCache' t.1.1 t.1.2 t.2 = some drKeyReal) := by
                    cases hFB : st.spkBundles.find? fun x => bu.pqspkB == x.2.pqPk with
                    | none =>
                        simp only [hFB, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hPlug
                        rcases hPlug with ⟨coins, _, hPlug⟩
                        cases hEnc : P.kemEncaps bu.pqspkB coins with
                        | none => simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
                        | some sc =>
                            simp only [hEnc, StateT.run_bind, StateT.run_get, StateT.run_set,
                              StateT.run_pure, pure_bind, mem_support_pure_iff,
                              Prod.mk.injEq, Option.some.injEq] at hPlug
                            rcases hPlug with ⟨⟨hCt, hDk, hCache⟩, rfl⟩
                            subst hCache
                            refine ⟨none, rfl, fun _ _ _ _ h => h, hInv.prfCacheNodup, ?_, fun _ h => by cases h⟩
                            rintro ⟨x, hx, hEq⟩
                            exact absurd (beq_iff_eq.mpr hEq) (by simpa using List.find?_eq_none.mp hFB x hx)
                    | some bPair =>
                        rcases bPair with ⟨kj, bE⟩
                        have hbMem := List.mem_of_find?_eq_some hFB
                        have hbEq : bu.pqspkB = bE.pqPk := by
                          have h := List.find?_some hFB; dsimp only at h; exact beq_iff_eq.mp h
                        simp only [hFB] at hPlug
                        cases hFSl : bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
                        | none => simp only [hFSl, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
                        | some slot =>
                            simp only [hFSl] at hPlug
                            cases hFirst : activeFirstSlot bE.revSlots slot.ct with
                            | none => simp only [hFirst, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
                            | some slotMin =>
                                simp only [hFirst, StateT.run_bind, StateT.run_get, StateT.run_set,
                                  StateT.run_pure, pure_bind, mem_support_bind_iff,
                                  mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hPlug
                                rcases hPlug with ⟨⟨⟨dk, cache'⟩, m0⟩, hRich, ⟨hCt, hDk, hC⟩, rfl⟩
                                obtain ⟨rfl, hFind', hPresCache, hNdCache, _⟩ := richEvalSlot_support hRich
                                subst hCt; subst hDk; subst hC
                                refine ⟨some ((bE.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?)),
                                  rfl, hPresCache, hNdCache hInv.prfCacheNodup, fun _ => rfl, ?_⟩
                                intro t ht; injection ht with ht; subst ht
                                exact ⟨rfl, ⟨kj, bE, slotMin, hbMem, rfl, hbEq, hFirst, rfl⟩, hFind'⟩
                  rcases hPlugInfo with ⟨tag?, hm1Eq, hPresCache, hNdCache, hTagHon, hTagSpec⟩
                  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
                    mem_support_bind_iff] at hp
                  rcases hp with ⟨drKeyRand, _, hp⟩
                  have hSidNm : sid ∉ st.sessions.map (·.sid) := by
                    intro hM; rcases List.mem_map.mp hM with ⟨s, hs, hEq⟩
                    exact hPreT.2.2 (List.any_eq_true.mpr ⟨s, hs, beq_iff_eq.mpr hEq⟩)
                  have hFinalSt : p.1.2 = { st with
                      sessions :=
                        { sid := sid,
                          fresh := activeIsHonestUncorrupted st.principals (P.pow8 bu.ikB),
                          spkHon := (activeCheckBundleProv st.principals st.spkBundles st.opkEntries
                            (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).1,
                          opkHon := (activeCheckBundleProv st.principals st.spkBundles st.opkEntries
                            (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).2.1,
                          pqspkHon := (activeCheckBundleProv st.principals st.spkBundles st.opkEntries
                            (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB).2.2,
                          tested := false, revealed := false,
                          pKeys :=
                            { ikAP8 := uEntry.ikAPkP8, peerIkP8 := P.pow8 bu.ikB,
                              peerSpkP8 := P.pow8 bu.spkB,
                              peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk,
                              ekAPk := P.x25519Base ekASk, peerPqspk := bu.pqspkB, kemCt := kemCt },
                          ekASk := ekASk, drKeyReal := drKeyReal, drKeyRand := drKeyRand } :: st.sessions,
                      sendCnt := st.sendCnt + 1, prfCache := prfCache' } ∧ p.2 = m1 := by
                    cases hHon : activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
                      (simp only [hHon, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨rfl, rfl⟩)
                  rw [hFinalSt.1, hFinalSt.2, hm1Eq]
                  refine {
                    prinsNodup := hInv.prinsNodup,
                    prinsWf := hInv.prinsWf,
                    advWf := hInv.advWf,
                    spksNodup := hInv.spksNodup,
                    spkCntEq := hInv.spkCntEq,
                    spksWf := hInv.spksWf,
                    spksBIdxNodup := hInv.spksBIdxNodup,
                    spksPqPkNodup := hInv.spksPqPkNodup,
                    opksNodup := hInv.opksNodup,
                    opksWf := hInv.opksWf,
                    prfCacheNodup := hNdCache,
                    initSidNodup := by rw [List.map_cons, List.nodup_cons]; exact ⟨hSidNm, hInv.initSidNodup⟩,
                    initMetaMapSid := by simp [hInv.initMetaMapSid],
                    initDh2Nodup := fun hNoD => by
                      simp only [Bool.or_eq_false_iff] at hNoD
                      rw [List.map_cons, List.nodup_cons]
                      refine ⟨?_, hInv.initDh2Nodup hNoD.1⟩
                      intro hM; rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩
                      have hA : (m.initMeta.any fun y => y.2.1 == dh2) = true :=
                        List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩
                      rw [hNoD.2] at hA; exact Bool.noConfusion hA,
                    initWf := fun s hs => by
                      rcases List.mem_cons.mp hs with rfl | hsOld
                      · refine ⟨uEntry.secIKA0, bu.ikB, bu.spkB, bu.opkB?.map Prod.snd, tag?,
                          ?_, hEkLen, rfl, huWf.1, huWf.2.2.trans (congrArg P.pow8 huWf.2.1),
                          hPreT.1.1, rfl, hSkB, hPreT.1.2.1, rfl, ?_, ?_, ?_, ?_⟩
                        · exact List.mem_cons_self
                        · cases bu.opkB? <;> rfl
                        · intro opk hO
                          cases hB : bu.opkB? with
                          | none => simp [hB] at hO
                          | some pr => simp [hB] at hO; subst hO; exact hPreT.2.1 pr hB
                        · intro hPq
                          unfold activeCheckBundleProv at hPq
                          cases hFP : activeFindHonestPrin st.principals (P.pow8 bu.ikB) with
                          | none => simp [hFP] at hPq
                          | some kp =>
                              rcases kp with ⟨kB, eB⟩
                              simp only [hFP, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hPq
                              rcases hPq with ⟨⟨⟨u', j'⟩, b'⟩, hb', huEq, hPqEq⟩
                              dsimp only at huEq
                              unfold activeFindHonestPrin at hFP
                              have hFPb := List.find?_some hFP; dsimp only at hFPb
                              exact ⟨u', j', eB, b', by dsimp only; rw [huEq]; exact List.mem_of_find?_eq_some hFP,
                                beq_iff_eq.mp hFPb, hb', hPqEq,
                                hTagHon ⟨((u', j'), b'), hb', hPqEq⟩⟩
                        · intro t ht
                          have hS := hTagSpec t ht
                          have hDh4Eq : (bu.opkB?.map Prod.snd).map (P.x25519 ekASk) = dh4? := by
                            dsimp only [dh4?]; cases bu.opkB? <;> rfl
                          dsimp only
                          rw [hDh4Eq]
                          exact ⟨hS.1, hS.2.1, hS.2.2⟩
                      · rcases hInv.initWf s hsOld with
                          ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
                        exact ⟨ikASk, ikB, spkB, opkB?, tag0?, List.mem_cons_of_mem _ hM0,
                          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
                          fun t ht => let hs := h13 t ht; ⟨hs.1, hs.2.1, hPresCache _ _ _ _ hs.2.2⟩⟩,
                    respSidNodup := hInv.respSidNodup,
                    respMetaMapSid := hInv.respMetaMapSid,
                    respUsed := hInv.respUsed,
                    seenTriplesNodup := hInv.seenTriplesNodup,
                    seenTriplesLen := hInv.seenTriplesLen,
                    respWf := fun i hi => by
                      rcases hInv.respWf i hi with
                        ⟨k, j, e, b, ikAPk, opkSk?, tag0?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
                      refine ⟨k, j, e, b, ikAPk, opkSk?, tag0?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
                      cases hAF : activeFirstSlot b.revSlots st.respSessions[i].pKeys.kemCt with
                      | none => simp only [hAF] at h12 ⊢; exact h12
                      | some slMin =>
                          simp only [hAF] at h12 ⊢
                          exact ⟨h12.1, hPresCache _ _ _ _ h12.2⟩ }
  -- Helper for `acceptOPK` / `acceptNoOPK`
  have hAccCase : ∀ (isOpk : Bool) (sid : SessionId S) (kB : Fin S.N_id) (jB : Fin S.N_recv)
      (ol : Nat) (hdr : HandshakeHdr),
      querySid? q = some sid →
      (∀ k j o, sid = .recvOPK k j o → isOpk = true ∧ (k.val, j.val, o.val) = (kB.val, jB.val, ol)) →
      (∀ k j l, sid = .recvNoOPK k j l → isOpk = false ∧ (k.val, j.val, l.val) = (kB.val, jB.val, ol)) →
      (activePrfRichStep P M_send roMode allowRevealDh q st).run m =
        (activeAcceptCore P isOpk sid kB jB ol hdr
          (fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
            match activeFirstSlot bEntry.revSlots hdr.kemCt with
            | none =>
                match P.kemDecaps bEntry.pqSk hdr.kemCt with
                | none => return (none, st'.prfCache)
                | some ss =>
                    let m0 ← get
                    set { m0 with respMeta := (sid, none) :: m0.respMeta }
                    return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
            | some slotMin =>
                let tag : ActiveTag := ((bEntry.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
                let (dk, cache') ← richEvalSlot st' tag
                let m0 ← get
                set { m0 with respMeta := (sid, some tag) :: m0.respMeta }
                return (some dk, cache'))
          st).run m →
      (sid ∉ st.respSessions.map (·.sid) ∨
        (if isOpk then st.usedRecvOPK.any fun t => t == (kB.val, jB.val, ol)
         else st.usedRecvNoOPK.any fun t => t == (kB.val, jB.val, ol)) = true) →
      RichInv P M_send p.1.2 p.2 := by
    intro isOpk sid kB jB ol hdr _ hSidOpk hSidNoOpk hStepDef hUsedOrNm
    rw [hStepDef] at hp
    unfold activeAcceptCore at hp
    simp only [stateT_run_ite] at hp
    rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨hHdrUsed, hp⟩
    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
    · have hHdrUsedT := eq_true_of_not_not_eq_true hHdrUsed
      have hHdrT : hdr.spkId = UInt32.ofNat jB.val ∧ hdr.pqspkId = UInt32.ofNat jB.val ∧
          hdr.ikAPk.length = 32 ∧ hdr.ekAPk.length = 32 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hHdrUsedT
        exact ⟨hHdrUsedT.1.1.1.1.1.1, hHdrUsedT.1.1.1.1.1.2, hHdrUsedT.1.1.1.2, hHdrUsedT.1.1.2⟩
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
      · cases hFK : st.principals.find? fun x => x.1 == kB.val with
        | none => simp only [hFK, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
        | some kPair =>
            rcases kPair with ⟨kIdx, kEntry⟩
            have hkEq : kIdx = kB.val := by
              have h := List.find?_some hFK; dsimp only at h; exact beq_iff_eq.mp h
            subst hkEq
            have hkMem := List.mem_of_find?_eq_some hFK
            simp only [hFK] at hp
            cases hFB : st.spkBundles.find? fun x => x.1 == (kB.val, jB.val) with
            | none => simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
            | some bPair =>
                rcases bPair with ⟨bKey, bEntry⟩
                have hbKeyEq : bKey = (kB.val, jB.val) := by
                  have h := List.find?_some hFB; dsimp only at h; exact beq_iff_eq.mp h
                subst hbKeyEq
                have hbMem := List.mem_of_find?_eq_some hFB
                simp only [hFB] at hp
                split at hp
                · rename_i oEntry hO
                  have hoWf : isOpk = true →
                      oEntry.opkSk.length = 32 ∧ oEntry.opkPk = P.x25519Base oEntry.opkSk ∧
                      oEntry.opkPkP8 = P.pow8 oEntry.opkPk := by
                    intro hT; simp only [hT, ↓reduceIte] at hO
                    cases hFO : st.opkEntries.find? fun p => p.1 == (kB.val, jB.val, ol) with
                    | none => rw [hFO] at hO; cases hO
                    | some op =>
                        rw [hFO] at hO
                        dsimp only at hO
                        split_ifs at hO
                        injection hO with hO; subst hO
                        exact hInv.opksWf op (List.mem_of_find?_eq_some hFO)
                  simp only [stateT_run_ite] at hp
                  rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨hRepNeg, hp⟩
                  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
                  · have hTripleNm : (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∉ st.seenTriples := by
                      intro hM
                      have hA : (st.seenTriples.any fun t =>
                          t.1 == kB.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId &&
                          hdr.ekAPk == t.2.2.2) = true :=
                        List.any_eq_true.mpr ⟨_, hM, by simp⟩
                      simp [hA] at hRepNeg
                    rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨hCanNeg, hp⟩
                    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
                    · have hCan : P.isCanonical hdr.ekAPk = true := eq_true_of_not_not_eq_true hCanNeg
                      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
                      · simp only [StateT.run_bind, mem_support_bind_iff] at hp
                        rcases hp with ⟨⟨⟨dk?, prfCache'⟩, m1⟩, hPlug, hp⟩
                        cases dk? with
                        | none =>
                            have hNoneInfo : prfCache' = st.prfCache ∧ m1 = m := by
                              cases hFirst : activeFirstSlot bEntry.revSlots hdr.kemCt with
                              | none =>
                                  simp only [hFirst] at hPlug
                                  cases hDec : P.kemDecaps bEntry.pqSk hdr.kemCt with
                                  | none =>
                                      simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hPlug
                                      cases hPlug; exact ⟨rfl, rfl⟩
                                  | some _ =>
                                      simp only [hDec, StateT.run_bind, StateT.run_get, StateT.run_set,
                                        StateT.run_pure, pure_bind, mem_support_pure_iff] at hPlug
                                      cases hPlug
                              | some slotMin =>
                                  simp only [hFirst, StateT.run_bind, StateT.run_get, StateT.run_set,
                                    StateT.run_pure, pure_bind, mem_support_bind_iff,
                                    mem_support_pure_iff] at hPlug
                                  rcases hPlug with ⟨_, _, hPlug⟩; cases hPlug
                            simp only [StateT.run_pure, mem_support_pure_iff] at hp
                            rw [hp, hNoneInfo.1, hNoneInfo.2]; exact hInv
                        | some dk =>
                            let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
                            let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
                            let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
                            let dh4? := if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none
                            have hPlugInfo :
                                ∃ tag? : Option ActiveTag,
                                  m1 = { m with respMeta := (sid, tag?) :: m.respMeta } ∧
                                  (∀ b s d v, activeFindPrfCache st.prfCache b s d = some v →
                                    activeFindPrfCache prfCache' b s d = some v) ∧
                                  (prfCache'.map fun e => (e.1, e.2.1)).Nodup ∧
                                  (match activeFirstSlot bEntry.revSlots hdr.kemCt with
                                   | none => tag? = none
                                   | some slMin =>
                                       tag? = some ((bEntry.bIdx, slMin.sIdx), (dh1, dh2, dh3, dh4?)) ∧
                                       activeFindPrfCache prfCache' bEntry.bIdx slMin.sIdx (dh1, dh2, dh3, dh4?) = some dk) := by
                              cases hFirst : activeFirstSlot bEntry.revSlots hdr.kemCt with
                              | none =>
                                  simp only [hFirst] at hPlug
                                  cases hDec : P.kemDecaps bEntry.pqSk hdr.kemCt with
                                  | none => simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
                                  | some ss =>
                                      simp only [hDec, StateT.run_bind, StateT.run_get, StateT.run_set,
                                        StateT.run_pure, pure_bind, mem_support_pure_iff,
                                        Prod.mk.injEq, Option.some.injEq] at hPlug
                                      rcases hPlug with ⟨⟨hDk, hC⟩, rfl⟩; subst hC
                                      exact ⟨none, rfl, fun _ _ _ _ h => h, hInv.prfCacheNodup, rfl⟩
                              | some slotMin =>
                                  simp only [hFirst, StateT.run_bind, StateT.run_get, StateT.run_set,
                                    StateT.run_pure, pure_bind, mem_support_bind_iff,
                                    mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hPlug
                                  rcases hPlug with ⟨⟨⟨dk0, cache'⟩, m0⟩, hRich, ⟨hDk, hC⟩, rfl⟩
                                  obtain ⟨rfl, hFind', hPresCache, hNdCache, _⟩ := richEvalSlot_support hRich
                                  subst hDk; subst hC
                                  exact ⟨some ((bEntry.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?)),
                                    rfl, hPresCache, hNdCache hInv.prfCacheNodup, ⟨rfl, hFind'⟩⟩
                            rcases hPlugInfo with ⟨tag?, hm1Eq, hPresCache, hNdCache, hTagSpec⟩
                            simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
                              pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
                            rcases hp with ⟨drKeyRand, _, hp⟩; rw [hp]
                            have hSidNm : sid ∉ st.respSessions.map (·.sid) := by
                              rcases hUsedOrNm with hNm | hUsed
                              · exact hNm
                              · exfalso
                                simp only [Bool.and_eq_true] at hHdrUsedT
                                have hU := hHdrUsedT.2
                                cases isOpk <;>
                                  (simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hU hUsed
                                   rw [hUsed] at hU; cases hU)
                            let opks' := if isOpk then
                                st.opkEntries.map fun (idx, o) =>
                                  if idx == (kB.val, jB.val, ol) then (idx, { o with consumed := true }) else (idx, o)
                              else st.opkEntries
                            have hOpksFst : opks'.map Prod.fst = st.opkEntries.map Prod.fst := by
                              cases isOpk with
                              | false => rfl
                              | true =>
                                  simp only [opks', ↓reduceIte, List.map_map]
                                  congr 1; funext ⟨idx, o⟩; dsimp only [Function.comp_apply]; cases idx == (kB.val, jB.val, ol) <;> rfl
                            rw [hm1Eq]
                            refine {
                              prinsNodup := hInv.prinsNodup,
                              prinsWf := hInv.prinsWf,
                              advWf := hInv.advWf,
                              spksNodup := hInv.spksNodup,
                              spkCntEq := hInv.spkCntEq,
                              spksWf := hInv.spksWf,
                              spksBIdxNodup := hInv.spksBIdxNodup,
                              spksPqPkNodup := hInv.spksPqPkNodup,
                              opksNodup := hOpksFst ▸ hInv.opksNodup,
                              opksWf := fun x hx => by
                                cases isOpk with
                                | false => exact hInv.opksWf x hx
                                | true =>
                                    simp only [↓reduceIte, List.mem_map] at hx
                                    rcases hx with ⟨⟨idx, o⟩, hM, rfl⟩
                                    split_ifs <;> exact hInv.opksWf (idx, o) hM,
                              prfCacheNodup := hNdCache,
                              initSidNodup := hInv.initSidNodup,
                              initMetaMapSid := hInv.initMetaMapSid,
                              initDh2Nodup := hInv.initDh2Nodup,
                              initWf := fun s hs => by
                                rcases hInv.initWf s hs with
                                  ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
                                exact ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
                                  fun t ht => let hs := h13 t ht; ⟨hs.1, hs.2.1, hPresCache _ _ _ _ hs.2.2⟩⟩,
                              respSidNodup := by rw [List.map_cons, List.nodup_cons]; exact ⟨hSidNm, hInv.respSidNodup⟩,
                              respMetaMapSid := by simp [hInv.respMetaMapSid],
                              respUsed := fun r hr => by
                                rcases List.mem_cons.mp hr with rfl | hrOld
                                · constructor
                                  · intro k j o hEq
                                    obtain ⟨hT, hE⟩ := hSidOpk k j o hEq
                                    simp [hT, hE]
                                  · intro k j l hEq
                                    obtain ⟨hF, hE⟩ := hSidNoOpk k j l hEq
                                    simp [hF, hE]
                                · obtain ⟨h1, h2⟩ := hInv.respUsed r hrOld
                                  constructor
                                  · intro k j o hEq
                                    cases isOpk
                                    · exact h1 k j o hEq
                                    · exact List.mem_cons_of_mem _ (h1 k j o hEq)
                                  · intro k j l hEq
                                    cases isOpk
                                    · exact List.mem_cons_of_mem _ (h2 k j l hEq)
                                    · exact h2 k j l hEq,
                              seenTriplesNodup := List.nodup_cons.mpr ⟨hTripleNm, hInv.seenTriplesNodup⟩,
                              seenTriplesLen := by simp [hInv.seenTriplesLen],
                              respWf := fun i hi => by
                                cases i with
                                | zero =>
                                    let opkSk? : Option Bytes := if isOpk then some oEntry.opkSk else none
                                    refine ⟨kB.val, jB.val, kEntry, bEntry, hdr.ikAPk, opkSk?, tag?,
                                      List.mem_cons_self, by simp [hHdrT.1, hHdrT.2.1],
                                      hkMem, rfl, hbMem, rfl, rfl, hHdrT.2.2.2, hCan, hHdrT.2.2.1, rfl,
                                      ?_, ?_, ?_⟩
                                    · cases isOpk with
                                      | false => rfl
                                      | true =>
                                          obtain ⟨_, hBase, hP8⟩ := hoWf rfl
                                          simp [opkSk?, hP8, hBase]
                                    · intro sk hSk
                                      cases isOpk with
                                      | false => simp [opkSk?] at hSk
                                      | true => simp [opkSk?] at hSk; subst hSk; exact (hoWf rfl).1
                                    · have hD4 : opkSk?.map (fun sk => P.x25519 sk hdr.ekAPk) = dh4? := by
                                        dsimp only [opkSk?, dh4?]; cases isOpk <;> rfl
                                      simp only [List.getElem_cons_zero]
                                      rw [hD4]
                                      exact hTagSpec
                                | succ i' =>
                                    have hi' : i' < st.respSessions.length := by simpa using hi
                                    rcases hInv.respWf i' hi' with
                                      ⟨k0, j0, e0, b0, ik0, opk0?, tag0?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
                                    refine ⟨k0, j0, e0, b0, ik0, opk0?, tag0?, List.mem_cons_of_mem _ hM0,
                                      by simpa using hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
                                    simp only [List.getElem_cons_succ]
                                    cases hAF : activeFirstSlot b0.revSlots st.respSessions[i'].pKeys.kemCt with
                                    | none => simp only [hAF] at h12 ⊢; exact h12
                                    | some slMin =>
                                        simp only [hAF] at h12 ⊢
                                        exact ⟨h12.1, hPresCache _ _ _ _ h12.2⟩ }
                · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
  cases q with
  | initPrin u =>
      unfold activePrfRichStep activeDispatch at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨hDup, hp⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
      · simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind,
          mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨sk, hSk, hp⟩; rw [hp]
        have hNm : u.val ∉ st.principals.map Prod.fst := by
          intro hM; rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩
          exact hDup (List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩)
        refine { hInv with
          prinsNodup := by rw [List.map_cons, List.nodup_cons]; exact ⟨hNm, hInv.prinsNodup⟩,
          prinsWf := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hM
            · exact ⟨length_of_mem_support_sampleBytes32 hSk, rfl, rfl⟩
            · exact hInv.prinsWf x hM,
          spksWf := fun x hx => by
            obtain ⟨a, b1, c, d, e, ⟨pe, hpe⟩⟩ := hInv.spksWf x hx
            exact ⟨a, b1, c, d, e, pe, List.mem_cons_of_mem _ hpe⟩,
          initWf := fun s hs => by
            rcases hInv.initWf s hs with
              ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
            exact ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
              fun hPq => let ⟨k, j, e, b, hP1, hP2, hP3, hP4, hP5⟩ := h12 hPq
                ⟨k, j, e, b, List.mem_cons_of_mem _ hP1, hP2, hP3, hP4, hP5⟩, h13⟩,
          respWf := fun i hi => by
            rcases hInv.respWf i hi with
              ⟨k, j, e, b, ikAPk, opkSk?, tag0?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
            exact ⟨k, j, e, b, ikAPk, opkSk?, tag0?, hM0, hT0, List.mem_cons_of_mem _ h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ }
  | corruptIK u =>
      unfold activePrfRichStep activeDispatch at hp
      cases hF : st.principals.find? fun x => x.1 == u.val with
      | none => simp only [hF, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
      | some _ =>
          simp only [hF, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
          have hMapFst : (st.principals.map fun (idx, e) =>
              if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)).map Prod.fst =
              st.principals.map Prod.fst := by
            rw [List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp_apply]; split_ifs <;> rfl
          have hPrinMem : ∀ {k e}, (k, e) ∈ st.principals →
              ∃ e', (k, e') ∈ (st.principals.map fun (idx, x) =>
                if idx == u.val then (idx, { x with corrupted := true }) else (idx, x)) ∧
                e'.secIKA0 = e.secIKA0 ∧ e'.ikAPk = e.ikAPk ∧ e'.ikAPkP8 = e.ikAPkP8 := by
            intro k e hM
            by_cases hk : k == u.val
            · exact ⟨{ e with corrupted := true },
                List.mem_map.mpr ⟨(k, e), hM, by simp [hk]⟩, rfl, rfl, rfl⟩
            · exact ⟨e, List.mem_map.mpr ⟨(k, e), hM, by simp [hk]⟩, rfl, rfl, rfl⟩
          refine { hInv with
            prinsNodup := hMapFst ▸ hInv.prinsNodup,
            prinsWf := fun x hx => by
              rcases List.mem_map.mp hx with ⟨⟨idx, e⟩, hM, rfl⟩
              split_ifs <;> exact hInv.prinsWf (idx, e) hM,
            spksWf := fun x hx => by
              obtain ⟨a, b1, c, d, e, ⟨pe, hpe⟩⟩ := hInv.spksWf x hx
              obtain ⟨pe', hpe', _⟩ := hPrinMem hpe
              exact ⟨a, b1, c, d, e, pe', hpe'⟩,
            initWf := fun s hs => by
              rcases hInv.initWf s hs with
                ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
              exact ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
                fun hPq => let ⟨k, j, e, b, hP1, hP2, hP3, hP4, hP5⟩ := h12 hPq
                  let ⟨e', he', _, _, hP8⟩ := hPrinMem hP1
                  ⟨k, j, e', b, he', hP2.trans hP8.symm, hP3, hP4, hP5⟩, h13⟩,
            respWf := fun i hi => by
              rcases hInv.respWf i hi with
                ⟨k, j, e, b, ikAPk, opkSk?, tag0?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
              obtain ⟨e', he', hSec, _, hP8⟩ := hPrinMem h1
              exact ⟨k, j, e', b, ikAPk, opkSk?, tag0?, hM0, hT0, he', h2.trans hP8.symm, h3, h4, h5, h6, h7, h8, h9, h10, h11,
                by simpa only [hSec] using h12⟩ }
  | genSPK u j =>
      unfold activePrfRichStep activeDispatch at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨hDup, hp⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
      · cases hFU : st.principals.find? fun x => x.1 == u.val with
        | none => simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
        | some uPair =>
            have huMem := List.mem_of_find?_eq_some hFU
            have huEq : uPair.1 = u.val := by
              have h := List.find?_some hFU; exact beq_iff_eq.mp h
            simp only [hFU, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
            rcases hp with ⟨spkSk, hSpkSk, _, _, ⟨pqPk, pqSk⟩, hPkSk, slots, hSl, _, _, hp⟩
            have hPkLen : pqPk.length = kyberPkLen := by
              simp only [sampleKemKeyGen, mem_support_bind_iff, mem_support_pure_iff] at hPkSk
              rcases hPkSk with ⟨seed, _, hEq⟩
              have h1 := congrArg Prod.fst hEq; dsimp only at h1; rw [h1]; exact (hP.kemKeyGen_valid seed).1
            have hOrd := genNormalSlotsLean_order hP hPkLen hSl
            have hNm : (u.val, j.val) ∉ st.spkBundles.map Prod.fst := by
              intro hM; rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩
              exact hDup (List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩)
            have hBIdxNm : st.spkCnt ∉ st.spkBundles.map fun x => x.2.bIdx := by
              intro hM; rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩
              have hLt := (hInv.spksWf x hx).1; omega
            rw [hp]
            refine { hInv with
              spksNodup := by rw [List.map_cons, List.nodup_cons]; exact ⟨hNm, hInv.spksNodup⟩,
              spkCntEq := by simp [hInv.spkCntEq],
              spksWf := fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hM
                · exact ⟨Nat.lt_succ_self _, length_of_mem_support_sampleBytes32 hSpkSk, rfl, rfl, hOrd,
                    uPair.2, huEq ▸ huMem⟩
                · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hInv.spksWf x hM
                  exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4, h5, h6⟩,
              spksBIdxNodup := by rw [List.map_cons, List.nodup_cons]; exact ⟨hBIdxNm, hInv.spksBIdxNodup⟩,
              spksPqPkNodup := fun hNoP => by
                simp only [Bool.or_eq_false_iff] at hNoP
                rw [List.map_cons, List.nodup_cons]
                refine ⟨?_, hInv.spksPqPkNodup hNoP.1⟩
                intro hM; rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩
                have hA : (st.spkBundles.any fun y => y.2.pqPk == pqPk) = true :=
                  List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩
                rw [hNoP.2] at hA; exact Bool.noConfusion hA,
              initWf := fun s hs => by
                rcases hInv.initWf s hs with
                  ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
                exact ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
                  fun hPq => let ⟨k, j0, e, b, hP1, hP2, hP3, hP4, hP5⟩ := h12 hPq
                    ⟨k, j0, e, b, hP1, hP2, List.mem_cons_of_mem _ hP3, hP4, hP5⟩,
                  fun t ht => let ⟨hT1, ⟨kj, b, slMin, hB1, hB2, hB3, hB4, hB5⟩, hT3⟩ := h13 t ht
                    ⟨hT1, ⟨kj, b, slMin, List.mem_cons_of_mem _ hB1, hB2, hB3, hB4, hB5⟩, hT3⟩⟩,
              respWf := fun i hi => by
                rcases hInv.respWf i hi with
                  ⟨k, j0, e, b, ikAPk, opkSk?, tag0?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
                exact ⟨k, j0, e, b, ikAPk, opkSk?, tag0?, hM0, hT0, h1, h2, List.mem_cons_of_mem _ h3,
                  h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ }
  | genOPK u j o =>
      unfold activePrfRichStep activeDispatch at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨hDup, hp⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
      · simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind,
          mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨sk, hSk, hp⟩; rw [hp]
        have hNm : (u.val, j.val, o.val) ∉ st.opkEntries.map Prod.fst := by
          intro hM; rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩
          exact hDup (List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩)
        exact { hInv with
          opksNodup := by rw [List.map_cons, List.nodup_cons]; exact ⟨hNm, hInv.opksNodup⟩,
          opksWf := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hM
            · exact ⟨length_of_mem_support_sampleBytes32 hSk, rfl, rfl⟩
            · exact hInv.opksWf x hM }
  | initiateOPK u i bu => exact hInitCase true (.sendOPK u i) u bu rfl rfl
  | initiateNoOPK u i bu => exact hInitCase false (.sendNoOPK u i) u bu rfl rfl
  | acceptOPK k j o hdr =>
      refine hAccCase true (.recvOPK k j o) k j o.val hdr rfl
        (fun k' j' o' h => by cases h; exact ⟨rfl, rfl⟩)
        (fun _ _ _ h => by cases h) rfl ?_
      by_cases hM : SessionId.recvOPK k j o ∈ st.respSessions.map (·.sid)
      · right
        rcases List.mem_map.mp hM with ⟨r, hr, hEq⟩
        exact List.any_eq_true.mpr ⟨(k.val, j.val, o.val), (hInv.respUsed r hr).1 k j o hEq, by simp⟩
      · left; exact hM
  | acceptNoOPK k j l hdr =>
      refine hAccCase false (.recvNoOPK k j l) k j l.val hdr rfl
        (fun _ _ _ h => by cases h)
        (fun k' j' l' h => by cases h; exact ⟨rfl, rfl⟩) rfl ?_
      by_cases hM : SessionId.recvNoOPK k j l ∈ st.respSessions.map (·.sid)
      · right
        rcases List.mem_map.mp hM with ⟨r, hr, hEq⟩
        exact List.any_eq_true.mpr ⟨(k.val, j.val, l.val), (hInv.respUsed r hr).2 k j l hEq, by simp⟩
      · left; exact hM
  | testSession sid =>
      unfold activePrfRichStep activeDispatch at hp
      cases hFS : st.sessions.find? fun s => s.sid == sid with
      | some e =>
          simp only [hFS, stateT_run_ite] at hp
          rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
            have hMapSid : (st.sessions.map fun s => if s.sid == sid then { s with tested := true } else s).map (·.sid) =
                st.sessions.map (·.sid) := by
              rw [List.map_map]; congr 1; funext s; dsimp only [Function.comp_apply]; split_ifs <;> rfl
            exact { hInv with
              initSidNodup := hMapSid ▸ hInv.initSidNodup,
              initMetaMapSid := hInv.initMetaMapSid.trans hMapSid.symm,
              initWf := fun s hs => by
                rcases List.mem_map.mp hs with ⟨s0, hM, rfl⟩
                split_ifs <;> exact hInv.initWf s0 hM }
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
      | none =>
          simp only [hFS] at hp
          cases hFR : st.respSessions.find? fun r => r.sid == sid with
          | none => simp only [hFR, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
          | some r =>
              simp only [hFR, stateT_run_ite] at hp
              rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
                have hMapSid : (st.respSessions.map fun x => if x.sid == sid then { x with tested := true } else x).map (·.sid) =
                    st.respSessions.map (·.sid) := by
                  rw [List.map_map]; congr 1; funext x; dsimp only [Function.comp_apply]; split_ifs <;> rfl
                exact { hInv with
                  respSidNodup := hMapSid ▸ hInv.respSidNodup,
                  respMetaMapSid := hInv.respMetaMapSid.trans hMapSid.symm,
                  respUsed := fun x hx => by
                    rcases List.mem_map.mp hx with ⟨x0, hM, rfl⟩
                    split_ifs <;> exact hInv.respUsed x0 hM,
                  seenTriplesLen := by simp [hInv.seenTriplesLen],
                  respWf := fun i hi => by
                    have hi' : i < st.respSessions.length := by simpa using hi
                    simp only [List.getElem_map]
                    split_ifs <;> exact hInv.respWf i hi' }
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
  | roQuery sec =>
      unfold activePrfRichStep activeDispatch at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
        (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv)
  | revealDhSecrets =>
      unfold activePrfRichStep activeDispatch at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
        (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv)
  | revealSessionKey sid =>
      unfold activePrfRichStep activeDispatch at hp
      cases hFS : st.sessions.find? fun s => s.sid == sid with
      | some e =>
          simp only [hFS, stateT_run_ite] at hp
          rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
            have hMapSid : (st.sessions.map fun s => if s.sid == sid then { s with revealed := true } else s).map (·.sid) =
                st.sessions.map (·.sid) := by
              rw [List.map_map]; congr 1; funext s; dsimp only [Function.comp_apply]; split_ifs <;> rfl
            exact { hInv with
              initSidNodup := hMapSid ▸ hInv.initSidNodup,
              initMetaMapSid := hInv.initMetaMapSid.trans hMapSid.symm,
              initWf := fun s hs => by
                rcases List.mem_map.mp hs with ⟨s0, hM, rfl⟩
                split_ifs <;> exact hInv.initWf s0 hM }
      | none =>
          simp only [hFS] at hp
          cases hFR : st.respSessions.find? fun r => r.sid == sid with
          | none => simp only [hFR, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
          | some r =>
              simp only [hFR, stateT_run_ite] at hp
              rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
                have hMapSid : (st.respSessions.map fun x => if x.sid == sid then { x with revealed := true } else x).map (·.sid) =
                    st.respSessions.map (·.sid) := by
                  rw [List.map_map]; congr 1; funext x; dsimp only [Function.comp_apply]; split_ifs <;> rfl
                exact { hInv with
                  respSidNodup := hMapSid ▸ hInv.respSidNodup,
                  respMetaMapSid := hInv.respMetaMapSid.trans hMapSid.symm,
                  respUsed := fun x hx => by
                    rcases List.mem_map.mp hx with ⟨x0, hM, rfl⟩
                    split_ifs <;> exact hInv.respUsed x0 hM,
                  seenTriplesLen := by simp [hInv.seenTriplesLen],
                  respWf := fun i hi => by
                    have hi' : i < st.respSessions.length := by simpa using hi
                    simp only [List.getElem_map]
                    split_ifs <;> exact hInv.respWf i hi' }
  | registerKey sk =>
      unfold activePrfRichStep activeDispatch at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨hLen, hp⟩ | ⟨_, hp⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
        exact { hInv with
          advWf := fun p8 hp8 => by
            rcases List.mem_cons.mp hp8 with rfl | hM
            · exact ⟨sk, beq_iff_eq.mp hLen, rfl⟩
            · exact hInv.advWf p8 hM }
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
  | revealSpkSk u j =>
      unfold activePrfRichStep activeDispatch at hp
      cases hFB : st.spkBundles.find? fun x => x.1 == (u.val, j.val) with
      | none => simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
      | some _ =>
          simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
          have hMapFst : (st.spkBundles.map fun (idx, b) =>
              if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)).map Prod.fst =
              st.spkBundles.map Prod.fst := by
            rw [List.map_map]; congr 1; funext ⟨idx, b⟩; dsimp only [Function.comp_apply]; split_ifs <;> rfl
          have hMapBIdx : (st.spkBundles.map fun (idx, b) =>
              if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)).map (fun p => p.2.bIdx) =
              st.spkBundles.map (fun p => p.2.bIdx) := by
            rw [List.map_map]; congr 1; funext ⟨idx, b⟩; dsimp only [Function.comp_apply]; split_ifs <;> rfl
          have hMapPqPk : (st.spkBundles.map fun (idx, b) =>
              if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)).map (fun p => p.2.pqPk) =
              st.spkBundles.map (fun p => p.2.pqPk) := by
            rw [List.map_map]; congr 1; funext ⟨idx, b⟩; dsimp only [Function.comp_apply]; split_ifs <;> rfl
          have hSpkMem : ∀ {kj b}, (kj, b) ∈ st.spkBundles →
              ∃ b', (kj, b') ∈ (st.spkBundles.map fun (idx, x) =>
                if idx == (u.val, j.val) then (idx, { x with revealed := true }) else (idx, x)) ∧
                b'.bIdx = b.bIdx ∧ b'.spkSk = b.spkSk ∧ b'.spkPkP8 = b.spkPkP8 ∧
                b'.pqPk = b.pqPk ∧ b'.revSlots = b.revSlots := by
            intro kj b hM
            by_cases hk : kj == (u.val, j.val)
            · exact ⟨{ b with revealed := true },
                List.mem_map.mpr ⟨(kj, b), hM, by simp [hk]⟩, rfl, rfl, rfl, rfl, rfl⟩
            · exact ⟨b, List.mem_map.mpr ⟨(kj, b), hM, by simp [hk]⟩, rfl, rfl, rfl, rfl, rfl⟩
          refine { hInv with
            spksNodup := hMapFst ▸ hInv.spksNodup,
            spkCntEq := by simp [hInv.spkCntEq],
            spksWf := fun x hx => by
              rcases List.mem_map.mp hx with ⟨⟨idx, b⟩, hM, rfl⟩
              split_ifs <;> exact hInv.spksWf (idx, b) hM,
            spksBIdxNodup := hMapBIdx ▸ hInv.spksBIdxNodup,
            spksPqPkNodup := fun hNoP => hMapPqPk ▸ hInv.spksPqPkNodup hNoP,
            initWf := fun s hs => by
              rcases hInv.initWf s hs with
                ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
              exact ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
                fun hPq => let ⟨k, j0, e, b, hP1, hP2, hP3, hP4, hP5⟩ := h12 hPq
                  let ⟨b', hb', _, _, _, hPq', _⟩ := hSpkMem hP3
                  ⟨k, j0, e, b', hP1, hP2, hb', hP4.trans hPq'.symm, hP5⟩,
                fun t ht => let ⟨hT1, ⟨kj, b, slMin, hB1, hB2, hB3, hB4, hB5⟩, hT3⟩ := h13 t ht
                  let ⟨b', hb', hBI', _, _, hPq', hRev'⟩ := hSpkMem hB1
                  ⟨hT1, ⟨kj, b', slMin, hb', hBI'.trans hB2, hB3.trans hPq'.symm, hRev'.symm ▸ hB4, hB5⟩, hT3⟩⟩,
            respWf := fun i hi => by
              rcases hInv.respWf i hi with
                ⟨k, j0, e, b, ikAPk, opkSk?, tag0?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
              obtain ⟨b', hb', hBI', hSk', hSpkP8', hPq', hRev'⟩ := hSpkMem h3
              exact ⟨k, j0, e, b', ikAPk, opkSk?, tag0?, hM0, hT0, h1, h2, hb',
                h4.trans hSpkP8'.symm, h5.trans hPq'.symm, h6, h7, h8, h9, h10, h11,
                by simpa only [hBI', hSk', hRev'] using h12⟩ }

/-! ### Algebraic Partner-Tag Lemmas (Zero `badCt`, Zero `InSecKemShCr`) -/

theorem init_tag_isSome_of_pqspkHon {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m)
    {s : ActiveInitSess S} (hs : s ∈ st.sessions) (hPq : s.pqspkHon = true) :
    ∃ t, m.findInitTag s.sid = some t := by
  rcases hInv.initWf s hs with ⟨_, _, _, _, tag?, hMem, _, _, _, _, _, _, _, _, _, _, _, hHon, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, hSome⟩ := hHon hPq
  rw [hInv.findInitTag_eq hMem]
  cases tag? with
  | none => simp at hSome
  | some t => exact ⟨t, rfl⟩

theorem init_tag_inj {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hNoDh2 : m.badDh2 = false)
    {s₁ s₂ : ActiveInitSess S} (hs₁ : s₁ ∈ st.sessions) (hs₂ : s₂ ∈ st.sessions)
    {t : ActiveTag} (h₁ : m.findInitTag s₁.sid = some t) (h₂ : m.findInitTag s₂.sid = some t) :
    s₁ = s₂ := by
  rcases hInv.initWf s₁ hs₁ with ⟨_, ikB₁, _, _, tag₁?, hM₁, _, _, _, _, _, _, _, _, _, _, _, _, hTS₁⟩
  rcases hInv.initWf s₂ hs₂ with ⟨_, ikB₂, _, _, tag₂?, hM₂, _, _, _, _, _, _, _, _, _, _, _, _, hTS₂⟩
  rw [hInv.findInitTag_eq hM₁] at h₁
  rw [hInv.findInitTag_eq hM₂] at h₂
  have ht₁ := (hTS₁ t h₁).1
  have ht₂ := (hTS₂ t h₂).1
  have hDh2Eq : P.x25519 s₁.ekASk ikB₁ = P.x25519 s₂.ekASk ikB₂ := by
    have hEq := ht₁.symm.trans ht₂
    exact congrArg (fun x => x.2.1) hEq
  have hEntryEq : (s₁.sid, P.x25519 s₁.ekASk ikB₁, tag₁?) = (s₂.sid, P.x25519 s₂.ekASk ikB₂, tag₂?) :=
    mem_unique_of_map_nodup (hInv.initDh2Nodup hNoDh2) hM₁ hM₂ hDh2Eq
  have hSidEq : s₁.sid = s₂.sid := congrArg Prod.fst hEntryEq
  exact mem_unique_of_map_nodup hInv.initSidNodup hs₁ hs₂ hSidEq

theorem init_pKeys_inj {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P)
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hNoDh2 : m.badDh2 = false)
    {s₁ s₂ : ActiveInitSess S} (hs₁ : s₁ ∈ st.sessions) (hs₂ : s₂ ∈ st.sessions)
    (hPK : s₁.pKeys = s₂.pKeys) :
    s₁ = s₂ := by
  rcases hInv.initWf s₁ hs₁ with
    ⟨_, ikB₁, _, _, tag₁?, hM₁, hEk₁, hBase₁, _, _, hIk₁Len, hIk₁P8, ⟨skB, hSkBLen, hSkBP8⟩, _, _, _, _, _, _⟩
  rcases hInv.initWf s₂ hs₂ with
    ⟨_, ikB₂, _, _, tag₂?, hM₂, hEk₂, hBase₂, _, _, hIk₂Len, hIk₂P8, _, _, _, _, _, _, _⟩
  have hDh2₁ : P.x25519 s₁.ekASk ikB₁ = P.x25519 skB s₁.pKeys.ekAPk := by
    rw [hP.x25519_pow8_congr s₁.ekASk ikB₁ (P.x25519Base skB) hIk₁Len (hP.x25519Base_len skB)
        (hIk₁P8.symm.trans hSkBP8), hP.x25519_comm, ← hBase₁]
  have hDh2₂ : P.x25519 s₂.ekASk ikB₂ = P.x25519 skB s₂.pKeys.ekAPk := by
    have hP8₂ : P.pow8 ikB₂ = P.pow8 (P.x25519Base skB) :=
      hIk₂P8.symm.trans ((congrArg ActivePKeys.peerIkP8 hPK).symm.trans hSkBP8)
    rw [hP.x25519_pow8_congr s₂.ekASk ikB₂ (P.x25519Base skB) hIk₂Len (hP.x25519Base_len skB) hP8₂,
      hP.x25519_comm, ← hBase₂]
  have hDh2Eq : P.x25519 s₁.ekASk ikB₁ = P.x25519 s₂.ekASk ikB₂ := by
    rw [hDh2₁, hDh2₂, hPK]
  have hEntryEq := mem_unique_of_map_nodup (hInv.initDh2Nodup hNoDh2) hM₁ hM₂ hDh2Eq
  exact mem_unique_of_map_nodup hInv.initSidNodup hs₁ hs₂ (congrArg Prod.fst hEntryEq)

theorem resp_tag_inj {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P)
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m)
    {r₁ r₂ : ActiveRespSess S} (hr₁ : r₁ ∈ st.respSessions) (hr₂ : r₂ ∈ st.respSessions)
    {t : ActiveTag} (h₁ : m.findRespTag r₁.sid = some t) (h₂ : m.findRespTag r₂.sid = some t) :
    r₁ = r₂ := by
  rcases List.getElem_of_mem hr₁ with ⟨i₁, hi₁, rfl⟩
  rcases List.getElem_of_mem hr₂ with ⟨i₂, hi₂, rfl⟩
  rcases hInv.respWf i₁ hi₁ with
    ⟨k₁, j₁, e₁, b₁, ik₁, opk₁?, tag₁?, hM₁, hTr₁, hPr₁, _, hSpk₁, _, _, hEk₁Len, hCan₁, _, _, _, _, hTag₁⟩
  rcases hInv.respWf i₂ hi₂ with
    ⟨k₂, j₂, e₂, b₂, ik₂, opk₂?, tag₂?, hM₂, hTr₂, hPr₂, _, hSpk₂, _, _, hEk₂Len, hCan₂, _, _, _, _, hTag₂⟩
  rw [hInv.findRespTag_eq hM₁] at h₁
  rw [hInv.findRespTag_eq hM₂] at h₂
  cases hAF₁ : activeFirstSlot b₁.revSlots st.respSessions[i₁].pKeys.kemCt with
  | none => simp only [hAF₁] at hTag₁; rw [hTag₁] at h₁; cases h₁
  | some sl₁ =>
      cases hAF₂ : activeFirstSlot b₂.revSlots st.respSessions[i₂].pKeys.kemCt with
      | none => simp only [hAF₂] at hTag₂; rw [hTag₂] at h₂; cases h₂
      | some sl₂ =>
          simp only [hAF₁] at hTag₁; simp only [hAF₂] at hTag₂
          have ht₁ : ((b₁.bIdx, sl₁.sIdx), _) = t := Option.some.inj (hTag₁.1.symm.trans h₁)
          have ht₂ : ((b₂.bIdx, sl₂.sIdx), _) = t := Option.some.inj (hTag₂.1.symm.trans h₂)
          have hBIdxEq : b₁.bIdx = b₂.bIdx := by
            have h := ht₁.trans ht₂.symm; exact congrArg (fun x => x.1.1) h
          have hSpkEq : ((k₁, j₁), b₁) = ((k₂, j₂), b₂) :=
            mem_unique_of_map_nodup hInv.spksBIdxNodup hSpk₁ hSpk₂ hBIdxEq
          have hkEq : k₁ = k₂ := congrArg (fun x => x.1.1) hSpkEq
          have hjEq : j₁ = j₂ := congrArg (fun x => x.1.2) hSpkEq
          subst hkEq; subst hjEq
          have hPrEq : (k₁, e₁) = (k₁, e₂) := mem_unique_of_map_nodup hInv.prinsNodup hPr₁ hPr₂ rfl
          injection hPrEq with _ heEq; subst heEq
          have hDh2Eq : P.x25519 e₁.secIKA0 st.respSessions[i₁].pKeys.ekAPk =
              P.x25519 e₁.secIKA0 st.respSessions[i₂].pKeys.ekAPk := by
            have h := ht₁.trans ht₂.symm; exact congrArg (fun x => x.2.2.1) h
          have hSecLen : e₁.secIKA0.length = 32 := (hInv.prinsWf (k₁, e₁) hPr₁).1
          have hP8Eq := hP.x25519_inj_pow8 e₁.secIKA0 _ _ hSecLen hEk₁Len hEk₂Len hDh2Eq
          have hEkEq := hP.canon_pow8_inj _ _ hCan₁ hCan₂ hP8Eq
          have hi₁' : i₁ < st.seenTriples.length := by rw [hInv.seenTriplesLen]; exact hi₁
          have hi₂' : i₂ < st.seenTriples.length := by rw [hInv.seenTriplesLen]; exact hi₂
          have hTrEq : st.seenTriples[i₁]'hi₁' = st.seenTriples[i₂]'hi₂' := by
            rw [hTr₁, hTr₂, hEkEq]
          have hIdxEq : i₁ = i₂ :=
            congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hInv.seenTriplesNodup)
              (a₁ := ⟨i₁, hi₁'⟩) (a₂ := ⟨i₂, hi₂'⟩) hTrEq)
          subst hIdxEq; rfl

theorem resp_pKeys_inj {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hNoPk : m.badPk = false)
    {r₁ r₂ : ActiveRespSess S} (hr₁ : r₁ ∈ st.respSessions) (hr₂ : r₂ ∈ st.respSessions)
    (hPK : r₁.pKeys = r₂.pKeys) :
    r₁ = r₂ := by
  rcases List.getElem_of_mem hr₁ with ⟨i₁, hi₁, rfl⟩
  rcases List.getElem_of_mem hr₂ with ⟨i₂, hi₂, rfl⟩
  rcases hInv.respWf i₁ hi₁ with
    ⟨k₁, j₁, e₁, b₁, _, _, _, _, hTr₁, _, _, hSpk₁, _, hPq₁, _, _, _, _, _, _, _⟩
  rcases hInv.respWf i₂ hi₂ with
    ⟨k₂, j₂, e₂, b₂, _, _, _, _, hTr₂, _, _, hSpk₂, _, hPq₂, _, _, _, _, _, _, _⟩
  have hPqEq : b₁.pqPk = b₂.pqPk :=
    hPq₁.symm.trans ((congrArg ActivePKeys.peerPqspk hPK).trans hPq₂)
  have hSpkEq : ((k₁, j₁), b₁) = ((k₂, j₂), b₂) :=
    mem_unique_of_map_nodup (hInv.spksPqPkNodup hNoPk) hSpk₁ hSpk₂ hPqEq
  have hkEq : k₁ = k₂ := congrArg (fun x => x.1.1) hSpkEq
  have hjEq : j₁ = j₂ := congrArg (fun x => x.1.2) hSpkEq
  have hEkEq : st.respSessions[i₁].pKeys.ekAPk = st.respSessions[i₂].pKeys.ekAPk :=
    congrArg ActivePKeys.ekAPk hPK
  have hi₁' : i₁ < st.seenTriples.length := by rw [hInv.seenTriplesLen]; exact hi₁
  have hi₂' : i₂ < st.seenTriples.length := by rw [hInv.seenTriplesLen]; exact hi₂
  have hTrEq : st.seenTriples[i₁]'hi₁' = st.seenTriples[i₂]'hi₂' := by
    rw [hTr₁, hTr₂, hkEq, hjEq, hEkEq]
  have hIdxEq : i₁ = i₂ :=
    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hInv.seenTriplesNodup)
      (a₁ := ⟨i₁, hi₁'⟩) (a₂ := ⟨i₂, hi₂'⟩) hTrEq)
  subst hIdxEq; rfl

theorem forward_partner_tag_of_tag {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P)
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hNoPk : m.badPk = false)
    {s : ActiveInitSess S} (hs : s ∈ st.sessions)
    {r : ActiveRespSess S} (hr : r ∈ st.respSessions)
    (hPart : s.pKeys = r.pKeys)
    {t : ActiveTag} (hSt : m.findInitTag s.sid = some t) :
    m.findRespTag r.sid = some t := by
  rcases hInv.initWf s hs with
    ⟨ikASk, ikB, spkB, opkB?, tagS?, hMS, hEkLen, hEkBase, hIkALen, hIkAP8, hIkBLen, hIkBP8,
      _, hSpkBLen, hSpkBP8, hOpkBP8, hOpkBLen, _, hTS⟩
  rw [hInv.findInitTag_eq hMS] at hSt
  obtain ⟨hT2, ⟨kjS, bS, slS, hBS, hBI, hPqS, hAFS, hSlS⟩, _⟩ := hTS t hSt
  rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
  rcases hInv.respWf i hi with
    ⟨kR, jR, eR, bR, ikAR, opkSkR?, tagR?, hMR, _, hPrR, hPIkR, hSpkR, hPSpkR, hPqR,
      hEkRLen, _, hIkARLen, hIkARP8, hOpkRP8, hOpkRLen, hTR⟩
  have hBReq : (kjS, bS) = ((kR, jR), bR) :=
    mem_unique_of_map_nodup (hInv.spksPqPkNodup hNoPk) hBS hSpkR
      (hPqS.symm.trans ((congrArg ActivePKeys.peerPqspk hPart).trans hPqR))
  injection hBReq with _ hbEq; subst hbEq
  have hCtEq : s.pKeys.kemCt = st.respSessions[i].pKeys.kemCt := congrArg ActivePKeys.kemCt hPart
  rw [hCtEq] at hAFS
  simp only [hAFS] at hTR
  rw [hInv.findRespTag_eq hMR, hTR.1]
  have hPrWf := hInv.prinsWf (kR, eR) hPrR
  have hSpkWf := hInv.spksWf ((kR, jR), bS) hSpkR
  have hEkEq : P.x25519Base s.ekASk = st.respSessions[i].pKeys.ekAPk :=
    hEkBase.symm.trans (congrArg ActivePKeys.ekAPk hPart)
  -- Show `(dh1_R, dh2_R, dh3_R, dh4?_R) = (dh1_S, dh2_S, dh3_S, dh4?_S)`
  have hDh1 : P.x25519 bS.spkSk ikAR = P.x25519 ikASk spkB := by
    have hP8Spk : P.pow8 spkB = P.pow8 (P.x25519Base bS.spkSk) :=
      hSpkBP8.symm.trans ((congrArg ActivePKeys.peerSpkP8 hPart).trans
        (hPSpkR.trans (hSpkWf.2.2.2.1.trans (congrArg P.pow8 hSpkWf.2.2.1))))
    have hP8IkA : P.pow8 ikAR = P.pow8 (P.x25519Base ikASk) :=
      hIkARP8.symm.trans ((congrArg ActivePKeys.ikAP8 hPart).symm.trans hIkAP8)
    rw [hP.x25519_pow8_congr bS.spkSk ikAR (P.x25519Base ikASk) hIkARLen (hP.x25519Base_len ikASk) hP8IkA,
      hP.x25519_comm,
      hP.x25519_pow8_congr ikASk (P.x25519Base bS.spkSk) spkB (hP.x25519Base_len bS.spkSk) hSpkBLen hP8Spk.symm]
  have hDh2 : P.x25519 eR.secIKA0 st.respSessions[i].pKeys.ekAPk = P.x25519 s.ekASk ikB := by
    have hP8IkB : P.pow8 ikB = P.pow8 (P.x25519Base eR.secIKA0) :=
      hIkBP8.symm.trans ((congrArg ActivePKeys.peerIkP8 hPart).trans
        (hPIkR.trans (hPrWf.2.2.trans (congrArg P.pow8 hPrWf.2.1))))
    rw [← hEkEq, hP.x25519_comm,
      hP.x25519_pow8_congr s.ekASk (P.x25519Base eR.secIKA0) ikB (hP.x25519Base_len eR.secIKA0) hIkBLen hP8IkB.symm]
  have hDh3 : P.x25519 bS.spkSk st.respSessions[i].pKeys.ekAPk = P.x25519 s.ekASk spkB := by
    have hP8Spk : P.pow8 spkB = P.pow8 (P.x25519Base bS.spkSk) :=
      hSpkBP8.symm.trans ((congrArg ActivePKeys.peerSpkP8 hPart).trans
        (hPSpkR.trans (hSpkWf.2.2.2.1.trans (congrArg P.pow8 hSpkWf.2.2.1))))
    rw [← hEkEq, hP.x25519_comm,
      hP.x25519_pow8_congr s.ekASk (P.x25519Base bS.spkSk) spkB (hP.x25519Base_len bS.spkSk) hSpkBLen hP8Spk.symm]
  have hDh4 : (opkSkR?.map fun sk => P.x25519 sk st.respSessions[i].pKeys.ekAPk) =
      opkB?.map (P.x25519 s.ekASk) := by
    have hOpkEq : opkB?.map P.pow8 = opkSkR?.map fun sk => P.pow8 (P.x25519Base sk) :=
      hOpkBP8.symm.trans ((congrArg ActivePKeys.peerOpkP8? hPart).trans hOpkRP8)
    cases opkB? with
    | none =>
        cases opkSkR? with
        | none => rfl
        | some _ => simp at hOpkEq
    | some opk =>
        cases opkSkR? with
        | none => simp at hOpkEq
        | some opkSk =>
            simp only [Option.map_some, Option.some.injEq] at hOpkEq ⊢
            rw [← hEkEq, hP.x25519_comm,
              hP.x25519_pow8_congr s.ekASk (P.x25519Base opkSk) opk (hP.x25519Base_len opkSk)
                (hOpkBLen opk rfl) hOpkEq.symm]
  congr 1
  rcases t with ⟨⟨b0, s0⟩, d0⟩
  simp only [Prod.mk.injEq] at hT2 ⊢
  exact ⟨⟨hBI, hSlS⟩, by rw [hT2, hDh1, hDh2, hDh3, hDh4]⟩

theorem forward_partner_tag {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P)
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hNoPk : m.badPk = false)
    {s : ActiveInitSess S} (hs : s ∈ st.sessions) (hPq : s.pqspkHon = true)
    {r : ActiveRespSess S} (hr : r ∈ st.respSessions)
    (hPart : s.pKeys = r.pKeys) :
    ∃ t, m.findInitTag s.sid = some t ∧ m.findRespTag r.sid = some t := by
  obtain ⟨t, ht⟩ := init_tag_isSome_of_pqspkHon hInv hs hPq
  exact ⟨t, ht, forward_partner_tag_of_tag hP hInv hNoPk hs hr hPart ht⟩

theorem backward_partner_tag {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P)
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hNoPk : m.badPk = false)
    {s : ActiveInitSess S} (hs : s ∈ st.sessions) (hPq : s.pqspkHon = true)
    {r : ActiveRespSess S} (hr : r ∈ st.respSessions)
    {t : ActiveTag} (hSt : m.findInitTag s.sid = some t) (hRt : m.findRespTag r.sid = some t) :
    s.pKeys = r.pKeys := by
  rcases hInv.initWf s hs with
    ⟨ikASk, ikB, spkB, opkB?, tagS?, hMS, hEkLen, hEkBase, hIkALen, hIkAP8, hIkBLen, hIkBP8,
      _, hSpkBLen, hSpkBP8, hOpkBP8, hOpkBLen, hHon, hTS⟩
  rw [hInv.findInitTag_eq hMS] at hSt
  obtain ⟨kS, jS, eS, bSHon, hPrS, hPIkS, hSpkSHon, hPqSHon, _⟩ := hHon hPq
  obtain ⟨hT2, ⟨kjS, bS, slS, hBS, hBI, hPqS, hAFS, hSlS⟩, _⟩ := hTS t hSt
  rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
  rcases hInv.respWf i hi with
    ⟨kR, jR, eR, bR, ikAR, opkSkR?, tagR?, hMR, _, hPrR, hPIkR, hSpkR, hPSpkR, hPqR,
      hEkRLen, hCanR, hIkARLen, hIkARP8, hOpkRP8, hOpkRLen, hTR⟩
  rw [hInv.findRespTag_eq hMR] at hRt
  cases hAFR : activeFirstSlot bR.revSlots st.respSessions[i].pKeys.kemCt with
  | none => simp only [hAFR] at hTR; rw [hTR] at hRt; cases hRt
  | some slR =>
      simp only [hAFR] at hTR
      have htR : ((bR.bIdx, slR.sIdx), _) = t := Option.some.inj (hTR.1.symm.trans hRt)
      -- 1. `bS = bR` via `bIdx` uniqueness -> `peerPqspk` matches
      have hBIdxEq : bS.bIdx = bR.bIdx := hBI.trans (congrArg (fun x => x.1.1) htR).symm
      have hBEq := mem_unique_of_map_nodup hInv.spksBIdxNodup hBS hSpkR hBIdxEq
      injection hBEq with _ hbEq; subst hbEq
      have hPeerPq : s.pKeys.peerPqspk = st.respSessions[i].pKeys.peerPqspk := hPqS.trans hPqR.symm
      -- 2. `((kS, jS), bSHon) = ((kR, jR), bS)` via `pqPk` uniqueness (`¬ badPk`) -> `peerIkP8` matches
      have hHonEq := mem_unique_of_map_nodup (hInv.spksPqPkNodup hNoPk) hSpkSHon hSpkR
        (hPqSHon.symm.trans hPqS)
      have hkEq : kS = kR := congrArg (fun x => x.1.1) hHonEq
      subst hkEq
      have hPrEq := mem_unique_of_map_nodup hInv.prinsNodup hPrS hPrR rfl
      injection hPrEq with _ heEq; subst heEq
      have hPeerIk : s.pKeys.peerIkP8 = st.respSessions[i].pKeys.peerIkP8 := hPIkS.trans hPIkR.symm
      -- 3. `slS = slR` via `sIdx` uniqueness -> `kemCt` matches
      have hSpkWf := hInv.spksWf ((kS, jR), bS) hSpkR
      have hSlNd : (bS.revSlots.map (·.sIdx)).Nodup := by
        rw [hSpkWf.2.2.2.2.1]; exact List.nodup_reverse.mpr List.nodup_range
      have hSlEq : slS = slR :=
        mem_unique_of_map_nodup hSlNd
          (List.mem_reverse.mp (List.mem_of_find?_eq_some hAFS))
          (List.mem_reverse.mp (List.mem_of_find?_eq_some hAFR))
          (hSlS.trans (congrArg (fun x => x.1.2) htR).symm)
      have hKemCt : s.pKeys.kemCt = st.respSessions[i].pKeys.kemCt := by
        unfold activeFirstSlot at hAFS hAFR
        have hS := List.find?_some hAFS
        have hR := List.find?_some hAFR
        exact (beq_iff_eq.mp hS).trans ((congrArg ActiveKemSlot.ct hSlEq).trans (beq_iff_eq.mp hR).symm)
      -- Extract DH tuple equality
      have hDhEq := (congrArg Prod.snd htR).trans hT2
      have hDh1Eq : P.x25519 bS.spkSk ikAR = P.x25519 ikASk spkB := congrArg Prod.fst hDhEq
      have hDh2Eq : P.x25519 eS.secIKA0 st.respSessions[i].pKeys.ekAPk = P.x25519 s.ekASk ikB :=
        congrArg (fun x => x.2.1) hDhEq
      have hDh3Eq : P.x25519 bS.spkSk st.respSessions[i].pKeys.ekAPk = P.x25519 s.ekASk spkB :=
        congrArg (fun x => x.2.2.1) hDhEq
      have hDh4Eq : (opkSkR?.map fun sk => P.x25519 sk st.respSessions[i].pKeys.ekAPk) =
          opkB?.map (P.x25519 s.ekASk) := congrArg (fun x => x.2.2.2) hDhEq
      -- 4. `ekAPk` matches via `dh2` + `x25519_inj_pow8` + `canon_pow8_inj`
      have hPrWf := hInv.prinsWf (kS, eS) hPrR
      have hIkBP8' : P.pow8 ikB = P.pow8 (P.x25519Base eS.secIKA0) :=
        hIkBP8.symm.trans (hPIkS.trans (hPrWf.2.2.trans (congrArg P.pow8 hPrWf.2.1)))
      have hDh2S : P.x25519 s.ekASk ikB = P.x25519 eS.secIKA0 s.pKeys.ekAPk := by
        rw [hP.x25519_pow8_congr s.ekASk ikB (P.x25519Base eS.secIKA0) hIkBLen (hP.x25519Base_len eS.secIKA0) hIkBP8',
          hP.x25519_comm, ← hEkBase]
      have hEkP8 := hP.x25519_inj_pow8 eS.secIKA0 s.pKeys.ekAPk st.respSessions[i].pKeys.ekAPk
        hPrWf.1 (hEkBase ▸ hP.x25519Base_len s.ekASk) hEkRLen (hDh2S.symm.trans hDh2Eq.symm)
      have hEkAPk : s.pKeys.ekAPk = st.respSessions[i].pKeys.ekAPk :=
        hP.canon_pow8_inj _ _ (hEkBase ▸ hP.canon_base s.ekASk) hCanR hEkP8
      -- 5. `peerSpkP8` matches via `dh3` + `x25519_inj_pow8`
      have hDh3R : P.x25519 bS.spkSk st.respSessions[i].pKeys.ekAPk = P.x25519 s.ekASk (P.x25519Base bS.spkSk) := by
        rw [← hEkAPk, hEkBase, hP.x25519_comm]
      have hSpkP8Eq := hP.x25519_inj_pow8 s.ekASk spkB (P.x25519Base bS.spkSk)
        hEkLen hSpkBLen (hP.x25519Base_len bS.spkSk) (hDh3Eq.symm.trans hDh3R)
      have hPeerSpk : s.pKeys.peerSpkP8 = st.respSessions[i].pKeys.peerSpkP8 :=
        hSpkBP8.trans (hSpkP8Eq.trans ((congrArg P.pow8 hSpkWf.2.2.1.symm).trans
          (hSpkWf.2.2.2.1.symm.trans hPSpkR.symm)))
      -- 6. `ikAP8` matches via `dh1` + `x25519_inj_pow8`
      have hDh1S : P.x25519 ikASk spkB = P.x25519 bS.spkSk (P.x25519Base ikASk) := by
        rw [hP.x25519_pow8_congr ikASk spkB (P.x25519Base bS.spkSk) hSpkBLen (hP.x25519Base_len bS.spkSk) hSpkP8Eq,
          hP.x25519_comm]
      have hIkAP8Eq := hP.x25519_inj_pow8 bS.spkSk (P.x25519Base ikASk) ikAR
        hSpkWf.2.1 (hP.x25519Base_len ikASk) hIkARLen (hDh1S.symm.trans hDh1Eq.symm)
      have hIkA : s.pKeys.ikAP8 = st.respSessions[i].pKeys.ikAP8 :=
        hIkAP8.trans (hIkAP8Eq.trans hIkARP8.symm)
      -- 7. `peerOpkP8?` matches via `dh4?` + `x25519_inj_pow8`
      have hPeerOpk : s.pKeys.peerOpkP8? = st.respSessions[i].pKeys.peerOpkP8? := by
        rw [hOpkBP8, hOpkRP8]
        cases opkB? with
        | none =>
            cases opkSkR? with
            | none => rfl
            | some _ => simp at hDh4Eq
        | some opk =>
            cases opkSkR? with
            | none => simp at hDh4Eq
            | some opkSk =>
                simp only [Option.map_some, Option.some.injEq] at hDh4Eq ⊢
                have hDh4R : P.x25519 opkSk st.respSessions[i].pKeys.ekAPk =
                    P.x25519 s.ekASk (P.x25519Base opkSk) := by
                  rw [← hEkAPk, hEkBase, hP.x25519_comm]
                exact hP.x25519_inj_pow8 s.ekASk opk (P.x25519Base opkSk) hEkLen
                  (hOpkBLen opk rfl) (hP.x25519Base_len opkSk) (hDh4Eq.symm.trans hDh4R)
      cases h1 : s.pKeys; cases h2 : st.respSessions[i].pKeys
      simp only [h1, h2] at hIkA hPeerIk hPeerSpk hPeerOpk hEkAPk hPeerPq hKemCt
      congr

/-! ### Unconditionally Monotone Early-Abort Predicate `isDeadRich` -/

/-- Unconditionally monotone early-abort predicate on `(ActiveCoreState S, Hop4Meta S)`.
Catches `badPk`, `badDh2`, any tested session that violates HNDL freshness, or any tag/partner
overlap between a tested session and a revealed/unfresh session. -/
@[expose] def isDeadRich {S : Setup} (st : ActiveCoreState S) (m : Hop4Meta S) : Bool :=
  m.badPk || m.badDh2 ||
  st.sessions.any (fun s =>
    s.tested &&
      (!(s.fresh && s.pqspkHon && !s.revealed) ||
       (m.findInitTag s.sid).isNone ||
       st.respSessions.any (fun r =>
         ((m.findRespTag r.sid == m.findInitTag s.sid) || (s.pKeys == r.pKeys)) &&
           (r.revealed || !r.senderHon)))) ||
  st.respSessions.any (fun r =>
    r.tested &&
      (!(!r.revealed && r.senderHon) ||
       (m.findRespTag r.sid).isNone ||
       st.sessions.any (fun s =>
         ((m.findInitTag s.sid == m.findRespTag r.sid) || (s.pKeys == r.pKeys)) &&
           (s.revealed || !s.fresh || !s.pqspkHon))))

theorem isDeadRich_empty {S : Setup} (secb : Bool) :
    isDeadRich (ActiveCoreState.empty S secb) (Hop4Meta.empty S) = false := rfl

private theorem isDeadRich_mono_of_step {S : Setup}
    {st st' : ActiveCoreState S} {m m' : Hop4Meta S}
    (hPk : m.badPk = true → m'.badPk = true)
    (hDh2 : m.badDh2 = true → m'.badDh2 = true)
    (hInit : ∀ s ∈ st.sessions, ∃ s' ∈ st'.sessions,
      s'.sid = s.sid ∧ s'.fresh = s.fresh ∧ s'.pqspkHon = s.pqspkHon ∧ s'.pKeys = s.pKeys ∧
      (s.tested = true → s'.tested = true) ∧ (s.revealed = true → s'.revealed = true) ∧
      m'.findInitTag s'.sid = m.findInitTag s.sid)
    (hResp : ∀ r ∈ st.respSessions, ∃ r' ∈ st'.respSessions,
      r'.sid = r.sid ∧ r'.senderHon = r.senderHon ∧ r'.pKeys = r.pKeys ∧
      (r.tested = true → r'.tested = true) ∧ (r.revealed = true → r'.revealed = true) ∧
      m'.findRespTag r'.sid = m.findRespTag r.sid)
    (hDead : isDeadRich st m = true) :
    isDeadRich st' m' = true := by
  unfold isDeadRich at hDead ⊢
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hDead ⊢
  rcases hDead with ((hB1 | hB2) | ⟨s, hs, hST, hSBad⟩) | ⟨r, hr, hRT, hRBad⟩
  · exact Or.inl (Or.inl (Or.inl (hPk hB1)))
  · exact Or.inl (Or.inl (Or.inr (hDh2 hB2)))
  · obtain ⟨s', hs', _, hFr, hPq, hPK, hT', hRev', hTag'⟩ := hInit s hs
    refine Or.inl (Or.inr ⟨s', hs', hT' hST, ?_⟩)
    rcases hSBad with (hF | hNone) | ⟨r, hr, hMatch, hR⟩
    · left; left
      rw [hFr, hPq]
      cases hSR : s.revealed with
      | true => simp [hRev' hSR]
      | false =>
          cases hSR' : s'.revealed with
          | true => simp
          | false => simpa [hSR] using hF
    · left; right; rw [hTag']; exact hNone
    · right
      obtain ⟨r', hr', _, hSH, hRPK, _, hRRev', hRTag'⟩ := hResp r hr
      refine ⟨r', hr', ?_, ?_⟩
      · rw [hRTag', hTag', hPK, hRPK]; exact hMatch
      · rcases hR with hRv | hSh
        · exact Or.inl (hRRev' hRv)
        · exact Or.inr (hSH ▸ hSh)
  · obtain ⟨r', hr', _, hSH, hRPK, hT', hRev', hTag'⟩ := hResp r hr
    refine Or.inr ⟨r', hr', hT' hRT, ?_⟩
    rcases hRBad with (hF | hNone) | ⟨s, hs, hMatch, hS⟩
    · left; left
      rw [hSH]
      cases hRR : r.revealed with
      | true => simp [hRev' hRR]
      | false =>
          cases hRR' : r'.revealed with
          | true => simp
          | false => simpa [hRR] using hF
    · left; right; rw [hTag']; exact hNone
    · right
      obtain ⟨s', hs', _, hFr, hPq, hSPK, _, hSRev', hSTag'⟩ := hInit s hs
      refine ⟨s', hs', ?_, ?_⟩
      · rw [hSTag', hTag', hSPK, hRPK]; exact hMatch
      · rcases hS with (hRv | hNf) | hNp
        · exact Or.inl (Or.inl (hSRev' hRv))
        · exact Or.inl (Or.inr (hFr ▸ hNf))
        · exact Or.inr (hPq ▸ hNp)

set_option maxHeartbeats 800000 in
/-- `isDeadRich` is unconditionally monotone across every step of `activePrfRichStep` (under `RichInv`). -/
theorem isDeadRich_mono {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh : Bool)
    (q : KeyIndQuery S) (st : ActiveCoreState S) (m : Hop4Meta S)
    (hInv : RichInv P M_send st m)
    (p : (KeyIndResponse × ActiveCoreState S) × Hop4Meta S)
    (hp : p ∈ support ((activePrfRichStep P M_send roMode allowRevealDh q st).run m))
    (hDead : isDeadRich st m = true) :
    isDeadRich p.1.2 p.2 = true := by
  have hInv' := activePrfRichStep_preserves_richInv hP roMode allowRevealDh q st m hInv p hp
  have hSame : ∀ (st' : ActiveCoreState S) (m' : Hop4Meta S),
      st'.sessions = st.sessions → st'.respSessions = st.respSessions →
      m'.initMeta = m.initMeta → m'.respMeta = m.respMeta →
      (m.badPk = true → m'.badPk = true) → (m.badDh2 = true → m'.badDh2 = true) →
      isDeadRich st' m' = true := fun st' m' h1 h2 h3 h4 h5 h6 =>
    isDeadRich_mono_of_step h5 h6
      (fun s hs => ⟨s, h1 ▸ hs, rfl, rfl, rfl, rfl, id, id, by simp [Hop4Meta.findInitTag, h3]⟩)
      (fun r hr => ⟨r, h2 ▸ hr, rfl, rfl, rfl, id, id, by simp [Hop4Meta.findRespTag, h4]⟩)
      hDead
  cases q with
  | initPrin u =>
      unfold activePrfRichStep activeDispatch at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
      · simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind,
          mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨_, _, hp⟩; rw [hp]; exact hSame _ _ rfl rfl rfl rfl id id
  | corruptIK u =>
      unfold activePrfRichStep activeDispatch at hp
      cases hF : st.principals.find? fun x => x.1 == u.val <;>
        (simp only [hF, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSame _ _ rfl rfl rfl rfl id id)
  | genSPK u j =>
      unfold activePrfRichStep activeDispatch at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
      · cases hFU : st.principals.find? fun x => x.1 == u.val with
        | none => simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
        | some _ =>
            simp only [hFU, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
            rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, hp⟩; rw [hp]
            exact hSame _ _ rfl rfl rfl rfl (fun h => by simp [h]) id
  | genOPK u j o =>
      unfold activePrfRichStep activeDispatch at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
      · simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind,
          mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨_, _, hp⟩; rw [hp]; exact hSame _ _ rfl rfl rfl rfl id id
  | initiateOPK u i bu | initiateNoOPK u i bu =>
      unfold activePrfRichStep activeDispatch activeInitiateCore at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
      · cases hFU : st.principals.find? fun x => x.1 == u.val with
        | none => simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
        | some _ =>
            simp only [hFU, stateT_run_ite] at hp
            rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
            · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
            · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
              · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
                  mem_support_bind_iff] at hp
                rcases hp with ⟨ekASk, _, ⟨res, m1⟩, hPlug, hp⟩
                cases res with
                | none =>
                    have hm1 : m1 = m := by
                      cases hFB : st.spkBundles.find? fun x => bu.pqspkB == x.2.pqPk with
                      | none =>
                          simp only [hFB, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hPlug
                          rcases hPlug with ⟨coins, _, hPlug⟩
                          cases hEnc : P.kemEncaps bu.pqspkB coins with
                          | none =>
                              simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hPlug
                              cases hPlug; rfl
                          | some _ =>
                              simp only [hEnc, StateT.run_bind, StateT.run_get, StateT.run_set,
                                StateT.run_pure, pure_bind, mem_support_pure_iff] at hPlug
                              cases hPlug
                      | some bPair =>
                          simp only [hFB] at hPlug
                          cases hFSl : bPair.2.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
                          | none => simp only [hFSl, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug; rfl
                          | some slot =>
                              simp only [hFSl] at hPlug
                              cases hFirst : activeFirstSlot bPair.2.revSlots slot.ct with
                              | none => simp only [hFirst, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug; rfl
                              | some slotMin =>
                                  simp only [hFirst, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
                                    pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hPlug
                                  rcases hPlug with ⟨_, _, hPlug⟩; cases hPlug
                    simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp, hm1]; exact hDead
                | some triple =>
                    have hm1 : m1.badPk = m.badPk ∧ (m.badDh2 = true → m1.badDh2 = true) ∧
                        m1.respMeta = m.respMeta ∧ ∃ entry, m1.initMeta = entry :: m.initMeta := by
                      cases hFB : st.spkBundles.find? fun x => bu.pqspkB == x.2.pqPk with
                      | none =>
                          simp only [hFB, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hPlug
                          rcases hPlug with ⟨coins, _, hPlug⟩
                          cases hEnc : P.kemEncaps bu.pqspkB coins with
                          | none =>
                              simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
                          | some _ =>
                              simp only [hEnc, StateT.run_bind, StateT.run_get, StateT.run_set,
                                StateT.run_pure, pure_bind, mem_support_pure_iff,
                                Prod.mk.injEq] at hPlug
                              rcases hPlug with ⟨_, rfl⟩
                              exact ⟨rfl, fun h => by simp [h], rfl, _, rfl⟩
                      | some bPair =>
                          simp only [hFB] at hPlug
                          cases hFSl : bPair.2.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
                          | none => simp only [hFSl, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
                          | some slot =>
                              simp only [hFSl] at hPlug
                              cases hFirst : activeFirstSlot bPair.2.revSlots slot.ct with
                              | none => simp only [hFirst, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
                              | some slotMin =>
                                  simp only [hFirst, StateT.run_bind, StateT.run_get, StateT.run_set,
                                    StateT.run_pure, pure_bind, mem_support_bind_iff,
                                    mem_support_pure_iff, Prod.mk.injEq] at hPlug
                                  rcases hPlug with ⟨⟨_, m0⟩, hRich, _, rfl⟩
                                  obtain ⟨rfl, _, _, _, _⟩ := richEvalSlot_support hRich
                                  exact ⟨rfl, fun h => by rw [h]; simp, rfl, _, rfl⟩
                    rcases hm1 with ⟨hm1Pk, hm1Dh2, hm1R, entry, hm1I⟩
                    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
                      mem_support_bind_iff] at hp
                    rcases hp with ⟨drKeyRand, _, hp⟩
                    have hPeq : p.2 = m1 ∧ p.1.2.respSessions = st.respSessions ∧
                        ∃ sNew, p.1.2.sessions = sNew :: st.sessions := by
                      cases hHon : activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
                        (simp only [hHon, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨rfl, rfl, _, rfl⟩)
                    rcases hPeq with ⟨hp2, hpResp, sNew, hpSess⟩
                    refine isDeadRich_mono_of_step (hp2 ▸ hm1Pk ▸ id) (hp2 ▸ hm1Dh2) ?_
                      (fun r hr => ⟨r, hpResp ▸ hr, rfl, rfl, rfl, id, id, by simp [Hop4Meta.findRespTag, hp2, hm1R]⟩)
                      hDead
                    intro s hs
                    refine ⟨s, hpSess ▸ List.mem_cons_of_mem _ hs, rfl, rfl, rfl, rfl, id, id, ?_⟩
                    rcases hInv.initWf s hs with ⟨_, _, _, _, tag?, hM0, _⟩
                    rw [hInv.findInitTag_eq hM0,
                      hInv'.findInitTag_eq (hp2 ▸ hm1I ▸ List.mem_cons_of_mem _ hM0)]
  | acceptOPK k j o hdr | acceptNoOPK k j l hdr =>
      unfold activePrfRichStep activeDispatch activeAcceptCore at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
      · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
        · cases hFK : st.principals.find? fun x => x.1 == k.val with
          | none => simp only [hFK, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
          | some _ =>
              simp only [hFK] at hp
              cases hFB : st.spkBundles.find? fun x => x.1 == (k.val, j.val) with
              | none => simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
              | some bPair =>
                  simp only [hFB] at hp
                  split at hp
                  · simp only [stateT_run_ite] at hp
                    rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                    · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
                    · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
                      · rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
                        · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
                        · simp only [StateT.run_bind, mem_support_bind_iff] at hp
                          rcases hp with ⟨⟨⟨dk?, _⟩, m1⟩, hPlug, hp⟩
                          cases dk? with
                          | none =>
                              have hm1 : m1 = m := by
                                cases hFirst : activeFirstSlot bPair.2.revSlots hdr.kemCt with
                                | none =>
                                    simp only [hFirst] at hPlug
                                    cases hDec : P.kemDecaps bPair.2.pqSk hdr.kemCt with
                                    | none =>
                                        simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hPlug
                                        cases hPlug; rfl
                                    | some _ =>
                                        simp only [hDec, StateT.run_bind, StateT.run_get, StateT.run_set,
                                          StateT.run_pure, pure_bind, mem_support_pure_iff] at hPlug
                                        cases hPlug
                                | some slotMin =>
                                    simp only [hFirst, StateT.run_bind, StateT.run_get, StateT.run_set,
                                      StateT.run_pure, pure_bind, mem_support_bind_iff,
                                      mem_support_pure_iff] at hPlug
                                    rcases hPlug with ⟨_, _, hPlug⟩; cases hPlug
                              simp only [StateT.run_pure, mem_support_pure_iff] at hp
                              rw [hp, hm1]; exact hSame _ _ rfl rfl rfl rfl id id
                          | some dk =>
                              have hm1 : m1.badPk = m.badPk ∧ m1.badDh2 = m.badDh2 ∧
                                  m1.initMeta = m.initMeta ∧ ∃ entry, m1.respMeta = entry :: m.respMeta := by
                                cases hFirst : activeFirstSlot bPair.2.revSlots hdr.kemCt with
                                | none =>
                                    simp only [hFirst] at hPlug
                                    cases hDec : P.kemDecaps bPair.2.pqSk hdr.kemCt with
                                    | none =>
                                        simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
                                    | some _ =>
                                        simp only [hDec, StateT.run_bind, StateT.run_get, StateT.run_set,
                                          StateT.run_pure, pure_bind, mem_support_pure_iff,
                                          Prod.mk.injEq] at hPlug
                                        rcases hPlug with ⟨_, rfl⟩
                                        exact ⟨rfl, rfl, rfl, _, rfl⟩
                                | some slotMin =>
                                    simp only [hFirst, StateT.run_bind, StateT.run_get, StateT.run_set,
                                      StateT.run_pure, pure_bind, mem_support_bind_iff,
                                      mem_support_pure_iff, Prod.mk.injEq] at hPlug
                                    rcases hPlug with ⟨⟨_, m0⟩, hRich, _, rfl⟩
                                    obtain ⟨rfl, _, _, _, _⟩ := richEvalSlot_support hRich
                                    exact ⟨rfl, rfl, rfl, _, rfl⟩
                              rcases hm1 with ⟨hm1Pk, hm1Dh2, hm1I, entry, hm1R⟩
                              simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
                                pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
                              rcases hp with ⟨_, _, hp⟩
                              refine isDeadRich_mono_of_step
                                (by rw [hp, hm1Pk]; exact id) (by rw [hp, hm1Dh2]; exact id)
                                (fun s hs => ⟨s, by rw [hp]; exact hs, rfl, rfl, rfl, rfl, id, id,
                                  by simp [Hop4Meta.findInitTag, hp, hm1I]⟩) ?_ hDead
                              intro r hr
                              refine ⟨r, by rw [hp]; exact List.mem_cons_of_mem _ hr, rfl, rfl, rfl, id, id, ?_⟩
                              rcases List.getElem_of_mem hr with ⟨idx, hIdx, rfl⟩
                              rcases hInv.respWf idx hIdx with ⟨_, _, _, _, _, _, tag?, hM0, _⟩
                              rw [hInv.findRespTag_eq hM0,
                                hInv'.findRespTag_eq (by rw [hp, hm1R]; exact List.mem_cons_of_mem _ hM0)]
                  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
  | testSession sid =>
      unfold activePrfRichStep activeDispatch at hp
      cases hFS : st.sessions.find? fun s => s.sid == sid with
      | some e =>
          simp only [hFS, stateT_run_ite] at hp
          rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; dsimp only
            refine isDeadRich_mono_of_step (st := st) id id ?_
              (fun r hr => ⟨r, hr, rfl, rfl, rfl, id, id, rfl⟩) hDead
            intro s hs
            by_cases hEq : s.sid == sid
            · exact ⟨{ s with tested := true }, List.mem_map.mpr ⟨s, hs, by simp [hEq]⟩,
                rfl, rfl, rfl, rfl, fun _ => rfl, id, rfl⟩
            · exact ⟨s, List.mem_map.mpr ⟨s, hs, by simp [hEq]⟩, rfl, rfl, rfl, rfl, id, id, rfl⟩
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
      | none =>
          simp only [hFS] at hp
          cases hFR : st.respSessions.find? fun r => r.sid == sid with
          | none => simp only [hFR, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
          | some r0 =>
              simp only [hFR, stateT_run_ite] at hp
              rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; dsimp only
                refine isDeadRich_mono_of_step (st := st) id id
                  (fun s hs => ⟨s, hs, rfl, rfl, rfl, rfl, id, id, rfl⟩) ?_ hDead
                intro r hr
                by_cases hEq : r.sid == sid
                · exact ⟨{ r with tested := true }, List.mem_map.mpr ⟨r, hr, by simp [hEq]⟩,
                    rfl, rfl, rfl, fun _ => rfl, id, rfl⟩
                · exact ⟨r, List.mem_map.mpr ⟨r, hr, by simp [hEq]⟩, rfl, rfl, rfl, id, id, rfl⟩
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
  | roQuery sec =>
      unfold activePrfRichStep activeDispatch at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
        (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead)
  | revealDhSecrets =>
      unfold activePrfRichStep activeDispatch at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
        (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead)
  | revealSessionKey sid =>
      unfold activePrfRichStep activeDispatch at hp
      cases hFS : st.sessions.find? fun s => s.sid == sid with
      | some e =>
          simp only [hFS, stateT_run_ite] at hp
          rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; dsimp only
            refine isDeadRich_mono_of_step (st := st) id id ?_
              (fun r hr => ⟨r, hr, rfl, rfl, rfl, id, id, rfl⟩) hDead
            intro s hs
            by_cases hEq : s.sid == sid
            · exact ⟨{ s with revealed := true }, List.mem_map.mpr ⟨s, hs, by simp [hEq]⟩,
                rfl, rfl, rfl, rfl, id, fun _ => rfl, rfl⟩
            · exact ⟨s, List.mem_map.mpr ⟨s, hs, by simp [hEq]⟩, rfl, rfl, rfl, rfl, id, id, rfl⟩
      | none =>
          simp only [hFS] at hp
          cases hFR : st.respSessions.find? fun r => r.sid == sid with
          | none => simp only [hFR, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
          | some r0 =>
              simp only [hFR, stateT_run_ite] at hp
              rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hDead
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; dsimp only
                refine isDeadRich_mono_of_step (st := st) id id
                  (fun s hs => ⟨s, hs, rfl, rfl, rfl, rfl, id, id, rfl⟩) ?_ hDead
                intro r hr
                by_cases hEq : r.sid == sid
                · exact ⟨{ r with revealed := true }, List.mem_map.mpr ⟨r, hr, by simp [hEq]⟩,
                    rfl, rfl, rfl, id, fun _ => rfl, rfl⟩
                · exact ⟨r, List.mem_map.mpr ⟨r, hr, by simp [hEq]⟩, rfl, rfl, rfl, id, id, rfl⟩
  | registerKey sk =>
      unfold activePrfRichStep activeDispatch at hp
      simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
        (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSame _ _ rfl rfl rfl rfl id id)
  | revealSpkSk u j =>
      unfold activePrfRichStep activeDispatch at hp
      cases hFB : st.spkBundles.find? fun x => x.1 == (u.val, j.val) <;>
        (simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hSame _ _ rfl rfl rfl rfl id id)

/-- Soundness of early abort: if `isDeadRich st m = true` under `RichInv`, then either
`m.badPk = true`, or `m.badDh2 = true`, or `activeAllTestedClean hybridCheck st = false`. -/
theorem isDeadRich_imp_bad_or_unclean {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P)
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hybridCheck : Bool)
    (hDead : isDeadRich st m = true) :
    m.badPk = true ∨ m.badDh2 = true ∨ activeAllTestedClean hybridCheck st = false := by
  by_cases hPk : m.badPk = true
  · exact Or.inl hPk
  by_cases hDh2 : m.badDh2 = true
  · exact Or.inr (Or.inl hDh2)
  right; right
  have hNoPk : m.badPk = false := Bool.eq_false_iff.mpr hPk
  have hNoDh2 : m.badDh2 = false := Bool.eq_false_iff.mpr hDh2
  by_contra hCleanNe
  have hClean : activeAllTestedClean hybridCheck st = true := Bool.eq_true_of_not_eq_false hCleanNe
  have hHndlClean : activeAllTestedCleanMode false st = true := by
    unfold activeAllTestedClean at hClean
    cases hybridCheck
    · exact hClean
    · exact (Bool.and_eq_true _ _ |>.mp hClean).2
  unfold activeAllTestedCleanMode at hHndlClean
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, Bool.and_eq_false_iff, Bool.not_eq_false'] at hHndlClean
  rcases hHndlClean with ⟨hInitOk, hRespOk⟩
  unfold isDeadRich at hDead
  simp only [hNoPk, hNoDh2, Bool.false_or, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hDead
  rcases hDead with ⟨s, hs, hST, hSBad⟩ | ⟨r, hr, hRT, hRBad⟩
  · have hSOk := hInitOk s hs
    have hFr : s.fresh = true := by
      cases h : s.fresh with
      | false => exact absurd ⟨hST, Or.inl (Or.inl (Or.inl h))⟩ hSOk
      | true => rfl
    have hPq : s.pqspkHon = true := by
      cases h : s.pqspkHon with
      | false => exact absurd ⟨hST, Or.inl (Or.inl (Or.inr h))⟩ hSOk
      | true => rfl
    have hNotRev : s.revealed = false := by
      cases h : s.revealed with
      | true => exact absurd ⟨hST, Or.inl (Or.inr h)⟩ hSOk
      | false => rfl
    have hNoBadR : ∀ r ∈ st.respSessions, (s.pKeys == r.pKeys && !(r.senderHon && !r.revealed)) = false := by
      have hA : (st.respSessions.any fun r => s.pKeys == r.pKeys && !(r.senderHon && !r.revealed)) = false := by
        cases h : st.respSessions.any fun r => s.pKeys == r.pKeys && !(r.senderHon && !r.revealed) with
        | true => exact absurd ⟨hST, Or.inr h⟩ hSOk
        | false => rfl
      intro r hr
      exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hA r hr)
    rcases hSBad with (hF | hNone) | ⟨r, hr, hMatch, hR⟩
    · simp [hFr, hPq, hNotRev] at hF
    · obtain ⟨t, ht⟩ := init_tag_isSome_of_pqspkHon hInv hs hPq
      rw [ht] at hNone; simp at hNone
    · have hPart : s.pKeys = r.pKeys := by
        simp only [beq_iff_eq] at hMatch
        rcases hMatch with hTagEq | hPKEq
        · obtain ⟨t, ht⟩ := init_tag_isSome_of_pqspkHon hInv hs hPq
          exact backward_partner_tag hP hInv hNoPk hs hPq hr ht (hTagEq.trans ht)
        · exact hPKEq
      have hROk := hNoBadR r hr
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
        Bool.not_eq_true'] at hROk
      rcases hROk with hNe | ⟨hSH, hNR⟩
      · exact absurd (beq_iff_eq.mpr hPart) (by simp [hNe])
      · rcases hR with hRv | hNsh
        · simp [hNR] at hRv
        · simp [hSH] at hNsh
  · have hROk := hRespOk r hr
    have hNotRev : r.revealed = false := by
      cases h : r.revealed with
      | true => exact absurd ⟨hRT, Or.inl (Or.inl h)⟩ hROk
      | false => rfl
    have hSH : r.senderHon = true := by
      cases h : r.senderHon with
      | false => exact absurd ⟨hRT, Or.inl (Or.inr h)⟩ hROk
      | true => rfl
    have hPartOk : (if (st.sessions.any fun s => s.pKeys == r.pKeys) = true then
        !st.sessions.any fun s => s.pKeys == r.pKeys && !(!s.revealed && (s.fresh && s.pqspkHon))
      else false) = true := by
      cases h : (if (st.sessions.any fun s => s.pKeys == r.pKeys) = true then
          !st.sessions.any fun s => s.pKeys == r.pKeys && !(!s.revealed && (s.fresh && s.pqspkHon))
        else false) with
      | false => exact absurd ⟨hRT, Or.inr h⟩ hROk
      | true => rfl
    cases hExS : st.sessions.any fun s => s.pKeys == r.pKeys with
    | false => simp [hExS] at hPartOk
    | true =>
        simp only [hExS, ↓reduceIte, Bool.not_eq_true', List.any_eq_false] at hPartOk
        obtain ⟨s₀, hs₀, hPK₀⟩ := List.any_eq_true.mp hExS
        have hPK₀Eq : s₀.pKeys = r.pKeys := beq_iff_eq.mp hPK₀
        have hSExtract : ∀ s ∈ st.sessions, s.pKeys = r.pKeys →
            s.revealed = false ∧ s.fresh = true ∧ s.pqspkHon = true := by
          intro s hs hPK
          have hSk := hPartOk s hs
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
            Bool.and_eq_false_iff, Bool.not_eq_false'] at hSk
          refine ⟨?_, ?_, ?_⟩
          · cases h : s.revealed with
            | true => exact absurd ⟨hPK, Or.inl h⟩ hSk
            | false => rfl
          · cases h : s.fresh with
            | false => exact absurd ⟨hPK, Or.inr (Or.inl h)⟩ hSk
            | true => rfl
          · cases h : s.pqspkHon with
            | false => exact absurd ⟨hPK, Or.inr (Or.inr h)⟩ hSk
            | true => rfl
        obtain ⟨hS₀NR, hS₀Fr, hS₀Pq⟩ := hSExtract s₀ hs₀ hPK₀Eq
        obtain ⟨t₀, ht₀S, ht₀R⟩ := forward_partner_tag hP hInv hNoPk hs₀ hS₀Pq hr hPK₀Eq
        rcases hRBad with (hF | hNone) | ⟨s, hs, hMatch, hS⟩
        · simp [hNotRev, hSH] at hF
        · rw [ht₀R] at hNone; simp at hNone
        · simp only [beq_iff_eq] at hMatch
          rcases hMatch with hTagEq | hPKEq
          · have hsEq : s = s₀ := init_tag_inj hInv hNoDh2 hs hs₀ (hTagEq.trans ht₀R) ht₀S
            subst hsEq
            rcases hS with (hRv | hNf) | hNp
            · simp [hS₀NR] at hRv
            · simp [hS₀Fr] at hNf
            · simp [hS₀Pq] at hNp
          · obtain ⟨hSNR, hSFr, hSPq⟩ := hSExtract s hs hPKEq
            rcases hS with (hRv | hNf) | hNp
            · simp [hSNR] at hRv
            · simp [hSFr] at hNf
            · simp [hSPq] at hNp

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4Base
