/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.E2E.ComposedPrefixHelpers
import Computational.Proofs.GameHop.GlobalHybrid
public import Computational.Proofs.LibsignalCli.PrefixCouplingWithCore -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic

/-!
# Polymorphic `bhPrefixRedWith` Prefix-Hybrid Telescope

**Checked by Lean.** Generalizes the Stage-1/Stage-2 prefix factorization and `qStart`-step
prefix-hybrid telescope of `BhPrefixCouplingV1` to an arbitrary key-indistinguishability oracle
`ki` under an explicit lazy-replacement hypothesis `hLazyEq`.
-/

public section

set_option autoImplicit false

namespace CryptoVerification.E2E.Prefix1Key

open scoped BigOperators
open _root_.Computational.Proofs.GameHop.GlobalHybrid (
  slotStep_bool_le_false slotStep_bool_le_true
)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey Spqr)
open _root_.CryptoGames.SM (gameR initState oracleImplR runR spec)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open _root_.MeasureTheory (Measure)
open _root_.OracleComp (construct_query_bind isQueryBoundP_query_bind_iff run_simulateQ_query_bind)
open _root_.ReductionDsl (Mid isGameQuery)

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}

@[simp] private theorem stateT_run_liftM {M : Type → Type} [Monad M] {σ α : Type} (mx : M α) (s : σ) :
    (liftM mx : StateT σ M α).run s = (mx >>= fun x => pure (x, s)) := rfl

/-! ## Stage-1 factorization through `bhPrefixRedWith` -/

section PrefixFactorizationWith

/-- Naturality of `simulateQ` under a state map `f` commuting with every single-query step. -/
theorem simulateQ_map_state {ι σ α : Type} {ospec : OracleSpec ι}
    (impl : QueryImpl ospec (StateT σ ProbComp)) (f : σ → σ)
    (hstep : ∀ q s, (impl q).run (f s) = (fun (r, s') => (r, f s')) <$> (impl q).run s)
    (oa : OracleComp ospec α) (s : σ) :
    (simulateQ impl oa).run (f s) = (fun (r, s') => (r, f s')) <$> (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => rfl
  | query_bind q mx ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, hstep]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact bind_congr fun ⟨r, s'⟩ => by
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih r s'

theorem bhE2EDrvImplGenWith_with_paused
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mkKeyBit : ModelDriverKeyBitGen)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) (σ : BHE2EDrvState S ℓ) (paused' : Bool) :
    (bhE2EDrvImplGenWith ki P C K qep decT encT mkKeyBit q).run { σ with paused := paused' } =
      (fun (r, σ') => (r,
        { σ' with paused := paused' })) <$> (bhE2EDrvImplGenWith ki P C K qep decT encT mkKeyBit q).run σ := by
  rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
  · change ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>=
        fun u => pure (u, { σ with paused := paused' })) =
      ((fun (r, σ') => (r, { σ' with paused := paused' })) <$>
        ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun u => pure (u, σ)))
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  · dsimp only [bhE2EDrvImplGenWith]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    have hBase : ({ σ with paused := paused' } : BHE2EDrvState S ℓ).toModelDriverBase =
        σ.toModelDriverBase := rfl
    have hMeta : ({ σ with paused := paused' } : BHE2EDrvState S ℓ).instMeta = σ.instMeta := rfl
    rw [hBase, hMeta]
    split_ifs
    · simp [StateT.run_pure]
    · simp [StateT.run_pure]
    · simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure, bind_assoc,
        pure_bind, map_eq_bind_pure_comp, Function.comp_def]
      rfl
  · dsimp only [bhE2EDrvImplGenWith]
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, Prod.mk.eta, bind_pure]
    unfold bhE2ELocalStartGenWith
    have hG : bhE2EGuard { σ with paused := paused' } sid = bhE2EGuard σ sid := rfl
    rw [hG]
    cases hG0 : bhE2EGuard σ sid with
    | none => simp
    | some val =>
      rcases val with ⟨_, _, ⟨_, _⟩⟩
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
      refine bind_congr fun ⟨kr1, st1⟩ => ?_
      cases kr1 with
      | drKeyResp dk =>
        simp only [bind_assoc, pure_bind]
        refine bind_congr fun ⟨kr2, st2⟩ => bind_congr fun kb => ?_
        unfold bhFinishStartSpkGen
        have hG1 : bhE2EGuard { ({ σ with paused := paused' } : BHE2EDrvState S ℓ) with st := st2 }
            sid = bhE2EGuard σ sid := rfl
        have hG2 : bhE2EGuard { σ with st := st2 } sid = bhE2EGuard σ sid := rfl
        rw [hG1, hG2, hG0]
        cases kr2 with
        | spkSkResp spkSk =>
          dsimp only
          split_ifs
          · rfl
          · rfl
        | _ => rfl
      | _ => simp
  · dsimp only [bhE2EDrvImplGenWith]
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, bhE2EStepLocalSm_with_paused, map_eq_bind_pure_comp, Function.comp_def]

theorem simulateQ_bhE2EDrvImplGenWith_with_paused {α : Type}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mkKeyBit : ModelDriverKeyBitGen)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σ : BHE2EDrvState S ℓ) (paused' : Bool) :
    (simulateQ (bhE2EDrvImplGenWith ki P C K qep decT encT mkKeyBit) oa).run { σ with paused := paused' } =
      (fun (r, σ') => (r,
        { σ' with paused := paused' })) <$>
        (simulateQ (bhE2EDrvImplGenWith ki P C K qep decT encT mkKeyBit) oa).run σ :=
  simulateQ_map_state _ (fun σ' => { σ' with paused := paused' })
    (fun q σ' => bhE2EDrvImplGenWith_with_paused ki P C K qep decT encT mkKeyBit q σ' paused') oa σ

theorem simulateQ_bhE2EDrvImplGenWith_preserves_paused {α : Type}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mkKeyBit : ModelDriverKeyBitGen)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σ : BHE2EDrvState S ℓ) :
    (fun (r, σ') => (r,
      { σ' with paused := σ.paused })) <$> (simulateQ (bhE2EDrvImplGenWith ki P C K qep decT encT mkKeyBit) oa).run σ =
      (simulateQ (bhE2EDrvImplGenWith ki P C K qep decT encT mkKeyBit) oa).run σ :=
  (simulateQ_bhE2EDrvImplGenWith_with_paused ki P C K qep decT encT mkKeyBit oa σ σ.paused).symm

theorem simulateQ_bhE2EDrvImplGenWith_with_b {α : Type}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (mkKeyBit : ModelDriverKeyBitGen)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σ : BHE2EDrvState S ℓ) (b0 : Bool) :
    (simulateQ (bhE2EDrvImplGenWith ki P C K qep decT encT mkKeyBit) oa).run { σ with b := b0 } =
      (fun (r, σ') => (r,
        { σ' with b := b0 })) <$> (simulateQ (bhE2EDrvImplGenWith ki P C K qep decT encT mkKeyBit) oa).run σ :=
  simulateQ_map_state _ (fun σ' => { σ' with b := b0 })
    (fun q σ' => bhE2EDrvImplGenWith_with_b ki P C K qep decT encT mkKeyBit q σ' b0) oa σ

theorem simulateQ_bhE2EDrvImplPrefixWith_mkPrefixLazy_of_gt {α : Type}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ) (b_k : Bool)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σ : BHE2EDrvState S ℓ) (hgt : k <
      σ.insts.length) :
    (simulateQ (bhE2EDrvImplPrefixWith ki P C K qep decT encT (bhMkPrefixLazy k b_k)) oa).run σ =
      (simulateQ (bhE2EDrvImplGenWith ki P C K qep decT encT (bhMkKeyBitConst false)) oa).run σ := by
  induction oa using OracleComp.inductionOn generalizing σ with
  | pure x => rfl
  | query_bind q mx ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, bhE2EDrvImplPrefixWith_run_eq_gen,
      bhMkPrefixLazy_eq_const_false_of_gt k σ.insts.length b_k hgt]
    exact prob_bind_congr_of_support _ _ _ fun ⟨r, σ'⟩ hp =>
      ih r σ' (lt_of_lt_of_le hgt (bhE2EDrvImplGenWith_step_length ki P C K qep decT encT
        (bhMkKeyBitConst false) q σ hp).2.1)

theorem bhE2ELocalStartWith_preserves_allInstsSome
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (b : Bool) (σ : BHE2EDrvState S ℓ) (hAll : BHAllInstsSome σ)
    (sid : SignalPqxdh.SessionId S) {p : Option ℕ × BHE2EDrvState S ℓ}
    (hp : p ∈ support (compositionLocalStart ki C K (some b) σ sid)) :
    BHAllInstsSome p.2 ∧ p.2.paused = σ.paused := by
  unfold compositionLocalStart at hp
  cases hG : bhE2EGuard σ sid with
  | none =>
    rw [hG] at hp
    simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨hAll, rfl⟩
  | some val =>
    rcases val with ⟨_, _, ⟨_, _⟩⟩
    rw [hG] at hp
    dsimp only at hp
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hp
    rcases hp with ⟨⟨kr1, st1⟩, _, hp⟩
    cases kr1 with
    | drKeyResp dk =>
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hp
      rcases hp with ⟨⟨kr2, st2⟩, _, ac, _, rfl⟩
      unfold bhE2EFinishStartSpk
      have hG2 : bhE2EGuard { σ with st := st2 } sid = bhE2EGuard σ sid := rfl
      rw [hG2, hG]
      cases kr2 with
      | spkSkResp spkSk =>
        dsimp only
        split_ifs
        · refine ⟨fun d' hd' => ?_, rfl⟩
          rcases List.mem_append.mp hd' with hd' | hd'
          · exact hAll d' hd'
          · rw [List.mem_singleton.mp hd']
            simp
        · exact ⟨hAll, rfl⟩
      | _ => exact ⟨hAll, rfl⟩
    | _ =>
      simp only [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨hAll, rfl⟩

theorem bhE2EDrvImplGenWith_const_true_step_props
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) (σ : BHE2EDrvState S ℓ) (hAll : BHAllInstsSome σ)
    {p : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range q × BHE2EDrvState S ℓ}
    (hp : p ∈ support ((bhE2EDrvImplGenWith ki P C K qep decT encT (bhMkKeyBitConst true) q).run σ)) :
    BHAllInstsSome p.2 ∧ p.2.paused = σ.paused := by
  have hPure : ∀ {α : Type} {a : α} {p' : α × BHE2EDrvState S ℓ},
      p' ∈ support (pure (a, σ) : ProbComp _) → BHAllInstsSome p'.2 ∧ p'.2.paused = σ.paused := by
    intro α a p' hp'
    simp only [support_pure, Set.mem_singleton_iff] at hp'
    subst hp'
    exact ⟨hAll, rfl⟩
  rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
  · change p ∈ support ((query (spec := unifSpec) n : ProbComp _) >>= fun u => pure (u, σ)) at hp
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hp
    rcases hp with ⟨_, _, hp⟩
    exact hPure hp
  · dsimp only [bhE2EDrvImplGenWith] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    split_ifs at hp
    · exact hPure hp
    · exact hPure hp
    · simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hp
      rcases hp with ⟨⟨_, _⟩, _, rfl⟩
      exact ⟨hAll, rfl⟩
  · dsimp only [bhE2EDrvImplGenWith] at hp
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, Prod.mk.eta, bind_pure, bhE2ELocalStartGenWith_const_eq] at hp
    exact bhE2ELocalStartWith_preserves_allInstsSome ki C K true σ hAll sid hp
  · dsimp only [bhE2EDrvImplGenWith] at hp
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hp
    rcases hp with ⟨⟨_, _⟩, hsm, rfl⟩
    exact bhE2EStepLocalSm_preserves_allInstsSome C K qep decT encT σ hAll i sq hsm

@[simp] theorem bhStage1ToProb_bhLiftP {α : Type} (mx : ProbComp α) :
    stageOneAsProbComp (bhLiftP (G := spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) mx) = mx := by
  unfold stageOneAsProbComp bhLiftP
  induction mx using OracleComp.inductionOn with
  | pure a => simp [simulateQ_pure]
  | query_bind n k ih =>
    simp only [simulateQ_bind]
    exact bind_congr ih

@[simp] theorem bhStage1ToProb_bhFwdU (n : ℕ) :
    stageOneAsProbComp (bhFwdU (G := spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) n) =
      (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) := by
  unfold stageOneAsProbComp bhFwdU
  simp

@[simp] theorem bhPrefixRedWith_run1_pure (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (k : ℕ) (default x : Bool) (fuel : ℕ) (σ : BHE2EDrvState S ℓ) :
    (bhPrefixRedWith S ℓ P ki C K qep decT encT k).run1 default (pure x) fuel σ = pure (.done x σ) := rfl

@[simp] theorem bhPrefixRedWith_run1_query_bind_inl (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (k : ℕ) (default : Bool) (n : ℕ)
    (mx : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range (Sum.inl n) → OracleComp (unifSpec +
      bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (fuel : ℕ) (σ : BHE2EDrvState S ℓ) :
    (bhPrefixRedWith S ℓ P ki C K qep decT encT k).run1 default
      (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (Sum.inl n)) >>= mx) fuel σ =
    (bhFwdU (G := spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) n >>= fun u =>
      (bhPrefixRedWith S ℓ P ki C K qep decT encT k).run1 default (mx u) fuel σ) := rfl

@[simp] theorem bhPrefixRedWith_run1_query_bind_inr_zero (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (k : ℕ) (default : Bool) (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (mx : (bhTargetGameSpec S ℓ (BitVec 512)).Range t → OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (σ : BHE2EDrvState S ℓ) :
    (bhPrefixRedWith S ℓ P ki C K qep decT encT k).run1 default
      (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (Sum.inr t)) >>= mx) 0 σ =
    pure (.done default σ) := rfl

theorem bhPrefixRedWith_run1_query_bind_inr_succ (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (k : ℕ) (default : Bool) (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (mx : (bhTargetGameSpec S ℓ (BitVec 512)).Range t → OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (f : ℕ) (σ : BHE2EDrvState S ℓ) :
    (bhPrefixRedWith S ℓ P ki C K qep decT encT k).run1 default
      (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (Sum.inr t)) >>= mx) (f + 1) σ =
    (bhPrefixHandlePreWith S ℓ P ki C K qep decT encT k σ (bhTargetQenc t) >>= fun step =>
      match step with
      | .inl (r, σ') => (bhPrefixRedWith S ℓ P ki C K qep decT encT k).run1 default (mx (bhTargetRdec t r)) f σ'
      | .inr (c, p, σ') => pure (.paused t c p σ' mx)) := by
  conv_lhs => unfold BhShallowTwoStageRed.run1
  rw [construct_query_bind]
  refine bind_congr fun step => ?_
  rcases step with ⟨_, _⟩ | ⟨_, _, _⟩
  · rfl
  · rfl

@[expose] def bhPrefixPlugContWith
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b_k : Bool)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ) (BHE2EDrvState S ℓ) BHPrefixCtx) :
    ProbComp (Bool × BHE2EDrvState S ℓ) :=
  match o.2 with
  | .done a σ' => pure (a, σ')
  | .paused t _ p σ_p cont => do
    let k_fresh ← ($ᵗ SampledSessionKey : ProbComp SampledSessionKey)
    let spqr := spqrV1SessionUniformCoins C.F K
    let gs0 := initState
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr o.1.idA o.1.idB) ℓ o.1.spkCoins).sendPart k_fresh b_k
    let v := bhTargetRdec t (.inl (.inr p))
    (simulateQ (bhE2EDrvImplGenWith ki P C K qep decT encT (bhMkKeyBitConst false)) (cont v)).run (bhPlugExt gs0 σ_p)

@[expose] def bhPrefixExtPairExpWith (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b_k : Bool)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ) (BHE2EDrvState S ℓ) BHPrefixCtx) :
    ProbComp (Bool × Bool) := do
  let (b', σ') ← bhPrefixPlugContWith ki P C K qep decT encT b_k o
  let y ← bhComposedPostObs P (b', σ')
  return (match o.2 with | .paused _ _ _ _ _ => true | .done _ _ => false, y)

/-- Scalar experiment at `o` in the plugged world over `ki`. -/
@[expose] def bhPrefixExtExpWith (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b_k : Bool)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ) (BHE2EDrvState S ℓ) BHPrefixCtx) :
    ProbComp Bool :=
  Prod.snd <$> bhPrefixExtPairExpWith S ki P C K ℓ qep decT encT b_k o

/-- When a `startDR` key-indistinguishability response pair fails the length/tag validity guard,
both finish helpers are no-ops and `bhMkPrefixLazy` ignores the sampled key. -/
theorem start_not_succ_eqs (C : Crypto) (K : MlKem) (b? : Option Bool)
    (k : ℕ) (b_k : Bool) (σ : BHE2EDrvState S ℓ) (sid : SignalPqxdh.SessionId S)
    (kr1 kr2 : SignalPqxdh.KeyIndResponse)
    (hNotSucc : ¬ ∃ (dk : SignalPqxdh.DRKey) (spkSk : SignalPqxdh.Bytes),
      kr1 = .drKeyResp dk ∧ kr2 = .spkSkResp spkSk ∧
      (dk.rootKey.length == 32 && dk.chainKey.length == 32 &&
        dk.pqrKey.length == 32 && spkSk.length == 32) = true) :
    (∀ kb, bhFinishStartSpkGen C K σ sid kr1 kr2 kb = (none, σ)) ∧
    (∀ ac, bhE2EFinishStartSpk C K b? σ sid kr1 kr2 ac = (none, σ)) ∧
    (∀ {α : Type} (m : ProbComp α),
      (bhMkPrefixLazy k b_k k kr1 kr2 >>= fun _ => m) =
        (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => m)) := by
  have hFalse : ∀ (dk : SignalPqxdh.DRKey) (spkSk : SignalPqxdh.Bytes),
      kr1 = .drKeyResp dk → kr2 = .spkSkResp spkSk →
      (dk.rootKey.length == 32 && dk.chainKey.length == 32 &&
        dk.pqrKey.length == 32 && spkSk.length == 32) = false := fun dk spkSk h1 h2 =>
    Bool.eq_false_iff.mpr fun h => hNotSucc ⟨dk, spkSk, h1, h2, h⟩
  have hMk : ∀ {α : Type} (m : ProbComp α),
      (bhMkPrefixLazy k b_k k kr1 kr2 >>= fun _ => m) =
        (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => m) := fun m => by
    unfold bhMkPrefixLazy
    simp only [beq_self_eq_true, Bool.and_true, bind_assoc]
    refine bind_congr fun _ => ?_
    cases kr1 with
    | drKeyResp dk =>
      cases kr2 with
      | spkSkResp spkSk => simp [hFalse dk spkSk rfl rfl]
      | _ => simp
    | _ => simp
  cases hG : bhE2EGuard σ sid with
  | none =>
    refine ⟨fun _ => ?_, fun _ => ?_, hMk⟩
    · simp [bhFinishStartSpkGen, hG]
    · simp [bhE2EFinishStartSpk, hG]
  | some val =>
    rcases val with ⟨_, _, ⟨_, _⟩⟩
    cases kr1 with
    | drKeyResp dk =>
      cases kr2 with
      | spkSkResp spkSk =>
        have hf := hFalse dk spkSk rfl rfl
        refine ⟨fun _ => ?_, fun _ => ?_, hMk⟩
        · simp [bhFinishStartSpkGen, hG, hf]
        · simp [bhE2EFinishStartSpk, hG, hf]
      | _ =>
        refine ⟨fun _ => ?_, fun _ => ?_, hMk⟩
        · simp [bhFinishStartSpkGen, hG]
        · simp [bhE2EFinishStartSpk, hG]
    | _ =>
      refine ⟨fun _ => ?_, fun _ => ?_, hMk⟩
      · simp [bhFinishStartSpkGen, hG]
      · simp [bhE2EFinishStartSpk, hG]

theorem simulateQ_bhE2EDrvImplPrefixWith_mkPrefixLazy_eq_run1_bind
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ) (b_k : Bool)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) {qB fuel : ℕ}
    (hQ : oa.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qB) (hfuel : qB ≤ fuel)
    (σ : BHE2EDrvState S ℓ) (hAll : BHAllInstsSome σ) (hle : σ.insts.length ≤ k) (hpaused : σ.paused = false) :
    (simulateQ (bhE2EDrvImplPrefixWith ki P C K qep decT encT (bhMkPrefixLazy k b_k)) oa).run σ =
      ((fun (a, σ') => (a, { σ' with paused := false })) <$>
        (stageOneAsProbComp ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).run1 false oa fuel σ) >>=
          fun m => bhPrefixPlugContWith ki P C K qep decT encT b_k
            (match m with | .done _ _ => bhDefaultPrefixCtx | .paused _ c _ _ _ => c, m))) := by
  let prefImpl := bhE2EDrvImplPrefixWith (ℓ := ℓ) ki P C K qep decT encT (bhMkPrefixLazy k b_k)
  let genImpl := bhE2EDrvImplGenWith (ℓ := ℓ) ki P C K qep decT encT
  induction oa using OracleComp.inductionOn generalizing qB fuel σ with
  | pure x =>
    have hσ : { σ with paused := false } = σ := by
      cases σ
      simp_all
    simp [bhPrefixPlugContWith, hσ]
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hQ
    cases q with
    | inl n =>
      rw [run_simulateQ_query_bind, bhPrefixRedWith_run1_query_bind_inl, bhStage1ToProb_bind,
        bhStage1ToProb_bhFwdU]
      simp only [bhE2EDrvImplPrefixWith_run_eq_gen, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc]
      change ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>=
        fun u => (simulateQ prefImpl (mx u)).run σ) = _
      refine bind_congr fun u => ?_
      simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
        ih u (hQ.2 u) hfuel σ hAll hle hpaused
    | inr t =>
      have hpos : 0 < qB := hQ.1.resolve_left (by simp [isGameQuery])
      obtain ⟨m, rfl⟩ : ∃ m, qB = m + 1 := ⟨qB - 1, by omega⟩
      have hqm : ∀ v, (mx v).IsQueryBoundP
          (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) m := fun v => by
        simpa [isGameQuery] using hQ.2 v
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hle_f : m ≤ f := by omega
      rw [run_simulateQ_query_bind, bhE2EDrvImplPrefixWith_run_eq_gen]
      rcases t with (kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩
      · change ((genImpl (bhMkKeyBitConst true) (.inr (.inl (.inl kq)))).run σ >>=
          fun x => (simulateQ prefImpl (mx x.1)).run x.2) = _
        have hKi :
            bhShallowStepPreNonCtl P ki C K qep decT encT σ (.inl (.inl kq)) =
              ((genImpl (bhMkKeyBitConst true) (.inr (.inl (.inl kq)))).run σ >>=
                fun p => pure (Sum.inl (Sum.inl p.1), p.2)) := by
          dsimp only [genImpl, bhE2EDrvImplGenWith, bhShallowStepPreNonCtl]
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          split_ifs
          · simp
          · simp
          · simp
        rw [bhPrefixRedWith_run1_query_bind_inr_succ]
        simp only [bhPrefixHandlePreWith, bhTargetQenc, bhTargetRdec, bhStage1ToProb_bind,
          bhStage1ToProb_bhLiftP, hKi, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
          pure_bind]
        refine prob_bind_congr_of_support _ _ _ fun ⟨r, σ'⟩ hp => ?_
        obtain ⟨hAll', hpaused'⟩ := bhE2EDrvImplGenWith_const_true_step_props ki P C K qep decT
          encT (.inr (.inl (.inl kq))) σ hAll hp
        have hlen' := (bhE2EDrvImplGenWith_step_length ki P C K qep decT encT
          (bhMkKeyBitConst true) (.inr (.inl (.inl kq))) σ hp).1 rfl
        dsimp only at hlen'
        simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
          ih r (hqm r) hle_f σ' hAll' (by omega) (hpaused'.trans hpaused)
      · rw [bhPrefixRedWith_run1_query_bind_inr_succ]
        simp only [bhPrefixHandlePreWith, bhTargetQenc, bhTargetRdec, bhShallowStepPreCtl,
          bhStage1ToProb_bind, bhStage1ToProb_bhLiftP, bind_assoc]
        by_cases hlt : σ.insts.length < k
        · have hmk : bhMkPrefixLazy k b_k σ.insts.length = bhMkKeyBitConst true := by
            funext kr1 kr2
            unfold bhMkPrefixLazy bhMkKeyBitConst
            simp only [beq_eq_false_iff_ne.mpr (by omega : σ.insts.length ≠ k),
              decide_eq_true hlt, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            refine bind_congr fun _ => ?_
            cases kr1 with
            | drKeyResp dk =>
              cases kr2 with
              | spkSkResp _ => rfl
              | _ => rfl
            | _ => rfl
          have hGenStart :
              (genImpl (bhMkKeyBitConst true) (.inr (.inl (.inr (.startDR sid))))).run σ =
              compositionLocalStart ki C K (some true) σ sid := by
            dsimp only [genImpl, bhE2EDrvImplGenWith]
            simp [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind, Prod.mk.eta,
              bhE2ELocalStartGenWith_const_eq]
          change ((genImpl (bhMkPrefixLazy k b_k σ.insts.length)
            (.inr (.inl (.inr (.startDR sid))))).run σ >>=
              fun x => (simulateQ prefImpl (mx x.1)).run x.2) = _
          rw [hmk, hGenStart]
          simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
          refine prob_bind_congr_of_support _ _ _ fun ⟨idx?, σ'⟩ hp => ?_
          rw [← hGenStart] at hp
          obtain ⟨hAll', hpaused'⟩ := bhE2EDrvImplGenWith_const_true_step_props ki P C K qep decT
            encT (.inr (.inl (.inr (.startDR sid)))) σ hAll hp
          have hlen_le := (bhE2EDrvImplGenWith_step_length ki P C K qep decT encT
            (bhMkKeyBitConst true) (.inr (.inl (.inr (.startDR sid)))) σ hp).2.2
          dsimp only at hlen_le
          have hNotGt : ¬ (k < σ'.insts.length) := by omega
          simp only [hNotGt, ↓reduceIte, bhStage1ToProb_pure, pure_bind]
          simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
            ih idx? (hqm idx?) hle_f σ' hAll' (by omega) (hpaused'.trans hpaused)
        · have hlen_eq : σ.insts.length = k := by omega
          let hNone (st' : SignalPqxdh.KeyIndState S) :=
            ih none (hqm none) hle_f { σ with st := st' } hAll hle hpaused
          have hlt_false : ¬ (k < σ.insts.length) := by omega
          change ((genImpl (bhMkPrefixLazy k b_k σ.insts.length)
            (.inr (.inl (.inr (.startDR sid))))).run σ >>=
              fun x => (simulateQ prefImpl (mx x.1)).run x.2) = _
          dsimp only [genImpl, bhE2EDrvImplGenWith]
          simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind, Prod.mk.eta, bind_pure, hlen_eq]
          unfold bhE2ELocalStartGenWith compositionLocalStart
          cases hG : bhE2EGuard σ sid with
          | none =>
            simp only [pure_bind, hlt_false, ↓reduceIte, bhStage1ToProb_pure]
            exact hNone σ.st
          | some val =>
            rcases val with ⟨hdr, bnd, ⟨u, j⟩⟩
            simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
            refine bind_congr fun ⟨kr1, st1⟩ => ?_
            cases kr1 with
            | drKeyResp dk =>
              simp only [bind_assoc, pure_bind]
              refine bind_congr fun ⟨kr2, st2⟩ => ?_
              dsimp only
              by_cases hSucc :
                  ∃ (dk' : SignalPqxdh.DRKey) (spkSk : SignalPqxdh.Bytes),
                    SignalPqxdh.KeyIndResponse.drKeyResp dk = .drKeyResp dk' ∧
                    kr2 = .spkSkResp spkSk ∧
                    (dk'.rootKey.length == 32 && dk'.chainKey.length == 32 &&
                      dk'.pqrKey.length == 32 && spkSk.length == 32) = true
              · rcases hSucc with ⟨_, spkSk, hDk, rfl, hLen⟩
                cases hDk
                simp only [bhMkPrefixLazy, beq_self_eq_true, Bool.and_true, hLen, ↓reduceIte,
                  bind_assoc, pure_bind]
                refine bind_congr fun ac => ?_
                have hG2 : bhE2EGuard { σ with st := st2 } sid = some (hdr, bnd, (u, j)) := hG
                let σ_true := (bhE2EFinishStartSpk C K (some true) { σ with st := st2 } sid
                  (.drKeyResp dk) (.spkSkResp spkSk) ac).2
                have hTrue :
                    bhE2EFinishStartSpk C K (some true) { σ with st := st2 } sid
                      (.drKeyResp dk) (.spkSkResp spkSk) ac = (some k, σ_true) ∧
                    k < σ_true.insts.length ∧
                    ∃ d, σ_true.insts[k]? = some d ∧ d.idA = bhIdKeyOf hdr.ikAPk ∧
                      d.idB = bhIdKeyOf bnd.ikB ∧ d.spkCoins = bhBytesWord spkSk := by
                  dsimp only [σ_true, bhE2EFinishStartSpk]
                  rw [hG2]
                  simp only [hLen, ↓reduceIte, ← hlen_eq, List.length_append, List.length_singleton,
                    Nat.lt_succ_self, List.getElem?_append_right (le_refl _), Nat.sub_self,
                    List.getElem?_cons_zero, true_and]
                  exact ⟨_, rfl, rfl, rfl, rfl⟩
                rcases hTrue with ⟨hFinish, hLenK, d, hGetK, hidA, hidB, hspk⟩
                simp only [hFinish, hLenK, ↓reduceIte, bhStage1ToProb_pure, pure_bind]
                unfold bhPrefixPlugContWith
                dsimp only [bhTargetRdec]
                simp only [hGetK, hidA, hidB, hspk, bind_assoc]
                refine bind_congr fun k_fresh => ?_
                let σ_lazy := (bhFinishStartSpkGen C K { σ with st := st2 } sid
                  (.drKeyResp dk) (.spkSkResp spkSk) (k_fresh, b_k)).2
                have hLazy :
                    (bhFinishStartSpkGen C K { σ with st := st2 } sid
                      (.drKeyResp dk) (.spkSkResp spkSk) (k_fresh, b_k)).1 = some k ∧
                    k < σ_lazy.insts.length ∧ σ_lazy.paused = false := by
                  dsimp only [σ_lazy, bhFinishStartSpkGen]
                  rw [hG2]
                  simp [hLen, hlen_eq, hpaused]
                have hPlug := bhPlugExt_mapIdx_bhFinishStartSpkGen_eq C K σ hAll st2 sid hG dk
                  spkSk hLen ac k_fresh b_k
                rw [hlen_eq] at hPlug
                rw [hLazy.1,
                  simulateQ_bhE2EDrvImplPrefixWith_mkPrefixLazy_of_gt ki P C K qep decT encT k
                    b_k (mx (some k)) σ_lazy hLazy.2.1,
                  hPlug,
                  simulateQ_bhE2EDrvImplGenWith_with_paused ki P C K qep decT encT
                    (bhMkKeyBitConst false) (mx (some k)) σ_lazy true]
                have hPres := simulateQ_bhE2EDrvImplGenWith_preserves_paused ki P C K qep decT
                  encT (bhMkKeyBitConst false) (mx (some k)) σ_lazy
                rw [hLazy.2.2] at hPres
                simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
                  hPres.symm
              · obtain ⟨hFinishGen, hFinishSpk, hMkBind⟩ :=
                  start_not_succ_eqs C K (some true) k b_k { σ with st := st2 } sid
                    (.drKeyResp dk) kr2 hSucc
                simp only [hFinishGen, hFinishSpk, hMkBind]
                refine bind_congr fun _ => ?_
                simp only [hlt_false, ↓reduceIte, bhStage1ToProb_pure, pure_bind]
                simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
                  hNone st2
            | _ =>
              simp only [pure_bind, hlt_false, ↓reduceIte, bhStage1ToProb_pure]
              simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
                hNone st1
      · have hGenSm : ∀ mk,
            (genImpl mk (.inr (.inr ⟨i, sq⟩))).run σ =
            (bhE2EStepLocalSm C K qep decT encT σ i sq >>= fun ⟨sr, σ'⟩ =>
              pure (bhUnpackSmResp sq sr, σ')) := fun _ => by
          dsimp only [genImpl, bhE2EDrvImplGenWith]
          simp [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind]
        change ((genImpl (bhMkPrefixLazy k b_k σ.insts.length) (.inr (.inr ⟨i, sq⟩))).run σ >>=
          fun x => (simulateQ prefImpl (mx x.1)).run x.2) = _
        rw [hGenSm, bhPrefixRedWith_run1_query_bind_inr_succ]
        simp only [bhPrefixHandlePreWith, bhTargetQenc, bhTargetRdec, bhShallowStepPreNonCtl,
          bhStage1ToProb_bind, bhStage1ToProb_bhLiftP, map_eq_bind_pure_comp, Function.comp_def,
          bind_assoc, pure_bind]
        refine prob_bind_congr_of_support _ _ _ fun ⟨sr, σ'⟩ hsm => ?_
        obtain ⟨hAll', hpaused'⟩ :=
          bhE2EStepLocalSm_preserves_allInstsSome C K qep decT encT σ hAll i sq hsm
        have hp' : (bhUnpackSmResp sq sr, σ') ∈ support
            ((genImpl (bhMkKeyBitConst true) (.inr (.inr ⟨i, sq⟩))).run σ) := by
          rw [hGenSm]
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff]
          exact ⟨(sr, σ'), hsm, rfl⟩
        have hlen' := (bhE2EDrvImplGenWith_step_length ki P C K qep decT encT
          (bhMkKeyBitConst true) (.inr (.inr ⟨i, sq⟩)) σ hp').1 rfl
        dsimp only at hlen'
        simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
          ih (bhUnpackSmResp sq sr) (hqm _) hle_f σ' hAll' (by omega) (hpaused'.trans hpaused)

theorem bhStage1ToProb_eval1_with_eq_run1_bind (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (k qTot : ℕ) (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    stageOneAsProbComp ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval1 (fun _ => B) () qTot false) =
      (stageOneAsProbComp ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).run1 false B qTot {}) >>=
        fun m => pure (match m with | .done _ _ => bhDefaultPrefixCtx | .paused _ c _ _ _ => c, m)) := by
  unfold BhShallowTwoStageRed.eval1
  dsimp only [bhPrefixRedWith, bhDefaultPrefixCtx]
  simp only [bhStage1ToProb_bind, pure_bind]
  refine bind_congr fun m => ?_
  cases m with
  | done _ _ => rfl
  | paused _ _ _ _ _ => rfl

theorem bhPrefixLazyFullExpWith_eq_bind_bhPrefixExtExpWith (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k qTot : ℕ) (b_k : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hQ : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot) :
    bhPrefixLazyFullExpWith S ki P C K ℓ qep decT encT k b_k B =
      (stageOneAsProbComp ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval1 (fun _ => B) () qTot false) >>=
        bhPrefixExtExpWith S ki P C K ℓ qep decT encT b_k) := by
  unfold bhPrefixLazyFullExpWith
  rw [simulateQ_bhE2EDrvImplPrefixWith_mkPrefixLazy_eq_run1_bind ki P C K qep decT encT k b_k B hQ le_rfl
    {} bhAllInstsSome_empty (Nat.zero_le k) rfl,
    bhStage1ToProb_eval1_with_eq_run1_bind]
  simp only [bhPrefixExtExpWith, bhPrefixExtPairExpWith, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind]
  congr 1
  funext m
  congr 1
  funext ⟨_, _⟩
  simp only [bhComposedPostObs_with_paused, bind_pure]

/-! ## Stage-1 support invariants and Stage-2 commutation -/

theorem mem_support_bhStage1ToProb_run1_with_props (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (k : ℕ) {oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool} {q f : ℕ}
    (hQ : oa.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) q)
    (σ : BHE2EDrvState S ℓ) (hAll : BHAllInstsSome σ) (hpaused : σ.paused = false) {m}
    (hm : m ∈ support (stageOneAsProbComp ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).run1 false oa f σ))) :
    BHMidStage1Props k q m := by
  induction oa using OracleComp.inductionOn generalizing q f σ m with
  | pure a =>
    rw [bhPrefixRedWith_run1_pure, bhStage1ToProb_pure, support_pure, Set.mem_singleton_iff] at hm
    subst hm
    exact hpaused
  | query_bind q_step mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hQ
    cases q_step with
    | inl n =>
      rw [bhPrefixRedWith_run1_query_bind_inl, bhStage1ToProb_bind, bhStage1ToProb_bhFwdU] at hm
      simp only [support_bind, Set.mem_iUnion, exists_prop] at hm
      rcases hm with ⟨u, _, hm⟩
      exact ih u (hQ.2 u) σ hAll hpaused hm
    | inr t =>
      have hqm : ∀ v, (mx v).IsQueryBoundP
          (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) q := fun v =>
        (hQ.2 v).mono (by simp [isGameQuery])
      cases f with
      | zero =>
        rw [bhPrefixRedWith_run1_query_bind_inr_zero, bhStage1ToProb_pure, support_pure,
          Set.mem_singleton_iff] at hm
        subst hm
        exact hpaused
      | succ f' =>
        rw [bhPrefixRedWith_run1_query_bind_inr_succ] at hm
        rcases t with (kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩
        · simp only [bhPrefixHandlePreWith, bhTargetQenc, bhTargetRdec, bhShallowStepPreNonCtl,
            bhStage1ToProb_bind, bhStage1ToProb_bhLiftP, bind_assoc, pure_bind] at hm
          split_ifs at hm
          · exact ih .noneResp (hqm _) σ hAll hpaused hm
          · exact ih .noneResp (hqm _) σ hAll hpaused hm
          · simp only [bind_assoc, pure_bind, support_bind, Set.mem_iUnion, exists_prop] at hm
            rcases hm with ⟨⟨kr, st'⟩, _, hm⟩
            exact ih kr (hqm kr) (bhE2EMirror { σ with st := st' } kq kr) hAll hpaused hm
        · simp only [bhPrefixHandlePreWith, bhTargetQenc, bhTargetRdec, bhShallowStepPreCtl,
            bhStage1ToProb_bind, bhStage1ToProb_bhLiftP, bind_assoc] at hm
          rw [support_bind, Set.mem_iUnion] at hm
          rcases hm with ⟨⟨idx?, σ'⟩, hm⟩
          rw [Set.mem_iUnion] at hm
          rcases hm with ⟨hstart, hm⟩
          dsimp only at hm
          obtain ⟨hAll', hpaused'⟩ :=
            bhE2ELocalStartWith_preserves_allInstsSome ki C K true σ hAll sid hstart
          by_cases hlt : k < σ'.insts.length
          · simp only [hlt, ↓reduceIte, pure_bind, bhStage1ToProb_pure, support_pure,
              Set.mem_singleton_iff] at hm
            subst hm
            exact ⟨bhPrefixPlugInv_init k σ' hAll' hlt, hqm⟩
          · simp only [hlt, ↓reduceIte, pure_bind, bhStage1ToProb_pure] at hm
            exact ih idx? (hqm _) σ' hAll' (hpaused'.trans hpaused) hm
        · simp only [bhPrefixHandlePreWith, bhTargetQenc, bhTargetRdec, bhShallowStepPreNonCtl,
            bhStage1ToProb_bind, bhStage1ToProb_bhLiftP, bind_assoc, pure_bind, support_bind,
            Set.mem_iUnion, exists_prop] at hm
          rcases hm with ⟨⟨sr, σ'⟩, hsm, hm⟩
          obtain ⟨hAll', hpaused'⟩ :=
            bhE2EStepLocalSm_preserves_allInstsSome C K qep decT encT σ hAll i sq hsm
          exact ih (bhUnpackSmResp sq sr) (hqm _) σ' hAll' (hpaused'.trans hpaused) hm

theorem mem_support_bhStage1ToProb_eval1_with_props (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (k qTot : ℕ) (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hQ : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot) {o}
    (ho : o ∈ support (stageOneAsProbComp ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval1 (fun _ =>
      B) () qTot false))) :
    BHMidEval1Props k qTot o := by
  rw [bhStage1ToProb_eval1_with_eq_run1_bind] at ho
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at ho
  rcases ho with ⟨m, hm, rfl⟩
  have hprops := mem_support_bhStage1ToProb_run1_with_props P ki C K qep decT encT k hQ {} bhAllInstsSome_empty rfl hm
  cases m with
  | done _ _ => exact hprops
  | paused _ _ _ _ _ => exact ⟨rfl, hprops.1, hprops.2⟩

@[simp] theorem simulateQ_implExt_bhFwdU_run (C : Crypto) (spqr : Spqr Bytes (BitVec 512)) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt →
      PublicKey) (idA idB : IdentityKey) (s : BitVec 256) (n : ℕ) (gs_ext : ExtState ℓ) :
    (simulateQ (implExt C spqr ℓ qep decT encT idA idB s) (bhFwdU (G :=
      spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) n)).run gs_ext =
    ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun u => pure (u, gs_ext)) :=
  simulateQ_implExt_query_inl_run C spqr qep decT encT idA idB s n gs_ext

@[simp] theorem simulateQ_implExt_bhLiftP_run {α : Type} (C : Crypto) (spqr : Spqr Bytes (BitVec 512)) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt →
      PublicKey) (idA idB : IdentityKey) (s : BitVec 256) (mx : ProbComp α) (gs_ext : ExtState ℓ) :
    (simulateQ (implExt C spqr ℓ qep decT encT idA idB s) (bhLiftP (G :=
      spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) mx)).run gs_ext =
    (mx >>= fun x => pure (x, gs_ext)) := by
  unfold bhLiftP
  induction mx using OracleComp.inductionOn generalizing gs_ext with
  | pure a => rfl
  | query_bind n k ih =>
    rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind]
    have hq := simulateQ_implExt_query_inl_run C spqr qep decT encT idA idB s n gs_ext
    dsimp only [bhFwdU, OracleSpec.query_def, liftM, monadLift] at hq ⊢
    erw [hq]
    simp only [bind_assoc, pure_bind]
    exact bind_congr fun u => ih u gs_ext

theorem bhE2ELocalStartWith_false_bhPlugExt
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (σ : BHE2EDrvState S ℓ) (gs_ext : ExtState ℓ)
      (sid : SignalPqxdh.SessionId S) :
    compositionLocalStart ki C K (some false) (bhPlugExt gs_ext σ) sid =
      (fun (idx?, σ1) => (idx?, bhPlugExt gs_ext σ1)) <$> compositionLocalStart ki C K (some false) σ sid ∧
    ∀ p ∈ support (compositionLocalStart ki C K (some false) σ sid),
      ∀ {k idA idB s}, BHPrefixPlugInv k idA idB s σ → BHPrefixPlugInv k idA idB s p.2 := by
  unfold compositionLocalStart
  rw [bhE2EGuard_bhPlugExt]
  cases hG : bhE2EGuard σ sid with
  | none =>
    simp only [map_pure, support_pure, Set.mem_singleton_iff, true_and]
    rintro p rfl _ _ _ _ h
    exact h
  | some val =>
    rcases val with ⟨_, _, ⟨_, _⟩⟩
    change (ki (.testSession sid)).run σ.st >>= _ = _ ∧ _
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
    have hSt : ∀ st', { bhPlugExt gs_ext σ with st := st' } = bhPlugExt gs_ext { σ with st := st' } := by
      intro st'
      cases σ
      rfl
    have hFin : ∀ st2 kr1 kr2 ac,
        bhE2EFinishStartSpk C K (some false) { bhPlugExt gs_ext σ with st := st2 } sid kr1 kr2 ac =
          (let (idx?, σ1) := bhE2EFinishStartSpk C K (some false) { σ with st := st2 } sid kr1 kr2 ac
           (idx?, bhPlugExt gs_ext σ1)) ∧
        ∀ {k idA idB s}, BHPrefixPlugInv k idA idB s σ →
          BHPrefixPlugInv k idA idB s
            (bhE2EFinishStartSpk C K (some false) { σ with st := st2 } sid kr1 kr2 ac).2 :=
          fun st2 kr1 kr2 ac => by
      unfold bhE2EFinishStartSpk
      have hG2 : bhE2EGuard { σ with st := st2 } sid = bhE2EGuard σ sid := rfl
      rw [hSt st2, bhE2EGuard_bhPlugExt, hG2, hG]
      cases kr1 with
      | drKeyResp dk =>
        cases kr2 with
        | spkSkResp spkSk =>
          dsimp only
          split_ifs
          · refine ⟨?_, fun h => bhPrefixPlugInv_append_some h _ _ st2 ?_⟩
            · simp [bhPlugExt, bhPlugExtInst]
            · simp
          · exact ⟨rfl, fun h => bhPrefixPlugInv_with_st h st2⟩
        | _ => exact ⟨rfl, fun h => bhPrefixPlugInv_with_st h st2⟩
      | _ => exact ⟨rfl, fun h => bhPrefixPlugInv_with_st h st2⟩
    refine ⟨bind_congr fun ⟨kr1, st1⟩ => ?_, fun p hp k idA idB s hInv => ?_⟩
    · cases kr1 with
      | drKeyResp dk =>
        simp only [bind_assoc, pure_bind]
        exact bind_congr fun ⟨kr2, st2⟩ => bind_congr fun ac => by
          rw [(hFin st2 (.drKeyResp dk) kr2 ac).1]
      | _ => simp [hSt st1]
    · simp only [support_bind, Set.mem_iUnion, exists_prop] at hp
      rcases hp with ⟨⟨kr1, st1⟩, _, hp⟩
      cases kr1 with
      | drKeyResp dk =>
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hp
        rcases hp with ⟨⟨kr2, st2⟩, _, ac, _, rfl⟩
        exact (hFin st2 (.drKeyResp dk) kr2 ac).2 hInv
      | _ =>
        simp only [support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact bhPrefixPlugInv_with_st hInv st1

private theorem bhPrefixHandlePostWith_plugExt_sm_bind_eq {α : Type}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ) (idA idB : IdentityKey)
    (s : BitVec 256) (i : ℕ)
    (sq : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (σ : BHE2EDrvState S ℓ) (gs_ext : ExtState ℓ)
    (h : BHPrefixPlugInv k idA idB s σ)
    (k1 : ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range (.inr (.inr ⟨i, sq⟩)) ×
      BHE2EDrvState S ℓ) × ExtState ℓ → ProbComp α)
    (k2 : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range (.inr (.inr ⟨i, sq⟩)) ×
      BHE2EDrvState S ℓ → ProbComp α)
    (hk : ∀ r σ' gs_ext', BHPrefixPlugInv k idA idB s σ' → gs_ext'.b = gs_ext.b →
      k1 ((r, σ'), gs_ext') = k2 (r, bhPlugExt gs_ext' σ')) :
    ((simulateQ (implExt C (spqrV1SessionUniformCoins C.F K) ℓ qep decT encT idA idB s)
        ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
          (bhPrefixHandlePostWith S ℓ P ki C K qep decT encT k)
          (.inr (.inr ⟨i, sq⟩))).run σ)).run gs_ext >>= k1) =
    ((bhE2EDrvImplGenWith ki P C K qep decT encT (bhMkKeyBitConst false)
      (.inr (.inr ⟨i, sq⟩))).run (bhPlugExt gs_ext σ) >>= k2) := by
  let spqr := spqrV1SessionUniformCoins C.F K
  let extImpl := implExt C spqr ℓ qep decT encT idA idB s
  let stepL := match bhShallowCheckExtSm k σ i sq with
    | .inl _ =>
      bhE2EStepLocalSm C K qep decT encT σ i sq >>=
        fun (sr, σ') => pure ((bhUnpackSmResp sq sr, σ'), gs_ext)
    | .inr sq' =>
      (oracleImplR (sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr idA idB) ℓ s) (2 + 1) qep
        (configRefuseEarlyBobCorr decT encT) sq').run gs_ext >>= fun (r, gs_ext') =>
        pure ((bhUnpackSmResp sq (bhPackSmResp sq' r),
          (bhShallowCommitExtSm k σ sq' (bhPackSmResp sq' r)).2), gs_ext')
  have hL :
      (simulateQ extImpl
        ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
          (bhPrefixHandlePostWith S ℓ P ki C K qep decT encT k)
          (.inr (.inr ⟨i, sq⟩))).run σ)).run gs_ext = stepL := by
    change (simulateQ extImpl
      (bhPrefixHandlePostWith S ℓ P ki C K qep decT encT k σ (bhTargetQenc (.inr ⟨i, sq⟩)) >>=
        fun p => pure (bhTargetRdec (.inr ⟨i, sq⟩) p.1, p.2))).run gs_ext = _
    dsimp only [extImpl, stepL, bhPrefixHandlePostWith, bhTargetQenc]
    cases bhShallowCheckExtSm k σ i sq
    · simp only [bhShallowStepPostLocal, bhTargetRdec, simulateQ_bind, StateT.run_bind,
        simulateQ_implExt_bhLiftP_run, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
    · simp only [bhTargetRdec, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
        bind_assoc, pure_bind]
      erw [simulateQ_implExt_query_inr_run]
      rfl
  have hR :
      (bhE2EDrvImplGenWith ki P C K qep decT encT (bhMkKeyBitConst false)
        (.inr (.inr ⟨i, sq⟩))).run (bhPlugExt gs_ext σ) =
      (bhE2EStepLocalSm C K qep decT encT (bhPlugExt gs_ext σ) i sq >>=
        fun (sr, σ') => pure (bhUnpackSmResp sq sr, σ')) := by
    dsimp only [bhE2EDrvImplGenWith]
    simp only [StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind]
  have hPure (sr : BHE2ESmResp ℓ) (σ' : BHE2EDrvState S ℓ) (h' : BHPrefixPlugInv k idA idB s σ')
      (hChk : i = k → ∃ x, bhShallowCheckExtSm k σ i sq = .inl x)
      (h1 : bhE2EStepLocalSm C K qep decT encT σ i sq = pure (sr, σ'))
      (h2 : bhE2EStepLocalSm C K qep decT encT (bhPlugExt gs_ext σ) i sq =
        pure (sr, bhPlugExt gs_ext σ')) :
      (stepL >>= k1) =
      ((bhE2EStepLocalSm C K qep decT encT (bhPlugExt gs_ext σ) i sq >>=
        fun (sr, σ') => pure (bhUnpackSmResp sq sr, σ')) >>= k2) := by
    have hInl : ∃ x, bhShallowCheckExtSm k σ i sq = .inl x := by
      by_cases hik : i = k
      · exact hChk hik
      · rw [checkExtSm_eval_eq_filter]
        simp [bne_iff_ne.mpr hik]
    rcases hInl with ⟨_, hEq⟩
    dsimp only [stepL]
    rw [hEq, h1, h2]
    simp only [pure_bind]
    exact hk _ σ' gs_ext h' rfl
  change ((simulateQ extImpl _).run gs_ext >>= k1) = _
  rw [hL, hR]
  let noopResp : BHE2ESmResp ℓ := (none, none, none)
  by_cases hClean : (!bhE2EDrvInstClean σ i) = true
  · refine hPure noopResp σ h ?_
      (by simp [bhE2EStepLocalSm_eq_filter, hClean, noopResp])
      (by simp [bhE2EStepLocalSm_eq_filter, bhE2EDrvInstClean_bhPlugExt, hClean, noopResp])
    rintro rfl
    rw [checkExtSm_eval_eq_filter]
    simp [hClean]
  · cases hi : σ.insts[i]? with
    | none =>
      refine hPure noopResp σ h ?_
        (by simp [bhE2EStepLocalSm_eq_filter, hClean, hi, noopResp])
        (by simp [bhE2EStepLocalSm_eq_filter, bhE2EDrvInstClean_bhPlugExt, hClean,
          getElem?_insts_bhPlugExt, hi, noopResp])
      rintro rfl
      rw [checkExtSm_eval_eq_filter]
      simp [hClean, hi]
    | some d =>
      cases him : σ.instMeta[i]? with
      | none =>
        have him_plug : (bhPlugExt gs_ext σ).instMeta[i]? = none := him
        refine hPure noopResp σ h ?_
          (by simp [bhE2EStepLocalSm_eq_filter, hClean, hi, him, noopResp])
          (by simp [bhE2EStepLocalSm_eq_filter, bhE2EDrvInstClean_bhPlugExt, hClean,
            getElem?_insts_bhPlugExt, hi, him_plug, noopResp])
        rintro rfl
        rw [checkExtSm_eval_eq_filter]
        simp [hClean, hi, him]
      | some im =>
        have him_plug : (bhPlugExt gs_ext σ).instMeta[i]? = some im := him
        by_cases hCorr : (!im.bobAccepted && bhIsBobRecvSMQuery sq && bhE2EInstIkACorr σ d) = true
        · refine hPure noopResp
            { σ with
              instMeta := σ.instMeta.set i
                { im with
                  bobAccepted := true
                  ikACorrAtAccept := true } }
            (bhPrefixPlugInv_set_instMeta h i _) ?_
            (by simp [bhE2EStepLocalSm_eq_filter, hClean, hi, him, hCorr, noopResp])
            (by
              simp only [bhE2EStepLocalSm_eq_filter, bhE2EDrvInstClean_bhPlugExt, hClean,
                Bool.false_eq_true, ↓reduceIte, getElem?_insts_bhPlugExt, hi, Option.map_some,
                him_plug, bhE2EInstIkACorr_bhPlugExt, bhE2EInstIkACorr_bhPlugExtInst, hCorr,
                noopResp]
              rfl)
          rintro rfl
          rw [checkExtSm_eval_eq_filter]
          simp [hClean, hi, him, hCorr]
        · cases hfilt : bhFilterSmQuery d im sq with
          | none =>
            refine hPure noopResp σ h ?_
              (by simp [bhE2EStepLocalSm_eq_filter, hClean, hi, him, hCorr, hfilt, noopResp]) ?_
            · rintro rfl
              rw [checkExtSm_eval_eq_filter]
              simp [hClean, hi, him, hCorr, hfilt]
            · cases hd : d.gs
              · simp [bhE2EStepLocalSm_eq_filter, bhE2EDrvInstClean_bhPlugExt, hClean,
                  getElem?_insts_bhPlugExt, hi, him_plug, bhE2EInstIkACorr_bhPlugExt,
                  hCorr, bhPlugExtInst, hd, bhFilterSmQuery_with_gs, hfilt, noopResp]
              · simp [bhE2EStepLocalSm_eq_filter, bhE2EDrvInstClean_bhPlugExt, hClean,
                  getElem?_insts_bhPlugExt, hi, him_plug, bhE2EInstIkACorr_bhPlugExt,
                  hCorr, bhPlugExtInst, hd, hfilt, noopResp]
          | some sq' =>
            dsimp only [stepL]
            let updMeta (r : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq') :=
              if !im.bobAccepted && bhIsBobAcceptSMResp sq' r then
                { im with
                  bobAccepted := true
                  ikACorrAtAccept := bhE2EInstIkACorr σ d }
              else im
            rw [checkExtSm_eval_eq_filter]
            by_cases hik : i = k
            · subst hik
              rcases h.inst_k_none with ⟨d', hi_d', hd'_none⟩
              have hd_eq : d = d' := Option.some.inj (hi.symm.trans hi_d')
              subst hd_eq
              rcases h.params_none d (List.mem_of_getElem? hi) hd'_none with ⟨hidA, hidB, hspk⟩
              have hCorr' : (!im.bobAccepted && bhIsBobRecvSMQuery sq' && bhE2EInstIkACorr σ d) = false := by
                rw [bhIsBobRecvSMQuery_of_bhFilterSmQuery hfilt]
                exact Bool.eq_false_iff.mpr hCorr
              have hCheck : (i != i || !bhE2EDrvInstClean σ i) = false := by simp [hClean]
              rw [hCheck]
              simp only [hClean, Bool.false_eq_true, ↓reduceIte, hi, him, hCorr, hfilt,
                bhE2EStepLocalSm_eq_filter, bhE2EDrvInstClean_bhPlugExt, getElem?_insts_bhPlugExt,
                Option.map_some, him_plug, bhE2EInstIkACorr_bhPlugExt, bhE2EInstIkACorr_with_gs,
                bhPlugExtInst_of_none gs_ext d hd'_none, bhFilterSmQuery_with_gs, bind_assoc,
                pure_bind]
              have hScheme :
                  sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr d.idA d.idB) ℓ d.spkCoins =
                  sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr idA idB) ℓ s := by
                rw [hidA, hidB, hspk]
              rw [hScheme]
              refine prob_bind_congr_of_support _ _ _ fun ⟨r, gs_ext'⟩ hsm => ?_
              dsimp only [bhShallowCommitExtSm, bhTargetRdec]
              simp only [hClean, Bool.false_eq_true, ↓reduceIte, hi, him, hCorr',
                bhUnpackSmResp_bhPackSmResp]
              erw [bhPlugExt_set_none_of_onlyInstKNone h.only_k gs_ext gs_ext' hi hd'_none (updMeta r)]
              exact hk _ { σ with instMeta := σ.instMeta.set i (updMeta r) } gs_ext'
                (bhPrefixPlugInv_set_instMeta h i (updMeta r))
                (oracleImplR_preserves_b _ _ _ _ sq' gs_ext hsm)
            · cases hd : d.gs with
              | none => exact False.elim (hik (h.only_k i d hi hd))
              | some gs =>
                have hCheck : (i != k || !bhE2EDrvInstClean σ k) = true := by
                  simp [bne_iff_ne.mpr hik]
                simp only [hCheck, ↓reduceIte, bhE2EStepLocalSm_eq_filter,
                  bhE2EDrvInstClean_bhPlugExt, hClean, Bool.false_eq_true, getElem?_insts_bhPlugExt,
                  hi, Option.map_some, bhPlugExtInst_of_some gs_ext d gs hd, him, him_plug,
                  bhE2EInstIkACorr_bhPlugExt, hCorr, hd, hfilt, bind_assoc, pure_bind]
                refine bind_congr fun ⟨r, gs'⟩ => ?_
                have hPlugSet :
                    { bhPlugExt gs_ext σ with
                      insts := (bhPlugExt gs_ext σ).insts.set i { d with gs := some gs' }
                      instMeta := (bhPlugExt gs_ext σ).instMeta.set i (updMeta r) } =
                    bhPlugExt gs_ext
                      { σ with
                        insts := σ.insts.set i { d with gs := some gs' }
                        instMeta := σ.instMeta.set i (updMeta r) } := by
                  cases σ
                  simp [bhPlugExt, List.map_set, bhPlugExtInst]
                rw [hPlugSet]
                refine hk _ _ gs_ext
                  (bhPrefixPlugInv_set_some h i _ (updMeta r) (by simp) fun d' hd' => ?_) rfl
                rw [hi] at hd'
                injection hd' with hEq
                rw [← hEq, hd]
                simp

theorem bhPrefixHandlePostWith_plugExt_step_bind_eq {α : Type}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ) (idA idB : IdentityKey) (s : BitVec 256)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) (σ : BHE2EDrvState S ℓ) (gs_ext : ExtState ℓ)
    (h : BHPrefixPlugInv k idA idB s σ)
    (k1 : ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range q × BHE2EDrvState S ℓ) × ExtState ℓ → ProbComp α)
    (k2 : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range q × BHE2EDrvState S ℓ → ProbComp α)
    (hk : ∀ r σ' gs_ext', BHPrefixPlugInv k idA idB s σ' → gs_ext'.b = gs_ext.b → k1 ((r, σ'), gs_ext') = k2 (r,
      bhPlugExt gs_ext' σ')) :
    ((simulateQ (implExt C (spqrV1SessionUniformCoins C.F K) ℓ qep decT encT idA idB s)
        ((bhShallowImplOfHandle bhTargetQenc bhTargetRdec
          (bhPrefixHandlePostWith S ℓ P ki C K qep decT encT k) q).run σ)).run gs_ext >>= k1) =
    ((bhE2EDrvImplGenWith ki P C K qep decT encT (bhMkKeyBitConst false) q).run (bhPlugExt gs_ext σ) >>= k2) := by
  let spqr := spqrV1SessionUniformCoins C.F K
  let extImpl := implExt C spqr ℓ qep decT encT idA idB s
  let postImpl := bhShallowImplOfHandle bhTargetQenc bhTargetRdec
    (bhPrefixHandlePostWith S ℓ P ki C K qep decT encT k)
  rcases q with n | ((kq | ⟨⟨sid⟩⟩) | ⟨i, sq⟩)
  · change ((simulateQ extImpl (bhFwdU (G := spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
        n >>= fun u => pure (u, σ))).run gs_ext >>= k1) =
      (((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>=
        fun u => pure (u, bhPlugExt gs_ext σ)) >>= k2)
    rw [simulateQ_bind, StateT.run_bind, simulateQ_implExt_bhFwdU_run]
    simp only [simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
    exact bind_congr fun u => hk u σ gs_ext h rfl
  · change ((simulateQ extImpl ((postImpl (.inr (.inl (.inl kq)))).run σ)).run gs_ext >>= k1) = _
    dsimp only [extImpl, postImpl, bhShallowImplOfHandle, bhPrefixHandlePostWith, bhTargetQenc,
      bhTargetRdec, bhShallowStepPostLocal, bhE2EDrvImplGenWith]
    simp only [StateT.run_mk, StateT.run_bind, StateT.run_get, simulateQ_bind,
      simulateQ_implExt_bhLiftP_run, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
    have hOk : bhDrvKiQueryOk P (bhPlugExt gs_ext σ).toModelDriverBase kq =
        bhDrvKiQueryOk P σ.toModelDriverBase kq := rfl
    have hRef : bhKiRefusedByInstMeta (bhPlugExt gs_ext σ).instMeta kq =
        bhKiRefusedByInstMeta σ.instMeta kq := rfl
    have hKiSt : (ki kq).run (bhPlugExt gs_ext σ).st = (ki kq).run σ.st := rfl
    rw [hOk, hRef]
    split_ifs
    · simp only [StateT.run_pure, pure_bind]
      exact hk .noneResp σ gs_ext h rfl
    · simp only [StateT.run_pure, pure_bind]
      exact hk .noneResp σ gs_ext h rfl
    · rw [hKiSt]
      simp only [stateT_run_liftM, StateT.run_bind, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind]
      refine bind_congr fun ⟨kr, st'⟩ => ?_
      have hPlugSt : { bhPlugExt gs_ext σ with st := st' } = bhPlugExt gs_ext { σ with st := st' } := by
        cases σ
        rfl
      rw [hPlugSt, bhE2EMirror_bhPlugExt gs_ext { σ with st := st' } kq kr]
      exact hk kr (bhE2EMirror { σ with st := st' } kq kr) gs_ext
        (bhPrefixPlugInv_bhE2EMirror h st' kq kr) rfl
  · change ((simulateQ extImpl ((postImpl (.inr (.inl (.inr ⟨sid⟩)))).run σ)).run gs_ext >>= k1) = _
    dsimp only [extImpl, postImpl, bhShallowImplOfHandle, bhPrefixHandlePostWith, bhTargetQenc,
      bhTargetRdec, bhShallowStepPostLocal, bhE2EDrvImplGenWith]
    simp only [StateT.run_mk, StateT.run_bind, StateT.run_get, stateT_run_liftM, StateT.run_set,
      StateT.run_pure, simulateQ_bind, simulateQ_implExt_bhLiftP_run, simulateQ_pure, bind_assoc,
      pure_bind, Prod.mk.eta, bind_pure, bhE2ELocalStartGenWith_const_eq]
    obtain ⟨hStartEq, hStartInv⟩ := bhE2ELocalStartWith_false_bhPlugExt ki C K σ gs_ext sid
    rw [hStartEq]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact prob_bind_congr_of_support _ _ _ fun ⟨idx?, σ1⟩ hp =>
      hk idx? σ1 gs_ext (hStartInv (idx?, σ1) hp h) rfl
  · exact bhPrefixHandlePostWith_plugExt_sm_bind_eq ki P C K qep decT encT k idA idB s i sq σ gs_ext h k1 k2 hk

theorem bhShallowRunFuel_eq_simulateQ_with {κ ι Q R St : Type} {G : OracleSpec κ} {T : OracleSpec ι}
    (qenc : G.Domain → Q) (rdec : (t : G.Domain) → R → G.Range t) (h : St → Q → OracleComp (unifSpec + T) (R ×
      St)) {α : Type} (dflt : α) :
    ∀ {oa : OracleComp (unifSpec + G) α} {q : ℕ}, oa.IsQueryBoundP (isGameQuery (G := G)) q → ∀ {fuel : ℕ}, q ≤
      fuel → ∀ (s : St),
        bhShallowRunFuel qenc rdec h dflt oa fuel s = (simulateQ (bhShallowImplOfHandle qenc rdec h) oa).run s := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _ _ _ _
    simp [bhShallowRunFuel, simulateQ_pure]
  | query_bind q mx ih =>
    intro qB hq fuel hfuel s
    rw [isQueryBoundP_query_bind_iff] at hq
    cases q with
    | inl n =>
      rw [run_simulateQ_query_bind]
      simp only [bhShallowRunFuel_query_inl, bhShallowImplOfHandle, StateT.run_mk, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u (hq.2 u) hfuel s
    | inr t =>
      have hpos : 0 < qB := hq.1.resolve_left (by simp [isGameQuery])
      obtain ⟨m, rfl⟩ : ∃ m, qB = m + 1 := ⟨qB - 1, by omega⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      rw [run_simulateQ_query_bind]
      simp only [bhShallowRunFuel_query_inr_succ, bhShallowImplOfHandle, StateT.run_mk, bind_assoc, pure_bind]
      exact bind_congr fun p => ih (rdec t p.1) (by simpa [isGameQuery] using hq.2 _) (by omega) p.2

theorem bhPrefixHandlePostWith_plugExt_simulateQ_bind_eq {α β : Type}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ) (idA idB : IdentityKey) (s : BitVec 256)
    (mx : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σ : BHE2EDrvState S ℓ) (gs_ext : ExtState ℓ)
    (h : BHPrefixPlugInv k idA idB s σ)
    (k1 : (α × BHE2EDrvState S ℓ) × ExtState ℓ → ProbComp β) (k2 : α × BHE2EDrvState S ℓ → ProbComp β)
    (hk : ∀ r σ' gs_ext', BHPrefixPlugInv k idA idB s σ' → gs_ext'.b = gs_ext.b → k1 ((r, σ'), gs_ext') = k2 (r,
      bhPlugExt gs_ext' σ')) :
    ((simulateQ (implExt C (spqrV1SessionUniformCoins C.F K) ℓ qep decT encT idA idB s)
        ((simulateQ (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
          (bhPrefixHandlePostWith S ℓ P ki C K qep decT encT k)) mx).run σ)).run gs_ext >>= k1) =
    ((simulateQ (bhE2EDrvImplGenWith ki P C K qep decT encT (bhMkKeyBitConst false)) mx).run (bhPlugExt gs_ext σ) >>=
      k2) := by
  induction mx using OracleComp.inductionOn generalizing σ gs_ext with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hk x σ gs_ext h rfl
  | query_bind q m ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind]
    simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
    exact bhPrefixHandlePostWith_plugExt_step_bind_eq ki P C K qep decT encT k idA idB s q σ gs_ext h _ _
      fun u σ' gs_ext' h' hb' => ih u σ' gs_ext' h' fun r σ'' gs_ext'' h'' hb'' =>
        hk r σ'' gs_ext'' h'' (hb''.trans hb')

theorem bhPrefixHandlePostWith_plugExt_simulateQ_postObs_bind_eq {β : Type}
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k : ℕ) (idA idB : IdentityKey) (s : BitVec 256)
    (mx : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) (σ : BHE2EDrvState S ℓ) (gs_ext : ExtState ℓ)
    (h : BHPrefixPlugInv k idA idB s σ) (f : Bool → ProbComp β) :
    ((simulateQ (implExt C (spqrV1SessionUniformCoins C.F K) ℓ qep decT encT idA idB s)
        ((simulateQ (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
          (bhPrefixHandlePostWith S ℓ P ki C K qep decT encT k)) mx).run σ)).run gs_ext >>= fun x =>
          bhComposedPostObsPlug P gs_ext.b x >>= f) =
    ((simulateQ (bhE2EDrvImplGenWith ki P C K qep decT encT (bhMkKeyBitConst false)) mx).run (bhPlugExt gs_ext σ) >>=
      fun x => bhComposedPostObs P x >>= f) :=
  bhPrefixHandlePostWith_plugExt_simulateQ_bind_eq ki P C K qep decT encT k idA idB s mx σ gs_ext h _ _
    fun b' σ' gs_ext' h' hb' => by rw [bhComposedPostObs_bhPlugExt_eq P gs_ext.b b' σ' gs_ext' h' hb']

theorem simulateQ_implExt_bhPrefixRedWith_eval2_paused
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (idA idB : IdentityKey) (s : BitVec 256) (k qTot : ℕ)
    (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain) (c : BHPrefixCtx) (p : Option ℕ) (σ_p : BHE2EDrvState S ℓ)
    (cont : (bhTargetGameSpec S ℓ (BitVec 512)).Range t → OracleComp (unifSpec +
      bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hInv : BHPrefixPlugInv k idA idB s σ_p)
    (hQ : ∀ v, (cont v).IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot)
    (flip : Bool) (gs0 : ExtState ℓ) :
    let v := bhTargetRdec t (.inl (.inr p))
    (simulateQ (implExt C (spqrV1SessionUniformCoins C.F K) ℓ qep decT encT idA idB s)
      ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval2 (.paused t c p σ_p cont) flip qTot false)).run gs0 =
    (do
      let ((b', σ'), gs_ext) ← ((simulateQ (implExt C (spqrV1SessionUniformCoins C.F K) ℓ qep decT encT idA idB s)
          ((simulateQ (bhShallowImplOfHandle bhTargetQenc bhTargetRdec (bhPrefixHandlePostWith S ℓ P ki C K qep decT encT k))
            (cont v)).run { σ_p with b := flip })).run gs0)
      let w ← bhPrefixRedPost P flip b' σ'
      return (w, gs_ext)) := by
  intro v
  let spqr := spqrV1SessionUniformCoins C.F K
  let extImpl := implExt C spqr ℓ qep decT encT idA idB s
  let postH := bhPrefixHandlePostWith S ℓ P ki C K qep decT encT k
  change (simulateQ extImpl (bhShallowRunFuel bhTargetQenc bhTargetRdec postH false
    (cont v) qTot { σ_p with b := flip } >>=
    fun (b', σ') => (bhPrefixRedWith S ℓ P ki C K qep decT encT k).finish σ' b' flip)).run gs0 = _
  rw [bhShallowRunFuel_eq_simulateQ_with bhTargetQenc bhTargetRdec postH false (hQ v) le_rfl]
  simp only [simulateQ_bind, StateT.run_bind]
  refine prob_bind_congr_of_support _ _ _ fun ⟨⟨b', σ'⟩, gs_ext⟩ hmem => ?_
  have hpaused' : σ'.paused = true := by
    have h0 := bhPrefixHandlePostWith_plugExt_simulateQ_bind_eq ki P C K qep decT encT k idA idB s
      (cont v) { σ_p with b := flip } gs0 (bhPrefixPlugInv_with_b hInv flip)
      (fun x => pure x.1.2.paused) (fun _ => pure true) (fun _ _ _ h'' _ => by rw [h''.paused_true])
    have h2 : σ'.paused ∈ support
        (((simulateQ extImpl ((simulateQ (bhShallowImplOfHandle bhTargetQenc bhTargetRdec postH)
          (cont v)).run { σ_p with b := flip })).run gs0) >>= fun z => pure z.1.2.paused) := by
      simp only [support_bind, Set.mem_iUnion]
      exact ⟨((b', σ'), gs_ext), hmem, by simp⟩
    rw [h0] at h2
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at h2
    rcases h2 with ⟨_, _, hEq⟩
    exact hEq
  dsimp only [extImpl, bhPrefixRedWith, bhShallowFinishPrefix]
  rw [simulateQ_implExt_bhLiftP_run]
  unfold bhPrefixRedPost
  simp only [hpaused', Bool.not_true, Bool.false_eq_true, ↓reduceIte]

end PrefixFactorizationWith

/-! ## Prefix telescope under `hLazyEq` -/

section PrefixSandwichWith

private theorem evalDist_bind_pure_false_apply_true {α : Type} (c : ProbComp α) :
    𝒟[c >>= fun _ => (pure false : ProbComp Bool)] {true} = 0 := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  simp

theorem evalDist_bhPrefixExtPairExpWith_not_fst_eq (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (flip : Bool)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ) (BHE2EDrvState S ℓ) BHPrefixCtx) :
    𝒟[(fun p : Bool × Bool => !p.1 && (p.2 ==
      !flip)) <$> bhPrefixExtPairExpWith S ki P C K ℓ qep decT encT true o] {true} =
    𝒟[(fun p : Bool × Bool => !p.1 && (p.2 ==
      !flip)) <$> bhPrefixExtPairExpWith S ki P C K ℓ qep decT encT false o] {true} := by
  rcases o with ⟨ctx, m⟩
  cases m with
  | done b' σ' => rfl
  | paused t c p σ_p cont =>
    simp only [bhPrefixExtPairExpWith, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
      pure_bind, Bool.not_true, Bool.false_and]
    rw [← bind_assoc, ← bind_assoc, evalDist_bind_pure_false_apply_true,
      evalDist_bind_pure_false_apply_true]

private theorem evalDist_paused_slotStep (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k qTot : ℕ) (flip b_k : Bool)
    (ctx : BHPrefixCtx) (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (p : Option ℕ) (σ_p : BHE2EDrvState S ℓ)
    (cont : (bhTargetGameSpec S ℓ (BitVec 512)).Range t →
      OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hInv : BHPrefixPlugInv k ctx.idA ctx.idB ctx.spkCoins σ_p)
    (hQ_cont : ∀ v, (cont v).IsQueryBoundP
      (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot) :
    let spqr := spqrV1SessionUniformCoins C.F K
    let extP := (fun p0 : Bool × Bool => p0.1 && (p0.2 == !flip)) <$>
      bhPrefixExtPairExpWith S ki P C K ℓ qep decT encT b_k (ctx, .paused t ctx p σ_p cont)
    let runP (post : Bool × ExtState ℓ → Bool) :=
      runR (sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr ctx.idA ctx.idB) ℓ ctx.spkCoins)
        (2 + 1) qep (configRefuseEarlyBobCorr decT encT) b_k
        ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval2
          (.paused t ctx p σ_p cont) flip qTot false) >>= fun p0 => pure (post p0)
    if b_k then
      𝒟[extP] {true} ≤ 𝒟[runP fun p0 => p0.1 || p0.2.win] {true}
    else
      𝒟[runP fun p0 => p0.1 && !p0.2.win] {true} ≤ 𝒟[extP] {true} := by
  intro spqr extP runP
  let v := bhTargetRdec t (.inl (.inr p))
  let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr ctx.idA ctx.idB) ℓ ctx.spkCoins
  let ext := implExt C spqr ℓ qep decT encT ctx.idA ctx.idB ctx.spkCoins
  let gsOf (k_fresh : SampledSessionKey) := initState sch.sendPart k_fresh b_k
  let base (k_fresh : SampledSessionKey) :=
    (simulateQ ext ((simulateQ (bhShallowImplOfHandle bhTargetQenc bhTargetRdec
      (bhPrefixHandlePostWith S ℓ P ki C K qep decT encT k))
      (cont v)).run { σ_p with b := flip })).run (gsOf k_fresh)
  have hL :
      extP =
        (($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= fun k_fresh =>
          base k_fresh >>= fun x =>
            bhComposedPostObsPlug P b_k x >>= fun y => pure (y == !flip)) := by
    unfold extP bhPrefixExtPairExpWith bhPrefixPlugContWith
    dsimp only
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Bool.true_and]
    refine bind_congr fun k_fresh => ?_
    let sim (σ₀ : BHE2EDrvState S ℓ) :=
      (simulateQ (bhE2EDrvImplGenWith ki P C K qep decT encT (bhMkKeyBitConst false)) (cont v)).run
        σ₀ >>= fun x => bhComposedPostObs P x >>= fun y => pure (y == !flip)
    have hWithB : sim (bhPlugExt (gsOf k_fresh) σ_p) = sim (bhPlugExt (gsOf k_fresh) { σ_p with b := flip }) := by
      have hPlugB : bhPlugExt (gsOf k_fresh) { σ_p with b := flip } =
          { bhPlugExt (gsOf k_fresh) σ_p with b := flip } := rfl
      symm
      dsimp only [sim]
      rw [hPlugB, simulateQ_bhE2EDrvImplGenWith_with_b]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
        bhComposedPostObs_with_b, Prod.mk.eta]
    change sim (bhPlugExt (gsOf k_fresh) σ_p) = _
    rw [hWithB]
    exact (bhPrefixHandlePostWith_plugExt_simulateQ_postObs_bind_eq ki P C K qep decT encT k
      ctx.idA ctx.idB ctx.spkCoins (cont v) { σ_p with b := flip } (gsOf k_fresh)
      (bhPrefixPlugInv_with_b hInv flip) (fun y => pure (y == !flip))).symm
  have hR : ∀ post : Bool × ExtState ℓ → Bool,
      runP post =
        (($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= fun k_fresh =>
          base k_fresh >>= fun x =>
            bhPrefixRedPost P flip x.1.1 x.1.2 >>= fun w => pure (post (w, x.2))) := fun post => by
    unfold runP runR
    simp only [bind_assoc]
    refine bind_congr fun k_fresh => ?_
    change ((simulateQ ext ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval2
      (.paused t ctx p σ_p cont) flip qTot false)).run (gsOf k_fresh) >>=
      fun p0 => pure (post p0)) = _
    rw [simulateQ_implExt_bhPrefixRedWith_eval2_paused ki P C K qep decT encT ctx.idA ctx.idB
      ctx.spkCoins k qTot t ctx p σ_p cont hInv hQ_cont flip (gsOf k_fresh)]
    simp only [bind_assoc, pure_bind]
    rfl
  have hPureImp : ∀ {a b : Bool}, (a = true → b = true) →
      𝒟[(pure a : ProbComp Bool)] {true} ≤ 𝒟[(pure b : ProbComp Bool)] {true} := fun {a b} hab => by
    simpa using evalDist_bind_mono_of_imp (pure ()) (fun _ => a) (fun _ => b) (fun _ => hab)
  cases b_k
  · simp only [Bool.false_eq_true, ↓reduceIte, hL, hR]
    refine evalDist_bind_mono_prob ($ᵗ SampledSessionKey) _ _ fun _ =>
      evalDist_bind_mono_prob_of_support _ _ _ fun ⟨⟨b', σ'⟩, gs_ext⟩ _ => ?_
    unfold bhComposedPostObsPlug bhPrefixRedPost
    simp only [beq_self_eq_true, Bool.true_and, show (false == true) = false from rfl,
      Bool.false_and, Bool.or_false]
    cases allTestedSessionsFresh P σ'.st with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact hPureImp (slotStep_bool_le_false true true false (bhE2EDrvWon σ' true)
        (bhE2EDrvWon σ' false) gs_ext.win b' flip)
    | false =>
      simp only [Bool.not_false, ↓reduceIte, bind_assoc, pure_bind]
      exact evalDist_bind_mono_of_imp ($ᵗ Bool) _ _ fun coin =>
        slotStep_bool_le_false true false coin (bhE2EDrvWon σ' true)
          (bhE2EDrvWon σ' false) gs_ext.win b' flip
  · simp only [↓reduceIte, hL, hR]
    refine evalDist_bind_mono_prob ($ᵗ SampledSessionKey) _ _ fun _ =>
      evalDist_bind_mono_prob_of_support _ _ _ fun ⟨⟨b', σ'⟩, gs_ext⟩ _ => ?_
    unfold bhComposedPostObsPlug bhPrefixRedPost
    simp only [beq_self_eq_true, Bool.true_and, show (true == false) = false from rfl,
      Bool.false_and, Bool.or_false]
    cases allTestedSessionsFresh P σ'.st with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact hPureImp (slotStep_bool_le_true true true false (bhE2EDrvWon σ' true)
        (bhE2EDrvWon σ' false) gs_ext.win b' flip)
    | false =>
      simp only [Bool.not_false, ↓reduceIte, bind_assoc, pure_bind]
      exact evalDist_bind_mono_of_imp ($ᵗ Bool) _ _ fun coin =>
        slotStep_bool_le_true true false coin (bhE2EDrvWon σ' true)
          (bhE2EDrvWon σ' false) gs_ext.win b' flip

theorem evalDist_bhPrefixExtPairExpWith_fst_true_le_runR (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k qTot : ℕ) (flip : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hQ : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ) (BHE2EDrvState S ℓ) BHPrefixCtx)
    (ho : o ∈ support (stageOneAsProbComp ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval1 (fun _ =>
      B) () qTot false))) :
    𝒟[(fun p : Bool × Bool => p.1 && (p.2 ==
      !flip)) <$> bhPrefixExtPairExpWith S ki P C K ℓ qep decT encT true o] {true} ≤
    𝒟[runR (sessionSchemeFixedSpk (paramsIdsWithSpqr C
      (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB) ℓ o.1.spkCoins)
        (2 + 1) qep (configRefuseEarlyBobCorr decT encT) true
          ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval2 o.2 flip qTot false) >>=
        fun p => pure (p.1 || p.2.win)] {true} := by
  have hprops := mem_support_bhStage1ToProb_eval1_with_props P ki C K qep decT encT k qTot B hQ ho
  rcases o with ⟨ctx, m⟩
  cases m with
  | done b' σ' =>
    simp only [bhPrefixExtPairExpWith, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
      pure_bind, Bool.false_and]
    rw [← bind_assoc, evalDist_bind_pure_false_apply_true]
    exact zero_le
  | paused t c p σ_p cont =>
    change ctx = c ∧ BHPrefixPlugInv k ctx.idA ctx.idB ctx.spkCoins σ_p ∧ _ at hprops
    rcases hprops with ⟨rfl, hInv, hQ_cont⟩
    exact evalDist_paused_slotStep S ki P C K ℓ qep decT encT k qTot flip true ctx t p σ_p cont
      hInv hQ_cont

theorem evalDist_runR_le_bhPrefixExtPairExpWith_fst_false (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k qTot : ℕ) (flip : Bool)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hQ : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot)
    (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ) (BHE2EDrvState S ℓ) BHPrefixCtx)
    (ho : o ∈ support (stageOneAsProbComp ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval1 (fun _ =>
      B) () qTot false))) :
    𝒟[runR (sessionSchemeFixedSpk (paramsIdsWithSpqr C
      (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB) ℓ o.1.spkCoins)
        (2 + 1) qep (configRefuseEarlyBobCorr decT encT) false
          ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval2 o.2 flip qTot false) >>=
        fun p => pure (p.1 && !p.2.win)] {true} ≤
    𝒟[(fun p : Bool × Bool => p.1 && (p.2 ==
      !flip)) <$> bhPrefixExtPairExpWith S ki P C K ℓ qep decT encT false o] {true} := by
  have hprops := mem_support_bhStage1ToProb_eval1_with_props P ki C K qep decT encT k qTot B hQ ho
  rcases o with ⟨ctx, m⟩
  cases m with
  | done b' σ' =>
    have hpaused : σ'.paused = false := hprops
    unfold runR
    let spqr := spqrV1SessionUniformCoins C.F K
    let body (k_fresh : SampledSessionKey) :=
      (simulateQ (implExt C spqr ℓ qep decT encT ctx.idA ctx.idB ctx.spkCoins)
        (bhLiftP (G := spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
          (bhShallowFinishPrefix P σ' b' flip))).run
        (initState (sessionSchemeFixedSpk (paramsIdsWithSpqr C spqr ctx.idA ctx.idB) ℓ
          ctx.spkCoins).sendPart k_fresh false) >>= fun p => pure (p.1 && !p.2.win)
    have hDone : ∀ k_fresh, body k_fresh = pure false := fun _ => by
      dsimp only [body, bhShallowFinishPrefix]
      rw [simulateQ_implExt_bhLiftP_run]
      simp [hpaused]
    change 𝒟[($ᵗ SampledSessionKey : ProbComp SampledSessionKey) >>= body] {true} ≤ _
    rw [show body = fun _ => pure false from funext hDone, evalDist_bind_pure_false_apply_true]
    exact zero_le
  | paused t c p σ_p cont =>
    change ctx = c ∧ BHPrefixPlugInv k ctx.idA ctx.idB ctx.spkCoins σ_p ∧ _ at hprops
    rcases hprops with ⟨rfl, hInv, hQ_cont⟩
    exact evalDist_paused_slotStep S ki P C K ℓ qep decT encT k qTot flip false ctx t p σ_p cont
      hInv hQ_cont

/-- Under `hLazyEq`, bounds the `k`-th prefix-creation hybrid step over `ki` by the supremum
over `flip` of the mixture bias of `SM.gameR` on `bhPrefixRedWith`. -/
theorem boolDist_bhPrefixHybExpWith_step_le_of_lazyEq (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (k qTot : ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hLazyEq : ∀ b_k,
      𝒟[bhPrefixLazyFullExpWith S ki P C K ℓ qep decT encT k b_k B] =
      𝒟[bhPrefixExactFullExpWith S ki P C K ℓ qep decT encT k b_k B])
    (hQTot : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot) :
    𝒟[bhPrefixHybExpWith S ki P C K ℓ qep decT encT (k +
      1) B].boolDist 𝒟[bhPrefixHybExpWith S ki P C K ℓ qep decT encT k B] ≤
      ⨆ flip : Bool, 𝒟[stageOneAsProbComp ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval1 (fun _ =>
        B) () qTot false) >>=
          fun o => gameR
            (sessionSchemeFixedSpk (paramsIdsWithSpqr C
            (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB) ℓ o.1.spkCoins)
              (2 + 1) qep (configRefuseEarlyBobCorr decT encT)
                ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval2 o.2 flip qTot false)].boolBias := by
  rw [← bhPrefixExactFullExpWith_true_eq, ← bhPrefixExactFullExpWith_false_eq, ← hLazyEq true, ← hLazyEq false,
    bhPrefixLazyFullExpWith_eq_bind_bhPrefixExtExpWith S ki P C K ℓ qep decT encT k qTot true B hQTot,
    bhPrefixLazyFullExpWith_eq_bind_bhPrefixExtExpWith S ki P C K ℓ qep decT encT k qTot false B hQTot]
  refine boolDist_le_iSup_flip_of_beq_not_le _ _ _ fun flip => ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
  let oa := stageOneAsProbComp ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval1 (fun _ => B) () qTot false)
  let pairExp (b : Bool) := bhPrefixExtPairExpWith S ki P C K ℓ qep decT encT b
  let schOf (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ) BHPrefixCtx) :=
    sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K)
      o.1.idA o.1.idB) ℓ o.1.spkCoins
  let ev2 (o : BHPrefixCtx × Mid (bhTargetGameSpec S ℓ (BitVec 512)) Bool (Option ℕ)
      (BHE2EDrvState S ℓ) BHPrefixCtx) :=
    (bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval2 o.2 flip qTot false
  have hdec : ∀ b : Bool,
      𝒟[oa >>= fun o => bhPrefixExtExpWith S ki P C K ℓ qep decT encT b o >>= fun x => pure (x == !flip)] {true} =
        𝒟[oa >>= fun o => (fun p : Bool × Bool => p.1 && (p.2 == !flip)) <$> pairExp b o] {true} +
        𝒟[oa >>= fun o => (fun p : Bool × Bool => !p.1 && (p.2 == !flip)) <$> pairExp b o] {true} := fun b =>
    Signed.evalDist_bind_apply_eq_add _ _ _ _ true fun o => by
      unfold bhPrefixExtExpWith
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      exact evalDist_bind_fst_or_not_fst _ flip
  have h0 : 𝒟[oa >>= fun o => (fun p : Bool × Bool => !p.1 && (p.2 == !flip)) <$> pairExp true o] {true} =
      𝒟[oa >>= fun o => (fun p : Bool × Bool => !p.1 && (p.2 == !flip)) <$> pairExp false o] {true} :=
    evalDist_bind_congr_prob_of_support _ _ _ fun o _ =>
      evalDist_bhPrefixExtPairExpWith_not_fst_eq S ki P C K ℓ qep decT encT flip o
  have h1 := evalDist_bind_mono_prob_of_support oa _ _ fun o ho =>
    evalDist_bhPrefixExtPairExpWith_fst_true_le_runR S ki P C K ℓ qep decT encT k qTot flip B hQTot o ho
  have h2 := evalDist_bind_mono_prob_of_support oa _ _ fun o ho =>
    evalDist_runR_le_bhPrefixExtPairExpWith_fst_false S ki P C K ℓ qep decT encT k qTot flip B hQTot o ho
  have h3 := Measure.apply_true_le_add_boolDist
    𝒟[oa >>= fun o => runR (schOf o) (2 + 1) qep (configRefuseEarlyBobCorr decT encT) true (ev2 o) >>=
      fun p => pure (p.1 || p.2.win)]
    𝒟[oa >>= fun o => runR (schOf o) (2 + 1) qep (configRefuseEarlyBobCorr decT encT) false (ev2 o) >>=
      fun p => pure (p.1 && !p.2.win)]
  have hb := Signed.boolBias_mix_gameR_eq oa schOf (2 + 1) qep (configRefuseEarlyBobCorr decT encT) ev2
  beta_reduce at hb
  change 𝒟[oa >>= fun o => bhPrefixExtExpWith S ki P C K ℓ qep decT encT true o >>= fun x => pure (x == !flip)] {true} ≤
    𝒟[oa >>= fun o => bhPrefixExtExpWith S ki P C K ℓ qep decT encT false o >>= fun x => pure (x == !flip)] {true} + _
  rw [hb, hdec true, hdec false, h0]
  exact (add_le_add (h1.trans (h3.trans (add_le_add h2 le_rfl))) le_rfl).trans_eq (by ac_rfl)

/-- Under `hLazyEq`, bounds
`𝒟[bhE2EExpWithKi S ki false P C K ℓ qep decT encT B].boolBias` by the sum over
`k ∈ Finset.range qStart` of the mixture session biases of `bhPrefixRedWith`. -/
theorem boolBias_bhE2EExpWithKi_false_le_sum_prefix_steps_of_lazyEq (S : SignalPqxdh.Setup)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (qStart qTot : ℕ)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hLazyEq : ∀ k < qStart, ∀ b_k,
      𝒟[bhPrefixLazyFullExpWith S ki P C K ℓ qep decT encT k b_k B] =
      𝒟[bhPrefixExactFullExpWith S ki P C K ℓ qep decT encT k b_k B])
    (hQStart : B.IsQueryBoundP (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q =
      true) qStart)
    (hQTot : B.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512))) qTot) :
    𝒟[bhE2EExpWithKi S ki false P C K ℓ qep decT encT B].boolBias ≤
      ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval1 (fun _ => B) () qTot false) >>=
          fun o => gameR
            (sessionSchemeFixedSpk (paramsIdsWithSpqr C
            (spqrV1SessionUniformCoins C.F K) o.1.idA o.1.idB) ℓ o.1.spkCoins)
              (2 + 1) qep (configRefuseEarlyBobCorr decT encT)
                ((bhPrefixRedWith S ℓ P ki C K qep decT encT k).eval2 o.2 flip qTot false)].boolBias := by
  rw [boolBias_bhE2EExpWithKi_false_eq_boolDist_prefixHyb_endpoints S ki P C K ℓ qep decT encT qStart B hQStart,
    Measure.boolDist_comm]
  refine (Measure.boolDist_le_sum_range (fun k =>
    𝒟[bhPrefixHybExpWith S ki P C K ℓ qep decT encT k B]) qStart).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Measure.boolDist_comm]
  exact boolDist_bhPrefixHybExpWith_step_le_of_lazyEq S ki P C K ℓ qep decT encT k qTot B
    (hLazyEq k (Finset.mem_range.mp hk)) hQTot

end PrefixSandwichWith

end CryptoVerification.E2E.Prefix1Key
