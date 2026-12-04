/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.ReductionDsl.OpQueryWire
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Session.WireBijIso

/-!
# Native Transducer Assembly for `redsHalted` (`CompiledHaltedAssembly`, D1)

Untrusted, proofs only (`Computational/Proofs/`). Combines the phase/chain/kernel theorems of
`HaltedCompNativeChain` with the semantic resampling, query-cap, and `ProbComp` joint-coupling
bridges of `HaltedCompiledInst` to establish:

1. **`CompiledHaltedKindForNative`** (`compiledHaltedKindForNative_of_holes`):
   the complete `w = 64`-satisfiable 1-stage `R_kind` native transducer interface consumed by
   `ModelAdvKLink`, proved from `HaltedKindNativeHoles` with zero additional hypotheses.
2. **`ModelSessLeafLink.CompiledHaltedPrefixForNative modelAdviceBudget`**
   (`compiledHaltedPrefixForNative_of_holes`):
   the complete `w = 64`-satisfiable 2-stage `R_pref k` native transducer family interface consumed
   by `ModelSessLeafLink`, proved from `HaltedPrefixNativeHolesPlus`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec LawfulBitCodec OracleRAMTransducer
  OracleRangeCodec RAMMacros RAMWidthOK RAMWordWindow ShortAnsAt TwoStageRAMTransducer
  ansBudgetSum eqOnAnsAt restrictAnsAt specAnsAt)
open _root_.MainSecurity.RAMBound (RAMKindBudget2 RAMTwoStageTotalTime ramTime)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery Primitives
  QueryBounded QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAnsBudget)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhClassifyTarget bhE2ECostBudget bhE2ECostBudgetByKindN
  bhKindCounts bhModelSmDefault bhTargetGameSpec keyIndReductionBudget stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessionGroupAndKemOK
  modelAdviceBudget modelStepCostMin mprimAnsBudget sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG kindWire modelDflt
  modelRAMTime modelRAMTimeByKind modelWireMin prefixStage1 prefixStage2 prefixWire)
open _root_.ReductionDsl (Iface Sig e2eKeyIndTargetIface)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit BhAnsWordWFSat
  bhAnsBudgetTight deqOnAnsAt deqOnAnsPred restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (HaltedKindNativeHoles
  HaltedPrefixNativeHoles KindChainWithin KindObsChain MidRelQPaused
  haltedKindNativeBaseTransducer haltedKindNativeTransducer haltedKindNative_chain_and_kernel
  haltedPrefixNativeTransducer haltedPrefixNative_chain_and_kernels mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst (haltedKindKernel_eqOnAnsAt
  haltedKindResamp_spec haltedPrefixKernel_qb_and_joint haltedPurePrefixRed2Sat_stateDflt
  simMPrimAdv_eq_sim)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPurePrefixRed2Sat
  nInst_succ_le_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn prefixLiftIface
  prefixWireBij stageOneModelImpl)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (CompiledHaltedPrefixForNative
  MPrimSessHonest RAMStage1ChainHaltsOrAbortByKind RAMStage1ChainHonestRespPred SessHonestAns
  modelSessChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)

/-! ## §1. Internal Query-Bound & `WireBij` Transport Helpers -/

section Helpers

private theorem wireBij_impl_to_ans {S₀ : Sig} {ιW ιX : Type} {W : OracleSpec ιW}
    {X : OracleSpec ιX} {J : Iface S₀ (unifSpec + W)} (B : WireBij W J)
    (implX : QueryImpl (unifSpec + W) (OracleComp X)) (A : AnsPred J)
    (h : ∀ g z a, a ∈ support (implX (.inr (B.toQ g z))) → A g z (B.ansBack g z a))
    (g : J.Tag) (z : (J.dom g).denote) (u : (unifSpec + W).Range (J.enc g z))
    (hu : u ∈ support (implX (J.enc g z))) :
    A g z (J.dec g z u) := by
  have go : ∀ (q0 : (unifSpec + W).Domain) (hq : q0 = .inr (B.toQ g z))
      (f : (unifSpec + W).Range q0 → (J.cod g).denote) (hf : HEq f (B.ansBack g z))
      (v : (unifSpec + W).Range q0),
      v ∈ support (implX q0) → A g z (f v) := by
    rintro _ rfl f hf v hv
    cases eq_of_heq hf
    exact h g z v hv
  exact go (J.enc g z) (B.enc_eq g z) (J.dec g z) (B.dec_heq g z) u hu

private theorem isQueryBoundP_or_add {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p₁ p₂ p : ι → Prop} [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p]
    (hsplit : ∀ t, p t → p₁ t ∨ p₂ t) {oa : OracleComp spec α} {n₁ n₂ : ℕ}
    (h₁ : oa.IsQueryBoundP p₁ n₁) (h₂ : oa.IsQueryBoundP p₂ n₂) :
    oa.IsQueryBoundP p (n₁ + n₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ with
  | pure _ => trivial
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂ ⊢
    refine ⟨?_, fun u => ?_⟩
    · by_cases hp : p t
      · rcases hsplit t hp with hp1 | hp2
        · exact Or.inr (by have := h₁.1.resolve_left (not_not.mpr hp1); omega)
        · exact Or.inr (by have := h₂.1.resolve_left (not_not.mpr hp2); omega)
      · exact Or.inl hp
    · have k₁ := h₁.2 u
      have k₂ := h₂.2 u
      by_cases hp : p t
      · rcases hsplit t hp with hp1 | hp2
        · have _hpos := h₁.1.resolve_left (not_not.mpr hp1)
          simp only [hp1, ite_true] at k₁
          have k₂' : (mx u).IsQueryBoundP p₂ n₂ := k₂.mono (by split <;> omega)
          have := ih u k₁ k₂'
          simp only [hp, ite_true]
          exact this.mono (by omega)
        · have _hpos := h₂.1.resolve_left (not_not.mpr hp2)
          simp only [hp2, ite_true] at k₂
          have k₁' : (mx u).IsQueryBoundP p₁ n₁ := k₁.mono (by split <;> omega)
          have := ih u k₁' k₂
          simp only [hp, ite_true]
          exact this.mono (by omega)
      · simp only [hp, ite_false]
        have k₁' : (mx u).IsQueryBoundP p₁ n₁ := k₁.mono (by split <;> omega)
        have k₂' : (mx u).IsQueryBoundP p₂ n₂ := k₂.mono (by split <;> omega)
        exact (ih u k₁' k₂').mono le_rfl

private theorem isRight_bound_of_bhTargetAdvPerInstanceBounded {S : Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + BhG S ℓ) Bool}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs) :
    IsQueryBoundP B_A (fun q => q.isRight = true)
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) := by
  have hB := targetAdvPerInstanceBounded_of_bh hBh
  rcases hB with ⟨_, _, _, hTot, _, _, hStart, hDr, _⟩
  refine isQueryBoundP_or_add
    (p₁ := fun q =>
      bhClassifyTarget (fun _ => true) (fun _ => false) (fun _ => false) q = true ∨
      bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
    (p₂ := fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
    (fun q hq => by
      rcases q with _ | ((_ | _) | ⟨_, _⟩)
      · exact absurd hq (by simp)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
    (isQueryBoundP_or_add (fun _ hq => hq) hTot hStart) hDr

private theorem allGameQueries_of_fit {S : Setup} {ℓ n : ℕ} {α : Type}
    (oa : OracleComp (unifSpec + BhG S ℓ) α) (h : AllGameQueriesFit n oa) :
    AllGameQueries (fun t => (BitCodec.encode t).length ≤ n) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
      rcases q with _ | _
      · simp only [AllGameQueriesFit, construct_query_bind] at h
        simp only [AllGameQueries, construct_query_bind]
        exact fun v => ih v (h v)
      · simp only [AllGameQueriesFit, construct_query_bind] at h
        simp only [AllGameQueries, construct_query_bind]
        exact ⟨h.1, fun v => ih v (h.2 v)⟩

end Helpers

/-! ## §2. 1-Stage `CompiledHaltedKindForNative` Assembly -/

section KindAssembly

/-- **Clean, `w = 64`-satisfiable compiled `redsHalted.kindRed` transducer interface
(`CompiledHaltedKindForNative`)**: matches `ModelAdvKLink.CompiledHaltedKindForNative` 1:1 over
`HaltedCompNativeChain.KindChainWithin` and `HaltedCompNativeChain.KindObsChain`. -/
@[expose] def CompiledHaltedKindForNative {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  SetupFits32 S →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P →
    SpqrOutBounded P →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n : ℕ),
    RAMWordWindow w →
    modelWireMin ≤ n →
    let nIO := sessionIOBound ℓ qep n
    RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO))
      nIO →
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let cnt := bhKindCounts b qStart qDR
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let b_ki := keyIndReductionBudget S qStart b
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    ∃ (R_kind : OracleRAMTransducer) (S_R T_R_exec c_R_exec W_R_exec : ℕ),
      R_kind.r ≤ 256 ∧
      R_kind.descBits ≤ 2 ^ 50 ∧
      S_R ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
      c_R_exec ≤ c_min ∧
      2 * T_R_exec + 12 * W_R_exec + 128 * c_R_exec ≤
        4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
      KindChainWithin (Pt := Pt) S ℓ w nIO qTot (cnt 0) (cnt 1) S_R T_R_exec c_R_exec W_R_exec
        R_kind ∧
      KindObsChain S ℓ MP w nIO qTot (cnt 0) (cnt 1) R_kind ∧
      ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
        BhTargetAdvPerInstanceBounded S B_A b qStart qs →
        AllGameQueriesFit nIO B_A →
        AllBhKiQueriesFit S ℓ n B_A →
        ∃ oa_resamp : OracleComp (unifSpec + keyIndSpec S) Bool,
          QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki ∧
          AllGameQueriesFit n oa_resamp ∧
          eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) oa_resamp
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (R_kind.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot)) ∧
          deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
            (Re.kindRed.eval (fun _ => B_A) ()) oa_resamp

/-- **1-Stage Master Assembly Theorem (`compiledHaltedKindForNative_of_holes`):**
assembles `HaltedCompNativeChain.haltedKindNative_chain_and_kernel`,
`HaltedCompiledInst.haltedKindResamp_spec`, and `HaltedCompiledInst.haltedKindKernel_eqOnAnsAt`
directly into `CompiledHaltedKindForNative S ℓ`. -/
theorem compiledHaltedKindForNative_of_holes {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hHoles :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P →
        SpqrOutBounded P →
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        modelWireMin ≤ n →
        RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n) →
        HaltedKindNativeHoles S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin b qStart qs) :
    CompiledHaltedKindForNative (Pt := Pt) S ℓ := by
  intro hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs
    w n hWin hnMin nIO hW qDR qInst qTot cnt c_min MP b_ki Re
  let H := hHoles hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess
    b qStart qs hqs w n hWin hnMin hW
  obtain ⟨hrLe, hDesc50, _, hSR, _, _, _, ⟨T_R_exec, c_R_exec, W_R_exec, hcExec, hBudExec, hChain⟩,
      hObs, hKernels⟩ :=
    haltedKindNative_chain_and_kernel S ℓ MP qep w n hWin b qStart qs hW H
  refine ⟨haltedKindNativeTransducer S ℓ MP qep w n hWin b qStart qs H,
    H.S_R, T_R_exec, c_R_exec, W_R_exec, hrLe, hDesc50, hSR, hcExec, hBudExec, hChain, hObs, ?_⟩
  intro B_A hBh hFit hFitKi
  have hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2) :=
    nInst_succ_le_two_pow_of_ramWidthOK hWin hW
  have hQBRight : IsQueryBoundP B_A (fun q => q.isRight = true) qTot :=
    isRight_bound_of_bhTargetAdvPerInstanceBounded hBh
  obtain ⟨hQB, hFitRs, hDeq⟩ :=
    haltedKindResamp_spec (Pt := Pt) S ℓ hS P C K qep decT encT b qStart qs w n
      (hwPos hWin) hnMin B_A hBh hFitKi
  let MP_args := mpArgsOfBundle MP
  let B_bij := compKindBij S ℓ Pt MP_args w (hwPos hWin)
  have himpl :
      ∀ g z u,
        u ∈ support ((restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ
            MP_args.sim (keyIndSpec S))
          ((compKindIface S ℓ Pt MP_args w (hwPos hWin)).enc g z)) →
          H.A g z ((compKindIface S ℓ Pt MP_args w (hwPos hWin)).dec g z u) := by
    refine wireBij_impl_to_ans B_bij
      (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ MP_args.sim (keyIndSpec S))
      H.A fun g z a ha => ?_
    dsimp only [MP_args, mpArgsOfBundle] at ha
    rw [← simMPrimAdv_eq_sim MP (keyIndSpec S)] at ha
    exact H.honest_to_A g z a ha
  have hEqOn :=
    haltedKindKernel_eqOnAnsAt S ℓ MP qep w hWin b qStart qs hwInst
      (haltedKindNativeBaseTransducer S ℓ MP qep w n hWin b qStart qs H)
      H.A himpl B_A ((hKernels B_A hFit).2.2 hQBRight).1
  exact ⟨(reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w (hwPos hWin))
      Re.kindRed).eval (fun _ => B_A) (),
    hQB, hFitRs, hEqOn, hDeq⟩

end KindAssembly

/-! ## §3. 2-Stage `CompiledHaltedPrefixForNative` Assembly -/

section PrefixAssembly

/-- Complete 2-stage holes package pairing `HaltedPrefixNativeHoles` with the 3 `AnsPred`
conditions (`modelDflt`, `stageOneModelImpl`, and `SessHonestAns ∘ₛ MP_args.sim`) required by
`HaltedCompiledInst.haltedPrefixKernel_qb_and_joint` (`MPrimSessHonest` is derived automatically
from `holes.honest_to_A`). -/
structure HaltedPrefixNativeHolesPlus {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) where
  holes : HaltedPrefixNativeHoles S ℓ MP_args qep w n hWin b qStart qs k
  A_dflt :
    let J := prefixLiftIface ℓ Pt MP_args w (hwPos hWin)
    ∀ g z, holes.A g z (J.dec g z (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault (J.enc g z)))
  A_stage1 :
    let J := prefixLiftIface ℓ Pt MP_args w (hwPos hWin)
    ∀ g z u, u ∈ support (stageOneModelImpl MP_args (J.enc g z)) → holes.A g z (J.dec g z u)
  A_simHonest :
    let J := prefixLiftIface ℓ Pt MP_args w (hwPos hWin)
    ∀ g z u,
      u ∈ support ((restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) ∘ₛ MP_args.sim (SessG ℓ))
        (J.enc g z)) →
        holes.A g z (J.dec g z u)

/-- **2-Stage Master Assembly Theorem (`compiledHaltedPrefixForNative_of_holes`):**
assembles `HaltedCompNativeChain.haltedPrefixNative_chain_and_kernels` and
`HaltedCompiledInst.haltedPrefixKernel_qb_and_joint` directly into
`ModelSessLeafLink.CompiledHaltedPrefixForNative modelAdviceBudget S ℓ`. -/
theorem compiledHaltedPrefixForNative_of_holes {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hHoles :
      LawfulBitCodec Pt →
      (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P →
        SpqrOutBounded P →
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        modelWireMin ≤ n →
        RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n) →
      ∀ k < qStart,
        HaltedPrefixNativeHolesPlus S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
          b qStart qs k) :
    CompiledHaltedPrefixForNative (Pt := Pt) (2 ^ 58) S ℓ := by
  intro hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs
    w n hWin hnMin nAns nIO hW qDR qInst qTot counts c MP_args ansChal Re k hk
  let HP := hHoles hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess
    b qStart qs hqs w n hWin hnMin hW k hk
  let H := HP.holes
  obtain ⟨hDesc50, hAdvB, hrLe, hSR, h3Unif, h3Split, hPreLe, hPostLe, hTotTime, hKB2,
      hChainHalt, hChainHonest, hK1, hK2_both⟩ :=
    haltedPrefixNative_chain_and_kernels S ℓ MP_args qep w n hWin b qStart qs hk hW H
  have hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2) :=
    nInst_succ_le_two_pow_of_ramWidthOK hWin hW
  let B_bij := prefixWireBij ℓ Pt MP_args w (hwPos hWin)
  have hAHonest :
      let J := prefixLiftIface ℓ Pt MP_args w (hwPos hWin)
      ∀ g z u,
        u ∈ support (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)
          (J.enc g z)) →
          H.A g z (J.dec g z u) := by
    refine wireBij_impl_to_ans B_bij
      (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)) H.A
      fun g z a ha => ?_
    simp only [restrictAnsPred, support_map, Set.mem_image] at ha
    obtain ⟨⟨a', ha'⟩, _, rfl⟩ := ha
    exact H.honest_to_A g z a' ha'
  let Rp := haltedPurePrefixRed2Sat S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k
  let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
  let RelM := MidRelQPaused Rp Q_in H.PausedT
    (fun snap s => H.Inv2 qTot snap s ∧ H.Reach2 qTot s)
    (fun snap pv s => H.InvP snap pv s ∧ H.ReachP pv s)
  obtain ⟨hQB, hJoint⟩ :=
    haltedPrefixKernel_qb_and_joint S ℓ MP_args qep w n hWin b qStart qs hk hwInst
      (haltedPrefixNativeTransducer S ℓ MP_args qep w n hWin b qStart qs k H)
      Rp rfl (haltedPurePrefixRed2Sat_stateDflt S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k)
      H.A RelM HP.A_dflt HP.A_stage1 hAHonest HP.A_simHonest
      (fun oa _ hFit => hK1 (fun _ => oa) (fun _ => allGameQueries_of_fit oa hFit))
      (fun mid m hm flip => (hK2_both mid m hm flip).2)
  exact ⟨haltedPrefixNativeTransducer S ℓ MP_args qep w n hWin b qStart qs k H,
    hDesc50, hAdvB, hrLe,
    ⟨H.S_R, modelRAMTime S ℓ qep b qStart qs nIO, modelRAMTimeByKind S ℓ qep b qStart qs nIO,
      H.qInit, H.qCD, H.qRes, H.qFin, H.qPreK, H.qPostK,
      hSR, h3Unif, h3Split, hPreLe, hPostLe, hTotTime, hKB2, hChainHalt⟩,
    hChainHonest, hQB, hJoint⟩

end PrefixAssembly

end Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly
