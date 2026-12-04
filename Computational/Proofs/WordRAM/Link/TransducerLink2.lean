/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Proofs.IntermediateSpecs.MainSecurity.RAMNative
public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Specifications.Pqxdh.Security.NativeCodecs -- proof-setup: allow-public-import KemShCr, AeadIndCpa, BitCodec primSpec
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import ShortAnsNonempty, ProgAt, ramExec
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import linkRegs, CapMode, ModeSpec, relocProg
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics
import Computational.Proofs.WordRAM.Link.AutoLinkNativeBitLoop

/-!
# Generic Two-Stage Native Word-RAM Transducer Linker (`TransducerLink2`)

Untrusted, proofs only (`0` `ReductionDsl` imports). Links any bounded `TwoStageRAMTransducer` `R`
with a native external game adversary (`GameAdvRAMWithinAt` / `GameAdvRAMWithin`) into a native
two-stage assumption adversary `(p₁, p₂)` (`State := RAMSnapshot r`, `enc := id`) satisfying
`TargetRAMWithin2`, syntactic per-class `IsQueryBoundP` on both stages (for **all** intermediate
snapshots `st : RAMSnapshot r`), and coupled simulation equivalence (`eqOnAnsLe` / game equality)
on `KemShCr`, `AeadIndCpa`, and `KemShCrMPrim`.

## Architecture

1. **Pure `OracleComp` coupling (`CoupPure`) & query-scoped `ShortAns` transport
   (`AllQueriesShortUnder`)**:
   * Couples Stage-1 executions on `OracleComp (unifSpec + specAnsLe W n)` without `OptionT` or
     `Inhabited` side conditions, and transports coupled/equal runs to any `ProbComp` challenger
     `impl` whose answers on queries *actually emitted* along `ShortAns W n` paths satisfy
     `ShortAns W n` (`coupPure_simulateQ_of_ansLe`, `simulateQ_bind_eq_of_coup_ansLe_short`).
     Using query-scoped `AllQueriesShortUnder` rather than unguarded `AnswersFitLe` keeps the
     hypothesis satisfiable on variable-length echo primitives such as `aeadEnc`.
2. **Free-monad inversion of `restrictAnsLe` & `oa` → `evalOracleRAM p_A` transfer (`MidEqOnAnsLe`)**:
   * Transfers `(R.eval1Kernel … (fun _ => oa), R.eval2Kernel …)` across `eqOnAnsLe G n
     (evalOracleRAM … p_A … ()) oa` and `AllQueriesFit n oa` to concrete machine runs of `p_A`,
     via `MidEqOnAnsLe` on `RAMTransducerMid`.
3. **Self-contained `capQ_eq_self`**: strips external `capQ` / `capQ₀` wrappers from Form-1
   transducer stages once `IsQueryBoundP` holds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.TransducerLink2

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec Fits RAMBinOp RAMCond RAMInstr RAMData RAMCfg
  RAMStep capDec capImpl capQ RAMMacros RAMProgram RAMSnapshot WireCodec GameWireCodec
  TwoStageWireSpec RAMTransducerMid TwoStageRAMTransducer stepFuel natToBits bitsToNat natFieldBits
  ramInstrBits ramProgramBits wordsFor packBits wordBits unpackWords writeWords ramStep
  ramInstrPreCost ramStepWithin ramRunWithin ramLoad ramRunPhase evalRAMPhase supportAnsLe
  runRAMHandleLoop runRAMStage1Loop evalOracleRAM ShortAns ShortAnsAt ansBudgetSum specAnsLe
  specAnsAt restrictAnsLe restrictAnsAt supportAnsAt eqOnAnsLe eqOnAnsAt AllQueriesFit
  ramQueryPreOK ramRunHalts ramRunHaltsAt RAMPhaseHaltsStep RAMPhaseHaltsStepAt RAMComputesWithin
  RAMComputesWithinAt ramCanonQueriesWhere ramCanonQueriesAt ramCanonQueries
  RAMPhaseCanonQueriesWhere RAMPhaseCanonQueriesAt RAMPhaseCanonQueries
  RAMComputesWithinCanonWhere GameAdvRAMWithin GameAdvRAMWithinAns GameAdvRAMWithinAt
  TargetRAMWithin TargetRAMWithin2 decodeOrDefault ramLinkFactor ramComposeD linkOverhead)
open _root_.MainSecurity.RAMBound (AnswersFitLe)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_lt_two_pow)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ShortAnsNonempty
  supportAnsLe_eq_support_restrictAnsLe supportAnsLe_nonempty ProgAt ramExec ramExec_step
  ramExec_det_next natToBits_length_le natToBits_length_mono natFieldBits_le_of_lt_pow
  binTreeAux binTreeAux_length_le binTreeAux_exec)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight
  ramExec_straight_jump ramExec_straight_branch_true straightData straightTouched
  straightData_regs_of_not_mem straightData_mem_of_no_store)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics (regUpdate_self regUpdate_of_ne)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeBitLoop (bitCopyLoopCode bitCopyLoop_exec)

/-! ## 1. Pure `OracleComp` coupling (`CoupPure`) -/

section CoupPure

/-- Exact coupling of two `OracleComp spec` computations with relation `Rel` on the joint support. -/
@[expose] def CoupPure {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (Rel : α → β → Prop) (x : OracleComp spec α) (y : OracleComp spec β) : Prop :=
  ∃ J : OracleComp spec (α × β),
    Prod.fst <$> J = x ∧ Prod.snd <$> J = y ∧ ∀ p ∈ support J, Rel p.1 p.2

theorem CoupPure.pure {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {Rel : α → β → Prop} {a : α} {b : β} (h : Rel a b) :
    CoupPure (spec := spec) Rel (pure a) (pure b) :=
  ⟨Pure.pure (a, b), by simp, by simp, by simpa using h⟩

theorem CoupPure.refl {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (x : OracleComp spec α) :
    CoupPure (· = ·) x x :=
  ⟨(fun a => (a, a)) <$> x, by simp [Functor.map_map], by simp [Functor.map_map], by
    intro p hp
    rw [support_map, Set.mem_image] at hp
    obtain ⟨a, -, rfl⟩ := hp
    rfl⟩

theorem CoupPure.refl_mem {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (x : OracleComp spec α) :
    CoupPure (fun a b => a = b ∧ a ∈ support x) x x :=
  ⟨(fun a => (a, a)) <$> x, by simp [Functor.map_map], by simp [Functor.map_map], by
    intro p hp
    rw [support_map, Set.mem_image] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    exact ⟨rfl, ha⟩⟩

theorem CoupPure.of_eq {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {x y : OracleComp spec α} (h : x = y) : CoupPure (· = ·) x y :=
  h ▸ CoupPure.refl x

theorem CoupPure.eq {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} {x y : OracleComp spec α}
    (h : CoupPure (· = ·) x y) : x = y := by
  obtain ⟨J, rfl, rfl, hEq⟩ := h
  simp only [map_eq_bind_pure_comp]
  refine OracleComp.bind_congr_of_forall_mem_support J fun p hp => ?_
  simp [Function.comp, hEq p hp]

theorem CoupPure.mono {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {R₁ R₂ : α → β → Prop} {x : OracleComp spec α} {y : OracleComp spec β}
    (h : CoupPure R₁ x y) (himp : ∀ a b, R₁ a b → R₂ a b) : CoupPure R₂ x y := by
  obtain ⟨J, h1, h2, hR⟩ := h
  exact ⟨J, h1, h2, fun p hp => himp p.1 p.2 (hR p hp)⟩

theorem CoupPure.symm {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {Rel : α → β → Prop} {x : OracleComp spec α} {y : OracleComp spec β}
    (h : CoupPure Rel x y) : CoupPure (fun b a => Rel a b) y x := by
  obtain ⟨J, h1, h2, hR⟩ := h
  refine ⟨Prod.swap <$> J, ?_, ?_, ?_⟩
  · simp [Functor.map_map, h2]
  · simp [Functor.map_map, h1]
  · intro p hp
    rw [support_map, Set.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hR q hq

theorem CoupPure.map {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β α' β' : Type}
    {Rel : α → β → Prop} {Rel' : α' → β' → Prop}
    {x : OracleComp spec α} {y : OracleComp spec β}
    (f : α → α') (g : β → β')
    (h : CoupPure Rel x y) (hfg : ∀ a b, Rel a b → Rel' (f a) (g b)) :
    CoupPure Rel' (f <$> x) (g <$> y) := by
  obtain ⟨J, rfl, rfl, hR⟩ := h
  refine ⟨Prod.map f g <$> J, ?_, ?_, ?_⟩
  · simp [Functor.map_map]
  · simp [Functor.map_map]
  · intro p hp
    rw [support_map, Set.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hfg q.1 q.2 (hR q hq)

/-- Support-indexed monadic bind constructed directly by `OracleComp.construct` (no `Inhabited`). -/
private noncomputable def bindOnSupport {ι : Type} {spec : OracleSpec.{0, 0} ι} {α γ : Type}
    (J : OracleComp spec α) {P : α → Prop}
    (k : (a : α) → P a → OracleComp spec γ) :
    (∀ a ∈ support J, P a) → OracleComp spec γ :=
  OracleComp.construct
    (C := fun J' => (∀ a ∈ support J', P a) → OracleComp spec γ)
    (fun a h => k a (h a (by simp)))
    (fun t _ rec h =>
      (OracleSpec.query (spec := spec) t : OracleComp spec (spec.Range t)) >>= fun u =>
        rec u (fun a ha => h a (by
          rw [mem_support_bind_iff]
          exact ⟨u, by simp, ha⟩)))
    J

private theorem map_bindOnSupport_eq {ι : Type} {spec : OracleSpec.{0, 0} ι} {α γ δ : Type}
    (J : OracleComp spec α) {P : α → Prop}
    (k : (a : α) → P a → OracleComp spec γ)
    (pr : γ → δ) (f : α → OracleComp spec δ)
    (hpr : ∀ a (ha : P a), pr <$> k a ha = f a) :
    ∀ (h : ∀ a ∈ support J, P a), pr <$> bindOnSupport J k h = J >>= f := by
  induction J using OracleComp.inductionOn with
  | pure a =>
      intro h
      change pr <$> k a _ = pure a >>= f
      rw [pure_bind]
      exact hpr a _
  | query_bind t mx ih =>
      intro h
      change pr <$> ((OracleSpec.query (spec := spec) t : OracleComp spec (spec.Range t)) >>=
        fun u => bindOnSupport (mx u) k _) = (query t >>= mx) >>= f
      rw [map_bind, bind_assoc]
      refine bind_congr fun u => ih u _

private theorem mem_support_bindOnSupport {ι : Type} {spec : OracleSpec.{0, 0} ι} {α γ : Type}
    (J : OracleComp spec α) {P : α → Prop}
    (k : (a : α) → P a → OracleComp spec γ) :
    ∀ (h : ∀ a ∈ support J, P a) {z : γ},
      z ∈ support (bindOnSupport J k h) →
      ∃ (a : α) (ha : P a), a ∈ support J ∧ z ∈ support (k a ha) := by
  induction J using OracleComp.inductionOn with
  | pure a =>
      intro h z hz
      exact ⟨a, h a (by simp), by simp, hz⟩
  | query_bind t mx ih =>
      intro h z hz
      change z ∈ support ((OracleSpec.query (spec := spec) t : OracleComp spec (spec.Range t)) >>=
        fun u => bindOnSupport (mx u) k _) at hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨u, -, hzu⟩ := hz
      obtain ⟨a, haP, haJ, hzk⟩ := ih u _ hzu
      refine ⟨a, haP, ?_, hzk⟩
      rw [mem_support_bind_iff]
      exact ⟨u, by simp, haJ⟩

theorem CoupPure.bind {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β α' β' : Type}
    {Rel : α → β → Prop} {Rel' : α' → β' → Prop}
    {x : OracleComp spec α} {y : OracleComp spec β}
    {f : α → OracleComp spec α'} {g : β → OracleComp spec β'}
    (hxy : CoupPure Rel x y)
    (hfg : ∀ a b, Rel a b → CoupPure Rel' (f a) (g b)) :
    CoupPure Rel' (x >>= f) (y >>= g) := by
  classical
  obtain ⟨J, rfl, rfl, hJR⟩ := hxy
  let k : (p : α × β) → Rel p.1 p.2 → OracleComp spec (α' × β') :=
    fun p hp => (hfg p.1 p.2 hp).choose
  refine ⟨bindOnSupport J k hJR, ?_, ?_, ?_⟩
  · rw [bind_map_left]
    exact map_bindOnSupport_eq J k Prod.fst (fun p => f p.1)
      (fun p hp => (hfg p.1 p.2 hp).choose_spec.1) hJR
  · rw [bind_map_left]
    exact map_bindOnSupport_eq J k Prod.snd (fun p => g p.2)
      (fun p hp => (hfg p.1 p.2 hp).choose_spec.2.1) hJR
  · intro z hz
    obtain ⟨p, hpR, -, hzk⟩ := mem_support_bindOnSupport J k hJR hz
    exact (hfg p.1 p.2 hpR).choose_spec.2.2 z hzk

theorem CoupPure.query_inl {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {Rel : α → β → Prop} (u : ℕ)
    (k₁ : unifSpec.Range u → OracleComp (unifSpec + spec) α)
    (k₂ : unifSpec.Range u → OracleComp (unifSpec + spec) β)
    (hk : ∀ r, CoupPure Rel (k₁ r) (k₂ r)) :
    CoupPure Rel
      ((OracleSpec.query (spec := unifSpec + spec) (.inl u) :
        OracleComp (unifSpec + spec) (unifSpec.Range u)) >>= k₁)
      ((OracleSpec.query (spec := unifSpec + spec) (.inl u) :
        OracleComp (unifSpec + spec) (unifSpec.Range u)) >>= k₂) := by
  refine CoupPure.bind
    (CoupPure.refl (OracleSpec.query (spec := unifSpec + spec) (.inl u) :
      OracleComp (unifSpec + spec) (unifSpec.Range u))) ?_
  intro r₁ r₂ hEq
  subst hEq
  exact hk r₁

end CoupPure

/-! ## 2. Per-query `ShortAnsAt` / `eqOnAnsAt` & challenger simulation transport -/

section ShortTransport

theorem eqOnAnsAt.refl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    eqOnAnsAt (spec := spec) ansBudget oa oa := rfl

theorem eqOnAnsAt.symm {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    (h : eqOnAnsAt (spec := spec) ansBudget oa₁ oa₂) :
    eqOnAnsAt (spec := spec) ansBudget oa₂ oa₁ := Eq.symm h

theorem eqOnAnsAt.trans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type} {oa₁ oa₂ oa₃ : OracleComp (unifSpec + spec) α}
    (h₁ : eqOnAnsAt (spec := spec) ansBudget oa₁ oa₂)
    (h₂ : eqOnAnsAt (spec := spec) ansBudget oa₂ oa₃) :
    eqOnAnsAt (spec := spec) ansBudget oa₁ oa₃ := Eq.trans h₁ h₂

theorem eqOnAnsAt.bind {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α β : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    {f₁ f₂ : α → OracleComp (unifSpec + spec) β}
    (h : eqOnAnsAt (spec := spec) ansBudget oa₁ oa₂)
    (hf : ∀ a ∈ supportAnsAt (spec := spec) ansBudget oa₁,
      eqOnAnsAt (spec := spec) ansBudget (f₁ a) (f₂ a)) :
    eqOnAnsAt (spec := spec) ansBudget (oa₁ >>= f₁) (oa₂ >>= f₂) := by
  unfold eqOnAnsAt at h ⊢
  rw [simulateQ_bind, simulateQ_bind, ← h]
  exact OracleComp.bind_congr_of_forall_mem_support _ hf

/-- Stateless per-query answer-length fit (`NonVacuityWitness.AnswersFitAt`). -/
@[expose] def AnswersFitAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (impl : QueryImpl spec ProbComp) : Prop :=
  ∀ (q : spec.Domain) (a : spec.Range q), a ∈ support (impl q) → ShortAnsAt spec ansBudget q a

/-- Along all `ShortAnsAt W ansBudget` paths of `X`, every emitted `W`-query `wq` has all outputs of
`impl wq` within `ShortAnsAt W ansBudget wq`. -/
@[expose] def AllQueriesShortUnderAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp) {α : Type}
    (X : OracleComp (unifSpec + W) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr wq =>
          (∀ a ∈ support (impl wq), ShortAnsAt W ansBudget wq a) ∧
          ∀ a, ShortAnsAt W ansBudget wq a → r a)
    X

/-- Tree-level version of `AllQueriesShortUnderAt` on `OracleComp (unifSpec + specAnsAt W ansBudget)`. -/
@[expose] def AllQueriesShortTreeAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp) {α : Type}
    (T : OracleComp (unifSpec + specAnsAt W ansBudget) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr wq =>
          (∀ a ∈ support (impl wq), ShortAnsAt W ansBudget wq a) ∧
          ∀ u : (specAnsAt W ansBudget).Range wq, r u)
    T

theorem allQueriesShortTreeAt_simulateQ_iff {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp) {α : Type}
    (X : OracleComp (unifSpec + W) α) :
    AllQueriesShortTreeAt ansBudget impl (simulateQ (restrictAnsAt ansBudget) X) ↔
      AllQueriesShortUnderAt ansBudget impl X := by
  induction X using OracleComp.inductionOn with
  | pure x => simp [AllQueriesShortTreeAt, AllQueriesShortUnderAt]
  | query_bind t mx ih =>
      rcases t with u | wq
      · change (∀ r : unifSpec.Range u,
            AllQueriesShortTreeAt ansBudget impl (simulateQ (restrictAnsAt ansBudget) (mx r))) ↔
          ∀ r : unifSpec.Range u, AllQueriesShortUnderAt ansBudget impl (mx r)
        exact forall_congr' fun r => ih r
      · rw [simulateQ_bind]
        change AllQueriesShortTreeAt ansBudget impl
            ((Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt W ansBudget) (.inr wq) :
              OracleComp (unifSpec + specAnsAt W ansBudget) ((specAnsAt W ansBudget).Range wq))) >>=
              fun r => simulateQ (restrictAnsAt ansBudget) (mx r)) ↔
          (∀ a ∈ support (impl wq), ShortAnsAt W ansBudget wq a) ∧
          ∀ a, ShortAnsAt W ansBudget wq a → AllQueriesShortUnderAt ansBudget impl (mx a)
        rw [bind_map_left]
        change ((∀ a ∈ support (impl wq), ShortAnsAt W ansBudget wq a) ∧
            ∀ u : { a : W.Range wq // ShortAnsAt W ansBudget wq a },
              AllQueriesShortTreeAt ansBudget impl
                (simulateQ (restrictAnsAt ansBudget) (mx u.1))) ↔ _
        simp only [Subtype.forall, ih]

theorem allQueriesShortTreeAt_map_iff {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp) {α β : Type} (f : α → β)
    (T : OracleComp (unifSpec + specAnsAt W ansBudget) α) :
    AllQueriesShortTreeAt ansBudget impl (f <$> T) ↔ AllQueriesShortTreeAt ansBudget impl T := by
  induction T using OracleComp.inductionOn with
  | pure x => simp [map_pure, AllQueriesShortTreeAt]
  | query_bind t mx ih =>
      rw [map_bind]
      rcases t with u | wq
      · change (∀ r, AllQueriesShortTreeAt ansBudget impl (f <$> mx r)) ↔
            ∀ r, AllQueriesShortTreeAt ansBudget impl (mx r)
        exact forall_congr' fun r => ih r
      · change ((∀ a ∈ support (impl wq), ShortAnsAt W ansBudget wq a) ∧
            ∀ u, AllQueriesShortTreeAt ansBudget impl (f <$> mx u)) ↔
          ((∀ a ∈ support (impl wq), ShortAnsAt W ansBudget wq a) ∧
            ∀ u, AllQueriesShortTreeAt ansBudget impl (mx u))
        exact and_congr Iff.rfl (forall_congr' fun u => ih u)

theorem allQueriesShortUnderAt_of_answersFitAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansBudget : W.Domain → ℕ} {impl : QueryImpl W ProbComp} (hFit : AnswersFitAt ansBudget impl)
    {α : Type} (X : OracleComp (unifSpec + W) α) :
    AllQueriesShortUnderAt ansBudget impl X := by
  induction X using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t mx ih =>
      rcases t with u | wq
      · exact fun r => ih r
      · exact ⟨fun a ha => hFit wq a ha, fun a _ => ih a⟩

private noncomputable def attachShortSupportAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansBudget : W.Domain → ℕ} {wq : W.Domain} (P : ProbComp (W.Range wq))
    (h : ∀ a ∈ support P, ShortAnsAt W ansBudget wq a) :
    ProbComp { a : W.Range wq // ShortAnsAt W ansBudget wq a } :=
  bindOnSupport P (fun a ha => pure ⟨a, ha⟩) h

private theorem map_val_attachShortSupportAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansBudget : W.Domain → ℕ} {wq : W.Domain} (P : ProbComp (W.Range wq))
    (h : ∀ a ∈ support P, ShortAnsAt W ansBudget wq a) :
    Subtype.val <$> attachShortSupportAt P h = P :=
  (map_bindOnSupport_eq P
    (fun a (ha : ShortAnsAt W ansBudget wq a) => pure (⟨a, ha⟩ : { a // ShortAnsAt W ansBudget wq a }))
    Subtype.val pure (fun a _ => by simp) h).trans (bind_pure P)

/-- Evaluate `T : OracleComp (unifSpec + specAnsAt W ansBudget) α` into `ProbComp α`. -/
private noncomputable def evalShortTreeAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp) {α : Type}
    (T : OracleComp (unifSpec + specAnsAt W ansBudget) α) :
    AllQueriesShortTreeAt ansBudget impl T → ProbComp α :=
  OracleComp.construct
    (C := fun T' => AllQueriesShortTreeAt ansBudget impl T' → ProbComp α)
    (fun a _ => pure a)
    (fun q _ rec h => match q with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec) u : ProbComp (unifSpec.Range u)) >>=
            fun r => rec r (h r)
      | .inr wq =>
          attachShortSupportAt (impl wq) h.1 >>= fun u => rec u (h.2 u))
    T

private theorem evalShortTreeAt_map {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp) {α β : Type} (f : α → β)
    (T : OracleComp (unifSpec + specAnsAt W ansBudget) α)
    (hT : AllQueriesShortTreeAt ansBudget impl T) :
    f <$> evalShortTreeAt ansBudget impl T hT =
      evalShortTreeAt ansBudget impl (f <$> T)
        ((allQueriesShortTreeAt_map_iff ansBudget impl f T).2 hT) := by
  induction T using OracleComp.inductionOn with
  | pure a =>
      have hCon : ∀ (T₁ T₂ : OracleComp (unifSpec + specAnsAt W ansBudget) β) (hEq : T₁ = T₂)
          (h₁ : AllQueriesShortTreeAt ansBudget impl T₁)
          (h₂ : AllQueriesShortTreeAt ansBudget impl T₂),
          evalShortTreeAt ansBudget impl T₁ h₁ = evalShortTreeAt ansBudget impl T₂ h₂ := by
        intro _ _ hEq _ _; subst hEq; rfl
      exact (map_pure f a).trans
        (hCon (pure (f a)) (f <$> pure a) (map_pure f a).symm trivial _)
  | query_bind t mx ih =>
      rcases t with u | wq
      · change f <$> ((OracleSpec.query (spec := unifSpec) u : ProbComp (unifSpec.Range u)) >>=
            fun r => evalShortTreeAt ansBudget impl (mx r) (hT r)) = _
        rw [map_bind]
        refine bind_congr fun r => ih r (hT r)
      · change f <$> (attachShortSupportAt (impl wq) hT.1 >>=
            fun u => evalShortTreeAt ansBudget impl (mx u) (hT.2 u)) = _
        rw [map_bind]
        refine bind_congr fun u => ih u (hT.2 u)

private theorem mem_support_evalShortTreeAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp) {α : Type}
    (T : OracleComp (unifSpec + specAnsAt W ansBudget) α) :
    ∀ (hT : AllQueriesShortTreeAt ansBudget impl T) {z : α},
      z ∈ support (evalShortTreeAt ansBudget impl T hT) → z ∈ support T := by
  induction T using OracleComp.inductionOn with
  | pure a =>
      intro _ z hz
      simpa [evalShortTreeAt] using hz
  | query_bind t mx ih =>
      intro hT z hz
      rcases t with u | wq
      · change z ∈ support ((OracleSpec.query (spec := unifSpec) u : ProbComp (unifSpec.Range u)) >>=
            fun r => evalShortTreeAt ansBudget impl (mx r) (hT r)) at hz
        rw [mem_support_bind_iff] at hz
        obtain ⟨r, -, hzr⟩ := hz
        rw [mem_support_bind_iff]
        exact ⟨r, by simp, ih r (hT r) hzr⟩
      · change z ∈ support (attachShortSupportAt (impl wq) hT.1 >>=
            fun u => evalShortTreeAt ansBudget impl (mx u) (hT.2 u)) at hz
        rw [mem_support_bind_iff] at hz
        obtain ⟨u, -, hzu⟩ := hz
        rw [mem_support_bind_iff]
        exact ⟨u, by simp, ih u (hT.2 u) hzu⟩

private theorem evalShortTreeAt_simulateQ_eq {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBudget : W.Domain → ℕ) (impl : QueryImpl W ProbComp) {α : Type}
    (X : OracleComp (unifSpec + W) α)
    (hX : AllQueriesShortUnderAt ansBudget impl X) :
    evalShortTreeAt ansBudget impl (simulateQ (restrictAnsAt ansBudget) X)
      ((allQueriesShortTreeAt_simulateQ_iff ansBudget impl X).2 hX) =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) X := by
  induction X using OracleComp.inductionOn with
  | pure a => simp [evalShortTreeAt]
  | query_bind t mx ih =>
      have hEval : ∀ (T₁ T₂ : OracleComp (unifSpec + specAnsAt W ansBudget) α) (hEq : T₁ = T₂)
          (h₁ : AllQueriesShortTreeAt ansBudget impl T₁)
          (h₂ : AllQueriesShortTreeAt ansBudget impl T₂),
          evalShortTreeAt ansBudget impl T₁ h₁ = evalShortTreeAt ansBudget impl T₂ h₂ := by
        intro T₁ T₂ hEq h₁ h₂; subst hEq; rfl
      rcases t with u | wq
      · have hSim : simulateQ (restrictAnsAt ansBudget)
            (liftM ((unifSpec + W).query (Sum.inl u)) >>= mx) =
            (OracleSpec.query (spec := unifSpec + specAnsAt W ansBudget) (.inl u) :
              OracleComp (unifSpec + specAnsAt W ansBudget) (unifSpec.Range u)) >>=
              fun r => simulateQ (restrictAnsAt ansBudget) (mx r) := by
          rw [simulateQ_bind, simulateQ_spec_query]; rfl
        refine (hEval _ _ hSim _
          (fun r => (allQueriesShortTreeAt_simulateQ_iff ansBudget impl (mx r)).2 (hX r))).trans ?_
        conv_rhs => rw [simulateQ_bind]
        have hL : simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl)
            (liftM ((unifSpec + W).query (Sum.inl u))) =
            (OracleSpec.query (spec := unifSpec) u : ProbComp (unifSpec.Range u)) := by
          simp
        rw [hL]
        change ((OracleSpec.query (spec := unifSpec) u : ProbComp (unifSpec.Range u)) >>=
            fun r => evalShortTreeAt ansBudget impl (simulateQ (restrictAnsAt ansBudget) (mx r)) _) = _
        refine bind_congr fun r => ih r (hX r)
      · have hSim : simulateQ (restrictAnsAt ansBudget)
            (liftM ((unifSpec + W).query (Sum.inr wq)) >>= mx) =
            (OracleSpec.query (spec := unifSpec + specAnsAt W ansBudget) (.inr wq) :
              OracleComp (unifSpec + specAnsAt W ansBudget) ((specAnsAt W ansBudget).Range wq)) >>=
              fun u => simulateQ (restrictAnsAt ansBudget) (mx u.1) := by
          rw [simulateQ_bind, simulateQ_spec_query]
          change (Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt W ansBudget) (.inr wq) :
            OracleComp (unifSpec + specAnsAt W ansBudget) ((specAnsAt W ansBudget).Range wq))) >>= _ = _
          rw [map_eq_bind_pure_comp, bind_assoc]
          simp only [Function.comp, pure_bind]
          rfl
        refine (hEval _ _ hSim _ ⟨hX.1,
          fun u => (allQueriesShortTreeAt_simulateQ_iff ansBudget impl (mx u.1)).2
            (hX.2 u.1 u.2)⟩).trans ?_
        have hR : simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl)
            (liftM ((unifSpec + W).query (Sum.inr wq))) = impl wq := by
          simp
        have hR' : (impl wq >>= fun u =>
            simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) (mx u)) =
            (attachShortSupportAt (impl wq) hX.1 >>= fun u =>
              simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) (mx u.1)) := by
          conv_lhs => rw [← map_val_attachShortSupportAt (impl wq) hX.1]
          rw [map_eq_bind_pure_comp, bind_assoc]
          simp only [Function.comp, pure_bind]
        change (attachShortSupportAt (impl wq) hX.1 >>= fun u =>
            evalShortTreeAt ansBudget impl (simulateQ (restrictAnsAt ansBudget) (mx u.1)) _) = _
        have hBind : (attachShortSupportAt (impl wq) hX.1 >>= fun u =>
            evalShortTreeAt ansBudget impl (simulateQ (restrictAnsAt ansBudget) (mx u.1))
              ((allQueriesShortTreeAt_simulateQ_iff ansBudget impl (mx u.1)).2 (hX.2 u.1 u.2))) =
            (attachShortSupportAt (impl wq) hX.1 >>= fun u =>
              simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) (mx u.1)) :=
          bind_congr fun u => ih u.1 (hX.2 u.1 u.2)
        refine hBind.trans ?_
        rw [simulateQ_bind, hR]
        exact hR'.symm

/-- **Coupling transport from `restrictAnsAt ansBudget` to `QueryImpl.ofLift unifSpec ProbComp + impl`**
under query-scoped `AllQueriesShortUnderAt ansBudget impl Y`. -/
theorem coupPure_simulateQ_of_ansAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansBudget : W.Domain → ℕ} (impl : QueryImpl W ProbComp) {α β : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + W) α} {Y : OracleComp (unifSpec + W) β}
    (hC : CoupPure Rel
      (simulateQ (restrictAnsAt ansBudget) X)
      (simulateQ (restrictAnsAt ansBudget) Y))
    (hY : AllQueriesShortUnderAt ansBudget impl Y) :
    CoupPure Rel
      (simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) X)
      (simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) Y) := by
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  have hYT : AllQueriesShortTreeAt ansBudget impl (simulateQ (restrictAnsAt ansBudget) Y) :=
    (allQueriesShortTreeAt_simulateQ_iff ansBudget impl Y).2 hY
  have hJT : AllQueriesShortTreeAt ansBudget impl J := by
    rw [← hJ2, allQueriesShortTreeAt_map_iff] at hYT
    exact hYT
  have hXT : AllQueriesShortTreeAt ansBudget impl (simulateQ (restrictAnsAt ansBudget) X) := by
    rw [← hJ1, allQueriesShortTreeAt_map_iff]
    exact hJT
  have hX : AllQueriesShortUnderAt ansBudget impl X :=
    (allQueriesShortTreeAt_simulateQ_iff ansBudget impl X).1 hXT
  refine ⟨evalShortTreeAt ansBudget impl J hJT, ?_, ?_, ?_⟩
  · rw [evalShortTreeAt_map ansBudget impl Prod.fst J hJT]
    have hCon : ∀ (T₁ T₂ : OracleComp (unifSpec + specAnsAt W ansBudget) α) (hEq : T₁ = T₂)
        (h₁ : AllQueriesShortTreeAt ansBudget impl T₁)
        (h₂ : AllQueriesShortTreeAt ansBudget impl T₂),
        evalShortTreeAt ansBudget impl T₁ h₁ = evalShortTreeAt ansBudget impl T₂ h₂ := by
      intro T₁ T₂ hEq h₁ h₂; subst hEq; rfl
    rw [hCon _ _ hJ1 _ hXT]
    exact evalShortTreeAt_simulateQ_eq ansBudget impl X hX
  · rw [evalShortTreeAt_map ansBudget impl Prod.snd J hJT]
    have hCon : ∀ (T₁ T₂ : OracleComp (unifSpec + specAnsAt W ansBudget) β) (hEq : T₁ = T₂)
        (h₁ : AllQueriesShortTreeAt ansBudget impl T₁)
        (h₂ : AllQueriesShortTreeAt ansBudget impl T₂),
        evalShortTreeAt ansBudget impl T₁ h₁ = evalShortTreeAt ansBudget impl T₂ h₂ := by
      intro T₁ T₂ hEq h₁ h₂; subst hEq; rfl
    rw [hCon _ _ hJ2 _ hYT]
    exact evalShortTreeAt_simulateQ_eq ansBudget impl Y hY
  · intro p hp
    exact hJR p (mem_support_evalShortTreeAt ansBudget impl J hJT hp)

theorem simulateQ_bind_eq_of_coup_ansAt_short {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansBudget : W.Domain → ℕ} (impl : QueryImpl W ProbComp) {α β γ : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + W) α} {Y : OracleComp (unifSpec + W) β}
    (hC : CoupPure Rel
      (simulateQ (restrictAnsAt ansBudget) X)
      (simulateQ (restrictAnsAt ansBudget) Y))
    (hY : AllQueriesShortUnderAt ansBudget impl Y)
    {f : α → ProbComp γ} {g : β → ProbComp γ}
    (hfg : ∀ a b, Rel a b →
      b ∈ support (simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) Y) → f a = g b) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) X >>= f =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) Y >>= g := by
  obtain ⟨J, hJ1, hJ2, hJR⟩ := coupPure_simulateQ_of_ansAt impl hC hY
  have hCP' : CoupPure
      (fun a b => Rel a b ∧ b ∈ support (simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) Y))
      (simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) X)
      (simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) Y) :=
    ⟨J, hJ1, hJ2, fun p hp =>
      ⟨hJR p hp, by rw [← hJ2, support_map]; exact Set.mem_image_of_mem Prod.snd hp⟩⟩
  exact CoupPure.eq (CoupPure.bind hCP' fun a b ⟨hab, hb⟩ => CoupPure.of_eq (hfg a b hab hb))

end ShortTransport

/-! ## 3. Free-monad inversion of `restrictAnsAt` & `AllQueriesFitShortAt` -/

section Inversion

private theorem simulateQ_restrictAnsAt_queryBind_inl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type} (u : ℕ)
    (k : (unifSpec + spec).Range (.inl u) → OracleComp (unifSpec + spec) α) :
    simulateQ (restrictAnsAt (spec := spec) ansBudget)
        (OracleComp.queryBind (spec := unifSpec + spec) (.inl u) k) =
      OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansBudget) (.inl u)
        (fun r => simulateQ (restrictAnsAt (spec := spec) ansBudget) (k r)) := by
  change simulateQ (restrictAnsAt (spec := spec) ansBudget)
      ((OracleSpec.query (spec := unifSpec + spec) (.inl u) :
        OracleComp (unifSpec + spec) (unifSpec.Range u)) >>= k) = _
  rw [simulateQ_bind]
  rfl

private theorem simulateQ_restrictAnsAt_queryBind_inr {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) {α : Type} (t : spec.Domain)
    (k : (unifSpec + spec).Range (.inr t) → OracleComp (unifSpec + spec) α) :
    simulateQ (restrictAnsAt (spec := spec) ansBudget)
        (OracleComp.queryBind (spec := unifSpec + spec) (.inr t) k) =
      OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansBudget) (.inr t)
        (fun a : (specAnsAt spec ansBudget).Range t =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget) (k a.1)) := by
  change simulateQ (restrictAnsAt (spec := spec) ansBudget)
      (liftM ((unifSpec + spec).query (.inr t)) >>= k) = _
  rw [simulateQ_bind, simulateQ_spec_query]
  change (Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr t) :
    OracleComp (unifSpec + specAnsAt spec ansBudget) ((specAnsAt spec ansBudget).Range t))) >>= _ = _
  rw [map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp, pure_bind]
  rfl

theorem eqOnAnsAt_pure_left {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type} {x : α} {oa : OracleComp (unifSpec + spec) α}
    (h : eqOnAnsAt (spec := spec) ansBudget (pure x) oa) :
    oa = pure x := by
  unfold eqOnAnsAt at h
  cases oa with
  | pure y =>
      change (PFunctor.FreeM.pure x : OracleComp (unifSpec + specAnsAt spec ansBudget) α) =
        PFunctor.FreeM.pure y at h
      injection h with hxy
      subst hxy
      rfl
  | queryBind q k =>
      rcases q with u | t
      · rw [simulateQ_restrictAnsAt_queryBind_inl] at h
        nomatch h
      · rw [simulateQ_restrictAnsAt_queryBind_inr] at h
        nomatch h

theorem eqOnAnsAt_queryBind_inl_left {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type} {u : ℕ}
    {k₁ : (unifSpec + spec).Range (.inl u) → OracleComp (unifSpec + spec) α}
    {oa : OracleComp (unifSpec + spec) α}
    (h : eqOnAnsAt (spec := spec) ansBudget
      (OracleComp.queryBind (spec := unifSpec + spec) (.inl u) k₁) oa) :
    ∃ k₂ : (unifSpec + spec).Range (.inl u) → OracleComp (unifSpec + spec) α,
      oa = OracleComp.queryBind (spec := unifSpec + spec) (.inl u) k₂ ∧
      ∀ r, eqOnAnsAt (spec := spec) ansBudget (k₁ r) (k₂ r) := by
  unfold eqOnAnsAt at h
  rw [simulateQ_restrictAnsAt_queryBind_inl] at h
  cases oa with
  | pure y =>
      change OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansBudget) (.inl u) _ =
        PFunctor.FreeM.pure y at h
      nomatch h
  | queryBind q k₂ =>
      rcases q with u₂ | t₂
      · rw [simulateQ_restrictAnsAt_queryBind_inl] at h
        injection h with hq hk
        injection hq with hu
        subst hu
        have hk' : (fun r => simulateQ (restrictAnsAt (spec := spec) ansBudget) (k₁ r)) =
            (fun r => simulateQ (restrictAnsAt (spec := spec) ansBudget) (k₂ r)) := eq_of_heq hk
        exact ⟨k₂, rfl, fun r => congrFun hk' r⟩
      · rw [simulateQ_restrictAnsAt_queryBind_inr] at h
        injection h with hq _
        nomatch hq

theorem eqOnAnsAt_queryBind_inr_left {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} {α : Type} {t : spec.Domain}
    {k₁ : (unifSpec + spec).Range (.inr t) → OracleComp (unifSpec + spec) α}
    {oa : OracleComp (unifSpec + spec) α}
    (h : eqOnAnsAt (spec := spec) ansBudget
      (OracleComp.queryBind (spec := unifSpec + spec) (.inr t) k₁) oa) :
    ∃ k₂ : (unifSpec + spec).Range (.inr t) → OracleComp (unifSpec + spec) α,
      oa = OracleComp.queryBind (spec := unifSpec + spec) (.inr t) k₂ ∧
      ∀ (a : spec.Range t), ShortAnsAt spec ansBudget t a →
        eqOnAnsAt (spec := spec) ansBudget (k₁ a) (k₂ a) := by
  unfold eqOnAnsAt at h
  rw [simulateQ_restrictAnsAt_queryBind_inr] at h
  cases oa with
  | pure y =>
      change OracleComp.queryBind (spec := unifSpec + specAnsAt spec ansBudget) (.inr t) _ =
        PFunctor.FreeM.pure y at h
      nomatch h
  | queryBind q k₂ =>
      rcases q with u₂ | t₂
      · rw [simulateQ_restrictAnsAt_queryBind_inl] at h
        injection h with hq _
        nomatch hq
      · rw [simulateQ_restrictAnsAt_queryBind_inr] at h
        injection h with hq hk
        injection hq with ht
        subst ht
        have hk' : (fun a : (specAnsAt spec ansBudget).Range t =>
              simulateQ (restrictAnsAt (spec := spec) ansBudget) (k₁ a.1)) =
            (fun a : (specAnsAt spec ansBudget).Range t =>
              simulateQ (restrictAnsAt (spec := spec) ansBudget) (k₂ a.1)) :=
          eq_of_heq hk
        exact ⟨k₂, rfl, fun a ha => congrFun hk' ⟨a, ha⟩⟩

/-- Every game query emitted along `ShortAnsAt G ansG` execution paths encodes in at most `n` bits. -/
@[expose] def AllQueriesFitShortAt {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (n : ℕ) (ansG : G.Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + G) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr t => (BitCodec.encode t).length ≤ n ∧ ∀ a, ShortAnsAt G ansG t a → r a)
    oa

theorem allQueriesFitShortAt_of_allQueriesFit {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {n : ℕ} (ansG : G.Domain → ℕ) {α : Type} {oa : OracleComp (unifSpec + G) α}
    (h : AllQueriesFit n oa) : AllQueriesFitShortAt G n ansG oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q mx ih =>
      rcases q with u | t
      · exact fun r => ih r (h r)
      · exact ⟨h.1, fun a _ => ih a (h.2 a)⟩

end Inversion

section CapQSelf

private theorem capImpl_run_eq_of_isQueryBoundP {ι : Type} {T : OracleSpec ι} {k : ℕ}
    (ps : Fin k → ι → Bool) (d : (i : ι) → T i) {α : Type} :
    ∀ (X : OracleComp T α) (b : Fin k → ℕ),
      (∀ j, IsQueryBoundP X (fun i => ps j i = true) (b j)) →
      Prod.fst <$> (simulateQ (capImpl ps d) X).run b = X := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure x =>
      intro b _
      simp
  | query_bind i mx ih =>
      intro b hb
      have hb' : ∀ j, (¬ ps j i = true ∨ 0 < b j) ∧
          ∀ u, IsQueryBoundP (mx u) (fun i' => ps j i' = true)
            (if ps j i = true then b j - 1 else b j) :=
        fun j => (isQueryBoundP_query_bind_iff _ _ _ _).1 (hb j)
      have hNoZero : ¬ ∃ j, ps j i = true ∧ b j = 0 := by
        rintro ⟨j, hpj, hbj⟩
        rcases (hb' j).1 with hnp | hpos
        · exact hnp hpj
        · omega
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      change Prod.fst <$> ((capImpl ps d i b) >>= fun p =>
          (simulateQ (capImpl ps d) (mx p.1)).run p.2) = liftM (T.query i) >>= mx
      have hCapI : capImpl ps d i b =
          (fun u => (u, capDec ps i b)) <$> (liftM (T.query i) : OracleComp T (T i)) := by
        unfold capImpl
        simp [hNoZero]
      rw [hCapI, bind_map_left, map_bind]
      refine bind_congr fun u => ih u (capDec ps i b) fun j => ?_
      simpa [capDec] using (hb' j).2 u

/-- When `X` already satisfies every per-class query bound `b j`, `capQ ps b d X = X`. -/
theorem capQ_eq_self {ι : Type} {T : OracleSpec ι} {k : ℕ}
    (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (d : (i : ι) → T i)
    {α : Type} (X : OracleComp T α)
    (h : ∀ j, IsQueryBoundP X (fun i => ps j i = true) (b j)) :
    capQ ps b d X = X := by
  unfold capQ
  rw [StateT.run'_eq]
  exact capImpl_run_eq_of_isQueryBoundP ps d X b h

end CapQSelf

/-! ## 6. Stage-2 counter clamp (`clampCapCode`) and bank-0 save/restore (`copyWordsCode`) -/

section Stage2Gadgets

/-- 3-instruction Stage-2 entry gadget clamping `regCap` to at most `cap` (`regCap := min regCap cap`),
so `CfgQueryBudget` holds from **arbitrary** (even unreachable) snapshots `st : RAMSnapshot r` while
leaving `regCap` unchanged whenever `regCap ≤ cap`. -/
@[expose] def clampCapCode {r : ℕ} (regCap regTmp : Fin r) (cap basePC : ℕ) : RAMProgram r :=
  [.const regTmp cap,
   .branch (.lt regCap regTmp) (basePC + 3),
   .copy regCap regTmp]

@[simp] theorem clampCapCode_length {r : ℕ} (regCap regTmp : Fin r) (cap basePC : ℕ) :
    (clampCapCode regCap regTmp cap basePC).length = 3 := rfl

theorem clampCapCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    (regCap regTmp : Fin r) (cap basePC : ℕ)
    (hNe : regCap ≠ regTmp) (hFits : Fits w cap)
    (hProg : ProgAt p basePC (clampCapCode regCap regTmp cap basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC) (htime : c.time + 3 ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 3 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 3 ∧
      c'.data.regs regCap = min (c.data.regs regCap) cap ∧
      ∀ rg : Fin r, rg ≠ regCap → rg ≠ regTmp → c'.data.regs rg = c.data.regs rg := by
  by_cases hlt : c.data.regs regCap < cap
  · have hP : ProgAt p basePC ([.const regTmp cap] ++ [.branch (.lt regCap regTmp) (basePC + 3)]) := fun k hk => by
      rcases k with _ | _ | k
      · exact hProg 0 (by simp)
      · exact hProg 1 (by simp)
      · simp at hk
    have hs := ramExec_straight_branch_true (spec := spec) (w := w) (maxTime := maxTime) hP hpc
      ⟨hFits, trivial⟩ (by dsimp [straightData, RAMData.set, AutoLinkNativeRamExec.ramCondProp]; rw [Function.update_of_ne hNe, Function.update_self]; exact hlt)
      (by simp; omega)
    refine ⟨_, hs, rfl, rfl, rfl, rfl, by simp, ?_, fun rg _ hT => by dsimp [straightData, RAMData.set]; exact Function.update_of_ne hT _ _⟩
    dsimp [straightData, RAMData.set]; rw [Function.update_of_ne hNe, Nat.min_eq_left (Nat.le_of_lt hlt)]
  · have hs := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := clampCapCode regCap regTmp cap basePC)
      hProg hpc ⟨hFits, by dsimp [straightData, RAMData.set, AutoLinkNativeRamExec.ramCondProp]; rw [Function.update_of_ne hNe, Function.update_self]; exact hlt, trivial⟩
      (by simp; omega)
    refine ⟨_, hs, rfl, rfl, rfl, rfl, by simp, ?_, fun rg hC hT => by
      dsimp [clampCapCode, straightData, RAMData.set]; rw [Function.update_of_ne hC, Function.update_of_ne hT]⟩
    dsimp [clampCapCode, straightData, RAMData.set]; rw [Function.update_self, Function.update_self, Nat.min_eq_right (Nat.le_of_not_lt hlt)]

/-- Inner loop copying words `[srcCur .. regs regEnd)` to `[dstCur ..)` (`6` instructions). -/
@[expose] def copyWordsLoop {r : ℕ} (regOne regSA regDA regEnd regV : Fin r) (loopPC : ℕ) :
    RAMProgram r :=
  [.branch (.eq regSA regEnd) (loopPC + 6),
   .load regV regSA,
   .store regDA regV,
   .bin .add regSA regSA regOne,
   .bin .add regDA regDA regOne,
   .jump loopPC]

/-- Copy `nWords` words from `[srcBase, srcBase + nWords)` to `[dstBase, dstBase + nWords)` (`9`
instructions, `6 * nWords + 4` steps, assuming `regs regOne = 1`). -/
@[expose] def copyWordsCode {r : ℕ} (regOne regSA regDA regEnd regV : Fin r)
    (srcBase dstBase nWords basePC : ℕ) : RAMProgram r :=
  [.const regSA srcBase,
   .const regDA dstBase,
   .const regEnd (srcBase + nWords)] ++
  copyWordsLoop regOne regSA regDA regEnd regV (basePC + 3)

@[simp] theorem copyWordsCode_length {r : ℕ} (regOne regSA regDA regEnd regV : Fin r)
    (srcBase dstBase nWords basePC : ℕ) :
    (copyWordsCode regOne regSA regDA regEnd regV srcBase dstBase nWords basePC).length = 9 := rfl

/-- Functional specification of copying `nWords` words from `srcBase` to `dstBase`. -/
@[expose] def copyMemRange (m : ℕ → ℕ) (srcBase dstBase nWords : ℕ) : ℕ → ℕ :=
  fun a => if dstBase ≤ a ∧ a < dstBase + nWords then m (srcBase + (a - dstBase)) else m a

private theorem copyMemRange_zero (m : ℕ → ℕ) (srcBase dstBase : ℕ) :
    copyMemRange m srcBase dstBase 0 = m := by
  funext a
  simp [copyMemRange]

private theorem copyMemRange_step (m : ℕ → ℕ) (srcCur dstCur rem : ℕ)
    (hDisj : srcCur + (rem + 1) ≤ dstCur ∨ dstCur + (rem + 1) ≤ srcCur) :
    copyMemRange (Function.update m dstCur (m srcCur)) (srcCur + 1) (dstCur + 1) rem =
      copyMemRange m srcCur dstCur (rem + 1) := by
  funext a
  unfold copyMemRange
  by_cases ha0 : a = dstCur
  · subst ha0
    split_ifs <;> first | omega | simp
  · split_ifs with h1 h2 h2
    · have hSrcNe : srcCur + 1 + (a - (dstCur + 1)) ≠ dstCur := by omega
      have hIdx : srcCur + 1 + (a - (dstCur + 1)) = srcCur + (a - dstCur) := by omega
      rw [Function.update_of_ne hSrcNe, hIdx]
    · omega
    · omega
    · exact Function.update_of_ne ha0 (m srcCur) m

private theorem copyWordsLoop_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    (regOne regSA regDA regEnd regV : Fin r)
    (hDistinct : List.Nodup [regOne, regSA, regDA, regEnd, regV])
    (loopPC : ℕ)
    (hProg : ProgAt p loopPC (copyWordsLoop regOne regSA regDA regEnd regV loopPC)) :
    ∀ (rem srcCur dstCur : ℕ) (c : RAMCfg r),
      c.pc = loopPC → c.data.regs regOne = 1 → c.data.regs regSA = srcCur →
      c.data.regs regDA = dstCur → c.data.regs regEnd = srcCur + rem →
      Fits w (srcCur + rem) → Fits w (dstCur + rem) →
      (srcCur + rem ≤ dstCur ∨ dstCur + rem ≤ srcCur) →
      c.time + (6 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = loopPC + 6 ∧ c'.data.mem = copyMemRange c.data.mem srcCur dstCur rem ∧
        c'.queries = c.queries ∧
        c'.touched = c.touched ∪ Finset.Ico srcCur (srcCur + rem) ∪ Finset.Ico dstCur (dstCur + rem) ∧
        c'.time ≤ c.time + (6 * rem + 1) ∧
        ∀ rg : Fin r, rg ≠ regSA → rg ≠ regDA → rg ≠ regV → c'.data.regs rg = c.data.regs rg := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hDistinct
  obtain ⟨⟨h1SA, h1DA, h1End, h1V⟩, ⟨hSADA, hSAEnd, hSAV⟩, ⟨hDAEnd, hDAV⟩, hEndV, -⟩ := hDistinct
  intro rem; induction rem with
  | zero =>
      intro srcCur dstCur c hpc _ hSA _ hEnd _ _ _ htime
      have hP0 : ProgAt p loopPC ([] ++ [.branch (.eq regSA regEnd) (loopPC + 6)]) :=
        fun k hk => by simp at hk; subst hk; simpa [copyWordsLoop] using hProg 0 (by simp [copyWordsLoop])
      have hs := ramExec_straight_branch_true (spec := spec) (w := w) (maxTime := maxTime) hP0 hpc
        trivial (by dsimp [straightData, AutoLinkNativeRamExec.ramCondProp]; rw [hSA, hEnd]; omega) (by simp; omega)
      exact ⟨_, hs, rfl, (copyMemRange_zero _ _ _).symm, rfl, by simp [straightTouched], by simp, fun _ _ _ _ => rfl⟩
  | succ rem ih =>
      intro srcCur dstCur c hpc h1 hSA hDA hEnd hFS hFD hDisj htime
      have hFS1 : Fits w (srcCur + 1) := by unfold Fits at hFS ⊢; omega
      have hFD1 : Fits w (dstCur + 1) := by unfold Fits at hFD ⊢; omega
      let bIter : RAMProgram r :=
        [ .branch (.eq regSA regEnd) (loopPC + 6), .load regV regSA, .store regDA regV,
          .bin .add regSA regSA regOne, .bin .add regDA regDA regOne ]
      have hPIter : ProgAt p loopPC (bIter ++ [.jump loopPC]) := hProg
      have hs := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := bIter) hPIter hpc
        ⟨by dsimp [AutoLinkNativeRamExec.ramCondProp]; rw [hSA, hEnd]; omega,
         by dsimp [straightData, RAMData.set, RAMBinOp.eval]; rw [Function.update_of_ne hSAV, Function.update_of_ne h1V, hSA, h1]; exact hFS1,
         by dsimp [straightData, RAMData.set, RAMBinOp.eval]; rw [Function.update_of_ne hSADA.symm, Function.update_of_ne hDAV, Function.update_of_ne h1SA, Function.update_of_ne h1V, hDA, h1]; exact hFD1,
         trivial⟩
        (by dsimp [bIter]; omega)
      let c_next : RAMCfg r :=
        ⟨loopPC, straightData bIter c.data, c.time + 6, c.queries,
         insert dstCur (insert srcCur c.touched)⟩
      have hTcEq : straightTouched bIter c.data c.touched = insert dstCur (insert srcCur c.touched) := by
        dsimp only [bIter, straightTouched, straightData, RAMData.set]
        rw [hSA, Function.update_of_ne hDAV, hDA]
      have hs' : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_next := by
        simpa [c_next, bIter, hTcEq] using hs
      have hMemEq : c_next.data.mem = Function.update c.data.mem dstCur (c.data.mem srcCur) := by
        dsimp only [c_next, bIter, straightData, RAMData.set]
        rw [hSA, Function.update_of_ne hDAV, hDA, Function.update_self]
      have hFrNext : ∀ rg : Fin r, rg ≠ regSA → rg ≠ regDA → rg ≠ regV → c_next.data.regs rg = c.data.regs rg :=
        fun rg h1' h2' h3' => straightData_regs_of_not_mem bIter c.data rg (by dsimp [bIter, AutoLinkNativeRamExec.straightWrittenRegs]; simp [h1', h2', h3'])
      obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
        ih (srcCur + 1) (dstCur + 1) c_next rfl (by rw [hFrNext _ h1SA h1DA h1V, h1])
          (by dsimp only [c_next, bIter, straightData, RAMData.set, RAMBinOp.eval]; rw [Function.update_of_ne hSADA, Function.update_self, Function.update_of_ne hSAV, Function.update_of_ne h1V, hSA, h1])
          (by dsimp only [c_next, bIter, straightData, RAMData.set, RAMBinOp.eval]; rw [Function.update_self, Function.update_of_ne hSADA.symm, Function.update_of_ne hDAV, Function.update_of_ne h1SA, Function.update_of_ne h1V, hDA, h1])
          (by rw [hFrNext _ hSAEnd.symm hDAEnd.symm hEndV, hEnd]; omega)
          (by unfold Fits at hFS ⊢; omega) (by unfold Fits at hFD ⊢; omega) (by omega)
          (by dsimp [c_next]; omega)
      refine ⟨c', hs'.trans hc', hpc', ?_, hq', ?_, by dsimp [c_next] at ht'; omega,
        fun rg h1' h2' h3' => (hrg' rg h1' h2' h3').trans (hFrNext rg h1' h2' h3')⟩
      · rw [hmem', hMemEq]; exact copyMemRange_step c.data.mem srcCur dstCur rem hDisj
      · rw [htc']; ext a; simp only [c_next, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]; by_cases ha : a ∈ c.touched
        · simp [ha]
        · simp [ha]; omega

theorem copyWordsCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    (regOne regSA regDA regEnd regV : Fin r)
    (hDistinct : List.Nodup [regOne, regSA, regDA, regEnd, regV])
    (srcBase dstBase nWords basePC : ℕ)
    (hFS : Fits w (srcBase + nWords)) (hFD : Fits w (dstBase + nWords))
    (hDisj : srcBase + nWords ≤ dstBase ∨ dstBase + nWords ≤ srcBase)
    (hProg : ProgAt p basePC (copyWordsCode regOne regSA regDA regEnd regV srcBase dstBase nWords basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC) (hOne : c.data.regs regOne = 1)
    (htime : c.time + (6 * nWords + 4) ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 9 ∧ c'.data.mem = copyMemRange c.data.mem srcBase dstBase nWords ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∪ Finset.Ico srcBase (srcBase + nWords) ∪ Finset.Ico dstBase (dstBase + nWords) ∧
      c'.time ≤ c.time + (6 * nWords + 4) ∧
      ∀ rg : Fin r, rg ≠ regSA → rg ≠ regDA → rg ≠ regEnd → rg ≠ regV → c'.data.regs rg = c.data.regs rg := by
  have hND := hDistinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hND
  obtain ⟨⟨h1SA, h1DA, h1End, _⟩, ⟨hSADA, hSAEnd, _⟩, ⟨hDAEnd, _⟩, _, -⟩ := hND
  obtain ⟨hHead, hLoop⟩ := ProgAt.split_append hProg
  let bH : RAMProgram r := [.const regSA srcBase, .const regDA dstBase, .const regEnd (srcBase + nWords)]
  have hs := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := bH) hHead hpc
    ⟨by unfold Fits at hFS ⊢; omega, by unfold Fits at hFD ⊢; omega, hFS, trivial⟩ (by dsimp [bH]; omega)
  let c₃ : RAMCfg r := ⟨basePC + 3, straightData bH c.data, c.time + 3, c.queries, c.touched⟩
  have hs' : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₃ := by simpa [c₃, bH, straightTouched] using hs
  have hFr3 : ∀ rg : Fin r, rg ∉ [regSA, regDA, regEnd] → c₃.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem bH c.data rg hrg
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
    copyWordsLoop_exec (spec := spec) (maxTime := maxTime) regOne regSA regDA regEnd regV hDistinct (basePC + 3) hLoop
      nWords srcBase dstBase c₃ rfl (by rw [hFr3 _ (by simp [h1SA, h1DA, h1End]), hOne])
      (by dsimp [c₃, bH, straightData, RAMData.set]; rw [Function.update_of_ne hSAEnd, Function.update_of_ne hSADA, Function.update_self])
      (by dsimp [c₃, bH, straightData, RAMData.set]; rw [Function.update_of_ne hDAEnd, Function.update_self])
      (by dsimp [c₃, bH, straightData, RAMData.set]; rw [Function.update_self])
      hFS hFD hDisj (by dsimp [c₃]; omega)
  refine ⟨c', hs'.trans hc', by omega, by rwa [straightData_mem_of_no_store bH c.data rfl] at hmem', hq', htc',
    by dsimp [c₃] at ht'; omega, fun rg h1 h2 h3 h4 => (hrg' rg h1 h2 h4).trans (hFr3 rg (by simp [h1, h2, h3]))⟩

/-- **Bank-0 save/restore identity across Stage-2 `ramLoad`:** saving `[0, saveWords)` to
`[saveBase, saveBase + saveWords)` at the end of Stage 1, letting Stage 2's `ramLoad` overwrite
`[0, ws.length + 1)` (`ws.length + 1 ≤ saveWords ≤ bankBase ≤ saveBase`), and copying `saveWords`
words back from `saveBase` to `0` restores every cell `< bankBase` identically! -/
theorem restore_ramLoad_bank0 (m : ℕ → ℕ) (ws : List ℕ) (saveWords bankBase saveBase : ℕ)
    (hws : ws.length + 1 ≤ saveWords)
    (hBank : saveWords ≤ bankBase)
    (hSave : bankBase ≤ saveBase) :
    ∀ a < bankBase,
      copyMemRange
        (writeWords (copyMemRange m 0 saveBase saveWords) 0 ws)
        saveBase 0 saveWords a = m a := by
  intro a ha
  dsimp only [copyMemRange, writeWords]
  split_ifs <;> first | omega | exact congrArg m (by omega)

end Stage2Gadgets

/-! ## 7. Bank-0 adversary compiler (`compileAdvUnit`), inertness, and `512 · D_A` bit bound -/

section AdvCompile

/-- Map a branch condition across register embedding `embA : Fin r_A → Fin r`. -/
@[expose] def mapCond {r_A r : ℕ} (embA : Fin r_A → Fin r) : RAMCond r_A → RAMCond r
  | .eq i j => .eq (embA i) (embA j)
  | .lt i j => .lt (embA i) (embA j)

/-- Extract `(pc, ptr, len, out, outLen)` for every `.query` in `xs` starting at PC `pc`. -/
@[expose] def advQuerySitesAux {r_A : ℕ} :
    ℕ → List (RAMInstr r_A) → List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A)
  | _, [] => []
  | pc, .query ptr len out outLen :: rest =>
      (pc, ptr, len, out, outLen) :: advQuerySitesAux (pc + 1) rest
  | pc, _ :: rest => advQuerySitesAux (pc + 1) rest

/-- Extract `(pc, ptr, len)` for every `.halt` in `xs` starting at PC `pc`. -/
@[expose] def advHaltSitesAux {r_A : ℕ} :
    ℕ → List (RAMInstr r_A) → List (ℕ × Fin r_A × Fin r_A)
  | _, [] => []
  | pc, .halt ptr len :: rest => (pc, ptr, len) :: advHaltSitesAux (pc + 1) rest
  | pc, _ :: rest => advHaltSitesAux (pc + 1) rest

/-- Compile `p_A`'s instructions 1-to-1 in bank `0` with clamped jump targets, routing `.query`
and `.halt` sites to compact stubs and appending a fall-off `.jump faultPC` guard. -/
@[expose] def compileAdvBodyAux {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (advBasePC qStubsBase hStubsBase faultPC L_A : ℕ) :
    ℕ → ℕ → List (RAMInstr r_A) → RAMProgram r
  | _, _, [] => [.jump faultPC]
  | qOrd, hOrd, instr :: rest =>
      let safeT := fun t => if t < L_A then advBasePC + t else faultPC
      let hd : RAMInstr r := match instr with
        | .const d v => .const (embA d) v
        | .copy d s => .copy (embA d) (embA s)
        | .bin f d i j => .bin f (embA d) (embA i) (embA j)
        | .load d a => .load (embA d) (embA a)
        | .store a s => .store (embA a) (embA s)
        | .jump t => .jump (safeT t)
        | .branch cnd t => .branch (mapCond embA cnd) (safeT t)
        | .rand d s => .rand (embA d) (embA s)
        | .macro _ _ _ _ _ => .jump faultPC
        | .query _ _ _ _ => .jump (qStubsBase + 5 * qOrd)
        | .halt _ _ => .jump (hStubsBase + 3 * hOrd)
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      hd :: compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd' hOrd' rest

@[simp] theorem compileAdvBodyAux_length {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (advBasePC qStubsBase hStubsBase faultPC L_A : ℕ) :
    ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r_A)),
      (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd hOrd xs).length =
        xs.length + 1
  | _, _, [] => rfl
  | qOrd, hOrd, _ :: rest => by
      simp [compileAdvBodyAux, compileAdvBodyAux_length _ _ _ _ _ _ _ _ rest]

theorem compileAdvBodyAux_end {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (advBasePC qStubsBase hStubsBase faultPC L_A : ℕ) :
    ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r_A)),
      (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd hOrd xs)[xs.length]'(by
        simp) = .jump faultPC
  | _, _, [] => rfl
  | _, _, _ :: rest => by
      simpa [compileAdvBodyAux] using
        compileAdvBodyAux_end embA advBasePC qStubsBase hStubsBase faultPC L_A _ _ rest

/-- Exact instruction lookup in `compileAdvBodyAux`, pairing `.query`/`.halt` with their site
ordinals in `advQuerySitesAux` / `advHaltSitesAux`. -/
theorem compileAdvBodyAux_getElem {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (advBasePC qStubsBase hStubsBase faultPC L_A : ℕ) :
    ∀ (pc qOrd hOrd : ℕ) (xs : List (RAMInstr r_A)) (i : ℕ) (hi : i < xs.length),
      let out := (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd hOrd xs)[i]'(by
        simp; omega)
      let safeT := fun t => if t < L_A then advBasePC + t else faultPC
      match xs[i] with
      | .const d v => out = .const (embA d) v
      | .copy d s => out = .copy (embA d) (embA s)
      | .bin f d j₁ j₂ => out = .bin f (embA d) (embA j₁) (embA j₂)
      | .load d a => out = .load (embA d) (embA a)
      | .store a s => out = .store (embA a) (embA s)
      | .jump t => out = .jump (safeT t)
      | .branch cnd t => out = .branch (mapCond embA cnd) (safeT t)
      | .rand d s => out = .rand (embA d) (embA s)
      | .macro _ _ _ _ _ => out = .jump faultPC
      | .query ptr len outR outLen =>
          ∃ (k : ℕ) (hk : k < (advQuerySitesAux pc xs).length),
            out = .jump (qStubsBase + 5 * (qOrd + k)) ∧
            (advQuerySitesAux pc xs)[k] = (pc + i, ptr, len, outR, outLen)
      | .halt ptr len =>
          ∃ (m : ℕ) (hm : m < (advHaltSitesAux pc xs).length),
            out = .jump (hStubsBase + 3 * (hOrd + m)) ∧
            (advHaltSitesAux pc xs)[m] = (pc + i, ptr, len)
  | _, _, _, [], _, hi => by simp at hi
  | pc, qOrd, hOrd, instr :: rest, 0, _ => by
      dsimp only
      cases instr with
      | query ptr len outR outLen =>
          exact ⟨0, Nat.zero_lt_succ _, by simp [compileAdvBodyAux], by simp [advQuerySitesAux]⟩
      | halt ptr len =>
          exact ⟨0, Nat.zero_lt_succ _, by simp [compileAdvBodyAux], by simp [advHaltSitesAux]⟩
      | _ => rfl
  | pc, qOrd, hOrd, instr :: rest, i + 1, hi => by
      have hi' : i < rest.length := by simp at hi; omega
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      have ih := compileAdvBodyAux_getElem embA advBasePC qStubsBase hStubsBase faultPC L_A
        (pc + 1) qOrd' hOrd' rest i hi'
      have hGet :
          (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd hOrd
              (instr :: rest))[i + 1]'(by simp; omega) =
            (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd' hOrd'
              rest)[i]'(by simp; omega) := by
        dsimp only [compileAdvBodyAux, qOrd', hOrd']
        cases instr <;> exact List.getElem_cons_succ _ _ i _
      dsimp only at ih ⊢
      simp only [List.getElem_cons_succ]
      rw [hGet]
      cases hxi : rest[i] with
      | const d v => rw [hxi] at ih; exact ih
      | copy d s => rw [hxi] at ih; exact ih
      | bin f d j₁ j₂ => rw [hxi] at ih; exact ih
      | load d a => rw [hxi] at ih; exact ih
      | store a s => rw [hxi] at ih; exact ih
      | jump t => rw [hxi] at ih; exact ih
      | branch cnd t => rw [hxi] at ih; exact ih
      | rand d s => rw [hxi] at ih; exact ih
      | «macro» m p l o n => rw [hxi] at ih; exact ih
      | query ptr len outR outLen =>
          rw [hxi] at ih
          obtain ⟨k', hk', hout, hsite⟩ := ih
          cases instr with
          | query _ _ _ _ =>
              refine ⟨k' + 1, Nat.succ_lt_succ hk', ?_, ?_⟩
              · rw [hout]; dsimp [qOrd']; congr 1; omega
              · simpa [advQuerySitesAux, Nat.add_right_comm, Nat.add_assoc] using hsite
          | _ =>
              refine ⟨k', hk', hout, ?_⟩
              simpa [advQuerySitesAux, Nat.add_right_comm, Nat.add_assoc] using hsite
      | halt ptr len =>
          rw [hxi] at ih
          obtain ⟨m', hm', hout, hsite⟩ := ih
          cases instr with
          | halt _ _ =>
              refine ⟨m' + 1, Nat.succ_lt_succ hm', ?_, ?_⟩
              · rw [hout]; dsimp [hOrd']; congr 1; omega
              · simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hsite
          | _ =>
              refine ⟨m', hm', hout, ?_⟩
              simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hsite

/-- 5-instruction `.query` call stub for site ordinal `k`. -/
@[expose] def compileQueryStub {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx : Fin r) (qHandlerPC k : ℕ)
    (site : ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A) : RAMProgram r :=
  let (_, ptr, len, outR, _) := site
  [ .copy regAPtr (embA ptr),
    .copy regALen (embA len),
    .copy regAOut (embA outR),
    .const regRetIdx k,
    .jump qHandlerPC ]

/-- Concatenate 5-instruction `.query` stubs starting at ordinal `k₀`. -/
@[expose] def compileQueryStubsAux {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx : Fin r) (qHandlerPC : ℕ) :
    ℕ → List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A) → RAMProgram r
  | _, [] => []
  | k₀, site :: rest =>
      compileQueryStub embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ site ++
        compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC (k₀ + 1) rest

@[simp] theorem compileQueryStubsAux_length {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx : Fin r) (qHandlerPC : ℕ) :
    ∀ (k₀ : ℕ) (sites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A)),
      (compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ sites).length =
        5 * sites.length
  | _, [] => rfl
  | k₀, _ :: rest => by
      simp [compileQueryStubsAux, compileQueryStub,
        compileQueryStubsAux_length _ _ _ _ _ _ (k₀ + 1) rest]
      omega

theorem compileQueryStubsAux_progAt {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx : Fin r) (qHandlerPC : ℕ) {p : RAMProgram r} :
    ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A))
      (_hP : ProgAt p off
        (compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ sites))
      (k : ℕ) (hk : k < sites.length),
      ProgAt p (off + 5 * k)
        (compileQueryStub embA regAPtr regALen regAOut regRetIdx qHandlerPC (k₀ + k) sites[k])
  | _, _, [], _, _, hk => by simp at hk
  | off, k₀, site :: rest, hP, 0, _ => by
      obtain ⟨hHead, -⟩ := ProgAt.split_append hP
      simpa using hHead
  | off, k₀, site :: rest, hP, k + 1, hk => by
      obtain ⟨-, hTail⟩ := ProgAt.split_append hP
      have hk' : k < rest.length := by simp at hk; omega
      have hSub := compileQueryStubsAux_progAt embA regAPtr regALen regAOut regRetIdx qHandlerPC
        (off + 5) (k₀ + 1) rest (by simpa [compileQueryStub] using hTail) k hk'
      have hOff : off + 5 + 5 * k = off + 5 * (k + 1) := by omega
      have hK : k₀ + 1 + k = k₀ + (k + 1) := by omega
      rw [hOff, hK] at hSub
      exact hSub

/-- 3-instruction `.halt` stub saving `(embA ptr, embA len)` into `(regAPtr, regALen)`. -/
@[expose] def compileHaltStub {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen : Fin r) (hHandlerPC : ℕ) (site : ℕ × Fin r_A × Fin r_A) : RAMProgram r :=
  let (_, ptr, len) := site
  [ .copy regAPtr (embA ptr),
    .copy regALen (embA len),
    .jump hHandlerPC ]

/-- Concatenate 3-instruction `.halt` stubs. -/
@[expose] def compileHaltStubs {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen : Fin r) (hHandlerPC : ℕ) :
    List (ℕ × Fin r_A × Fin r_A) → RAMProgram r
  | [] => []
  | site :: rest =>
      compileHaltStub embA regAPtr regALen hHandlerPC site ++
        compileHaltStubs embA regAPtr regALen hHandlerPC rest

@[simp] theorem compileHaltStubs_length {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen : Fin r) (hHandlerPC : ℕ) :
    ∀ (sites : List (ℕ × Fin r_A × Fin r_A)),
      (compileHaltStubs embA regAPtr regALen hHandlerPC sites).length = 3 * sites.length
  | [] => rfl
  | _ :: rest => by
      simp [compileHaltStubs, compileHaltStub, compileHaltStubs_length _ _ _ _ rest]
      omega

theorem compileHaltStubs_progAt {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen : Fin r) (hHandlerPC : ℕ) {p : RAMProgram r} :
    ∀ (off : ℕ) (sites : List (ℕ × Fin r_A × Fin r_A))
      (_hP : ProgAt p off (compileHaltStubs embA regAPtr regALen hHandlerPC sites))
      (m : ℕ) (hm : m < sites.length),
      ProgAt p (off + 3 * m) (compileHaltStub embA regAPtr regALen hHandlerPC sites[m])
  | _, [], _, _, hm => by simp at hm
  | off, _ :: _, hP, 0, _ => (ProgAt.split_append hP).1
  | off, _ :: rest, hP, m + 1, hm => by
      obtain ⟨-, hTail⟩ := ProgAt.split_append hP
      have hm' : m < rest.length := by simp at hm; omega
      have hSub := compileHaltStubs_progAt embA regAPtr regALen hHandlerPC (off + 3) rest
        (by simpa [compileHaltStub] using hTail) m hm'
      have hOff : off + 3 + 3 * m = off + 3 * (m + 1) := by omega
      rw [hOff] at hSub
      exact hSub

/-- Return-dispatch leaves for `binTreeAux`: leaf `k` sets `embA outLen_k := regVal` and jumps to
`advBasePC + pc_k + 1`. -/
@[expose] def advDispLeaves {r_A r : ℕ} (embA : Fin r_A → Fin r) (advBasePC : ℕ)
    (qSites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A)) : List (Fin r × ℕ) :=
  qSites.map fun (pc, _, _, _, outLen) => (embA outLen, advBasePC + pc + 1)

/-- Tree depth `Nat.log 2 n + 1` guaranteeing `n ≤ 2 ^ (advDispFuel n)` for all `n`. -/
@[expose] def advDispFuel (n : ℕ) : ℕ := Nat.log 2 n + 1

theorem le_two_pow_advDispFuel (n : ℕ) : n ≤ 2 ^ advDispFuel n :=
  Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) n)

theorem advDispFuel_le_of_lt_pow {n w : ℕ} (hw : 1 ≤ w) (hn : n < 2 ^ w) :
    advDispFuel n ≤ w := by
  by_cases hn0 : n = 0
  · subst hn0; simp [advDispFuel]; omega
  · have hlog : Nat.log 2 n < w := Nat.log_lt_of_lt_pow hn0 hn
    unfold advDispFuel; omega

/-- Complete compiled bank-0 adversary unit placed at `advBasePC`:
`compileAdvBody ++ compileQueryStubs ++ compileHaltStubs ++ binTreeAux`. -/
@[expose] def compileAdvUnit {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx regTmp regVal : Fin r)
    (advBasePC qHandlerPC hHandlerPC faultPC : ℕ) (p_A : RAMProgram r_A) : RAMProgram r :=
  let qSites := advQuerySitesAux 0 p_A
  let hSites := advHaltSitesAux 0 p_A
  let qStubsBase := advBasePC + p_A.length + 1
  let hStubsBase := qStubsBase + 5 * qSites.length
  let dispBase := hStubsBase + 3 * hSites.length
  let leaves := advDispLeaves embA advBasePC qSites
  compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC p_A.length 0 0 p_A ++
    compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC 0 qSites ++
    compileHaltStubs embA regAPtr regALen hHandlerPC hSites ++
    binTreeAux regRetIdx regTmp regVal (advDispFuel qSites.length) 0 dispBase leaves

/-- Entry PC of `compileAdvUnit`'s `binTreeAux` return dispatcher (used by both Stage-1/2 query
returns and Stage-2 `.paused` resume!). -/
@[expose] def advDispBasePC {r_A : ℕ} (advBasePC : ℕ) (p_A : RAMProgram r_A) : ℕ :=
  advBasePC + p_A.length + 1 + 5 * (advQuerySitesAux 0 p_A).length +
    3 * (advHaltSitesAux 0 p_A).length

theorem compileAdvUnit_length_le {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx regTmp regVal : Fin r)
    (advBasePC qHandlerPC hHandlerPC faultPC : ℕ) (p_A : RAMProgram r_A) :
    (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
        advBasePC qHandlerPC hHandlerPC faultPC p_A).length ≤
      p_A.length + 11 * (advQuerySitesAux 0 p_A).length +
        3 * (advHaltSitesAux 0 p_A).length + 2 := by
  dsimp only [compileAdvUnit]
  simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length,
    compileHaltStubs_length]
  have hbt := binTreeAux_length_le regRetIdx regTmp regVal
    (advDispFuel (advQuerySitesAux 0 p_A).length) 0 (advDispBasePC advBasePC p_A)
    (advDispLeaves embA advBasePC (advQuerySitesAux 0 p_A))
  have hLL : (advDispLeaves embA advBasePC (advQuerySitesAux 0 p_A)).length =
      (advQuerySitesAux 0 p_A).length := by simp [advDispLeaves]
  rw [hLL] at hbt
  change _ + _ + _ + (binTreeAux regRetIdx regTmp regVal
    (advDispFuel (advQuerySitesAux 0 p_A).length) 0 (advDispBasePC advBasePC p_A)
    (advDispLeaves embA advBasePC (advQuerySitesAux 0 p_A))).length ≤ _
  omega

/-- Execute `.jump (qStubsBase + 5 * k)` followed by `compileQueryStub` in **6 deterministic steps**,
landing at `qHandlerPC` with `(regAPtr, regALen, regAOut, regRetIdx)` loaded. -/
theorem exec_advQueryStub {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A r w maxTime : ℕ} {p : RAMProgram r}
    (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx : Fin r)
    (hNodup : List.Nodup [regAPtr, regALen, regAOut, regRetIdx])
    (hDisjA : ∀ j : Fin r_A, embA j ∉ [regAPtr, regALen, regAOut, regRetIdx])
    (qStubsBase qHandlerPC k pc_k : ℕ) (ptr len outR outLen : Fin r_A)
    (hFitsK : Fits w k)
    (hJump : p[pc_k]? = some (.jump (qStubsBase + 5 * k)))
    (hStub : ProgAt p (qStubsBase + 5 * k)
      (compileQueryStub embA regAPtr regALen regAOut regRetIdx qHandlerPC k (pc_k, ptr, len, outR, outLen)))
    (c : RAMCfg r) (hpc : c.pc = pc_k) (htime : c.time + 6 ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = qHandlerPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 6 ∧
      c'.data.regs regAPtr = c.data.regs (embA ptr) ∧
      c'.data.regs regALen = c.data.regs (embA len) ∧
      c'.data.regs regAOut = c.data.regs (embA outR) ∧
      c'.data.regs regRetIdx = k ∧
      ∀ rg : Fin r, rg ∉ [regAPtr, regALen, regAOut, regRetIdx] → c'.data.regs rg = c.data.regs rg := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hNodup
  obtain ⟨⟨hPL, hPO, hPR⟩, ⟨hLO, hLR⟩, hOR, -⟩ := hNodup
  have hLenNot : embA len ≠ regAPtr := fun h => hDisjA len (by simp [h])
  have hOutNot1 : embA outR ≠ regAPtr := fun h => hDisjA outR (by simp [h])
  have hOutNot2 : embA outR ≠ regALen := fun h => hDisjA outR (by simp [h])
  let c₀ : RAMCfg r := { c with pc := qStubsBase + 5 * k, time := c.time + 1 }
  have hE0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₀ :=
    ramExec_det_next (hpc ▸ hJump) (by simp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hpc, hJump]) (by dsimp [c₀]; omega)
  let bS : RAMProgram r := [.copy regAPtr (embA ptr), .copy regALen (embA len), .copy regAOut (embA outR), .const regRetIdx k]
  have hS' : ProgAt p (qStubsBase + 5 * k) (bS ++ [.jump qHandlerPC]) := hStub
  have hs := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := bS) hS' (c := c₀) rfl ⟨hFitsK, trivial⟩ (by dsimp [c₀, bS]; omega)
  refine ⟨_, hE0.trans hs, rfl, straightData_mem_of_no_store bS c.data rfl, rfl, rfl, by dsimp [c₀, bS]; omega, ?_, ?_, ?_, ?_,
    fun rg hrg => straightData_regs_of_not_mem bS c.data rg hrg⟩
  · dsimp [c₀, bS, straightData, RAMData.set]; rw [Function.update_of_ne hPR, Function.update_of_ne hPO, Function.update_of_ne hPL, Function.update_self]
  · dsimp [c₀, bS, straightData, RAMData.set]; rw [Function.update_of_ne hLR, Function.update_of_ne hLO, Function.update_self, Function.update_of_ne hLenNot]
  · dsimp [c₀, bS, straightData, RAMData.set]; rw [Function.update_of_ne hOR, Function.update_self, Function.update_of_ne hOutNot2, Function.update_of_ne hOutNot1]
  · dsimp [c₀, bS, straightData, RAMData.set]; rw [Function.update_self]

/-- Execute `.jump (hStubsBase + 3 * m)` followed by `compileHaltStub` in **4 deterministic steps**,
landing at `hHandlerPC` with `(regAPtr, regALen)` loaded. -/
theorem exec_advHaltStub {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A r w maxTime : ℕ} {p : RAMProgram r}
    (embA : Fin r_A → Fin r)
    (regAPtr regALen : Fin r) (hNe : regAPtr ≠ regALen)
    (hDisjA : ∀ j : Fin r_A, embA j ∉ [regAPtr, regALen])
    (hStubsBase hHandlerPC m pc_m : ℕ) (ptr len : Fin r_A)
    (hJump : p[pc_m]? = some (.jump (hStubsBase + 3 * m)))
    (hStub : ProgAt p (hStubsBase + 3 * m)
      (compileHaltStub embA regAPtr regALen hHandlerPC (pc_m, ptr, len)))
    (c : RAMCfg r) (hpc : c.pc = pc_m) (htime : c.time + 4 ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = hHandlerPC ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
      c'.touched = c.touched ∧ c'.time ≤ c.time + 4 ∧
      c'.data.regs regAPtr = c.data.regs (embA ptr) ∧
      c'.data.regs regALen = c.data.regs (embA len) ∧
      ∀ rg : Fin r, rg ∉ [regAPtr, regALen] → c'.data.regs rg = c.data.regs rg := by
  have hLenNot : embA len ≠ regAPtr := fun h => hDisjA len (by simp [h])
  let c₀ : RAMCfg r := { c with pc := hStubsBase + 3 * m, time := c.time + 1 }
  have hE0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₀ :=
    ramExec_det_next (hpc ▸ hJump) (by simp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hpc, hJump]) (by dsimp [c₀]; omega)
  let bS : RAMProgram r := [.copy regAPtr (embA ptr), .copy regALen (embA len)]
  have hS' : ProgAt p (hStubsBase + 3 * m) (bS ++ [.jump hHandlerPC]) := hStub
  have hs := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := bS) hS' (c := c₀) rfl trivial (by dsimp [c₀, bS]; omega)
  refine ⟨_, hE0.trans hs, rfl, straightData_mem_of_no_store bS c.data rfl, rfl, rfl, by dsimp [c₀, bS]; omega, ?_, ?_,
    fun rg hrg => straightData_regs_of_not_mem bS c.data rg hrg⟩
  · dsimp [c₀, bS, straightData, RAMData.set]; rw [Function.update_of_ne hNe, Function.update_self]
  · dsimp [c₀, bS, straightData, RAMData.set]; rw [Function.update_self, Function.update_of_ne hLenNot]

/-- Every configuration with `ramRunHaltsAt` has a valid in-bounds instruction `c.pc < p.length`. -/
theorem pc_lt_length_of_ramRunHaltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S fuel : ℕ} {ansBudget : spec.Domain → ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    (h : ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c) :
    c.pc < p.length := by
  cases fuel with
  | zero => exact False.elim h
  | succ fuel' =>
      obtain ⟨_, _, _, _, _, hStep⟩ := h
      by_contra hGe
      have hNone : p[c.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
      have hF : RAMStep.fault ∈
          supportAnsAt (spec := spec) ansBudget
            (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := by
        unfold ramStepWithin supportAnsAt
        rw [hNone]
        simp
      exact hStep .fault hF

private theorem natFieldBits_ge_two (n : ℕ) : 2 ≤ natFieldBits n := by
  unfold natFieldBits; omega

private theorem natFieldBits_le_398 {K x : ℕ} (hK : K ≤ 198) (hx : x < 2 ^ K) :
    natFieldBits x ≤ 398 :=
  le_trans (natFieldBits_le_of_lt_pow hx) (by omega)

theorem ramInstrBits_binTreeAux_le_gen {r : ℕ}
    (regRet regTmp regVal : Fin r) (K : ℕ) (hK : K ≤ 198)
    (hSys : regRet.val < 32 ∧ regTmp.val < 32 ∧ regVal.val < 32) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      leaves ≠ [] → idxBase + leaves.length ≤ 2 ^ K →
      basePC + (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length ≤ 2 ^ K →
      (∀ l ∈ leaves, l.2 < 2 ^ K) →
      ((binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).map ramInstrBits).sum + 841 ≤
        leaves.length * 1265 + (leaves.map (fun l => natFieldBits l.1.val)).sum
  | _, _, _, [], hne, _, _, _ => absurd rfl hne
  | _, _, _, [(outR, retPC)], _, _, _, hLeaves => by
      have hRet : natFieldBits retPC ≤ 398 := natFieldBits_le_398 hK (hLeaves (outR, retPC) (by simp))
      have hVal : natFieldBits regVal.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.2
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits, List.length_singleton, Nat.one_mul]; omega
  | 0, _, _, l₁ :: l₂ :: rest, _, _, _, _ => by
      have hTmp : natFieldBits regTmp.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.1
      have h0 : natFieldBits 0 ≤ 2 := by simpa using natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos
      have hLen2 : 2 ≤ (l₁ :: l₂ :: rest).length := by simp
      simp only [binTreeAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, _, hIdx, hPC, hLeaves => by
      let leaves := l₁ :: l₂ :: rest
      let m := leaves.length / 2
      have hm_pos : 1 ≤ m := by simp [m, leaves]; omega
      have hm_lt : m < leaves.length := by simp [m, leaves]; omega
      have hneR : leaves.drop m ≠ [] := by intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      have hneL : leaves.take m ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at this; simp at this; omega
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (leaves.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (leaves.take m)
      have hLenTot : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC (l₁ :: l₂ :: rest)).length = 2 + codeR.length + codeL.length := by
        simp [leaves, m, codeR, leftPC, codeL, binTreeAux]; omega
      rw [hLenTot] at hPC; change idxBase + leaves.length ≤ 2 ^ K at hIdx
      have hPCR : (basePC + 2) + codeR.length ≤ 2 ^ K := by omega
      have hPCL : leftPC + codeL.length ≤ 2 ^ K := by dsimp [leftPC]; omega
      have ihR := ramInstrBits_binTreeAux_le_gen regRet regTmp regVal K hK hSys fuel (idxBase + m) (basePC + 2) (leaves.drop m) hneR (by rw [List.length_drop]; omega) hPCR (fun l hl => hLeaves l (List.mem_of_mem_drop hl))
      have ihL := ramInstrBits_binTreeAux_le_gen regRet regTmp regVal K hK hSys fuel idxBase leftPC (leaves.take m) hneL (by rw [List.length_take_of_le (Nat.le_of_lt hm_lt)]; omega) hPCL (fun l hl => hLeaves l (List.mem_of_mem_take hl))
      rw [List.length_drop] at ihR; rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at ihL
      have hSumSplit : ((leaves.take m).map (fun l => natFieldBits l.1.val)).sum + ((leaves.drop m).map (fun l => natFieldBits l.1.val)).sum = (leaves.map (fun l => natFieldBits l.1.val)).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]
      have hRetB : natFieldBits regRet.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.1
      have hTmpB : natFieldBits regTmp.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.1
      have hMidB := natFieldBits_le_398 hK (by omega : idxBase + m < 2 ^ K)
      have hposL : 1 ≤ codeL.length := by
        dsimp only [codeL]; rcases htk : leaves.take m with _ | ⟨⟨_, _⟩, tl⟩
        · exact False.elim (hneL htk)
        · cases tl with | nil => simp [binTreeAux] | cons _ _ => cases fuel <;> simp [binTreeAux]
      have hLeftB := natFieldBits_le_398 hK (by dsimp [leftPC] at hPC ⊢; omega : leftPC < 2 ^ K)
      have hUnf : ((binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC (l₁ :: l₂ :: rest)).map ramInstrBits).sum =
          (4 + natFieldBits regTmp.val + natFieldBits (idxBase + m)) +
          (4 + 1 + natFieldBits regRet.val + natFieldBits regTmp.val + natFieldBits leftPC) +
          (codeR.map ramInstrBits).sum + (codeL.map ramInstrBits).sum := by
        simp [leaves, m, codeR, leftPC, codeL, binTreeAux, ramInstrBits]; omega
      rw [hUnf]; dsimp only [codeR, codeL]
      change _ ≤ leaves.length * 1265 + (leaves.map (fun l => natFieldBits l.1.val)).sum; omega

private theorem compileQueryStubsAux_bits_le_gen {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx : Fin r) (qHandlerPC K : ℕ) (hK : K ≤ 198)
    (hSys : regAPtr.val < 32 ∧ regALen.val < 32 ∧ regAOut.val < 32 ∧ regRetIdx.val < 32)
    (hEmb : ∀ j : Fin r_A, natFieldBits (embA j).val ≤ 386 + natFieldBits j.val)
    (hQH : qHandlerPC < 2 ^ K) :
    ∀ (k₀ : ℕ) (sites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A)),
      k₀ + sites.length ≤ 2 ^ K →
      ((compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ sites).map ramInstrBits).sum ≤
        (sites.map (fun s => 2022 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val + natFieldBits s.2.2.2.1.val)).sum
  | _, [], _ => by simp [compileQueryStubsAux]
  | k₀, (_, ptr, len, outR, _) :: rest, hKB => by
      have ih := compileQueryStubsAux_bits_le_gen embA regAPtr regALen regAOut regRetIdx qHandlerPC K hK hSys hEmb hQH (k₀ + 1) rest (by simp at hKB; omega)
      have hP : natFieldBits regAPtr.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.1
      have hL : natFieldBits regALen.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.1
      have hO : natFieldBits regAOut.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.2.1
      have hR : natFieldBits regRetIdx.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.2.2
      have h1 := hEmb ptr; have h2 := hEmb len; have h3 := hEmb outR
      have h4 := natFieldBits_le_398 hK (by simp at hKB; omega : k₀ < 2 ^ K)
      have h5 := natFieldBits_le_398 hK hQH
      simp only [compileQueryStubsAux, compileQueryStub, List.map_append, List.sum_append, List.map, List.sum_cons, List.sum_nil, ramInstrBits]
      omega

private theorem compileHaltStubs_bits_le_gen {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen : Fin r) (hHandlerPC K : ℕ) (hK : K ≤ 198)
    (hSys : regAPtr.val < 32 ∧ regALen.val < 32)
    (hEmb : ∀ j : Fin r_A, natFieldBits (embA j).val ≤ 386 + natFieldBits j.val)
    (hHH : hHandlerPC < 2 ^ K) :
    ∀ (sites : List (ℕ × Fin r_A × Fin r_A)),
      ((compileHaltStubs embA regAPtr regALen hHandlerPC sites).map ramInstrBits).sum ≤
        (sites.map (fun s => 1206 + natFieldBits s.2.1.val + natFieldBits s.2.2.val)).sum
  | [] => by simp [compileHaltStubs]
  | (_, ptr, len) :: rest => by
      have ih := compileHaltStubs_bits_le_gen embA regAPtr regALen hHandlerPC K hK hSys hEmb hHH rest
      have hP : natFieldBits regAPtr.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.1
      have hL : natFieldBits regALen.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2
      have h1 := hEmb ptr; have h2 := hEmb len; have h3 := natFieldBits_le_398 hK hHH
      simp only [compileHaltStubs, compileHaltStub, List.map_append, List.sum_append, List.map, List.sum_cons, List.sum_nil, ramInstrBits]
      omega

private theorem compileAdvBodyAux_bits_le_gen {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (advBasePC qStubsBase hStubsBase faultPC L_A K : ℕ) (hK : K ≤ 198)
    (hEmb : ∀ j : Fin r_A, natFieldBits (embA j).val ≤ 386 + natFieldBits j.val)
    (hAdvEnd : advBasePC + L_A ≤ 2 ^ K) (hFault : faultPC < 2 ^ K) :
    ∀ (pc qOrd hOrd : ℕ) (xs : List (RAMInstr r_A)),
      qStubsBase + 5 * (qOrd + (advQuerySitesAux pc xs).length) ≤ 2 ^ K →
      hStubsBase + 3 * (hOrd + (advHaltSitesAux pc xs).length) ≤ 2 ^ K →
      ((compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd hOrd xs).map ramInstrBits).sum +
        ((advQuerySitesAux pc xs).map (fun s =>
          3673 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val +
            natFieldBits s.2.2.2.1.val + natFieldBits s.2.2.2.2.val)).sum +
        ((advHaltSitesAux pc xs).map (fun s =>
          1206 + natFieldBits s.2.1.val + natFieldBits s.2.2.val)).sum ≤
      512 * (xs.map ramInstrBits).sum + 402
  | _, _, _, [], _, _ => by
      have hF := natFieldBits_le_398 hK hFault
      simp only [compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; omega
  | pc, qOrd, hOrd, instr :: rest, hQB, hHB => by
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      have ih := compileAdvBodyAux_bits_le_gen embA advBasePC qStubsBase hStubsBase faultPC L_A K
        hK hEmb hAdvEnd hFault (pc + 1) qOrd' hOrd' rest
        (by cases instr <;> (simp only [qOrd', advQuerySitesAux, List.length_cons] at hQB ⊢; omega))
        (by cases instr <;> (simp only [hOrd', advHaltSitesAux, List.length_cons] at hHB ⊢; omega))
      have hSafeT : ∀ t, natFieldBits (if t < L_A then advBasePC + t else faultPC) ≤ 398 := fun t => by
        split_ifs with ht
        · exact natFieldBits_le_398 hK (by omega)
        · exact natFieldBits_le_398 hK hFault
      have hFlt := natFieldBits_le_398 hK hFault
      cases instr with
      | const d v =>
          have := hEmb d; have := natFieldBits_ge_two d.val; have := natFieldBits_ge_two v
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | copy d s | load d s | store d s | rand d s =>
          have := hEmb d; have := hEmb s; have := natFieldBits_ge_two d.val; have := natFieldBits_ge_two s.val
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | bin f d j₁ j₂ =>
          have := hEmb d; have := hEmb j₁; have := hEmb j₂
          have := natFieldBits_ge_two d.val; have := natFieldBits_ge_two j₁.val; have := natFieldBits_ge_two j₂.val
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | jump t =>
          have := hSafeT t; have := natFieldBits_ge_two t
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | branch cnd t =>
          have := hSafeT t; have := natFieldBits_ge_two t
          cases cnd with
          | eq j₁ j₂ | lt j₁ j₂ =>
              have := hEmb j₁; have := hEmb j₂; have := natFieldBits_ge_two j₁.val; have := natFieldBits_ge_two j₂.val
              dsimp only [qOrd', hOrd', compileAdvBodyAux, mapCond, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | «macro» m p l o n =>
          have := natFieldBits_ge_two m; have := natFieldBits_ge_two p.val; have := natFieldBits_ge_two l.val
          have := natFieldBits_ge_two o.val; have := natFieldBits_ge_two n.val
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | query p l o n =>
          have hQJump := natFieldBits_le_398 hK (by simp only [advQuerySitesAux, List.length_cons] at hQB; omega : qStubsBase + 5 * qOrd < 2 ^ K)
          have := natFieldBits_ge_two p.val; have := natFieldBits_ge_two l.val; have := natFieldBits_ge_two o.val; have := natFieldBits_ge_two n.val
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega
      | halt p l =>
          have hHJump := natFieldBits_le_398 hK (by simp only [advHaltSitesAux, List.length_cons] at hHB; omega : hStubsBase + 3 * hOrd < 2 ^ K)
          have := natFieldBits_ge_two p.val; have := natFieldBits_ge_two l.val
          dsimp only [qOrd', hOrd', compileAdvBodyAux, advQuerySitesAux, advHaltSitesAux, List.map, List.sum_cons, ramInstrBits] at ih ⊢; omega

private theorem qSites_tree_sum_le {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (hEmb : ∀ j : Fin r_A, natFieldBits (embA j).val ≤ 386 + natFieldBits j.val)
    (advBasePC : ℕ) :
    ∀ (sites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A)),
      sites.length * 1265 + ((advDispLeaves embA advBasePC sites).map (fun l => natFieldBits l.1.val)).sum +
        (sites.map (fun s => 2022 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val + natFieldBits s.2.2.2.1.val)).sum ≤
      (sites.map (fun s => 3673 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val +
        natFieldBits s.2.2.2.1.val + natFieldBits s.2.2.2.2.val)).sum
  | [] => by simp [advDispLeaves]
  | (_, p, l, o, outLen) :: rest => by
      have ih := qSites_tree_sum_le embA hEmb advBasePC rest
      have hE := hEmb outLen
      unfold advDispLeaves at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      linarith

private theorem advQuerySitesAux_pc_lt_early {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)) (s : ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A),
      s ∈ advQuerySitesAux pc xs → s.1 < pc + xs.length
  | _, [], _, hs => by simp [advQuerySitesAux] at hs
  | pc, instr :: rest, s, hs => by
      cases instr with
      | query _ _ _ _ =>
          simp only [advQuerySitesAux, List.mem_cons] at hs
          rcases hs with rfl | hs
          · simp
          · have := advQuerySitesAux_pc_lt_early (pc + 1) rest s hs; simp; omega
      | _ =>
          simp only [advQuerySitesAux] at hs
          have := advQuerySitesAux_pc_lt_early (pc + 1) rest s hs; simp; omega

theorem compileAdvUnit_instrSum_le_gen {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx regTmp regVal : Fin r)
    (advBasePC qHandlerPC hHandlerPC faultPC K : ℕ) (p_A : RAMProgram r_A)
    (hK : K ≤ 198)
    (hSys : regAPtr.val < 32 ∧ regALen.val < 32 ∧ regAOut.val < 32 ∧ regRetIdx.val < 32 ∧
      regTmp.val < 32 ∧ regVal.val < 32)
    (hEmb : ∀ j : Fin r_A, natFieldBits (embA j).val ≤ 386 + natFieldBits j.val)
    (hEnd : advBasePC + (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
      advBasePC qHandlerPC hHandlerPC faultPC p_A).length ≤ 2 ^ K)
    (hQH : qHandlerPC < 2 ^ K) (hHH : hHandlerPC < 2 ^ K) (hFault : faultPC < 2 ^ K) :
    ((compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
        advBasePC qHandlerPC hHandlerPC faultPC p_A).map ramInstrBits).sum ≤
      512 * (p_A.map ramInstrBits).sum + 456 := by
  let qSites := advQuerySitesAux 0 p_A
  let hSites := advHaltSitesAux 0 p_A
  let qStubsBase := advBasePC + p_A.length + 1
  let hStubsBase := qStubsBase + 5 * qSites.length
  let dispBase := hStubsBase + 3 * hSites.length
  let leaves := advDispLeaves embA advBasePC qSites
  have hLenTot : (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
      advBasePC qHandlerPC hHandlerPC faultPC p_A).length =
      (p_A.length + 1) + 5 * qSites.length + 3 * hSites.length +
      (binTreeAux regRetIdx regTmp regVal (advDispFuel qSites.length) 0 dispBase leaves).length := by
    simp [compileAdvUnit, qSites, hSites, qStubsBase, hStubsBase, dispBase, leaves]; omega
  rw [hLenTot] at hEnd
  have hAdvEnd : advBasePC + p_A.length ≤ 2 ^ K := by omega
  have hQB : qStubsBase + 5 * (0 + qSites.length) ≤ 2 ^ K := by dsimp [qStubsBase]; omega
  have hHB : hStubsBase + 3 * (0 + hSites.length) ≤ 2 ^ K := by dsimp [hStubsBase, qStubsBase]; omega
  have hBody := compileAdvBodyAux_bits_le_gen embA advBasePC qStubsBase hStubsBase faultPC p_A.length K hK hEmb hAdvEnd hFault 0 0 0 p_A hQB hHB
  have hQStubs := compileQueryStubsAux_bits_le_gen embA regAPtr regALen regAOut regRetIdx qHandlerPC K hK ⟨hSys.1, hSys.2.1, hSys.2.2.1, hSys.2.2.2.1⟩ hEmb hQH 0 qSites (by omega)
  have hHStubs := compileHaltStubs_bits_le_gen embA regAPtr regALen hHandlerPC K hK ⟨hSys.1, hSys.2.1⟩ hEmb hHH hSites
  have hTreeQ : ((binTreeAux regRetIdx regTmp regVal (advDispFuel qSites.length) 0 dispBase leaves).map ramInstrBits).sum +
      ((compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC 0 qSites).map ramInstrBits).sum ≤
      (qSites.map (fun s => 3673 + natFieldBits s.2.1.val + natFieldBits s.2.2.1.val +
        natFieldBits s.2.2.2.1.val + natFieldBits s.2.2.2.2.val)).sum + 54 := by
    by_cases hne : leaves = []
    · have hq0 : qSites = [] := by cases hq : qSites with | nil => rfl | cons _ _ => simp [leaves, advDispLeaves, hq] at hne
      have hTmpB : natFieldBits regTmp.val ≤ 12 := by simpa using natFieldBits_le_of_lt_pow (k := 5) hSys.2.2.2.2.1
      have h0 : natFieldBits 0 ≤ 2 := by simpa using natFieldBits_le_of_lt_pow (k := 0) Nat.one_pos
      rw [hne, hq0]; simp only [binTreeAux, compileQueryStubsAux, List.map, List.sum_cons, List.sum_nil, ramInstrBits]; omega
    · have hLeavesOK : ∀ l ∈ leaves, l.2 < 2 ^ K := by
        intro l hl; simp only [leaves, advDispLeaves, List.mem_map] at hl
        obtain ⟨⟨pc, p1, p2, p3, p4⟩, hs, rfl⟩ := hl
        have hpc := advQuerySitesAux_pc_lt_early 0 p_A (pc, p1, p2, p3, p4) hs; dsimp only at hpc ⊢; omega
      have hLeavesLen : leaves.length = qSites.length := by simp [leaves, advDispLeaves]
      have hB := ramInstrBits_binTreeAux_le_gen regRetIdx regTmp regVal K hK
        ⟨hSys.2.2.2.1, hSys.2.2.2.2.1, hSys.2.2.2.2.2⟩ (advDispFuel qSites.length) 0 dispBase leaves hne
        (by rw [hLeavesLen]; omega) (by dsimp [dispBase, hStubsBase, qStubsBase] at hEnd ⊢; omega) hLeavesOK
      rw [hLeavesLen] at hB
      have hComb := qSites_tree_sum_le embA hEmb advBasePC qSites
      dsimp only [leaves, qSites] at hQStubs hComb hB ⊢; omega
  dsimp only [compileAdvUnit]; simp only [List.map_append, List.sum_append]
  change ((compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC p_A.length 0 0 p_A).map ramInstrBits).sum +
      ((compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC 0 qSites).map ramInstrBits).sum +
      ((compileHaltStubs embA regAPtr regALen hHandlerPC hSites).map ramInstrBits).sum +
      ((binTreeAux regRetIdx regTmp regVal (advDispFuel qSites.length) 0 dispBase leaves).map ramInstrBits).sum ≤ _
  dsimp only [qSites, hSites] at hHStubs hTreeQ ⊢; omega

theorem compileAdvUnit_ramInstrBits_le {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx regTmp regVal : Fin r)
    (advBasePC qHandlerPC hHandlerPC faultPC K : ℕ) (p_A : RAMProgram r_A)
    (hK : K ≤ 192)
    (hSys : regAPtr.val < 32 ∧ regALen.val < 32 ∧ regAOut.val < 32 ∧ regRetIdx.val < 32 ∧
      regTmp.val < 32 ∧ regVal.val < 32)
    (hr : r ≤ 2 ^ K)
    (hEnd : advBasePC + (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
      advBasePC qHandlerPC hHandlerPC faultPC p_A).length ≤ 2 ^ K)
    (hQH : qHandlerPC < 2 ^ K) (hHH : hHandlerPC < 2 ^ K) (hFault : faultPC < 2 ^ K) :
    ((compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
        advBasePC qHandlerPC hHandlerPC faultPC p_A).map ramInstrBits).sum ≤
      512 * ramProgramBits p_A := by
  have hSum := compileAdvUnit_instrSum_le_gen embA regAPtr regALen regAOut regRetIdx regTmp regVal
    advBasePC qHandlerPC hHandlerPC faultPC K p_A (by omega) hSys
    (fun j => le_trans (natFieldBits_le_of_lt_pow (lt_of_lt_of_le (embA j).isLt hr)) (by omega))
    hEnd hQH hHH hFault
  have hrA := natFieldBits_ge_two r_A; have hpA := natFieldBits_ge_two p_A.length
  unfold ramProgramBits; omega

end AdvCompile

/-! ## 8. Coupled 2-stage game-equivalence wrappers (`KemShCr` & `AeadIndCpa`) -/

section GameCoupling

open SignalPqxdh (Primitives Bytes PrimQuery KemShCrAdv kemShCrExp KemShCr sampleKemKeyGen
  sampleCoins32 primSpec primImpl primBaseImpl kyberCtLen kyberPkLen AeadIndCpaAdv aeadIndCpaExp
  AeadIndCpa sampleMessageKeys80)

/-- **Coupled game equality for `KemShCr` under per-query `ansBudget`** (`primAnsBudget` /
`mprimAnsBudget`). -/
theorem KemShCr_eq_of_coup_ansAt (P : Primitives) (ansBudget : PrimQuery → ℕ)
    (A₁ A₂ : KemShCrAdv)
    (Rel : A₁.State → A₂.State → Prop)
    (hStage1 : ∀ pk sk, (pk, sk) ∈ support (sampleKemKeyGen P) →
      CoupPure (fun x y => x.1 = y.1 ∧ Rel x.2 y.2)
        (simulateQ (restrictAnsAt (spec := primSpec) ansBudget) (A₁.choosePk pk sk))
        (simulateQ (restrictAnsAt (spec := primSpec) ansBudget) (A₂.choosePk pk sk)) ∧
      AllQueriesShortUnderAt ansBudget (primImpl P) (A₂.choosePk pk sk))
    (hStage2 : ∀ pk sk pk' st₁ st₂ r ss ct,
      (pk, sk) ∈ support (sampleKemKeyGen P) →
      (pk', st₂) ∈ support (simulateQ (primBaseImpl P) (A₂.choosePk pk sk)) →
      Rel st₁ st₂ →
      r ∈ support sampleCoins32 →
      P.kemEncaps pk' r = some (ss, ct) →
      eqOnAnsAt (spec := primSpec) ansBudget
        (A₁.findCollision st₁ ss ct) (A₂.findCollision st₂ ss ct) ∧
      AllQueriesShortUnderAt ansBudget (primImpl P) (A₂.findCollision st₂ ss ct)) :
    KemShCr P A₁ = KemShCr P A₂ := by
  suffices hExp : kemShCrExp P A₁ = kemShCrExp P A₂ by unfold KemShCr; rw [hExp]
  unfold kemShCrExp primBaseImpl
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨pk, sk⟩ hks => ?_
  dsimp only
  obtain ⟨hC1, hS1⟩ := hStage1 pk sk hks
  refine simulateQ_bind_eq_of_coup_ansAt_short (primImpl P) hC1 hS1 ?_
  intro ⟨pk₁, st₁⟩ ⟨pk₂, st₂⟩ ⟨hpk, hRel⟩ hMem₂
  dsimp only at hpk
  subst hpk
  refine OracleComp.bind_congr_of_forall_mem_support _ fun r hr => ?_
  cases hEnc : P.kemEncaps pk₁ r with
  | none => rfl
  | some sc =>
      rcases sc with ⟨ss, ct⟩
      dsimp only
      obtain ⟨hEq2, hS2⟩ := hStage2 pk sk pk₁ st₁ st₂ r ss ct hks hMem₂ hRel hr hEnc
      rw [CoupPure.eq (coupPure_simulateQ_of_ansAt (primImpl P) (CoupPure.of_eq hEq2) hS2)]

end GameCoupling

section AllQueriesFitInv

/-- Every decoded value re-encodes in at most the consumed prefix length:
`BitCodec.decode bs = some (x, rem) → (BitCodec.encode x).length + rem.length ≤ bs.length`. -/
class DecodeEncodeLenLe (α : Type) [BitCodec α] : Prop where
  decode_encode_len_le :
    ∀ (bs : List Bool) (x : α) (rem : List Bool),
      BitCodec.decode bs = some (x, rem) →
      (BitCodec.encode x).length + rem.length ≤ bs.length

instance instDecodeEncodeLenLeUnit : DecodeEncodeLenLe Unit where
  decode_encode_len_le bs x rem h := by
    cases x
    simp only [BitCodec.decode, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩
    simp [BitCodec.encode]

instance instDecodeEncodeLenLeBool : DecodeEncodeLenLe Bool where
  decode_encode_len_le bs x rem h := by
    cases bs with
    | nil => simp [BitCodec.decode] at h
    | cons b rest =>
        simp only [BitCodec.decode, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [BitCodec.encode]
        omega

private theorem flatMap_two_len : ∀ (xs : List Bool),
    (xs.flatMap fun b => [true, b]).length = 2 * xs.length
  | [] => rfl
  | _ :: xs => by simp [flatMap_two_len xs]; omega

private theorem decodeFramedBits_len :
    ∀ (bs bits rem : List Bool),
      MainSecurity.instBitCodecNat.decodeFramedBits bs = some (bits, rem) →
      (2 * bits.length + 2) + rem.length = bs.length
  | [], _, _, h => by simp [MainSecurity.instBitCodecNat.decodeFramedBits] at h
  | [true], _, _, h => by simp [MainSecurity.instBitCodecNat.decodeFramedBits] at h
  | [false], _, _, h => by simp [MainSecurity.instBitCodecNat.decodeFramedBits] at h
  | false :: true :: _, _, _, h => by simp [MainSecurity.instBitCodecNat.decodeFramedBits] at h
  | true :: false :: rest, _, _, h => by
      simp only [MainSecurity.instBitCodecNat.decodeFramedBits, Option.map_eq_some_iff] at h
      obtain ⟨⟨acc, tail⟩, hsub, hEq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have ih := decodeFramedBits_len rest acc tail hsub
      simp only [List.length_cons] at ih ⊢; omega
  | true :: true :: rest, _, _, h => by
      simp only [MainSecurity.instBitCodecNat.decodeFramedBits, Option.map_eq_some_iff] at h
      obtain ⟨⟨acc, tail⟩, hsub, hEq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have ih := decodeFramedBits_len rest acc tail hsub
      simp only [List.length_cons] at ih ⊢; omega
  | false :: false :: rest, _, _, h => by
      simp only [MainSecurity.instBitCodecNat.decodeFramedBits, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp; omega

instance instDecodeEncodeLenLeNat : DecodeEncodeLenLe ℕ where
  decode_encode_len_le bs x rem h := by
    simp only [BitCodec.decode, Option.map_eq_some_iff] at h
    obtain ⟨⟨bits, tail⟩, hf, hEq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have hfl := decodeFramedBits_len bs bits tail hf
    have hle := natToBits_length_le bits.length (bitsToNat bits) (bitsToNat_lt_two_pow bits)
    simp only [BitCodec.encode, List.length_append, flatMap_two_len,
      List.length_cons, List.length_nil]
    omega

instance instDecodeEncodeLenLeFin (n : ℕ) : DecodeEncodeLenLe (Fin n) where
  decode_encode_len_le bs x rem h := by
    change (match BitCodec.decode (α := ℕ) bs with
      | some (v, rest) => if hv : v < n then some (⟨v, hv⟩, rest) else none
      | none => none) = some (x, rem) at h
    rcases hN : BitCodec.decode (α := ℕ) bs with _ | ⟨v, rest⟩
    · rw [hN] at h; simp at h
    · rw [hN] at h
      dsimp only at h
      split_ifs at h with hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact DecodeEncodeLenLe.decode_encode_len_le bs v rest hN

instance instDecodeEncodeLenLeBitVec (w : ℕ) : DecodeEncodeLenLe (BitVec w) where
  decode_encode_len_le bs x rem h := by
    simp only [BitCodec.decode] at h
    split_ifs at h with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [BitCodec.encode, List.length_ofFn, List.length_drop]
    omega

instance instDecodeEncodeLenLeUInt8 : DecodeEncodeLenLe UInt8 where
  decode_encode_len_le bs x rem h := by
    simp only [BitCodec.decode, Option.map_eq_some_iff] at h
    obtain ⟨⟨v, tail⟩, hv, hEq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have h1 := DecodeEncodeLenLe.decode_encode_len_le bs v tail hv
    simpa [BitCodec.encode] using h1

instance instDecodeEncodeLenLeUInt32 : DecodeEncodeLenLe UInt32 where
  decode_encode_len_le bs x rem h := by
    simp only [BitCodec.decode, SignalPqxdh.NativeCodecs.dec, Option.map_eq_some_iff] at h
    obtain ⟨⟨v, tail⟩, hv, hEq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    have h1 := DecodeEncodeLenLe.decode_encode_len_le bs v tail hv
    simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc] using h1

instance instDecodeEncodeLenLeOption {α : Type} [BitCodec α] [DecodeEncodeLenLe α] :
    DecodeEncodeLenLe (Option α) where
  decode_encode_len_le bs x rem h := by
    cases bs with
    | nil => simp [BitCodec.decode] at h
    | cons b rest =>
        cases b with
        | false =>
            simp only [BitCodec.decode, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [BitCodec.encode]; omega
        | true =>
            simp only [BitCodec.decode, Option.map_eq_some_iff] at h
            obtain ⟨⟨v, tail⟩, hv, hEq⟩ := h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            have h1 := DecodeEncodeLenLe.decode_encode_len_le rest v tail hv
            simp only [BitCodec.encode, List.length_cons]
            omega

private theorem bind_dec_some {α β : Type} {m : Option (α × List Bool)}
    {f : α × List Bool → Option (β × List Bool)} {y : β × List Bool}
    (h : (do let p ← m; f p) = some y) :
    ∃ a r1, m = some (a, r1) ∧ f (a, r1) = some y := by
  rcases hm : m with _ | ⟨a, r1⟩
  · rw [hm] at h; simp at h
  · rw [hm] at h; exact ⟨a, r1, rfl, h⟩

instance instDecodeEncodeLenLeProd {α β : Type} [BitCodec α] [BitCodec β]
    [DecodeEncodeLenLe α] [DecodeEncodeLenLe β] :
    DecodeEncodeLenLe (α × β) where
  decode_encode_len_le bs x rem h := by
    change (do
      let (a, r1) ← BitCodec.decode (α := α) bs
      let (b, r2) ← BitCodec.decode (α := β) r1
      some ((a, b), r2)) = some (x, rem) at h
    rcases ha : BitCodec.decode (α := α) bs with _ | ⟨a, r1⟩
    · rw [ha] at h; simp at h
    · rw [ha] at h; dsimp only [Bind.bind, Option.bind] at h
      rcases hb : BitCodec.decode (α := β) r1 with _ | ⟨b, r2⟩
      · rw [hb] at h; simp at h
      · rw [hb] at h; dsimp only [Bind.bind, Option.bind] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := DecodeEncodeLenLe.decode_encode_len_le bs a r1 ha
        have h2 := DecodeEncodeLenLe.decode_encode_len_le r1 b r2 hb
        rw [show BitCodec.encode (a, b) = BitCodec.encode a ++ BitCodec.encode b from rfl,
          List.length_append]
        omega

instance instDecodeEncodeLenLeSum {α β : Type} [BitCodec α] [BitCodec β]
    [DecodeEncodeLenLe α] [DecodeEncodeLenLe β] :
    DecodeEncodeLenLe (α ⊕ β) where
  decode_encode_len_le bs x rem h := by
    cases bs with
    | nil => simp [BitCodec.decode] at h
    | cons b rest =>
        cases b with
        | false =>
            simp only [BitCodec.decode, Option.map_eq_some_iff] at h
            obtain ⟨⟨a, tail⟩, ha, hEq⟩ := h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            have h1 := DecodeEncodeLenLe.decode_encode_len_le rest a tail ha
            simp only [BitCodec.encode, List.length_cons]
            omega
        | true =>
            simp only [BitCodec.decode, Option.map_eq_some_iff] at h
            obtain ⟨⟨v, tail⟩, hv, hEq⟩ := h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            have h1 := DecodeEncodeLenLe.decode_encode_len_le rest v tail hv
            simp only [BitCodec.encode, List.length_cons]
            omega

private theorem decodeList_len {α : Type} [BitCodec α] [DecodeEncodeLenLe α] :
    ∀ (fuel : ℕ) (bs : List Bool) (xs : List α) (rem : List Bool),
      MainSecurity.instBitCodecList.decodeList fuel bs = some (xs, rem) →
      (MainSecurity.instBitCodecList.encodeList xs).length + rem.length ≤ bs.length
  | 0, _, _, _, h => by simp [MainSecurity.instBitCodecList.decodeList] at h
  | _ + 1, [], _, _, h => by simp [MainSecurity.instBitCodecList.decodeList] at h
  | _ + 1, false :: rest, xs, rem, h => by
      simp only [MainSecurity.instBitCodecList.decodeList, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [MainSecurity.instBitCodecList.encodeList]; omega
  | fuel + 1, true :: rest, xs, rem, h => by
      rw [MainSecurity.instBitCodecList.decodeList] at h
      rcases ha : BitCodec.decode (α := α) rest with _ | ⟨a, r1⟩
      · rw [ha] at h; simp at h
      · rw [ha] at h; dsimp only [Bind.bind, Option.bind] at h
        rcases hxs : MainSecurity.instBitCodecList.decodeList (α := α) fuel r1 with _ | ⟨xs', r2⟩
        · rw [hxs] at h; simp at h
        · rw [hxs] at h; dsimp only [Bind.bind, Option.bind] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := DecodeEncodeLenLe.decode_encode_len_le rest a r1 ha
          have h2 := decodeList_len fuel r1 xs' r2 hxs
          simp only [MainSecurity.instBitCodecList.encodeList, List.length_cons, List.length_append]
          omega

instance instDecodeEncodeLenLeList {α : Type} [BitCodec α] [DecodeEncodeLenLe α] :
    DecodeEncodeLenLe (List α) where
  decode_encode_len_le bs x rem h := by
    simp only [BitCodec.decode] at h
    exact decodeList_len bs.length bs x rem h

private theorem decodeVector_len {α : Type} [BitCodec α] [DecodeEncodeLenLe α] :
    ∀ (m : ℕ) (bs : List Bool) (v : List.Vector α m) (rem : List Bool),
      MainSecurity.instBitCodecVector.decodeVector m bs = some (v, rem) →
      (v.toList.flatMap BitCodec.encode).length + rem.length ≤ bs.length
  | 0, bs, v, rem, h => by
      simp only [MainSecurity.instBitCodecVector.decodeVector, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  | k + 1, bs, v, rem, h => by
      rw [MainSecurity.instBitCodecVector.decodeVector] at h
      rcases ha : BitCodec.decode (α := α) bs with _ | ⟨a, r1⟩
      · rw [ha] at h; simp at h
      · rw [ha] at h; dsimp only [Bind.bind, Option.bind] at h
        rcases hxs : MainSecurity.instBitCodecVector.decodeVector (α := α) k r1 with _ | ⟨xs, r2⟩
        · rw [hxs] at h; simp at h
        · rw [hxs] at h; dsimp only [Bind.bind, Option.bind] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 := DecodeEncodeLenLe.decode_encode_len_le bs a r1 ha
          have h2 := decodeVector_len k r1 xs r2 hxs
          simp only [List.Vector.toList_cons, List.flatMap_cons, List.length_append]
          omega

instance instDecodeEncodeLenLeVector {α : Type} [BitCodec α] [DecodeEncodeLenLe α] (n : ℕ) :
    DecodeEncodeLenLe (List.Vector α n) where
  decode_encode_len_le bs x rem h := by
    simp only [BitCodec.decode] at h
    exact decodeVector_len n bs x rem h

/-- Generic `DecodeEncodeLenLe` constructor for `BitCodec.via` codecs (`SessionCodecs`). -/
theorem decodeEncodeLenLe_of_via {α β : Type} [cα : BitCodec α] [DecodeEncodeLenLe α]
    (toF : β → α) (fromF : α → β)
    (hLen : ∀ a : α, (cα.encode (toF (fromF a))).length ≤ (cα.encode a).length) :
    @DecodeEncodeLenLe β ⟨fun b => cα.encode (toF b),
      fun bs => (cα.decode bs).map fun (a, r) => (fromF a, r)⟩ := by
  let _ : BitCodec β := ⟨fun b => cα.encode (toF b),
    fun bs => (cα.decode bs).map fun (a, r) => (fromF a, r)⟩
  refine ⟨fun bs x rem h => ?_⟩
  simp only [BitCodec.decode, Option.map_eq_some_iff] at h
  obtain ⟨⟨a, r⟩, ha, hEq⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  have h1 := DecodeEncodeLenLe.decode_encode_len_le bs a r ha
  have h2 := hLen a
  change (cα.encode (toF (fromF a))).length + r.length ≤ bs.length
  omega

private theorem decode_len_3 {α β γ δ : Type} [BitCodec α] [BitCodec β] [BitCodec γ] [BitCodec δ]
    [DecodeEncodeLenLe α] [DecodeEncodeLenLe β] [DecodeEncodeLenLe γ]
    {bs rem : List Bool} {x : δ} (f : α → β → γ → δ)
    (hEnc : ∀ a b c, BitCodec.encode (f a b c) = BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c)
    (h : ((BitCodec.decode bs).bind fun (a, r1) => (BitCodec.decode r1).bind fun (b, r2) =>
      (BitCodec.decode r2).bind fun (c, r3) => some (f a b c, r3)) = some (x, rem)) :
    (BitCodec.encode x).length + rem.length ≤ bs.length := by
  obtain ⟨a, r1, ha, h⟩ := bind_dec_some h
  obtain ⟨b, r2, hb, h⟩ := bind_dec_some h
  obtain ⟨c, r3, hc, h⟩ := bind_dec_some h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  have := DecodeEncodeLenLe.decode_encode_len_le bs a r1 ha
  have := DecodeEncodeLenLe.decode_encode_len_le r1 b r2 hb
  have := DecodeEncodeLenLe.decode_encode_len_le r2 c r3 hc
  rw [hEnc, List.length_append, List.length_append]; omega

instance instDecodeEncodeLenLeDRKey : DecodeEncodeLenLe SignalPqxdh.DRKey where
  decode_encode_len_le _ _ _ h :=
    decode_len_3 (fun a b c => ({ rootKey := a, chainKey := b, pqrKey := c } : SignalPqxdh.DRKey))
      (fun _ _ _ => rfl) h

instance instDecodeEncodeLenLeMessageKeys : DecodeEncodeLenLe SignalPqxdh.MessageKeys where
  decode_encode_len_le _ _ _ h :=
    decode_len_3 (fun a b c => ({ cipherKey := a, macKey := b, iv := c } : SignalPqxdh.MessageKeys))
      (fun _ _ _ => rfl) h

private theorem dec_tag_1 {α : Type} [BitCodec α] [DecodeEncodeLenLe α]
    {bs r0 rem : List Bool} {t : ℕ} {x : SignalPqxdh.PrimQuery} {f : α → SignalPqxdh.PrimQuery}
    (h0 : (BitCodec.encode t).length + r0.length ≤ bs.length)
    (h : ((BitCodec.decode r0).bind fun p => some (f p.1, p.2)) = some (x, rem))
    (hEnc : ∀ a, BitCodec.encode (f a) = BitCodec.encode t ++ BitCodec.encode a) :
    (BitCodec.encode x).length + rem.length ≤ bs.length := by
  obtain ⟨a, r1, ha, h⟩ := bind_dec_some h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  have := DecodeEncodeLenLe.decode_encode_len_le r0 a r1 ha
  rw [hEnc, List.length_append]; omega

private theorem dec_tag_2 {α β : Type} [BitCodec α] [BitCodec β]
    [DecodeEncodeLenLe α] [DecodeEncodeLenLe β]
    {bs r0 rem : List Bool} {t : ℕ} {x : SignalPqxdh.PrimQuery} {f : α → β → SignalPqxdh.PrimQuery}
    (h0 : (BitCodec.encode t).length + r0.length ≤ bs.length)
    (h : ((BitCodec.decode r0).bind fun p => (BitCodec.decode p.2).bind fun q => some (f p.1 q.1, q.2)) = some (x, rem))
    (hEnc : ∀ a b, BitCodec.encode (f a b) = BitCodec.encode t ++ BitCodec.encode a ++ BitCodec.encode b) :
    (BitCodec.encode x).length + rem.length ≤ bs.length := by
  obtain ⟨a, r1, ha, h⟩ := bind_dec_some h
  obtain ⟨b, r2, hb, h⟩ := bind_dec_some h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  have := DecodeEncodeLenLe.decode_encode_len_le r0 a r1 ha
  have := DecodeEncodeLenLe.decode_encode_len_le r1 b r2 hb
  rw [hEnc, List.length_append, List.length_append]; omega

private theorem dec_tag_3 {α β γ : Type} [BitCodec α] [BitCodec β] [BitCodec γ]
    [DecodeEncodeLenLe α] [DecodeEncodeLenLe β] [DecodeEncodeLenLe γ]
    {bs r0 rem : List Bool} {t : ℕ} {x : SignalPqxdh.PrimQuery} {f : α → β → γ → SignalPqxdh.PrimQuery}
    (h0 : (BitCodec.encode t).length + r0.length ≤ bs.length)
    (h : ((BitCodec.decode r0).bind fun p => (BitCodec.decode p.2).bind fun q =>
      (BitCodec.decode q.2).bind fun r => some (f p.1 q.1 r.1, r.2)) = some (x, rem))
    (hEnc : ∀ a b c, BitCodec.encode (f a b c) = BitCodec.encode t ++ BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c) :
    (BitCodec.encode x).length + rem.length ≤ bs.length := by
  obtain ⟨a, r1, ha, h⟩ := bind_dec_some h
  obtain ⟨b, r2, hb, h⟩ := bind_dec_some h
  obtain ⟨c, r3, hc, h⟩ := bind_dec_some h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  have := DecodeEncodeLenLe.decode_encode_len_le r0 a r1 ha
  have := DecodeEncodeLenLe.decode_encode_len_le r1 b r2 hb
  have := DecodeEncodeLenLe.decode_encode_len_le r2 c r3 hc
  rw [hEnc, List.length_append, List.length_append, List.length_append]; omega

instance instDecodeEncodeLenLePrimQuery : DecodeEncodeLenLe SignalPqxdh.PrimQuery where
  decode_encode_len_le bs x rem h := by
    change SignalPqxdh.NativeCodecs.instBitCodecPrimQuery.decode bs = some (x, rem) at h
    unfold SignalPqxdh.NativeCodecs.instBitCodecPrimQuery SignalPqxdh.NativeCodecs.dec at h
    dsimp only at h
    obtain ⟨t, r0, ht, h⟩ := bind_dec_some h
    have h0 := DecodeEncodeLenLe.decode_encode_len_le bs t r0 ht
    rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t'
    all_goals first
      | (simp at h; done)
      | exact dec_tag_1 h0 h (fun _ => rfl)
      | exact dec_tag_2 h0 h (fun _ _ => rfl)
      | exact dec_tag_3 h0 h (fun _ _ _ => rfl)

/-- Invariant-guided query-width contract (`RAMMacros.none`): `Inv` is preserved across `.next`
transitions and every non-faulting `.query` from an `Inv`-configuration emits `(encode q).length ≤ n_q`. -/
structure CfgAllQueriesFit {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime n_q : ℕ)
    (Inv : RAMCfg r → Prop) : Prop where
  inv_next :
    ∀ {c c' : RAMCfg r}, Inv c →
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
      Inv c'
  query_fit :
    ∀ {c : RAMCfg r} {ptr len outR outLen : Fin r} {q : spec.Domain} {rem : List Bool},
      Inv c →
      p[c.pc]? = some (.query ptr len outR outLen) →
      c.time + ramInstrPreCost w RAMMacros.none (.query ptr len outR outLen) c.data.regs ≤ maxTime →
      Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) →
      BitCodec.decode (α := spec.Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) →
      (BitCodec.encode q).length ≤ n_q

/-- Build `CfgAllQueriesFit` directly from a register bound `c.data.regs len ≤ n_q` at `.query` PCs
whenever `DecodeEncodeLenLe spec.Domain` holds. -/
theorem allQueriesFit_bind {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} {α β : Type} {X : OracleComp (unifSpec + G) α}
    {f : α → OracleComp (unifSpec + G) β}
    (hX : AllQueriesFit n X)
    (hf : ∀ a ∈ support X, AllQueriesFit n (f a)) :
    AllQueriesFit n (X >>= f) := by
  induction X using OracleComp.inductionOn with
  | pure a =>
      rw [pure_bind]
      exact hf a (by simp)
  | query_bind t mx ih =>
      rw [bind_assoc]
      rcases t with s | q
      · change ∀ u, AllQueriesFit n (mx u >>= f)
        intro u
        exact ih u (hX u) fun a ha => hf a (by rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)
      · change (BitCodec.encode q).length ≤ n ∧ ∀ u, AllQueriesFit n (mx u >>= f)
        exact ⟨hX.1, fun u => ih u (hX.2 u) fun a ha =>
          hf a (by rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)⟩

private theorem allQueriesFit_stepQuery_inl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] {n : ℕ} {α : Type} (s : ℕ)
    (mx : (unifSpec + spec).Range (.inl s) → OracleComp (unifSpec + spec) α)
    (h : ∀ u, AllQueriesFit n (mx u)) :
    AllQueriesFit n
      ((OracleSpec.query (spec := unifSpec + spec) (.inl s) :
        OracleComp (unifSpec + spec) _) >>= mx) := by
  change AllQueriesFit n (liftM ((unifSpec + spec).query (.inl s)) >>= mx)
  exact h

private theorem allQueriesFit_stepQuery_inr {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] {n : ℕ} {α : Type} (q : spec.Domain)
    (mx : (unifSpec + spec).Range (.inr q) → OracleComp (unifSpec + spec) α)
    (hlen : (BitCodec.encode q).length ≤ n)
    (h : ∀ u, AllQueriesFit n (mx u)) :
    AllQueriesFit n
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) _) >>= mx) := by
  change AllQueriesFit n (liftM ((unifSpec + spec).query (.inr q)) >>= mx)
  exact ⟨hlen, h⟩

theorem allQueriesFit_ramRunWithin_of_cfgFit {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime n_q : ℕ} {p : RAMProgram r} {Inv : RAMCfg r → Prop}
    (hF : CfgAllQueriesFit spec w p maxTime n_q Inv) :
    ∀ (fuel : ℕ) {c : RAMCfg r}, Inv c →
      AllQueriesFit n_q (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c)
  | 0, _, _ => trivial
  | fuel + 1, c, hInv => by
      simp only [ramRunWithin]
      have hNextF : ∀ c' : RAMCfg r,
          RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
          AllQueriesFit n_q (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c') :=
        fun c' hst => allQueriesFit_ramRunWithin_of_cfgFit hF fuel (hF.inv_next hInv hst)
      unfold ramStepWithin
      rcases hp : p[c.pc]? with _ | instr
      · trivial
      · dsimp only
        split_ifs with hpre
        · cases instr with
          | const d v =>
              rw [bind_assoc]; unfold ramStep; simp only [hp]
              split_ifs with hFi
              · simp only [pure_bind]; split_ifs with hT
                · simp only [pure_bind]; apply hNextF
                  unfold ramStepWithin ramStep; simp [hp, hpre, hFi, hT]
                · trivial
              · trivial
          | copy d s =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, pure_bind]
              split_ifs with hT
              · simp only [pure_bind]; apply hNextF
                unfold ramStepWithin ramStep; simp [hp, hpre, hT]
              · trivial
          | bin f d i j =>
              rw [bind_assoc]; unfold ramStep; simp only [hp]
              split_ifs with hFi
              · simp only [pure_bind]; split_ifs with hT
                · simp only [pure_bind]; apply hNextF
                  unfold ramStepWithin ramStep; simp [hp, hpre, hFi, hT]
                · trivial
              · trivial
          | load d a =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, pure_bind]
              split_ifs with hT
              · simp only [pure_bind]; apply hNextF
                unfold ramStepWithin ramStep; simp [hp, hpre, hT]
              · trivial
          | store a s =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, pure_bind]
              split_ifs with hT
              · simp only [pure_bind]; apply hNextF
                unfold ramStepWithin ramStep; simp [hp, hpre, hT]
              · trivial
          | jump t =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, pure_bind]
              split_ifs with hT
              · simp only [pure_bind]; apply hNextF
                unfold ramStepWithin ramStep; simp [hp, hpre, hT]
              · trivial
          | branch cnd t =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, pure_bind]
              by_cases hT : c.time + 1 ≤ maxTime
              · simp only [hT, ite_true, pure_bind]; apply hNextF
                unfold ramStepWithin ramStep; simp [hp, hpre, hT]
              · simp only [hT, ite_false, pure_bind]; trivial
          | rand d s =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, bind_assoc]
              refine allQueriesFit_stepQuery_inl (c.data.regs s) _ fun v => ?_
              split_ifs with hFi
              · simp only [pure_bind]; split_ifs with hT
                · simp only [pure_bind]; apply hNextF
                  unfold ramStepWithin ramStep
                  simp only [hp, hpre, ite_true, bind_assoc, mem_support_bind_iff]
                  exact ⟨v, by simp, by simp [hFi, hT]⟩
                · trivial
              · trivial
          | query ptr len outR outLen =>
              rw [bind_assoc]; unfold ramStep; simp only [hp]
              split_ifs with hFA
              · cases hDec : BitCodec.decode (α := spec.Domain)
                    (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                | none => simp only [pure_bind]; trivial
                | some qr =>
                    simp only [bind_assoc]
                    refine allQueriesFit_stepQuery_inr qr.1 _
                      (hF.query_fit hInv hp hpre hFA hDec) fun ans => ?_
                    split_ifs with hFO
                    · simp only [pure_bind]; split_ifs with hT
                      · simp only [pure_bind]; apply hNextF
                        unfold ramStepWithin ramStep
                        simp only [hp, hpre, ite_true, hFA, hDec, bind_assoc, mem_support_bind_iff]
                        exact ⟨ans, by simp, by simp [hFO, hT]⟩
                      · trivial
                    · trivial
              · simp only [pure_bind]; trivial
          | «macro» id ptr len outR outLen =>
              rw [bind_assoc]; unfold ramStep; simp only [hp]
              split_ifs with hFA <;> (simp only [RAMMacros.none, pure_bind]; trivial)
          | halt ptr len =>
              rw [bind_assoc]; unfold ramStep; simp only [hp]
              split_ifs with hFA
              · simp only [pure_bind]; split_ifs <;> (simp only [pure_bind]; trivial)
              · simp only [pure_bind]; trivial
        · simp only [pure_bind]; trivial

theorem allQueriesFit_ramRunPhase_of_cfgFit {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T n_q : ℕ} {p : RAMProgram r} {Inv : RAMCfg r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hF : CfgAllQueriesFit spec w p T n_q Inv)
    (hInit : ∀ c₀, ramLoad w snap bs = some c₀ → Inv c₀) :
    AllQueriesFit n_q (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs) := by
  unfold ramRunPhase
  cases hL : ramLoad w snap bs with
  | none => trivial
  | some c₀ => exact allQueriesFit_ramRunWithin_of_cfgFit hF T (hInit c₀ hL)

end AllQueriesFitInv

/-! ## 10. Bank-0 adversary step classifier (`adv_step_classify`) -/

section AdvStepSim

private theorem unpackWords_congr_below {w addrBound : ℕ} {m₁ m₂ : ℕ → ℕ} {a n : ℕ}
    (hMem : ∀ x < addrBound, m₁ x = m₂ x)
    (hIco : ∀ x ∈ Finset.Ico a (a + wordsFor w n), x < addrBound) :
    unpackWords w m₁ a n = unpackWords w m₂ a n := by
  unfold unpackWords
  congr 1
  refine List.flatMap_congr fun j hj => ?_
  rw [List.mem_range] at hj
  rw [hMem (a + j) (hIco (a + j) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))]

private theorem mem_supportAnsAt_pure {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansBudget : G.Domain → ℕ) {α : Type} (x : α) :
    x ∈ supportAnsAt (spec := G) ansBudget (pure x) := by
  simp [supportAnsAt]

private theorem mem_supportAnsAt_inl {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansBudget : G.Domain → ℕ} {α : Type} (u : ℕ)
    (k : Fin (u + 1) → OracleComp (unifSpec + G) α) (v : Fin (u + 1)) {x : α}
    (hx : x ∈ supportAnsAt (spec := G) ansBudget (k v)) :
    x ∈ supportAnsAt (spec := G) ansBudget
      ((OracleSpec.query (spec := unifSpec + G) (.inl u) :
        OracleComp (unifSpec + G) (Fin (u + 1))) >>= k) := by
  simp only [supportAnsAt, simulateQ_bind] at hx ⊢
  rw [mem_support_bind_iff]
  exact ⟨v, by simp [restrictAnsAt], hx⟩

private theorem mem_supportAnsAt_inr {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansBudget : G.Domain → ℕ} {α : Type} (gq : G.Domain)
    (k : G.Range gq → OracleComp (unifSpec + G) α) (ans : G.Range gq)
    (hShort : ShortAnsAt G ansBudget gq ans) {x : α}
    (hx : x ∈ supportAnsAt (spec := G) ansBudget (k ans)) :
    x ∈ supportAnsAt (spec := G) ansBudget
      ((OracleSpec.query (spec := unifSpec + G) (.inr gq) :
        OracleComp (unifSpec + G) (G.Range gq)) >>= k) := by
  simp only [supportAnsAt, simulateQ_bind] at hx ⊢
  rw [mem_support_bind_iff]
  refine ⟨ans, ?_, hx⟩
  change ans ∈ support (restrictAnsAt (spec := G) ansBudget (.inr gq))
  simp only [restrictAnsAt, support_map, Set.mem_image]
  exact ⟨⟨ans, hShort⟩, by simp, rfl⟩

private def evalCondA {r : ℕ} (cnd : RAMCond r) (regs : Fin r → ℕ) : Bool :=
  match cnd with
  | .eq i j => decide (regs i = regs j)
  | .lt i j => decide (regs i < regs j)

/-- Four-way outcome of one non-faulting step of `p_A` at `c_A` under per-query `ansBudget_A`
paired with its compiled bank-0 counterpart `c_L` inside host program `p`. -/
inductive AdvStepOutcomeAt {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx : Fin r)
    (w T_A Q_A Sp_A : ℕ) (ansBudget_A : G.Domain → ℕ)
    (addrBound maxTime_L advBasePC qHandlerPC hHandlerPC : ℕ)
    (p_A : RAMProgram r_A) (p : RAMProgram r)
    (post_A : List Bool → RAMSnapshot r_A → Prop)
    (fuel : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg r) : Prop where
  | detStep (c_A' : RAMCfg r_A) :
      ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A') →
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ansBudget_A (fun s => ∀ x ∈ s, x < addrBound)
        post_A fuel c_A' →
      c_A'.time = c_A.time + 1 →
      c_A'.queries = c_A.queries →
      (c_L.time + 1 ≤ maxTime_L →
        ∃ c_L' : RAMCfg r,
          ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
          c_L'.pc = advBasePC + c_A'.pc ∧
          (∀ j : Fin r_A, c_L'.data.regs (embA j) = c_A'.data.regs j) ∧
          (∀ rg : Fin r, (∀ j, rg ≠ embA j) → c_L'.data.regs rg = c_L.data.regs rg) ∧
          (∀ a < addrBound, c_L'.data.mem a = c_A'.data.mem a) ∧
          (∀ a, addrBound ≤ a → c_L'.data.mem a = c_L.data.mem a) ∧
          c_L'.time = c_L.time + 1 ∧
          c_L'.queries = c_L.queries ∧
          c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 addrBound) →
      AdvStepOutcomeAt G W embA regAPtr regALen regAOut regRetIdx w T_A Q_A Sp_A ansBudget_A
        addrBound maxTime_L advBasePC qHandlerPC hHandlerPC p_A p post_A fuel c_A c_L
  | randStep (d s : Fin r_A) (c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A) :
      p_A[c_A.pc]? = some (.rand d s) →
      c_A.time + 1 ≤ T_A →
      ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
        ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) :
            OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>=
          fun v => pure (.next (c_A_next v))) →
      (∀ v, ramRunHaltsAt G w p_A T_A Q_A Sp_A ansBudget_A (fun x => ∀ a ∈ x, a < addrBound)
        post_A fuel (c_A_next v)) →
      (∀ v, (c_A_next v).time = c_A.time + 1 ∧ (c_A_next v).queries = c_A.queries) →
      (c_L.time + 1 ≤ maxTime_L →
        ∃ c_L_next : Fin (c_A.data.regs s + 1) → RAMCfg r,
          ramExec (spec := W) w p maxTime_L c_L =
            ((OracleSpec.query (spec := unifSpec + W) (.inl (c_A.data.regs s)) :
                OracleComp (unifSpec + W) (Fin (c_A.data.regs s + 1))) >>=
              fun v => ramExec (spec := W) w p maxTime_L (c_L_next v)) ∧
          ∀ v,
            (c_L_next v).pc = advBasePC + (c_A_next v).pc ∧
            (∀ j : Fin r_A, (c_L_next v).data.regs (embA j) = (c_A_next v).data.regs j) ∧
            (∀ rg : Fin r, (∀ j, rg ≠ embA j) → (c_L_next v).data.regs rg = c_L.data.regs rg) ∧
            (c_L_next v).data.mem = c_L.data.mem ∧
            (c_L_next v).time = c_L.time + 1 ∧
            (c_L_next v).queries = c_L.queries ∧
            (c_L_next v).touched = c_L.touched) →
      AdvStepOutcomeAt G W embA regAPtr regALen regAOut regRetIdx w T_A Q_A Sp_A ansBudget_A
        addrBound maxTime_L advBasePC qHandlerPC hHandlerPC p_A p post_A fuel c_A c_L
  | querySite (ptr len outR outLen : Fin r_A) (k : ℕ) (gq : G.Domain) (rem : List Bool) :
      p_A[c_A.pc]? = some (.query ptr len outR outLen) →
      (∃ hk : k < (advQuerySitesAux 0 p_A).length,
        (advQuerySitesAux 0 p_A)[k] = (c_A.pc, ptr, len, outR, outLen)) →
      c_A.queries + 1 ≤ Q_A →
      c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A →
      Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) →
      (∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)),
        x < addrBound) →
      unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) =
        unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) →
      BitCodec.decode (α := G.Domain)
        (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem) →
      (∀ ans : G.Range gq, ShortAnsAt G ansBudget_A gq ans →
        let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
        let ws := packBits w bits
        let c_A' : RAMCfg r_A :=
          { pc := c_A.pc + 1
            data := ⟨Function.update c_A.data.regs outLen bits.length,
              writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
            time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
            queries := c_A.queries + 1
            touched := c_A.touched ∪
              Finset.Ico (c_A.data.regs ptr)
                (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
        Fits w bits.length ∧
        Fits w (c_A.data.regs outR + ws.length) ∧
        c_A'.time ≤ T_A ∧
        (∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length), x < addrBound) ∧
        ramRunHaltsAt G w p_A T_A Q_A Sp_A ansBudget_A (fun s => ∀ x ∈ s, x < addrBound)
          post_A fuel c_A') →
      (Fits w k → c_L.time + 6 ≤ maxTime_L →
        ∃ c_L' : RAMCfg r,
          ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
          c_L'.pc = qHandlerPC ∧
          c_L'.data.mem = c_L.data.mem ∧
          c_L'.queries = c_L.queries ∧
          c_L'.touched = c_L.touched ∧
          c_L'.time ≤ c_L.time + 6 ∧
          c_L'.data.regs regAPtr = c_A.data.regs ptr ∧
          c_L'.data.regs regALen = c_A.data.regs len ∧
          c_L'.data.regs regAOut = c_A.data.regs outR ∧
          c_L'.data.regs regRetIdx = k ∧
          ∀ rg : Fin r, rg ∉ [regAPtr, regALen, regAOut, regRetIdx] →
            c_L'.data.regs rg = c_L.data.regs rg) →
      AdvStepOutcomeAt G W embA regAPtr regALen regAOut regRetIdx w T_A Q_A Sp_A ansBudget_A
        addrBound maxTime_L advBasePC qHandlerPC hHandlerPC p_A p post_A fuel c_A c_L
  | haltSite (ptr len : Fin r_A) (outBits : List Bool) (c_A' : RAMCfg r_A) :
      p_A[c_A.pc]? = some (.halt ptr len) →
      ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.halt outBits c_A') →
      outBits = unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) →
      unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = outBits →
      c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A →
      Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) →
      (∀ x ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)),
        x < addrBound) →
      post_A outBits ⟨c_A'.data, c_A'.touched⟩ →
      (c_L.time + 4 ≤ maxTime_L →
        ∃ c_L' : RAMCfg r,
          ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
          c_L'.pc = hHandlerPC ∧
          c_L'.data.mem = c_L.data.mem ∧
          c_L'.queries = c_L.queries ∧
          c_L'.touched = c_L.touched ∧
          c_L'.time ≤ c_L.time + 4 ∧
          c_L'.data.regs regAPtr = c_A.data.regs ptr ∧
          c_L'.data.regs regALen = c_A.data.regs len ∧
          ∀ rg : Fin r, rg ∉ [regAPtr, regALen] → c_L'.data.regs rg = c_L.data.regs rg) →
      AdvStepOutcomeAt G W embA regAPtr regALen regAOut regRetIdx w T_A Q_A Sp_A ansBudget_A
        addrBound maxTime_L advBasePC qHandlerPC hHandlerPC p_A p post_A fuel c_A c_L

/-- Uniform `AdvStepOutcome` (`ansBudget_A = fun _ => nAns_A`). -/
abbrev AdvStepOutcome {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r_A r : ℕ} (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx : Fin r)
    (w T_A Q_A Sp_A nAns_A addrBound maxTime_L advBasePC qHandlerPC hHandlerPC : ℕ)
    (p_A : RAMProgram r_A) (p : RAMProgram r)
    (post_A : List Bool → RAMSnapshot r_A → Prop)
    (fuel : ℕ) (c_A : RAMCfg r_A) (c_L : RAMCfg r) : Prop :=
  AdvStepOutcomeAt G W embA regAPtr regALen regAOut regRetIdx w T_A Q_A Sp_A (fun _ => nAns_A)
    addrBound maxTime_L advBasePC qHandlerPC hHandlerPC p_A p post_A fuel c_A c_L

/-- **Universal single-step bank-0 adversary classifier (`adv_step_classify_at`)** under per-query
`ansBudget_A : G.Domain → ℕ`. -/
theorem adv_step_classify_at {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r_A r : ℕ} (embA : Fin r_A → Fin r) (hInjA : Function.Injective embA)
    (regAPtr regALen regAOut regRetIdx regTmp regVal : Fin r)
    (hNodup : List.Nodup [regAPtr, regALen, regAOut, regRetIdx])
    (hDisjA : ∀ j : Fin r_A, embA j ∉ [regAPtr, regALen, regAOut, regRetIdx])
    {w T_A Q_A Sp_A : ℕ} {ansBudget_A : G.Domain → ℕ}
    {addrBound maxTime_L advBasePC qHandlerPC hHandlerPC faultPC : ℕ}
    {p_A : RAMProgram r_A} {p : RAMProgram r}
    {post_A : List Bool → RAMSnapshot r_A → Prop}
    {fuel : ℕ} {c_A : RAMCfg r_A} {c_L : RAMCfg r}
    (hProg : ProgAt p advBasePC
      (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
        advBasePC qHandlerPC hHandlerPC faultPC p_A))
    (hHalts : ramRunHaltsAt G w p_A T_A Q_A Sp_A ansBudget_A (fun s => ∀ x ∈ s, x < addrBound)
      post_A (fuel + 1) c_A)
    (hpcL : c_L.pc = advBasePC + c_A.pc)
    (hRegs : ∀ j : Fin r_A, c_L.data.regs (embA j) = c_A.data.regs j)
    (hMem : ∀ a < addrBound, c_L.data.mem a = c_A.data.mem a) :
    AdvStepOutcomeAt G W embA regAPtr regALen regAOut regRetIdx w T_A Q_A Sp_A ansBudget_A
      addrBound maxTime_L advBasePC qHandlerPC hHandlerPC p_A p post_A fuel c_A c_L := by
  have hpc_lt : c_A.pc < p_A.length := pc_lt_length_of_ramRunHaltsAt G hHalts
  obtain ⟨_, _, _, _, hPreQ, hStep⟩ := hHalts
  obtain ⟨hP012, _⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, hPHStubs0⟩ := ProgAt.split_append hP012
  obtain ⟨hPBody, hPQStubs0⟩ := ProgAt.split_append hP01
  let qStubsBase := advBasePC + p_A.length + 1
  let hStubsBase := qStubsBase + 5 * (advQuerySitesAux 0 p_A).length
  have hPQStubs : ProgAt p qStubsBase
      (compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC 0
        (advQuerySitesAux 0 p_A)) := by
    have hOffQ : advBasePC + (p_A.length + 1) = qStubsBase := by dsimp [qStubsBase]; omega
    simpa [hOffQ] using hPQStubs0
  have hPHStubs : ProgAt p hStubsBase
      (compileHaltStubs embA regAPtr regALen hHandlerPC (advHaltSitesAux 0 p_A)) := by
    have hOff : advBasePC + ((p_A.length + 1) + 5 * (advQuerySitesAux 0 p_A).length) =
        hStubsBase := by dsimp [hStubsBase, qStubsBase]; omega
    simpa [hOff] using hPHStubs0
  have hBodyElem := compileAdvBodyAux_getElem embA advBasePC qStubsBase hStubsBase faultPC
    p_A.length 0 0 0 p_A c_A.pc hpc_lt
  have hpL_at : p[advBasePC + c_A.pc]? =
      some ((compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC p_A.length
        0 0 p_A)[c_A.pc]'(by simp; omega)) :=
    hPBody c_A.pc (by simp; omega)
  have hNotFault : ¬ (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure .fault) := by
    intro hEqF
    apply hStep .fault
    rw [hEqF]
    exact mem_supportAnsAt_pure ansBudget_A RAMStep.fault
  have hpA_some : p_A[c_A.pc]? = some p_A[c_A.pc] := List.getElem?_eq_getElem hpc_lt
  dsimp only at hBodyElem
  have mkPre1 : ∀ (h1 : ramInstrPreCost w RAMMacros.none p_A[c_A.pc] c_A.data.regs = 1), c_A.time + 1 ≤ T_A := fun h1 => by
    by_contra hNP; apply hNotFault; unfold ramStepWithin; rw [hpA_some]; dsimp only; rw [h1]; simp [hNP]
  have mkRegSet : ∀ (d : Fin r_A) (v : ℕ) (tA : Finset ℕ) (tL : Finset ℕ)
      (hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
        pure (.next ⟨c_A.pc + 1, c_A.data.set d v, c_A.time + 1, c_A.queries, tA⟩))
      (hStepL : ∀ (_hTL : c_L.time + 1 ≤ maxTime_L),
        ramExec (spec := W) w p maxTime_L c_L =
          ramExec (spec := W) w p maxTime_L ⟨c_L.pc + 1, c_L.data.set (embA d) v, c_L.time + 1, c_L.queries, tL⟩)
      (hTcSub : tL ⊆ c_L.touched ∪ Finset.Ico 0 addrBound),
      AdvStepOutcomeAt G W embA regAPtr regALen regAOut regRetIdx w T_A Q_A Sp_A ansBudget_A
        addrBound maxTime_L advBasePC qHandlerPC hHandlerPC p_A p post_A fuel c_A c_L :=
    fun d v tA tL hSW hStepL hTcSub => by
      let c_A' : RAMCfg r_A := ⟨c_A.pc + 1, c_A.data.set d v, c_A.time + 1, c_A.queries, tA⟩
      have hH' := hStep (.next c_A') (hSW ▸ mem_supportAnsAt_pure ansBudget_A (RAMStep.next c_A'))
      refine .detStep c_A' hSW hH' rfl rfl fun hTL => ?_
      let c_L' : RAMCfg r := ⟨c_L.pc + 1, c_L.data.set (embA d) v, c_L.time + 1, c_L.queries, tL⟩
      refine ⟨c_L', hStepL hTL, by dsimp [c_L', c_A']; omega, fun j => ?_,
        fun rg hrg => by simp [c_L', RAMData.set, Function.update_of_ne (hrg d)],
        hMem, fun _ _ => rfl, rfl, rfl, hTcSub⟩
      by_cases hj : j = d
      · subst hj; simp [c_L', c_A', RAMData.set]
      · simp [c_L', c_A', RAMData.set, Function.update_of_ne hj, Function.update_of_ne (hInjA.ne hj), hRegs j]
  cases hInstr : p_A[c_A.pc] with
  | const d v =>
      rw [hInstr] at hBodyElem hpA_some
      have hpL : p[c_L.pc]? = some (.const (embA d) v) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl)
      have hFV : Fits w v := by by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, hNF]
      exact mkRegSet d v c_A.touched c_L.touched
        (by unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, hFV])
        (fun hTL => ramExec_det_next hpL (by simp [ramInstrPreCost]; omega) (by unfold ramStep; simp [hpL, hFV]) hTL)
        Finset.subset_union_left
  | copy d s =>
      rw [hInstr] at hBodyElem hpA_some
      have hpL : p[c_L.pc]? = some (.copy (embA d) (embA s)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl)
      exact mkRegSet d (c_A.data.regs s) c_A.touched c_L.touched
        (by unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA])
        (fun hTL => ramExec_det_next hpL (by simp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hpL]; dsimp only; rw [hRegs s]) hTL)
        Finset.subset_union_left
  | bin f d j₁ j₂ =>
      rw [hInstr] at hBodyElem hpA_some
      have hpL : p[c_L.pc]? = some (.bin f (embA d) (embA j₁) (embA j₂)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl)
      let res := f.eval (c_A.data.regs j₁) (c_A.data.regs j₂)
      have hFR : Fits w res := by by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, res, hNF]
      exact mkRegSet d res c_A.touched c_L.touched
        (by unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, res, hFR])
        (fun hTL => ramExec_det_next hpL (by simp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hpL]; dsimp only; rw [hRegs j₁, hRegs j₂]; simp only [show Fits w (f.eval (c_A.data.regs j₁) (c_A.data.regs j₂)) from hFR, ↓reduceIte]; rfl) hTL)
        Finset.subset_union_left
  | load d a =>
      rw [hInstr] at hBodyElem hpA_some
      have hpL : p[c_L.pc]? = some (.load (embA d) (embA a)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl)
      let addr := c_A.data.regs a
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
          pure (.next ⟨c_A.pc + 1, c_A.data.set d (c_A.data.mem addr), c_A.time + 1, c_A.queries, insert addr c_A.touched⟩) := by
        unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, addr]
      have hAddrLt : addr < addrBound := by
        have hH' := hStep _ (hSW ▸ mem_supportAnsAt_pure ansBudget_A _)
        cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      exact mkRegSet d (c_A.data.mem addr) (insert addr c_A.touched) (insert addr c_L.touched) hSW
        (fun hTL => ramExec_det_next hpL (by simp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hpL]; dsimp only; rw [hRegs a, hMem addr hAddrLt]) hTL)
        (fun x hx => by simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at hx ⊢; rcases hx with rfl | hx; exact Or.inr ⟨Nat.zero_le _, hAddrLt⟩; exact Or.inl hx)
  | store a s =>
      rw [hInstr] at hBodyElem hpA_some
      have hpL : p[c_L.pc]? = some (.store (embA a) (embA s)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl)
      let addr := c_A.data.regs a; let val := c_A.data.regs s
      let c_A' : RAMCfg r_A := ⟨c_A.pc + 1, ⟨c_A.data.regs, Function.update c_A.data.mem addr val⟩, c_A.time + 1, c_A.queries, insert addr c_A.touched⟩
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A') := by
        unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, addr, val, c_A']
      have hH' := hStep (.next c_A') (hSW ▸ mem_supportAnsAt_pure ansBudget_A (RAMStep.next c_A'))
      have hAddrLt : addr < addrBound := by cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      refine .detStep c_A' hSW hH' rfl rfl fun hTL => ?_
      let c_L' : RAMCfg r := ⟨c_L.pc + 1, ⟨c_L.data.regs, Function.update c_L.data.mem addr val⟩, c_L.time + 1, c_L.queries, insert addr c_L.touched⟩
      refine ⟨c_L', ramExec_det_next hpL (by simp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hpL]; dsimp only; rw [hRegs a, hRegs s]) (by dsimp [c_L']; omega),
        by dsimp [c_L', c_A']; omega, hRegs, fun _ _ => rfl,
        fun x hx => by by_cases hxa : x = addr; subst hxa; simp [c_L', c_A']; simp [c_L', c_A', Function.update_of_ne hxa, hMem x hx],
        fun x hx => Function.update_of_ne (by omega : x ≠ addr) val c_L.data.mem, rfl, rfl,
        fun x hx => by simp only [c_L', Finset.mem_insert, Finset.mem_union, Finset.mem_Ico] at hx ⊢; rcases hx with rfl | hx; exact Or.inr ⟨Nat.zero_le _, hAddrLt⟩; exact Or.inl hx⟩
  | jump t =>
      rw [hInstr] at hBodyElem hpA_some
      have hpL : p[c_L.pc]? = some (.jump (if t < p_A.length then advBasePC + t else faultPC)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl)
      let c_A' : RAMCfg r_A := { c_A with pc := t, time := c_A.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A') := by
        unfold ramStepWithin ramStep; simp [hpA_some, ramInstrPreCost, hPreA, c_A']
      have hH' := hStep (.next c_A') (hSW ▸ mem_supportAnsAt_pure ansBudget_A (RAMStep.next c_A'))
      have ht_lt : t < p_A.length := pc_lt_length_of_ramRunHaltsAt G hH'
      simp only [ht_lt, ↓reduceIte] at hpL
      refine .detStep c_A' hSW hH' rfl rfl fun hTL =>
        ⟨{ c_L with pc := advBasePC + t, time := c_L.time + 1 },
         ramExec_det_next hpL (by simp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hpL]) hTL,
         rfl, hRegs, fun _ _ => rfl, hMem, fun _ _ => rfl, rfl, rfl, Finset.subset_union_left⟩
  | branch cnd t =>
      rw [hInstr] at hBodyElem hpA_some
      have hpL : p[c_L.pc]? = some (.branch (mapCond embA cnd) (if t < p_A.length then advBasePC + t else faultPC)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA := mkPre1 (by rw [hInstr]; rfl)
      let bVal : Bool := evalCondA cnd c_A.data.regs
      let nextPC_A := if bVal then t else c_A.pc + 1
      let c_A' : RAMCfg r_A := { c_A with pc := nextPC_A, time := c_A.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A') := by
        unfold ramStepWithin ramStep; cases cnd <;> simp [hpA_some, ramInstrPreCost, hPreA, bVal, evalCondA, nextPC_A, c_A']
      have hH' := hStep (.next c_A') (hSW ▸ mem_supportAnsAt_pure ansBudget_A (RAMStep.next c_A'))
      have hNextLt : nextPC_A < p_A.length := pc_lt_length_of_ramRunHaltsAt G hH'
      refine .detStep c_A' hSW hH' rfl rfl fun hTL =>
        ⟨{ c_L with pc := advBasePC + nextPC_A, time := c_L.time + 1 },
         ramExec_det_next hpL (by simp [ramInstrPreCost]; omega) ?_ hTL,
         rfl, hRegs, fun _ _ => rfl, hMem, fun _ _ => rfl, rfl, rfl, Finset.subset_union_left⟩
      cases cnd with
      | eq i j | lt i j =>
          unfold ramStep; rw [hpL]; dsimp only [mapCond]; simp only [hRegs i, hRegs j]
          change pure (RAMStep.next { c_L with pc := if bVal = true then (if t < p_A.length then advBasePC + t else faultPC) else c_L.pc + 1, time := c_L.time + 1 }) = _
          cases hb : bVal
          · simp [nextPC_A, hb, hpcL, Nat.add_assoc]
          · have ht_lt : t < p_A.length := by simpa [nextPC_A, hb] using hNextLt
            simp [nextPC_A, hb, ht_lt]
  | rand d s =>
      rw [hInstr] at hBodyElem hpA_some
      have hpL : p[c_L.pc]? = some (.rand (embA d) (embA s)) := by rw [hpcL, hpL_at, hBodyElem]
      have hPreA : c_A.time + 1 ≤ T_A := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hpA_some, ramInstrPreCost, hNP]
      let c_A_next : Fin (c_A.data.regs s + 1) → RAMCfg r_A := fun v =>
        { c_A with pc := c_A.pc + 1, data := c_A.data.set d v.val, time := c_A.time + 1 }
      have hRandEq : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
          ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) :
              OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>=
            fun v => if Fits w v.val then pure (.next (c_A_next v)) else pure .fault) := by
        unfold ramStepWithin ramStep
        simp only [hpA_some, ramInstrPreCost, hPreA, ↓reduceIte, bind_assoc]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        by_cases hF : Fits w v.val <;> simp [hF, hPreA, c_A_next]
      have hFitV : ∀ v : Fin (c_A.data.regs s + 1), Fits w v.val := by
        intro v
        by_contra hNF
        apply hStep .fault
        rw [hRandEq]
        refine mem_supportAnsAt_inl (c_A.data.regs s) _ v ?_
        simp only [hNF, ↓reduceIte]
        exact mem_supportAnsAt_pure ansBudget_A RAMStep.fault
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
          ((OracleSpec.query (spec := unifSpec + G) (.inl (c_A.data.regs s)) :
              OracleComp (unifSpec + G) (Fin (c_A.data.regs s + 1))) >>=
            fun v => pure (.next (c_A_next v))) := by
        rw [hRandEq]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        simp [hFitV v]
      have hHV : ∀ v, ramRunHaltsAt G w p_A T_A Q_A Sp_A ansBudget_A
          (fun x => ∀ a ∈ x, a < addrBound) post_A fuel (c_A_next v) := by
        intro v
        apply hStep (.next (c_A_next v))
        rw [hSW]
        exact mem_supportAnsAt_inl (c_A.data.regs s) _ v (mem_supportAnsAt_pure ansBudget_A _)
      refine .randStep d s c_A_next hpA_some hPreA hSW hHV (fun _ => ⟨rfl, rfl⟩) fun hTL => ?_
      let c_L_next : Fin (c_A.data.regs s + 1) → RAMCfg r := fun v =>
        RAMCfg.mk (advBasePC + (c_A.pc + 1)) (c_L.data.set (embA d) v.val)
          (c_L.time + 1) c_L.queries c_L.touched
      refine ⟨c_L_next, ?_, fun v => ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩⟩
      · rw [ramExec_step w p maxTime_L c_L (by omega)]
        unfold ramStepWithin ramStep
        simp only [hpL, ramInstrPreCost, hTL, ↓reduceIte, bind_assoc]
        rw [hRegs s]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        simp only [hFitV v, ↓reduceIte, pure_bind, hTL]
        congr 1
        dsimp [c_L_next]
        congr 1; omega
      · intro j; by_cases hj : j = d
        · subst hj; simp [c_L_next, c_A_next, RAMData.set]
        · simp [c_L_next, c_A_next, RAMData.set, Function.update_of_ne hj,
            Function.update_of_ne (hInjA.ne hj), hRegs j]
      · intro rg hrg; simp [c_L_next, RAMData.set, Function.update_of_ne (hrg d)]
  | «macro» m p1 p2 p3 p4 =>
      rw [hInstr] at hpA_some
      exfalso
      apply hNotFault
      unfold ramStepWithin ramStep
      rw [hpA_some]
      dsimp only
      split_ifs <;> simp [RAMMacros.none]
  | query ptr len outR outLen =>
      rw [hInstr] at hBodyElem hpA_some
      obtain ⟨k, hk, hOutJump, hSiteEq⟩ := hBodyElem
      simp only [Nat.zero_add] at hOutJump hSiteEq
      unfold ramQueryPreOK at hPreQ
      rw [hpA_some] at hPreQ
      obtain ⟨hQA, _, hMemPre⟩ := hPreQ
      have hIco : ∀ x ∈ Finset.Ico (c_A.data.regs ptr)
          (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)), x < addrBound :=
        fun x hx => hMemPre x (Finset.mem_union_right _ hx)
      have hUnpEq := unpackWords_congr_below hMem hIco
      have hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin
        simp only [hpA_some, ramInstrPreCost]
        have : ¬ (c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A) := by omega
        simp [this]
      have hFitQ : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) := by
        by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep
        have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
        simp [hpA_some, ramInstrPreCost, hPreT', hNF]
      rcases hDec : BitCodec.decode (α := G.Domain)
          (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) with _ | ⟨gq, rem⟩
      · exfalso; apply hNotFault; unfold ramStepWithin ramStep
        have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
        simp [hpA_some, ramInstrPreCost, hPreT', hFitQ, hDec]
      · refine .querySite ptr len outR outLen k gq rem hpA_some ⟨hk, hSiteEq⟩ hQA hPreT hFitQ
          hIco hUnpEq hDec ?_ ?_
        · intro ans hShort
          let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
          let ws := packBits w bits
          have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
          let kAns : G.Range gq → OracleComp (unifSpec + G) (RAMStep r_A) := fun a =>
            let b := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
            let wL := packBits w b
            let cN : RAMCfg r_A :=
              { pc := c_A.pc + 1
                data := ⟨Function.update c_A.data.regs outLen b.length,
                  writeWords c_A.data.mem (c_A.data.regs outR) wL⟩
                time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + wL.length
                queries := c_A.queries + 1
                touched := c_A.touched ∪
                  Finset.Ico (c_A.data.regs ptr)
                    (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
                  Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wL.length) }
            if Fits w b.length ∧ Fits w (c_A.data.regs outR + wL.length) then
              if cN.time ≤ T_A then pure (.next cN) else pure .fault
            else pure .fault
          have hQSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
              ((OracleSpec.query (spec := unifSpec + G) (.inr gq) :
                  OracleComp (unifSpec + G) (G.Range gq)) >>= kAns) := by
            unfold ramStepWithin ramStep
            simp only [hpA_some, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc]
            refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
            dsimp only [kAns]
            by_cases h1 : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')).length ∧
                Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length)
            · by_cases h2 : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
                  (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length ≤ T_A
              · simp [h1, h2, Finset.union_assoc]
              · simp [h1, h2]
            · simp [h1]
          have hFitBoth : Fits w bits.length ∧ Fits w (c_A.data.regs outR + ws.length) := by
            by_contra hNFO
            apply hStep .fault
            rw [hQSW]
            refine mem_supportAnsAt_inr gq kAns ans hShort ?_
            have hkF : kAns ans = pure .fault := by
              dsimp only [kAns]
              exact ite_eq_right_iff.2 fun h => absurd h hNFO
            rw [hkF]
            exact mem_supportAnsAt_pure ansBudget_A RAMStep.fault
          have hTimeOut : c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length ≤ T_A := by
            by_contra hNTO
            apply hStep .fault
            rw [hQSW]
            refine mem_supportAnsAt_inr gq kAns ans hShort ?_
            have hkF : kAns ans = pure .fault := by
              dsimp only [kAns]
              rw [ite_eq_left_iff.2 fun h => absurd hFitBoth h]
              exact ite_eq_right_iff.2 fun h => absurd h hNTO
            rw [hkF]
            exact mem_supportAnsAt_pure ansBudget_A RAMStep.fault
          let c_A' : RAMCfg r_A :=
            { pc := c_A.pc + 1
              data := ⟨Function.update c_A.data.regs outLen bits.length,
                writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
              time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
              queries := c_A.queries + 1
              touched := c_A.touched ∪
                Finset.Ico (c_A.data.regs ptr)
                  (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
                Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
          have hHAns : ramRunHaltsAt G w p_A T_A Q_A Sp_A ansBudget_A
              (fun s => ∀ x ∈ s, x < addrBound) post_A fuel c_A' := by
            apply hStep (.next c_A')
            rw [hQSW]
            refine mem_supportAnsAt_inr gq kAns ans hShort ?_
            have hkN : kAns ans = pure (.next c_A') := by
              dsimp only [kAns]
              rw [ite_eq_left_iff.2 fun h => absurd hFitBoth h]
              exact ite_eq_left_iff.2 fun h => absurd hTimeOut h
            rw [hkN]
            exact mem_supportAnsAt_pure ansBudget_A (RAMStep.next c_A')
          have hOutIco : ∀ x ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length),
              x < addrBound := by
            cases fuel with
            | zero => exact False.elim hHAns
            | succ _ =>
                intro x hx
                exact hHAns.2.2.2.1 x (Finset.mem_union_right _ hx)
          exact ⟨hFitBoth.1, hFitBoth.2, hTimeOut, hOutIco, hHAns⟩
        · intro hFitK hTL
          have hJumpL : p[advBasePC + c_A.pc]? = some (.jump (qStubsBase + 5 * k)) := by
            rw [hpL_at, hOutJump]
          have hStubK := compileQueryStubsAux_progAt embA regAPtr regALen regAOut regRetIdx
            qHandlerPC qStubsBase 0 (advQuerySitesAux 0 p_A) hPQStubs k hk
          simp only [Nat.zero_add, hSiteEq] at hStubK
          have hStubK' : ProgAt p (qStubsBase + 5 * k)
              (compileQueryStub embA regAPtr regALen regAOut regRetIdx qHandlerPC k
                (advBasePC + c_A.pc, ptr, len, outR, outLen)) := hStubK
          obtain ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hP, hL, hO, hR, hFr⟩ :=
            exec_advQueryStub (spec := W) embA regAPtr regALen regAOut regRetIdx hNodup hDisjA
              qStubsBase qHandlerPC k (advBasePC + c_A.pc) ptr len outR outLen hFitK
              hJumpL hStubK' c_L hpcL hTL
          rw [hRegs ptr] at hP; rw [hRegs len] at hL; rw [hRegs outR] at hO
          exact ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hP, hL, hO, hR, hFr⟩
  | halt ptr len =>
      rw [hInstr] at hBodyElem hpA_some
      obtain ⟨m, hm, hOutJump, hSiteEq⟩ := hBodyElem
      simp only [Nat.zero_add] at hOutJump hSiteEq
      have hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin
        simp only [hpA_some, ramInstrPreCost]
        have : ¬ (c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A) := by omega
        simp [this]
      have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
      have hFitH : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) := by
        by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep
        simp [hpA_some, ramInstrPreCost, hPreT', hNF]
      let outBits := unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
      let c_A' : RAMCfg r_A :=
        { c_A with time := c_A.time + 1 + wordsFor w (c_A.data.regs len)
                   touched := c_A.touched ∪
                     Finset.Ico (c_A.data.regs ptr)
                       (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
          pure (.halt outBits c_A') := by
        unfold ramStepWithin ramStep
        simp [hpA_some, ramInstrPreCost, hPreT', hPreT, hFitH, outBits, c_A']
      have hPostAll : c_A'.time ≤ T_A ∧ c_A'.queries ≤ Q_A ∧ c_A'.touched.card ≤ Sp_A ∧
          (∀ x ∈ c_A'.touched, x < addrBound) ∧ post_A outBits ⟨c_A'.data, c_A'.touched⟩ := by
        have hMemS := mem_supportAnsAt_pure ansBudget_A (RAMStep.halt outBits c_A')
        rw [← hSW] at hMemS
        exact hStep (.halt outBits c_A') hMemS
      have hIco : ∀ x ∈ Finset.Ico (c_A.data.regs ptr)
          (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)), x < addrBound :=
        fun x hx => hPostAll.2.2.2.1 x (Finset.mem_union_right _ hx)
      have hUnpEq := unpackWords_congr_below hMem hIco
      refine .haltSite ptr len outBits c_A' hpA_some hSW rfl hUnpEq hPreT hFitH hIco
        hPostAll.2.2.2.2 fun hTL => ?_
      have hND := hNodup
      simp only [List.nodup_cons, List.mem_cons, not_or, ← ne_eq] at hND
      have hDisj2 : ∀ j : Fin r_A, embA j ∉ [regAPtr, regALen] := fun j hm =>
        hDisjA j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto)
      have hJumpL : p[advBasePC + c_A.pc]? = some (.jump (hStubsBase + 3 * m)) := by
        rw [hpL_at, hOutJump]
      have hStubM := compileHaltStubs_progAt embA regAPtr regALen hHandlerPC hStubsBase
        (advHaltSitesAux 0 p_A) hPHStubs m hm
      rw [hSiteEq] at hStubM
      have hStubM' : ProgAt p (hStubsBase + 3 * m)
          (compileHaltStub embA regAPtr regALen hHandlerPC (advBasePC + c_A.pc, ptr, len)) := hStubM
      obtain ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hP, hL, hFr⟩ :=
        exec_advHaltStub (spec := W) embA regAPtr regALen hND.1.1 hDisj2 hStubsBase hHandlerPC
          m (advBasePC + c_A.pc) ptr len hJumpL hStubM' c_L hpcL hTL
      rw [hRegs ptr] at hP; rw [hRegs len] at hL
      exact ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hP, hL, hFr⟩

end AdvStepSim

section CanonQueries

/-- Alias for `MainSecurity.ramCanonQueriesWhere` (from `RAMAdversaryNative`). -/
abbrev ramCanonQueriesBufAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r) (maxTime : ℕ)
    (ansBudget : spec.Domain → ℕ) : ℕ → RAMCfg r → Prop :=
  ramCanonQueriesWhere spec w qBufOK p maxTime ansBudget

theorem ramCanonQueriesBufAt_of_det {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime fuel : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {c c' : RAMCfg r}
    (h : ramCanonQueriesBufAt spec w qBufOK p maxTime ansBudget (fuel + 1) c)
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure (.next c')) :
    ramCanonQueriesBufAt spec w qBufOK p maxTime ansBudget fuel c' := by
  apply h.2 (.next c')
  rw [hSW]
  simp [supportAnsAt]

theorem ramCanonQueriesAt_of_det {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w n_q maxTime fuel : ℕ} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {c c' : RAMCfg r}
    (h : ramCanonQueriesAt spec w n_q p maxTime ansBudget (fuel + 1) c)
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure (.next c')) :
    ramCanonQueriesAt spec w n_q p maxTime ansBudget fuel c' :=
  ramCanonQueriesBufAt_of_det h hSW

theorem ramCanonQueriesBufAt_of_rand {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime fuel bnd : ℕ} {qBufOK : ℕ → List Bool → Prop} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {c : RAMCfg r} {c_next : Fin (bnd + 1) → RAMCfg r}
    (h : ramCanonQueriesBufAt spec w qBufOK p maxTime ansBudget (fuel + 1) c)
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c =
      ((OracleSpec.query (spec := unifSpec + spec) (.inl bnd) :
          OracleComp (unifSpec + spec) (Fin (bnd + 1))) >>=
        fun v => pure (.next (c_next v))))
    (v : Fin (bnd + 1)) :
    ramCanonQueriesBufAt spec w qBufOK p maxTime ansBudget fuel (c_next v) := by
  apply h.2 (.next (c_next v))
  rw [hSW]
  exact mem_supportAnsAt_inl bnd _ v (by simp [supportAnsAt])

theorem ramCanonQueriesAt_of_rand {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w n_q maxTime fuel bnd : ℕ} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {c : RAMCfg r} {c_next : Fin (bnd + 1) → RAMCfg r}
    (h : ramCanonQueriesAt spec w n_q p maxTime ansBudget (fuel + 1) c)
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c =
      ((OracleSpec.query (spec := unifSpec + spec) (.inl bnd) :
          OracleComp (unifSpec + spec) (Fin (bnd + 1))) >>=
        fun v => pure (.next (c_next v))))
    (v : Fin (bnd + 1)) :
    ramCanonQueriesAt spec w n_q p maxTime ansBudget fuel (c_next v) :=
  ramCanonQueriesBufAt_of_rand h hSW v

/-- At a `.query ptr len outR outLen` site of `p_A`, `ramCanonQueriesAt` + `LawfulBitCodec G.Domain`
identifies the unpacked RAM buffer with `BitCodec.encode gq` (`rem = []`, `regs len ≤ n_q`) and
steps `ramCanonQueriesAt` across any `ShortAnsAt` answer. -/
theorem ramCanonQueriesAt_at_query {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (hLawful : LawfulBitCodec G.Domain)
    {r_A : ℕ} {w n_q T_A fuel : ℕ} {p_A : RAMProgram r_A}
    {ansBudget_A : G.Domain → ℕ} {c_A : RAMCfg r_A}
    {ptr len outR outLen : Fin r_A} {gq : G.Domain} {rem : List Bool}
    (hCanon : ramCanonQueriesAt G w n_q p_A T_A ansBudget_A (fuel + 1) c_A)
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A)
    (hFitQ : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDec : BitCodec.decode (α := G.Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem)) :
    c_A.data.regs len ≤ n_q ∧
    unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = BitCodec.encode gq ∧
    rem = [] ∧
    ∀ ans : G.Range gq, ShortAnsAt G ansBudget_A gq ans →
      let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
      let ws := packBits w bits
      let c_A' : RAMCfg r_A :=
        { pc := c_A.pc + 1
          data := ⟨Function.update c_A.data.regs outLen bits.length,
            writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
          time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
          queries := c_A.queries + 1
          touched := c_A.touched ∪
            Finset.Ico (c_A.data.regs ptr)
              (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
            Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
      Fits w bits.length → Fits w (c_A.data.regs outR + ws.length) → c_A'.time ≤ T_A →
      ramCanonQueriesAt G w n_q p_A T_A ansBudget_A fuel c_A' := by
  have hHead := hCanon.1
  rw [hpA] at hHead
  obtain ⟨hlen, q₀, hUnp⟩ := hHead hPreT
  have hDec0 : BitCodec.decode (α := G.Domain) (BitCodec.encode q₀) = some (q₀, []) := by
    simpa using hLawful q₀ []
  rw [hUnp, hDec0] at hDec
  injection hDec with hPair
  rcases Prod.mk.inj hPair with ⟨rfl, rfl⟩
  refine ⟨hlen, hUnp, rfl, fun ans hShort hFB hFO hT => ?_⟩
  apply hCanon.2 (.next _)
  have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
  have hDec' : BitCodec.decode (α := G.Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (q₀, []) := by
    rw [hUnp]; exact hDec0
  let kAns : G.Range q₀ → OracleComp (unifSpec + G) (RAMStep r_A) := fun a =>
    let b := BitCodec.encode (⟨q₀, a⟩ : Σ q', G.Range q')
    let wL := packBits w b
    let cN : RAMCfg r_A :=
      { pc := c_A.pc + 1
        data := ⟨Function.update c_A.data.regs outLen b.length,
          writeWords c_A.data.mem (c_A.data.regs outR) wL⟩
        time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + wL.length
        queries := c_A.queries + 1
        touched := c_A.touched ∪
          Finset.Ico (c_A.data.regs ptr)
            (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
          Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wL.length) }
    if Fits w b.length ∧ Fits w (c_A.data.regs outR + wL.length) then
      if cN.time ≤ T_A then pure (.next cN) else pure .fault
    else pure .fault
  have hQSW : ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inr q₀) :
          OracleComp (unifSpec + G) (G.Range q₀)) >>= kAns) := by
    unfold ramStepWithin ramStep
    simp only [hpA, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec', bind_assoc]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
    dsimp only [kAns]
    by_cases h1 : Fits w (BitCodec.encode (⟨q₀, a⟩ : Σ q', G.Range q')).length ∧
        Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨q₀, a⟩ : Σ q', G.Range q'))).length)
    · by_cases h2 : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
          (packBits w (BitCodec.encode (⟨q₀, a⟩ : Σ q', G.Range q'))).length ≤ T_A
      · simp [h1, h2, Finset.union_assoc]
      · simp [h1, h2]
    · simp [h1]
  rw [hQSW]
  refine mem_supportAnsAt_inr q₀ kAns ans hShort ?_
  dsimp only [kAns]
  have hBoth : Fits w (BitCodec.encode (⟨q₀, ans⟩ : Σ q', G.Range q')).length ∧
      Fits w (c_A.data.regs outR +
        (packBits w (BitCodec.encode (⟨q₀, ans⟩ : Σ q', G.Range q'))).length) := ⟨hFB, hFO⟩
  rw [ite_eq_left_iff.2 fun h => absurd hBoth h, ite_eq_left_iff.2 fun h => absurd hT h]
  exact mem_supportAnsAt_pure ansBudget_A _

end CanonQueries

/-! ## 11. Compositional instruction/target allowlists (`InstrAllowed`, `ProgAllowed`) -/

section InstrAllowed

/-- Generic register-write and jump-target allowlist for a single `RAMInstr r` (instantiates
directly to `NativePhaseReloc.CapInertInstr` at `regOK := (!isProtectedCapReg ·)` and
`tgtOK := ValidCapTarget bootDonePC dLen allDPCs`). -/
@[expose] def InstrAllowed {r : ℕ} (regOK : Fin r → Bool) (tgtOK : ℕ → Prop) :
    RAMInstr r → Prop
  | .const d _ | .copy d _ | .bin _ d _ _ | .load d _ | .rand d _ => regOK d = true
  | .query _ _ _ _ => False
  | .jump t | .branch _ t => tgtOK t
  | .store _ _ | .halt _ _ | .macro _ _ _ _ _ => True

/-- Every instruction in segment `seg` satisfies `InstrAllowed regOK tgtOK`. -/
@[expose] def ProgAllowed {r : ℕ} (regOK : Fin r → Bool) (tgtOK : ℕ → Prop)
    (seg : RAMProgram r) : Prop :=
  ∀ instr ∈ seg, InstrAllowed regOK tgtOK instr

@[simp] theorem progAllowed_nil {r : ℕ} (regOK : Fin r → Bool) (tgtOK : ℕ → Prop) :
    ProgAllowed regOK tgtOK [] := by
  simp [ProgAllowed]

@[simp] theorem progAllowed_cons {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    {x : RAMInstr r} {xs : RAMProgram r} :
    ProgAllowed regOK tgtOK (x :: xs) ↔
      InstrAllowed regOK tgtOK x ∧ ProgAllowed regOK tgtOK xs := by
  simp [ProgAllowed]

theorem progAllowed_append {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    {xs ys : RAMProgram r} (hx : ProgAllowed regOK tgtOK xs) (hy : ProgAllowed regOK tgtOK ys) :
    ProgAllowed regOK tgtOK (xs ++ ys) := by
  intro instr hm
  rcases List.mem_append.1 hm with h | h
  · exact hx instr h
  · exact hy instr h

theorem ProgAt.instrAllowed_of_range {r : ℕ} {p seg : RAMProgram r} {off : ℕ}
    {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (hProg : ProgAt p off seg) (hAllow : ProgAllowed regOK tgtOK seg)
    {pc : ℕ} (hpc : pc < p.length) (hge : off ≤ pc) (hlt : pc < off + seg.length) :
    InstrAllowed regOK tgtOK p[pc] := by
  have hi : pc - off < seg.length := by omega
  have hAt := hProg (pc - off) hi
  rw [show off + (pc - off) = pc by omega, List.getElem?_eq_getElem hpc] at hAt
  injection hAt with hEq
  rw [hEq]
  exact hAllow seg[pc - off] (List.getElem_mem hi)

theorem copyWordsCode_progAllowed {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (regOne regSA regDA regEnd regV : Fin r) (srcBase dstBase nWords basePC : ℕ)
    (hSA : regOK regSA = true) (hDA : regOK regDA = true)
    (hEnd : regOK regEnd = true) (hV : regOK regV = true)
    (hT3 : tgtOK (basePC + 3)) (hT9 : tgtOK (basePC + 9)) :
    ProgAllowed regOK tgtOK
      (copyWordsCode regOne regSA regDA regEnd regV srcBase dstBase nWords basePC) := by
  have h9 : basePC + 3 + 6 = basePC + 9 := by omega
  simp [copyWordsCode, copyWordsLoop, InstrAllowed, hSA, hDA, hEnd, hV, hT3, h9, hT9]

theorem binTreeAux_progAllowed {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (regRet regTmp regVal : Fin r) (hTmp : regOK regTmp = true) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      (∀ p ∈ leaves, regOK p.1 = true ∧ tgtOK p.2) →
      (∀ t, basePC ≤ t → tgtOK t) →
      ProgAllowed regOK tgtOK (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves)
  | _, _, _, [], _, _ => by simp [binTreeAux, InstrAllowed]
  | _, _, _, [(outR, retPC)], hL, _ => by
      obtain ⟨ho, hr⟩ := hL (outR, retPC) (by simp)
      simp [binTreeAux, InstrAllowed, ho, hr]
  | 0, _, _, _ :: _ :: _, _, _ => by simp [binTreeAux, InstrAllowed]
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, hL, hGe => by
      simp only [binTreeAux]
      refine progAllowed_append
        (progAllowed_append
          (progAllowed_cons.2 ⟨by simp [InstrAllowed, hTmp],
            progAllowed_cons.2 ⟨by dsimp [InstrAllowed]; exact hGe _ (by omega),
              progAllowed_nil _ _⟩⟩)
          (binTreeAux_progAllowed regRet regTmp regVal hTmp fuel _ (basePC + 2) _
            (fun p hp => hL p (List.mem_of_mem_drop hp))
            (fun t ht => hGe t (by omega))))
        (binTreeAux_progAllowed regRet regTmp regVal hTmp fuel idxBase _ _
          (fun p hp => hL p (List.mem_of_mem_take hp))
          (fun t ht => hGe t (by omega)))

private theorem compileAdvBodyAux_progAllowed {r_A r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r) (hEmb : ∀ j, regOK (embA j) = true)
    (advBasePC qStubsBase hStubsBase faultPC L_A : ℕ)
    (hQGe : advBasePC ≤ qStubsBase) (hHGe : advBasePC ≤ hStubsBase)
    (hFault : tgtOK faultPC) (hGe : ∀ t, advBasePC ≤ t → tgtOK t) :
    ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r_A)),
      ProgAllowed regOK tgtOK
        (compileAdvBodyAux embA advBasePC qStubsBase hStubsBase faultPC L_A qOrd hOrd xs)
  | _, _, [] => by simp [compileAdvBodyAux, InstrAllowed, hFault]
  | qOrd, hOrd, instr :: rest => by
      simp only [compileAdvBodyAux, progAllowed_cons]
      refine ⟨?_, compileAdvBodyAux_progAllowed embA hEmb advBasePC qStubsBase hStubsBase
        faultPC L_A hQGe hHGe hFault hGe _ _ rest⟩
      cases instr with
      | const d _ | copy d _ | bin _ d _ _ | load d _ | rand d _ =>
          simp [InstrAllowed, hEmb d]
      | store _ _ => simp [InstrAllowed]
      | jump t | branch _ t =>
          dsimp only [InstrAllowed]
          split_ifs
          · exact hGe (advBasePC + t) (by omega)
          · exact hFault
      | «macro» _ _ _ _ _ => exact hFault
      | query _ _ _ _ => exact hGe (qStubsBase + 5 * qOrd) (by omega)
      | halt _ _ => exact hGe (hStubsBase + 3 * hOrd) (by omega)

private theorem compileQueryStubsAux_progAllowed {r_A r : ℕ}
    {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx : Fin r) (qHandlerPC : ℕ)
    (hP : regOK regAPtr = true) (hL : regOK regALen = true)
    (hO : regOK regAOut = true) (hR : regOK regRetIdx = true)
    (hQH : tgtOK qHandlerPC) :
    ∀ (k₀ : ℕ) (sites : List (ℕ × Fin r_A × Fin r_A × Fin r_A × Fin r_A)),
      ProgAllowed regOK tgtOK
        (compileQueryStubsAux embA regAPtr regALen regAOut regRetIdx qHandlerPC k₀ sites)
  | _, [] => progAllowed_nil _ _
  | k₀, site :: rest => by
      rcases site with ⟨_, _, _, _, _⟩
      simp only [compileQueryStubsAux]
      exact progAllowed_append
        (by simp [compileQueryStub, InstrAllowed, hP, hL, hO, hR, hQH])
        (compileQueryStubsAux_progAllowed embA regAPtr regALen regAOut regRetIdx qHandlerPC
          hP hL hO hR hQH (k₀ + 1) rest)

private theorem compileHaltStubs_progAllowed {r_A r : ℕ}
    {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r)
    (regAPtr regALen : Fin r) (hHandlerPC : ℕ)
    (hP : regOK regAPtr = true) (hL : regOK regALen = true)
    (hHH : tgtOK hHandlerPC) :
    ∀ (sites : List (ℕ × Fin r_A × Fin r_A)),
      ProgAllowed regOK tgtOK (compileHaltStubs embA regAPtr regALen hHandlerPC sites)
  | [] => progAllowed_nil _ _
  | site :: rest => by
      rcases site with ⟨_, _, _⟩
      simp only [compileHaltStubs]
      exact progAllowed_append
        (by simp [compileHaltStub, InstrAllowed, hP, hL, hHH])
        (compileHaltStubs_progAllowed embA regAPtr regALen hHandlerPC hP hL hHH rest)

/-- Complete `ProgAllowed` certificate for `compileAdvUnit` placed at `advBasePC`. -/
theorem compileAdvUnit_progAllowed {r_A r : ℕ}
    {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (embA : Fin r_A → Fin r)
    (regAPtr regALen regAOut regRetIdx regTmp regVal : Fin r)
    (advBasePC qHandlerPC hHandlerPC faultPC : ℕ) (p_A : RAMProgram r_A)
    (hEmb : ∀ j, regOK (embA j) = true)
    (hP : regOK regAPtr = true) (hL : regOK regALen = true)
    (hO : regOK regAOut = true) (hR : regOK regRetIdx = true)
    (hTmp : regOK regTmp = true)
    (hQH : tgtOK qHandlerPC) (hHH : tgtOK hHandlerPC) (hFault : tgtOK faultPC)
    (hGe : ∀ t, advBasePC ≤ t → tgtOK t) :
    ProgAllowed regOK tgtOK
      (compileAdvUnit embA regAPtr regALen regAOut regRetIdx regTmp regVal
        advBasePC qHandlerPC hHandlerPC faultPC p_A) := by
  dsimp only [compileAdvUnit]
  refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
  · exact compileAdvBodyAux_progAllowed embA hEmb advBasePC _ _ faultPC p_A.length
      (by omega) (by omega) hFault hGe 0 0 p_A
  · exact compileQueryStubsAux_progAllowed embA regAPtr regALen regAOut regRetIdx qHandlerPC
      hP hL hO hR hQH 0 _
  · exact compileHaltStubs_progAllowed embA regAPtr regALen hHandlerPC hP hL hHH _
  · refine binTreeAux_progAllowed regRetIdx regTmp regVal hTmp _ 0 _ _ ?_ (fun t ht => hGe t (by omega))
    intro p hp
    simp only [advDispLeaves, List.mem_map] at hp
    obtain ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩ := hp
    exact ⟨hEmb outLen, hGe (advBasePC + pc + 1) (by omega)⟩

end InstrAllowed

/-! ## 12. Zero-fill (`zeroWordsCode`) & canonical 1-bit `Bool` extraction (`packBoolBitCode`) -/

section SmallMemGadgets

/-- Zero `nWords` consecutive memory cells `[dstBase, dstBase + nWords)` (`6` instructions,
`≤ 4 * nWords + 3` steps, assuming `regs regZero = 0` and `regs regOne = 1`). -/
@[expose] def zeroWordsCode {r : ℕ} (regZero regOne regDA regEnd : Fin r)
    (dstBase nWords basePC : ℕ) : RAMProgram r :=
  [ .const regDA dstBase,
    .const regEnd (dstBase + nWords),
    .branch (.eq regDA regEnd) (basePC + 6),
    .store regDA regZero,
    .bin .add regDA regDA regOne,
    .jump (basePC + 2) ]

@[simp] theorem zeroWordsCode_length {r : ℕ} (regZero regOne regDA regEnd : Fin r)
    (dstBase nWords basePC : ℕ) :
    (zeroWordsCode regZero regOne regDA regEnd dstBase nWords basePC).length = 6 := rfl

theorem zeroWordsCode_progAllowed {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (regZero regOne regDA regEnd : Fin r) (dstBase nWords basePC : ℕ)
    (hDA : regOK regDA = true) (hEnd : regOK regEnd = true)
    (hT2 : tgtOK (basePC + 2)) (hT6 : tgtOK (basePC + 6)) :
    ProgAllowed regOK tgtOK (zeroWordsCode regZero regOne regDA regEnd dstBase nWords basePC) := by
  simp [zeroWordsCode, InstrAllowed, hDA, hEnd, hT2, hT6]

/-- Functional specification of zeroing `[dstBase, dstBase + nWords)`. -/
@[expose] def zeroMemRange (m : ℕ → ℕ) (dstBase nWords : ℕ) : ℕ → ℕ :=
  fun a => if dstBase ≤ a ∧ a < dstBase + nWords then 0 else m a

private theorem zeroMemRange_zero (m : ℕ → ℕ) (dstBase : ℕ) :
    zeroMemRange m dstBase 0 = m := by
  funext a; simp [zeroMemRange]

private theorem zeroMemRange_step (m : ℕ → ℕ) (dstCur rem : ℕ) :
    zeroMemRange (Function.update m dstCur 0) (dstCur + 1) rem =
      zeroMemRange m dstCur (rem + 1) := by
  funext a
  unfold zeroMemRange
  by_cases ha : a = dstCur
  · subst ha; simp
  · simp only [Function.update_of_ne ha]
    split_ifs <;> first | rfl | omega

private theorem zeroWordsLoop_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    (regZero regOne regDA regEnd : Fin r)
    (hDistinct : List.Nodup [regZero, regOne, regDA, regEnd])
    (loopPC : ℕ)
    (hp0 : p[loopPC]? = some (.branch (.eq regDA regEnd) (loopPC + 4)))
    (hp1 : p[loopPC + 1]? = some (.store regDA regZero))
    (hp2 : p[loopPC + 2]? = some (.bin .add regDA regDA regOne))
    (hp3 : p[loopPC + 3]? = some (.jump loopPC)) :
    ∀ (rem dstCur : ℕ) (c : RAMCfg r),
      c.pc = loopPC → c.data.regs regZero = 0 → c.data.regs regOne = 1 →
      c.data.regs regDA = dstCur → c.data.regs regEnd = dstCur + rem →
      Fits w (dstCur + rem) → c.time + (4 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = loopPC + 4 ∧ c'.data.mem = zeroMemRange c.data.mem dstCur rem ∧
        c'.queries = c.queries ∧ c'.touched = c.touched ∪ Finset.Ico dstCur (dstCur + rem) ∧
        c'.time ≤ c.time + (4 * rem + 1) ∧
        ∀ rg : Fin r, rg ≠ regDA → c'.data.regs rg = c.data.regs rg := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hDistinct
  obtain ⟨⟨_, hZDA, _⟩, ⟨h1DA, _⟩, hDAEnd, -⟩ := hDistinct
  let bIter : RAMProgram r := [.branch (.eq regDA regEnd) (loopPC + 4), .store regDA regZero, .bin .add regDA regDA regOne]
  have hPIter : ProgAt p loopPC (bIter ++ [.jump loopPC]) := fun k hk => by
    rcases k with _ | _ | _ | _ | k
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · simp [bIter] at hk; omega
  intro rem; induction rem with
  | zero =>
      intro dstCur c hpc _ _ hDA hEnd _ htime
      have hP0 : ProgAt p loopPC ([] ++ [.branch (.eq regDA regEnd) (loopPC + 4)]) := fun k hk => by simp at hk; subst hk; exact hp0
      have hs := ramExec_straight_branch_true (spec := spec) (w := w) (maxTime := maxTime) hP0 hpc trivial
        (by dsimp [straightData, AutoLinkNativeRamExec.ramCondProp]; rw [hDA, hEnd]; omega) (by simp; omega)
      exact ⟨_, hs, rfl, (zeroMemRange_zero _ _).symm, rfl, by simp [straightTouched], by simp, fun _ _ => rfl⟩
  | succ rem ih =>
      intro dstCur c hpc hZ h1 hDA hEnd hFD htime
      have hFD1 : Fits w (dstCur + 1) := by unfold Fits at hFD ⊢; omega
      have hs := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := bIter) hPIter hpc
        ⟨by dsimp [AutoLinkNativeRamExec.ramCondProp]; rw [hDA, hEnd]; omega,
         by dsimp [straightData, RAMBinOp.eval]; rw [hDA, h1]; exact hFD1, trivial⟩ (by dsimp [bIter]; omega)
      let c_next : RAMCfg r := ⟨loopPC, straightData bIter c.data, c.time + 4, c.queries, insert dstCur c.touched⟩
      have hTcEq : straightTouched bIter c.data c.touched = insert dstCur c.touched := by dsimp [bIter, straightTouched, straightData]; rw [hDA]
      have hs' : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_next := by simpa [c_next, bIter, hTcEq] using hs
      have hFrNext : ∀ rg : Fin r, rg ≠ regDA → c_next.data.regs rg = c.data.regs rg :=
        fun rg hne => straightData_regs_of_not_mem bIter c.data rg (by dsimp [bIter, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hne])
      obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
        ih (dstCur + 1) c_next rfl (by rw [hFrNext _ hZDA, hZ]) (by rw [hFrNext _ h1DA, h1])
          (by dsimp [c_next, bIter, straightData, RAMData.set, RAMBinOp.eval]; rw [Function.update_self, hDA, h1])
          (by rw [hFrNext _ hDAEnd.symm, hEnd]; omega) (by unfold Fits at hFD ⊢; omega) (by dsimp [c_next]; omega)
      refine ⟨c', hs'.trans hc', hpc', ?_, hq', ?_, by dsimp [c_next] at ht'; omega, fun rg hne => (hrg' rg hne).trans (hFrNext rg hne)⟩
      · rw [hmem']; dsimp [c_next, bIter, straightData, RAMData.set]; rw [hDA, hZ]; exact zeroMemRange_step c.data.mem dstCur rem
      · rw [htc']; ext a; simp only [c_next, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]; by_cases ha : a ∈ c.touched
        · simp [ha]
        · simp [ha]; omega

theorem zeroWordsCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    (regZero regOne regDA regEnd : Fin r)
    (hDistinct : List.Nodup [regZero, regOne, regDA, regEnd])
    (dstBase nWords basePC : ℕ) (hFD : Fits w (dstBase + nWords))
    (hProg : ProgAt p basePC (zeroWordsCode regZero regOne regDA regEnd dstBase nWords basePC))
    (c : RAMCfg r) (hpc : c.pc = basePC) (hZ : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (htime : c.time + (4 * nWords + 3) ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 6 ∧ c'.data.mem = zeroMemRange c.data.mem dstBase nWords ∧
      c'.queries = c.queries ∧ c'.touched = c.touched ∪ Finset.Ico dstBase (dstBase + nWords) ∧
      c'.time ≤ c.time + (4 * nWords + 3) ∧
      ∀ rg : Fin r, rg ≠ regDA → rg ≠ regEnd → c'.data.regs rg = c.data.regs rg := by
  have hND := hDistinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hND
  obtain ⟨⟨_, hZDA, hZEnd⟩, ⟨h1DA, h1End⟩, hDAEnd, -⟩ := hND
  let bH : RAMProgram r := [.const regDA dstBase, .const regEnd (dstBase + nWords)]
  have hPHead : ProgAt p basePC bH := fun k hk => by rcases k with _ | _ | k; exact hProg 0 (by simp [zeroWordsCode]); exact hProg 1 (by simp [zeroWordsCode]); simp [bH] at hk
  have hs := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := bH) hPHead hpc
    ⟨by unfold Fits at hFD ⊢; omega, hFD, trivial⟩ (by dsimp [bH]; omega)
  let c₂ : RAMCfg r := ⟨basePC + 2, straightData bH c.data, c.time + 2, c.queries, c.touched⟩
  have hs' : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₂ := by simpa [c₂, bH, straightTouched] using hs
  have hFr2 : ∀ rg : Fin r, rg ∉ [regDA, regEnd] → c₂.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem bH c.data rg hrg
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
    zeroWordsLoop_exec (spec := spec) (maxTime := maxTime) regZero regOne regDA regEnd hDistinct (basePC + 2)
      (by simpa [zeroWordsCode, show basePC + 2 + 4 = basePC + 6 by omega] using hProg 2 (by simp [zeroWordsCode]))
      (by simpa [zeroWordsCode, show basePC + 2 + 1 = basePC + 3 by omega] using hProg 3 (by simp [zeroWordsCode]))
      (by simpa [zeroWordsCode, show basePC + 2 + 2 = basePC + 4 by omega] using hProg 4 (by simp [zeroWordsCode]))
      (by simpa [zeroWordsCode, show basePC + 2 + 3 = basePC + 5 by omega] using hProg 5 (by simp [zeroWordsCode]))
      nWords dstBase c₂ rfl (by rw [hFr2 _ (by simp [hZDA, hZEnd]), hZ]) (by rw [hFr2 _ (by simp [h1DA, h1End]), hOne])
      (by dsimp [c₂, bH, straightData, RAMData.set]; rw [Function.update_of_ne hDAEnd, Function.update_self])
      (by dsimp [c₂, bH, straightData, RAMData.set]; rw [Function.update_self]) hFD (by dsimp [c₂]; omega)
  refine ⟨c', hs'.trans hc', by omega, by rwa [straightData_mem_of_no_store bH c.data rfl] at hmem', hq', htc',
    by dsimp [c₂] at ht'; omega, fun rg h1 h2 => (hrg' rg h1).trans (hFr2 rg (by simp [h1, h2]))⟩

/-- Extract the decoded `Bool` from `(regs regAPtr, regs regALen)` (`BitCodec.decode out = some (b, rem)`)
and store its canonical 1-bit packed word (`if b then 1 else 0`) at `dstAddr` (`4` instructions,
`4` steps, assuming `regs regOne = 1`). -/
@[expose] def packBoolBitCode {r : ℕ} (regOne regAPtr regCur regTmp : Fin r) (dstAddr : ℕ) :
    RAMProgram r :=
  [ .load regCur regAPtr,
    .bin .and regCur regCur regOne,
    .const regTmp dstAddr,
    .store regTmp regCur ]

@[simp] theorem packBoolBitCode_length {r : ℕ} (regOne regAPtr regCur regTmp : Fin r) (dstAddr : ℕ) :
    (packBoolBitCode regOne regAPtr regCur regTmp dstAddr).length = 4 := rfl

theorem packBoolBitCode_progAllowed {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (regOne regAPtr regCur regTmp : Fin r) (dstAddr : ℕ)
    (hCur : regOK regCur = true) (hTmp : regOK regTmp = true) :
    ProgAllowed regOK tgtOK (packBoolBitCode regOne regAPtr regCur regTmp dstAddr) := by
  simp [packBoolBitCode, InstrAllowed, hCur, hTmp]

theorem packBits_singleton_bool {w : ℕ} (hw : 2 ≤ w) (b : Bool) :
    packBits w [b] = [if b then 1 else 0] := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hwf : wordsFor (w' + 1) 1 = 1 := by
    simp only [wordsFor, Nat.succ_ne_zero, ↓reduceIte]
    rw [show 1 + (w' + 1) - 1 = w' + 1 by omega]
    exact Nat.div_self (by omega)
  unfold packBits
  rw [List.length_singleton, hwf]
  simp [MainSecurity.packBitsAux, bitsToNat]

theorem testBit_zero_eq_and_one (v : ℕ) :
    (if v.testBit 0 then 1 else 0) = v &&& 1 := by
  rw [Nat.and_one_is_mod]
  cases h : v.testBit 0
  · simp only [Nat.testBit_zero, decide_eq_false_iff_not] at h
    have := Nat.mod_lt v (by decide : 0 < 2)
    simp; omega
  · simp only [Nat.testBit_zero, decide_eq_true_eq] at h
    simp [h]

theorem unpackWords_head_of_decode_bool {w : ℕ} (hw : 2 ≤ w) (mem : ℕ → ℕ) (ptr len : ℕ)
    {b : Bool} {rem : List Bool}
    (hDec : BitCodec.decode (α := Bool) (unpackWords w mem ptr len) = some (b, rem)) :
    1 ≤ len ∧ (mem ptr).testBit 0 = b ∧
      [mem ptr &&& 1] = packBits w (BitCodec.encode b) := by
  cases hU : unpackWords w mem ptr len with
  | nil =>
      rw [hU] at hDec
      simp [BitCodec.decode] at hDec
  | cons b₀ rest =>
      rw [hU] at hDec
      simp only [BitCodec.decode, Option.some.injEq, Prod.mk.injEq] at hDec
      rcases hDec with ⟨rfl, rfl⟩
      have hlen_pos : 1 ≤ len := by
        by_contra h0
        have hl0 : len = 0 := by omega
        subst hl0
        simp [unpackWords] at hU
      have hwf_pos : 1 ≤ wordsFor w len := by
        unfold wordsFor
        rw [ite_eq_right_iff.2 fun h => by omega]
        exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      obtain ⟨k, hwf_k⟩ : ∃ k, wordsFor w len = k + 1 := ⟨wordsFor w len - 1, by omega⟩
      have hw_fn : ∃ tl, wordBits w (mem ptr) = (mem ptr).testBit 0 :: tl := by
        obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
        exact ⟨_, List.ofFn_succ (f := fun i : Fin (w' + 1) => (mem ptr).testBit i.val)⟩
      obtain ⟨tl, hwb⟩ := hw_fn
      have hHead : (unpackWords w mem ptr len).head? = some ((mem ptr).testBit 0) := by
        unfold unpackWords
        rw [hwf_k, List.range_succ_eq_map, List.flatMap_cons, Nat.add_zero, hwb, List.cons_append]
        obtain ⟨len', rfl⟩ : ∃ len', len = len' + 1 := ⟨len - 1, by omega⟩
        simp
      rw [hU] at hHead
      simp only [List.head?_cons, Option.some.injEq] at hHead
      refine ⟨hlen_pos, hHead.symm, ?_⟩
      change [mem ptr &&& 1] = packBits w [b₀]
      rw [packBits_singleton_bool hw, hHead, testBit_zero_eq_and_one]

theorem packBoolBitCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} (hw : 2 ≤ w)
    (regOne regAPtr regCur regTmp : Fin r)
    (hDistinct : List.Nodup [regOne, regAPtr, regCur, regTmp])
    (dstAddr basePC : ℕ) (hFitDst : Fits w dstAddr)
    (hProg : ProgAt p basePC (packBoolBitCode regOne regAPtr regCur regTmp dstAddr))
    (c : RAMCfg r) (hpc : c.pc = basePC) (hOne : c.data.regs regOne = 1)
    (htime : c.time + 4 ≤ maxTime) :
    let bitWord := c.data.mem (c.data.regs regAPtr) &&& 1
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 4 ∧ c'.data.mem = writeWords c.data.mem dstAddr [bitWord] ∧
      c'.queries = c.queries ∧ c'.touched = insert dstAddr (insert (c.data.regs regAPtr) c.touched) ∧
      c'.time ≤ c.time + 4 ∧ c'.data.regs regCur = bitWord ∧
      ∀ rg : Fin r, rg ≠ regCur → rg ≠ regTmp → c'.data.regs rg = c.data.regs rg := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hDistinct
  obtain ⟨⟨_, h1Cur, _⟩, _, hCurTmp, -⟩ := hDistinct
  have hFitBit : Fits w (c.data.mem (c.data.regs regAPtr) &&& 1) := by
    unfold Fits; calc c.data.mem (c.data.regs regAPtr) &&& 1 ≤ 1 := Nat.and_le_right
      _ < 2 ^ 2 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hs := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := packBoolBitCode regOne regAPtr regCur regTmp dstAddr)
    hProg hpc
    ⟨by dsimp [straightData, RAMData.set, RAMBinOp.eval]; rw [Function.update_self, Function.update_of_ne h1Cur, hOne]; exact hFitBit,
     hFitDst, trivial⟩ (by simp; omega)
  refine ⟨_, hs, rfl, ?_, rfl, ?_, by simp, ?_,
    fun rg h1 h2 => straightData_regs_of_not_mem (packBoolBitCode regOne regAPtr regCur regTmp dstAddr) c.data rg (by dsimp [packBoolBitCode, AutoLinkNativeRamExec.straightWrittenRegs]; simp [h1, h2])⟩
  · dsimp [packBoolBitCode, straightData, RAMData.set, RAMBinOp.eval]
    rw [Function.update_self, Function.update_of_ne hCurTmp, Function.update_self, Function.update_self, Function.update_of_ne h1Cur, hOne]
    funext a; by_cases ha : a = dstAddr
    · subst ha; simp [writeWords]
    · rw [Function.update_of_ne ha, Computational.Proofs.WordRAM.Link.NativePhaseReloc.writeWords_out _ _ _ a (by simp; omega)]
  · dsimp [packBoolBitCode, straightTouched, straightData, RAMData.set]; rw [Function.update_self]
  · dsimp [packBoolBitCode, straightData, RAMData.set, RAMBinOp.eval]
    rw [Function.update_of_ne hCurTmp, Function.update_self, Function.update_self, Function.update_of_ne h1Cur, hOne]

end SmallMemGadgets

/-! ## 13a. `NativePhaseReloc` bridges, constant-word & bit-slice gadgets, and `nIO → ansBudget` upgrades -/

section PhaseRelocGadgetsAndBridges

open Computational.Proofs.WordRAM.Link.NativePhaseReloc (linkRegs sysReg fR fA
  regZero regOne regW regBank regBankSz regStage regCap0 regCap1 regCap2 regCap3
  regAPtr regALen regAOut regRetIdx regOutPtr regOutLen regTmp1 regTmp2 regTmp3
  regCur regSrcB regPaused sysReg_ne sysReg_ne_fR sysReg_ne_fA fR_ne_fA fR_injective fA_injective
  exec_const exec_copy exec_bin exec_load exec_store exec_jump
  exec_branch_eq_true exec_branch_eq_false exec_branch_lt_true exec_branch_lt_false
  packBits_length packBits_nil packBits_getElem packBits_mem_lt
  wordsFor_zero wordsFor_mono wordsFor_le_self wordsFor_gt_div_of_lt
  writeWords_nil writeWords_in writeWords_out writeWords_cons writeWords_packBits_snoc
  tailBits tailBits_length tailBits_nil tail_word_lt tail_word_writeWords bitsToNat_append_single
  unpackWords_length unpackWords_zero unpackWords_getElem unpackWords_congr
  and_two_pow_div and_one_eq_zero_iff
  StreamAppendRegs streamAppendCode streamAppendCode_length streamAppendCode_exec
  ramLoadAtBankCode ramLoadAtBankCode_length ramLoadAtBankCode_exec
  concatPackToACode concatPackToACode_length concatPackToACode_exec
  fits_min_two_pow_sub_one natFieldBits_add_le natFieldBits_sysReg_le natFieldBits_fR_le
  natFieldBits_fA_le natFieldBits_min_two_pow_sub_one_le natFieldBits_pos_two ramInstrBits_ge_six
  CapMode modeNumClasses capReg capReg_injective capReg_ne_fR capReg_ne_fA capReg_ne_sys
  capReg_ne_other_sys ModeSpec modeSpec_uncapped modeSpec_one modeSpec_twoSum
  modeSpec_threeRightSum modeSpec_fourSum2
  relocInstrLen relocOff relocProg relocProg_length relocProg_length_eq_relocOff relocProg_length_le
  relocProg_ramInstrBits_le relocDBlocks relocProg_wf_segment
  constBootHeader constBootHeader_length constBootHeader_exec ConstBootInv bootPrefixOK_const
  boot_step_pc_const clampBootHeader clampBootHeader_length clampBootHeader_exec ClampBootInv
  bootPrefixOK_clamp boot_step_pc_clamp
  isProtectedCapReg not_isProtectedCapReg_fR not_isProtectedCapReg_fA not_isProtectedCapReg_sys
  ValidCapTarget CapInertInstr DEntry queryDispatchLen queryDispatchCode
  WellFormedDispatchProg WellFormedCapProg
  isQueryBoundP_evalRAMPhase_of_wellFormed isQueryBoundP_evalOracleRAM_of_wellFormed
  RAMDataFits ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramRunWithin
  PhaseRel IsRelocPreservedReg isRelocPreservedReg_fA isRelocPreservedReg_sys
  isQueryBoundP_map_iff phaseRemComp relocProg_halts_sim relocProg_halts_sim_tight
  relocProg_exec_coup relocProg_exec_coup_tight)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred ramRunWithin_mono
  ramRunWithin_eq_ramExec ramExec_det_halt)

/-- Definitional bridge between `MainSecurity.ramRunHaltsAt` and `NativePhaseReloc.ramRunHaltsAt`. -/
theorem np_ramRunHaltsAt_iff {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime Q S : ℕ)
    (ansBudget : spec.Domain → ℕ)
    (memOK : Finset ℕ → Prop) (post : List Bool → RAMSnapshot r → Prop) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt
          spec w p maxTime Q S ansBudget memOK post fuel c ↔
        ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c
  | 0, _ => Iff.rfl
  | fuel + 1, c => by
      have hSupp : Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt
          (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) =
        supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := rfl
      simp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt,
        ramRunHaltsAt, hSupp]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun st =>
          imp_congr_right fun _ => ?_
      cases st with
      | fault => exact Iff.rfl
      | next c' => exact np_ramRunHaltsAt_iff spec w p maxTime Q S ansBudget memOK post fuel c'
      | halt _ _ => exact Iff.rfl

/-- Definitional bridge between `NativePhaseReloc.CoupPure` and `TransducerLink2.CoupPure`. -/
theorem np_coupPure_iff {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {Rel : α → β → Prop} {x : OracleComp spec α} {y : OracleComp spec β} :
    Computational.Proofs.WordRAM.Link.NativePhaseReloc.CoupPure Rel x y ↔
      CoupPure Rel x y := Iff.rfl

/-- `InstrAllowed` at `(!isProtectedCapReg ·)` and `ValidCapTarget` implies `CapInertInstr`. -/
theorem capInertInstr_of_instrAllowed {r_R r_A : ℕ} {bootDonePC dLen : ℕ} {dPCs : List ℕ}
    {instr : RAMInstr (linkRegs r_R r_A)}
    (h : InstrAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget bootDonePC dLen dPCs) instr) :
    CapInertInstr bootDonePC dLen dPCs instr := by
  cases instr with
  | store _ _ | halt _ _ | «macro» _ _ _ _ _ => trivial
  | query _ _ _ _ => simp [InstrAllowed] at h
  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | rand _ _ | jump _ | branch _ _ =>
      simpa [InstrAllowed, CapInertInstr] using h

theorem streamAppendCode_progAllowed {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r)
    (basePC : ℕ)
    (hDL : regOK rDstLen = true) (hIdx : regOK rIdx = true)
    (hT1 : regOK rTmp1 = true) (hT2 : regOK rTmp2 = true) (hT3 : regOK rTmp3 = true)
    (hB1 : tgtOK (basePC + 1)) (hB15 : tgtOK (basePC + 15))
    (hB16 : tgtOK (basePC + 16)) (hB22 : tgtOK (basePC + 22)) :
    ProgAllowed regOK tgtOK
      (streamAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW
        rIdx rTmp1 rTmp2 rTmp3 basePC) := by
  have e15 : basePC + 2 + 13 = basePC + 15 := by omega
  have e16 : basePC + 2 + 14 = basePC + 16 := by omega
  simp [streamAppendCode, InstrAllowed, hDL, hIdx, hT1, hT2, hT3, hB1, e15, hB15, e16, hB16, hB22]

theorem ramLoadAtBankCode_progAllowed {r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (rSrcBase rSrcLen : Fin (linkRegs r_R r_A)) (basePC : ℕ)
    (hSB : regOK regSrcB = true) (hOL : regOK regOutLen = true) (hCur : regOK regCur = true)
    (hT1 : regOK regTmp1 = true) (hT2 : regOK regTmp2 = true) (hT3 : regOK regTmp3 = true)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 25 → tgtOK t) :
    ProgAllowed regOK tgtOK (ramLoadAtBankCode rSrcBase rSrcLen basePC) := by
  refine progAllowed_append (by simp [InstrAllowed, hSB, hOL]) ?_
  exact streamAppendCode_progAllowed rSrcBase rSrcLen regSrcB regOutLen regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (basePC + 3) hOL hCur hT1 hT2 hT3
    (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
    (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))

theorem concatPackToACode_progAllowed {r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (basePC : ℕ)
    (hSB : regOK regSrcB = true) (hCur : regOK regCur = true)
    (hT1 : regOK regTmp1 = true) (hT2 : regOK regTmp2 = true) (hT3 : regOK regTmp3 = true)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 45 → tgtOK t) :
    ProgAllowed regOK tgtOK (concatPackToACode (r_R := r_R) (r_A := r_A) basePC) := by
  refine progAllowed_append (progAllowed_append (by simp [InstrAllowed, hSB]) ?_) ?_
  · exact streamAppendCode_progAllowed regStage regALen regAOut regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (basePC + 1) hSB hCur hT1 hT2 hT3
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · exact streamAppendCode_progAllowed regOutPtr regOutLen regAOut regSrcB regZero regOne regW
      regCur regTmp1 regTmp2 regTmp3 (basePC + 23) hSB hCur hT1 hT2 hT3
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))

/-! ### `unpackWords_writeWords_packBits` and `writeConstWordsCode` -/

private theorem bitsToNat_testBit_of_lt :
    ∀ (xs : List Bool) (k : ℕ) (hk : k < xs.length),
      (bitsToNat xs).testBit k = xs[k]
  | [], _, hk => by simp at hk
  | b :: xs, 0, _ => by cases b <;> simp [bitsToNat]
  | b :: xs, k + 1, hk => by
      have hk' : k < xs.length := by simp at hk; omega
      have hdiv : ((if b then 1 else 0) + 2 * bitsToNat xs) / 2 = bitsToNat xs := by
        cases b
        · simp
        · simp; omega
      rw [bitsToNat, Nat.testBit_succ, hdiv]
      exact bitsToNat_testBit_of_lt xs k hk'

theorem unpackWords_writeWords_packBits {w : ℕ} (hw : 0 < w) (m : ℕ → ℕ) (a : ℕ) (bs : List Bool) :
    unpackWords w (writeWords m a (packBits w bs)) a bs.length = bs := by
  refine List.ext_getElem (unpackWords_length hw _ a bs.length) fun i _ h2 => ?_
  rw [unpackWords_getElem hw _ a bs.length i h2]
  have hdiv : i / w < (packBits w bs).length := by
    rw [packBits_length hw]
    exact wordsFor_gt_div_of_lt hw h2
  rw [writeWords_in m a (packBits w bs) (i / w) hdiv,
    packBits_getElem bs (i / w) hdiv]
  have hmod_lt : i % w < ((bs.drop (i / w * w)).take w).length := by
    simp only [List.length_take, List.length_drop]
    have hdm := Nat.div_add_mod i w
    have hml := Nat.mod_lt i hw
    rw [Nat.mul_comm] at hdm
    omega
  rw [bitsToNat_testBit_of_lt _ (i % w) hmod_lt, List.getElem_take, List.getElem_drop]
  congr 1
  have hdm := Nat.div_add_mod i w
  rw [Nat.mul_comm] at hdm
  exact hdm

/-- Write a compile-time constant word list `ws` at `[dstBase, dstBase + ws.length)`
(`3 * ws.length` instructions, `3 * ws.length` steps, `0` queries). -/
@[expose] def writeConstWordsCode {r : ℕ} (regAddr regVal : Fin r) :
    ℕ → List ℕ → RAMProgram r
  | _, [] => []
  | dstCur, v :: rest =>
      [ .const regAddr dstCur,
        .const regVal v,
        .store regAddr regVal ] ++
      writeConstWordsCode regAddr regVal (dstCur + 1) rest

@[simp] theorem writeConstWordsCode_length {r : ℕ} (regAddr regVal : Fin r) :
    ∀ (dstCur : ℕ) (ws : List ℕ),
      (writeConstWordsCode regAddr regVal dstCur ws).length = 3 * ws.length
  | _, [] => rfl
  | dstCur, _ :: rest => by
      simp only [writeConstWordsCode, List.length_append, List.length_cons, List.length_nil,
        writeConstWordsCode_length regAddr regVal (dstCur + 1) rest]
      omega

theorem writeConstWordsCode_progAllowed {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (regAddr regVal : Fin r) (hA : regOK regAddr = true) (hV : regOK regVal = true) :
    ∀ (dstCur : ℕ) (ws : List ℕ),
      ProgAllowed regOK tgtOK (writeConstWordsCode regAddr regVal dstCur ws)
  | _, [] => progAllowed_nil _ _
  | dstCur, _ :: rest =>
      progAllowed_append (by simp [InstrAllowed, hA, hV])
        (writeConstWordsCode_progAllowed regAddr regVal hA hV (dstCur + 1) rest)

theorem writeConstWordsCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
    (regAddr regVal : Fin r) (hNe : regAddr ≠ regVal) :
    ∀ (ws : List ℕ) (dstCur basePC : ℕ) (c : RAMCfg r),
      ProgAt p basePC (writeConstWordsCode regAddr regVal dstCur ws) →
      (∀ v ∈ ws, Fits w v) → Fits w (dstCur + ws.length) →
      c.pc = basePC → c.time + 3 * ws.length ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 3 * ws.length ∧ c'.data.mem = writeWords c.data.mem dstCur ws ∧
        c'.queries = c.queries ∧ c'.touched ⊆ c.touched ∪ Finset.Ico dstCur (dstCur + ws.length) ∧
        c'.time = c.time + 3 * ws.length ∧
        ∀ rg : Fin r, rg ≠ regAddr → rg ≠ regVal → c'.data.regs rg = c.data.regs rg
  | [], dstCur, basePC, c, _, _, _, hpc, _ =>
      ⟨c, rfl, by simpa using hpc, (writeWords_nil _ _).symm, rfl, Finset.subset_union_left, by simp, fun _ _ _ => rfl⟩
  | v :: rest, dstCur, basePC, c, hProg, hFitsV, hFitDst, hpc, htime => by
      obtain ⟨hHead, hTail0⟩ := ProgAt.split_append hProg
      let bH : RAMProgram r := [.const regAddr dstCur, .const regVal v, .store regAddr regVal]
      have hs := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := bH) hHead hpc
        ⟨by unfold Fits at hFitDst ⊢; simp at hFitDst; omega, hFitsV v (by simp), trivial⟩ (by dsimp [bH]; simp at htime; omega)
      let c₃ : RAMCfg r := ⟨basePC + 3, straightData bH c.data, c.time + 3, c.queries, insert dstCur c.touched⟩
      have hTc3 : straightTouched bH c.data c.touched = insert dstCur c.touched := by
        dsimp [bH, straightTouched, straightData, RAMData.set]; rw [Function.update_of_ne hNe, Function.update_self]
      have hs' : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₃ := by simpa [c₃, bH, hTc3] using hs
      have hMem3 : c₃.data.mem = Function.update c.data.mem dstCur v := by
        dsimp [c₃, bH, straightData, RAMData.set]; rw [Function.update_of_ne hNe, Function.update_self, Function.update_self]
      obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
        writeConstWordsCode_exec (spec := spec) (maxTime := maxTime) regAddr regVal hNe rest (dstCur + 1) (basePC + 3) c₃ hTail0
          (fun u hu => hFitsV u (by simp [hu])) (by unfold Fits at hFitDst ⊢; simp at hFitDst; omega) rfl
          (by dsimp [c₃]; simp at htime; omega)
      refine ⟨c', hs'.trans hc', by simp; omega, ?_, hq', ?_, by dsimp [c₃] at ht'; simp; omega,
        fun rg h1 h2 => (hrg' rg h1 h2).trans (straightData_regs_of_not_mem bH c.data rg (by dsimp [bH, AutoLinkNativeRamExec.straightWrittenRegs]; simp [h1, h2]))⟩
      · rw [hmem', hMem3, writeWords_cons]
      · intro a ha; have := htc' ha; simp only [c₃, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at this ⊢
        rcases this with (rfl | hc) | ⟨h1, h2⟩
        · exact Or.inr ⟨le_rfl, by simp⟩
        · exact Or.inl hc
        · exact Or.inr ⟨by omega, by simp; omega⟩

/-! ### `bitSliceAppendCode`: append `(unpackWords w mem rSrcBase rSrcLen).drop 1` onto `(rDstBase, rDstLen)` -/

/-- Append bits `1 .. rSrcLen - 1` (`(unpackWords w mem rSrcBase rSrcLen).drop 1`) onto the packed
stream at `(rDstBase, rDstLen)` (`23` instructions, `≤ 21 * (rSrcLen - 1) + 3` steps, safe even when
`rSrcLen = 0`). -/
@[expose] def bitSliceAppendCode {r : ℕ}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r)
    (basePC : ℕ) : RAMProgram r :=
  let o := basePC + 3
  [ .branch (.eq rSrcLen rZero) (basePC + 23),
    .const rIdx 1,
    .branch (.eq rIdx rSrcLen) (basePC + 23),
    -- o + 0 .. 7: read bit `rIdx` of `rSrcBase` into `rTmp1`, increment `rIdx`
    .bin .mod rTmp1 rIdx rW,
    .bin .shiftLeft rTmp1 rOne rTmp1,
    .bin .div rTmp2 rIdx rW,
    .bin .add rTmp2 rSrcBase rTmp2,
    .load rTmp2 rTmp2,
    .bin .and rTmp2 rTmp2 rTmp1,
    .bin .div rTmp1 rTmp2 rTmp1,
    .bin .add rIdx rIdx rOne,
    -- o + 8 .. 18: append bit `rTmp1` to `(rDstBase, rDstLen)`, increment `rDstLen`
    .bin .div rTmp3 rDstLen rW,
    .bin .add rTmp3 rDstBase rTmp3,
    .bin .mod rTmp2 rDstLen rW,
    .branch (.eq rTmp2 rZero) (o + 13),
    .jump (o + 14),
    .store rTmp3 rZero,
    .bin .shiftLeft rTmp1 rTmp1 rTmp2,
    .load rTmp2 rTmp3,
    .bin .or rTmp2 rTmp2 rTmp1,
    .store rTmp3 rTmp2,
    .bin .add rDstLen rDstLen rOne,
    .jump (basePC + 2) ]

@[simp] theorem bitSliceAppendCode_length {r : ℕ}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r)
    (basePC : ℕ) :
    (bitSliceAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW
      rIdx rTmp1 rTmp2 rTmp3 basePC).length = 23 := rfl

theorem bitSliceAppendCode_progAllowed {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r)
    (basePC : ℕ)
    (hDL : regOK rDstLen = true) (hIdx : regOK rIdx = true)
    (hT1 : regOK rTmp1 = true) (hT2 : regOK rTmp2 = true) (hT3 : regOK rTmp3 = true)
    (hB2 : tgtOK (basePC + 2)) (hB16 : tgtOK (basePC + 16))
    (hB17 : tgtOK (basePC + 17)) (hB23 : tgtOK (basePC + 23)) :
    ProgAllowed regOK tgtOK
      (bitSliceAppendCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW
        rIdx rTmp1 rTmp2 rTmp3 basePC) := by
  have e16 : basePC + 3 + 13 = basePC + 16 := by omega
  have e17 : basePC + 3 + 14 = basePC + 17 := by omega
  simp [bitSliceAppendCode, InstrAllowed, hDL, hIdx, hT1, hT2, hT3, hB2, e16, hB16, e17, hB17, hB23]

theorem bitSliceAppendCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r}
    {rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 : Fin r}
    {basePC : ℕ} (hw : 2 ≤ w)
    (hR : StreamAppendRegs rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3)
    (hProg : ProgAt p basePC (bitSliceAppendCode rSrcBase rSrcLen rDstBase rDstLen
      rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 basePC))
    (m0 : ℕ → ℕ) (acc : List Bool) (c : RAMCfg r)
    (hpc : c.pc = basePC) (hZero : c.data.regs rZero = 0) (hOne : c.data.regs rOne = 1) (hW : c.data.regs rW = w)
    (hDstLen : c.data.regs rDstLen = acc.length)
    (hMem : c.data.mem = writeWords m0 (c.data.regs rDstBase) (packBits w acc))
    (hDisj : c.data.regs rSrcBase + wordsFor w (c.data.regs rSrcLen) ≤ c.data.regs rDstBase ∨
      c.data.regs rDstBase + wordsFor w (acc.length + (c.data.regs rSrcLen - 1)) ≤ c.data.regs rSrcBase)
    (hFitSLen : Fits w (c.data.regs rSrcLen))
    (hFitSAddr : Fits w (c.data.regs rSrcBase + wordsFor w (c.data.regs rSrcLen)))
    (hFitDLen : Fits w (acc.length + (c.data.regs rSrcLen - 1)))
    (hFitDAddr : Fits w (c.data.regs rDstBase + wordsFor w (acc.length + (c.data.regs rSrcLen - 1))))
    (hTime : c.time + (21 * (c.data.regs rSrcLen - 1) + 3) ≤ maxTime) :
    let bs := unpackWords w c.data.mem (c.data.regs rSrcBase) (c.data.regs rSrcLen)
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 23 ∧ c'.data.regs rDstLen = acc.length + (c.data.regs rSrcLen - 1) ∧
      c'.data.mem = writeWords m0 (c.data.regs rDstBase) (packBits w (acc ++ bs.drop 1)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪
        Finset.Ico (c.data.regs rSrcBase) (c.data.regs rSrcBase + wordsFor w (c.data.regs rSrcLen)) ∪
        Finset.Ico (c.data.regs rDstBase) (c.data.regs rDstBase + wordsFor w (acc.length + (c.data.regs rSrcLen - 1))) ∧
      c'.time ≤ c.time + (21 * (c.data.regs rSrcLen - 1) + 3) ∧
      ∀ rg : Fin r, rg ∉ [rDstLen, rIdx, rTmp1, rTmp2, rTmp3] → c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by omega
  have hp0 : p[basePC]? = some (.branch (.eq rSrcLen rZero) (basePC + 23)) := hProg 0 (by simp)
  by_cases hSL0 : c.data.regs rSrcLen = 0
  · let c₁ := RAMCfg.mk (basePC + 23) c.data (c.time + 1) c.queries c.touched
    have hs0 := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c (by rw [hpc]; exact hp0) (by rw [hSL0, hZero]) (by omega)
    dsimp only
    refine ⟨c₁, hs0, rfl, by dsimp [c₁]; rw [hDstLen, hSL0]; simp, ?_, rfl,
      Finset.subset_union_left.trans Finset.subset_union_left, by dsimp [c₁]; omega, fun _ _ => rfl⟩
    dsimp [c₁]; rw [hSL0, unpackWords_zero, List.drop_nil, List.append_nil]; exact hMem
  · have hPos : 1 ≤ c.data.regs rSrcLen := by omega
    have hbs_eq : unpackWords w c.data.mem (c.data.regs rSrcBase) (c.data.regs rSrcLen) =
        unpackWords w m0 (c.data.regs rSrcBase) (c.data.regs rSrcLen) := by
      rw [hMem]; refine unpackWords_congr w (c.data.regs rSrcBase) (c.data.regs rSrcLen) fun j hj => ?_
      apply writeWords_out; rw [packBits_length hw0]
      have := wordsFor_mono w (Nat.le_add_right acc.length (c.data.regs rSrcLen - 1)); omega
    dsimp only; rw [hbs_eq]
    have hnd := hR.mut_distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hFit1 : Fits w 1 := by unfold Fits; calc 1 < 2 ^ 2 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    let bPre : RAMProgram r := [.branch (.eq rSrcLen rZero) (basePC + 23), .const rIdx 1]
    have hSplit : ProgAt p basePC (bPre ++ bitCopyLoopCode rSrcBase rSrcLen rDstBase rDstLen rZero rOne rW rIdx rTmp1 rTmp2 rTmp3 (basePC + 2)) := hProg
    obtain ⟨hPPre, hPLoop0⟩ := ProgAt.split_append hSplit
    have hsPre := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := bPre) hPPre hpc
      ⟨by dsimp [AutoLinkNativeRamExec.ramCondProp]; rw [hZero]; exact hSL0, hFit1, trivial⟩ (by dsimp [bPre]; omega)
    let c₂ : RAMCfg r := ⟨basePC + 2, c.data.set rIdx 1, c.time + 2, c.queries, c.touched⟩
    have hsPre' : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₂ := by
      simpa [c₂, bPre, straightData, straightTouched] using hsPre
    obtain ⟨c', hc', hpc', hdl', hmem', hq', htc', ht', hrg'⟩ :=
      bitCopyLoop_exec (spec := spec) (maxTime := maxTime) hw0 hR (by simpa [bPre] using hPLoop0)
        m0 c.data.regs c.touched 1 acc hPos hZero hOne hW hDisj hFitSLen hFitSAddr hFitDLen hFitDAddr
        (c.data.regs rSrcLen - 1) 1 c₂ le_rfl (by omega) rfl (by simp [c₂, RAMData.set])
        (by simp [c₂, RAMData.set, Function.update_of_ne hnd.1.1, hDstLen])
        (by simpa [c₂, RAMData.set] using hMem)
        (fun rg hrg => by simp only [List.mem_cons, not_or] at hrg; simp [c₂, RAMData.set, Function.update_of_ne hrg.2.1])
        (Finset.subset_union_left.trans Finset.subset_union_left) (by dsimp [c₂]; omega)
    exact ⟨c', hsPre'.trans hc', by omega, hdl', hmem', hq', htc', by dsimp [c₂] at ht'; omega, hrg'⟩

/-! ### `wordShiftRight1Code`: 2x-unrolled word-level 1-bit right shift (`≤ 17 * (nw / 2) + 19` steps) -/

/-- Shifted words representing `(unpackWords w m0 srcBase srcLen).drop 1` (`nw = wordsFor w srcLen`). -/
@[expose] def shiftRightMemWords (w : ℕ) (m0 : ℕ → ℕ) (srcBase nw : ℕ) : List ℕ :=
  (List.range nw).map fun q =>
    (m0 (srcBase + q) >>> 1) |||
      ((if q + 1 < nw then m0 (srcBase + q + 1) &&& 1 else 0) <<< (w - 1))

@[simp] theorem shiftRightMemWords_length (w : ℕ) (m0 : ℕ → ℕ) (srcBase nw : ℕ) :
    (shiftRightMemWords w m0 srcBase nw).length = nw := by
  simp [shiftRightMemWords]

theorem unpackWords_shiftRightMemWords {w : ℕ} (hw : 2 ≤ w) (m0 : ℕ → ℕ)
    (srcBase dstBase srcLen : ℕ) (hPos : 1 ≤ srcLen)
    (hWordsFit : ∀ q < wordsFor w srcLen, m0 (srcBase + q) < 2 ^ w) :
    unpackWords w (writeWords m0 dstBase (shiftRightMemWords w m0 srcBase (wordsFor w srcLen)))
        dstBase (srcLen - 1) =
      (unpackWords w m0 srcBase srcLen).drop 1 := by
  have hw0 : 0 < w := by omega
  let nw := wordsFor w srcLen
  have hLenL : (unpackWords w (writeWords m0 dstBase (shiftRightMemWords w m0 srcBase nw))
      dstBase (srcLen - 1)).length = srcLen - 1 :=
    unpackWords_length hw0 _ dstBase (srcLen - 1)
  have hLenR : ((unpackWords w m0 srcBase srcLen).drop 1).length = srcLen - 1 := by
    rw [List.length_drop, unpackWords_length hw0 m0 srcBase srcLen]
  refine List.ext_getElem (hLenL.trans hLenR.symm) fun i h1 h2 => ?_
  have hi_lt : i < srcLen - 1 := by rwa [hLenL] at h1
  have hi1_lt : i + 1 < srcLen := by omega
  rw [unpackWords_getElem hw0 _ dstBase (srcLen - 1) i hi_lt, List.getElem_drop,
    unpackWords_getElem hw0 m0 srcBase srcLen (1 + i) (by omega), show 1 + i = i + 1 by omega]
  have hq_lt : i / w < nw := wordsFor_gt_div_of_lt hw0 (by omega : i < srcLen)
  have hq_len : i / w < (shiftRightMemWords w m0 srcBase nw).length := by simp [hq_lt]
  rw [writeWords_in m0 dstBase _ (i / w) hq_len]
  simp only [shiftRightMemWords, List.getElem_map, List.getElem_range]
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have hmod_lt : i % w < w := Nat.mod_lt i hw0
  have hdm := Nat.div_add_mod i w
  by_cases hlast : i % w + 1 < w
  · have hdiv_eq : (i + 1) / w = i / w := by
      have heq : i + 1 = (i % w + 1) + w * (i / w) := by omega
      rw [heq, Nat.add_mul_div_left _ _ hw0, Nat.div_eq_of_lt hlast, Nat.zero_add]
    have hmod_eq : (i + 1) % w = 1 + i % w := by
      have hdm1 := Nat.div_add_mod (i + 1) w
      rw [hdiv_eq] at hdm1
      omega
    have hnot_ge : decide (w - 1 ≤ i % w) = false := decide_eq_false (by omega)
    rw [hnot_ge, Bool.false_and, Bool.or_false, hdiv_eq, hmod_eq]
  · have hrem_eq : i % w = w - 1 := by omega
    have heq : i + 1 = w * (i / w + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hdiv_eq : (i + 1) / w = i / w + 1 := by
      rw [heq, Nat.mul_div_right _ hw0]
    have hmod_eq : (i + 1) % w = 0 := by
      rw [heq, Nat.mul_mod_right]
    have hq1_lt : i / w + 1 < nw := by
      rw [← hdiv_eq]
      exact wordsFor_gt_div_of_lt hw0 hi1_lt
    have hTopFalse : (m0 (srcBase + i / w)).testBit (1 + i % w) = false := by
      rw [show 1 + i % w = w by omega]
      exact Nat.testBit_lt_two_pow (hWordsFit (i / w) hq_lt)
    rw [hTopFalse, Bool.false_or, hrem_eq, decide_eq_true le_rfl, Bool.true_and, Nat.sub_self,
      ite_eq_left_iff.2 fun h => absurd hq1_lt h, Nat.testBit_and,
      show (1 : ℕ).testBit 0 = true by decide, Bool.and_true, hdiv_eq, hmod_eq, Nat.add_assoc]

/-- Straight-line 8-instruction backward 1-word shift step (`srcPtr--`, `dstPtr--`, shift & store). -/
@[expose] def shift1WordCode {r : ℕ}
    (rSrc rDst rVal rTmp rCarry rOne rW1 : Fin r) : RAMProgram r :=
  [ .bin .sub rSrc rSrc rOne,
    .bin .sub rDst rDst rOne,
    .load rVal rSrc,
    .bin .shiftRight rTmp rVal rOne,
    .bin .or rTmp rTmp rCarry,
    .store rDst rTmp,
    .bin .and rCarry rVal rOne,
    .bin .shiftLeft rCarry rCarry rW1 ]

@[simp] theorem shift1WordCode_length {r : ℕ}
    (rSrc rDst rVal rTmp rCarry rOne rW1 : Fin r) :
    (shift1WordCode rSrc rDst rVal rTmp rCarry rOne rW1).length = 8 := rfl

private theorem shift1WordCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} (hw : 2 ≤ w)
    (rSrc rDst rVal rTmp rCarry rOne rW1 : Fin r)
    (hDistinct : List.Nodup [rSrc, rDst, rVal, rTmp, rCarry, rOne, rW1])
    (m0 : ℕ → ℕ) (srcBase dstBase nw k basePC : ℕ)
    (hk : k + 1 ≤ nw) (hDisj : srcBase + nw ≤ dstBase) (hWordFit : m0 (srcBase + k) < 2 ^ w)
    (hProg : ProgAt p basePC (shift1WordCode rSrc rDst rVal rTmp rCarry rOne rW1))
    (c : RAMCfg r) (hpc : c.pc = basePC) (hOne : c.data.regs rOne = 1) (hW1 : c.data.regs rW1 = w - 1)
    (hSrc : c.data.regs rSrc = srcBase + k + 1) (hDst : c.data.regs rDst = dstBase + k + 1)
    (hCarry : c.data.regs rCarry = ((if k + 1 < nw then m0 (srcBase + k + 1) &&& 1 else 0) <<< (w - 1)))
    (hMem : c.data.mem = writeWords m0 (dstBase + k + 1) ((shiftRightMemWords w m0 srcBase nw).drop (k + 1)))
    (hFitSrc : Fits w (srcBase + k)) (hFitDst : Fits w (dstBase + k)) (hTime : c.time + 8 ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 8 ∧ c'.data.regs rSrc = srcBase + k ∧ c'.data.regs rDst = dstBase + k ∧
      c'.data.regs rCarry = ((if k < nw then m0 (srcBase + k) &&& 1 else 0) <<< (w - 1)) ∧
      c'.data.mem = writeWords m0 (dstBase + k) ((shiftRightMemWords w m0 srcBase nw).drop k) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + nw) ∪ Finset.Ico dstBase (dstBase + nw) ∧
      c'.time = c.time + 8 ∧
      ∀ rg : Fin r, rg ∉ [rSrc, rDst, rVal, rTmp, rCarry] → c'.data.regs rg = c.data.regs rg := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hDistinct
  obtain ⟨⟨hSD, hSV, hST, hSC, hS1, hSW⟩, ⟨hDV, hDT, hDC, hD1, hDW⟩, ⟨hVT, hVC, hV1, hVW⟩, ⟨hTC, hT1, hTW⟩, ⟨hC1, hCW⟩, _, -⟩ := hDistinct
  let v := m0 (srcBase + k)
  let oldCarry := (if k + 1 < nw then m0 (srcBase + k + 1) &&& 1 else 0) <<< (w - 1)
  let outW := (v >>> 1) ||| oldCarry
  let b0 := v &&& 1
  let newCarry := b0 <<< (w - 1)
  have hReadSrc : c.data.mem (srcBase + k) = v := by rw [hMem, writeWords_out]; left; clear * - hk hDisj; omega
  have hFitShr : Fits w (v >>> 1) := by unfold Fits; rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hWordFit
  have h2w1 : (2 : ℕ) ^ (w - 1) < 2 ^ w :=
    Nat.pow_lt_pow_right (by decide) (Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 2) hw) (by decide : 0 < 1))
  have hOldCarryLt : oldCarry < 2 ^ w := by
    dsimp only [oldCarry]; rw [Nat.shiftLeft_eq]
    have hle1 : (if k + 1 < nw then m0 (srcBase + k + 1) &&& 1 else 0) ≤ 1 := by
      split_ifs
      · exact Nat.and_le_right
      · exact Nat.zero_le 1
    have hmul := Nat.mul_le_mul_right (2 ^ (w - 1)) hle1; rw [Nat.one_mul] at hmul; exact lt_of_le_of_lt hmul h2w1
  have hFitOutW : Fits w outW := Nat.or_lt_two_pow hFitShr hOldCarryLt
  have hFitB0 : Fits w b0 := lt_of_le_of_lt Nat.and_le_right (lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw))
  have hFitNewCarry : Fits w newCarry := by
    unfold Fits; dsimp only [newCarry]; rw [Nat.shiftLeft_eq]
    have hmul := Nat.mul_le_mul_right (2 ^ (w - 1)) (Nat.and_le_right : b0 ≤ 1); rw [Nat.one_mul] at hmul; exact lt_of_le_of_lt hmul h2w1
  have hL8 : (shift1WordCode rSrc rDst rVal rTmp rCarry rOne rW1).length = 8 := rfl
  have hp0 : p[basePC]? = some (.bin .sub rSrc rSrc rOne) := hProg 0 (by rw [hL8]; decide)
  have hp1 : p[basePC + 1]? = some (.bin .sub rDst rDst rOne) := hProg 1 (by rw [hL8]; decide)
  have hp2 : p[basePC + 2]? = some (.load rVal rSrc) := hProg 2 (by rw [hL8]; decide)
  have hp3 : p[basePC + 3]? = some (.bin .shiftRight rTmp rVal rOne) := hProg 3 (by rw [hL8]; decide)
  have hp4 : p[basePC + 4]? = some (.bin .or rTmp rTmp rCarry) := hProg 4 (by rw [hL8]; decide)
  have hp5 : p[basePC + 5]? = some (.store rDst rTmp) := hProg 5 (by rw [hL8]; decide)
  have hp6 : p[basePC + 6]? = some (.bin .and rCarry rVal rOne) := hProg 6 (by rw [hL8]; decide)
  have hp7 : p[basePC + 7]? = some (.bin .shiftLeft rCarry rCarry rW1) := hProg 7 (by rw [hL8]; decide)
  let r1 := Function.update c.data.regs rSrc (srcBase + k)
  let r2 := Function.update r1 rDst (dstBase + k)
  let r3 := Function.update r2 rVal v
  let r4 := Function.update r3 rTmp (v >>> 1)
  let r5 := Function.update r4 rTmp outW
  let r7 := Function.update r5 rCarry b0
  let r8 := Function.update r7 rCarry newCarry
  let c1 := RAMCfg.mk (basePC + 1) ⟨r1, c.data.mem⟩ (c.time + 1) c.queries c.touched
  let c2 := RAMCfg.mk (basePC + 2) ⟨r2, c.data.mem⟩ (c.time + 2) c.queries c.touched
  let c3 := RAMCfg.mk (basePC + 3) ⟨r3, c.data.mem⟩ (c.time + 3) c.queries (insert (srcBase + k) c.touched)
  let c4 := RAMCfg.mk (basePC + 4) ⟨r4, c.data.mem⟩ (c.time + 4) c.queries (insert (srcBase + k) c.touched)
  let c5 := RAMCfg.mk (basePC + 5) ⟨r5, c.data.mem⟩ (c.time + 5) c.queries (insert (srcBase + k) c.touched)
  let c6 := RAMCfg.mk (basePC + 6) ⟨r5, Function.update c.data.mem (dstBase + k) outW⟩ (c.time + 6) c.queries (insert (dstBase + k) (insert (srcBase + k) c.touched))
  let c7 := RAMCfg.mk (basePC + 7) ⟨r7, Function.update c.data.mem (dstBase + k) outW⟩ (c.time + 7) c.queries (insert (dstBase + k) (insert (srcBase + k) c.touched))
  let c8 := RAMCfg.mk (basePC + 8) ⟨r8, Function.update c.data.mem (dstBase + k) outW⟩ (c.time + 8) c.queries (insert (dstBase + k) (insert (srcBase + k) c.touched))
  have hSubS : (srcBase + k + 1) - 1 = srcBase + k := Nat.add_sub_cancel _ 1
  have hSubD : (dstBase + k + 1) - 1 = dstBase + k := Nat.add_sub_cancel _ 1
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c1 := by
    simpa only [c1, r1, RAMData.set, hpc] using exec_bin (spec := spec) c (by rw [hpc]; exact hp0) (by simp only [RAMBinOp.eval, hSrc, hOne, hSubS]) hFitSrc (le_trans (Nat.add_le_add_left (by decide : 1 ≤ 8) c.time) hTime)
  have e1 : ramExec (spec := spec) w p maxTime c1 = ramExec (spec := spec) w p maxTime c2 :=
    exec_bin c1 hp1 (by simp only [c1, r1, RAMBinOp.eval, Function.update_of_ne hSD.symm, Function.update_of_ne hS1.symm, hDst, hOne, hSubD]) hFitDst (by dsimp only [c1]; clear * - hTime; omega)
  have e2 : ramExec (spec := spec) w p maxTime c2 = ramExec (spec := spec) w p maxTime c3 :=
    exec_load c2 hp2 (by simp only [c2, r2, r1, Function.update_of_ne hSD, Function.update_self]) hReadSrc (by dsimp only [c2]; clear * - hTime; omega)
  have e3 : ramExec (spec := spec) w p maxTime c3 = ramExec (spec := spec) w p maxTime c4 :=
    exec_bin c3 hp3 (by simp only [c3, r3, r2, r1, RAMBinOp.eval, Function.update_self, Function.update_of_ne hV1.symm, Function.update_of_ne hD1.symm, Function.update_of_ne hS1.symm, hOne]) hFitShr (by dsimp only [c3]; clear * - hTime; omega)
  have e4 : ramExec (spec := spec) w p maxTime c4 = ramExec (spec := spec) w p maxTime c5 :=
    exec_bin c4 hp4 (by simp only [c4, r4, r3, r2, r1, RAMBinOp.eval, Function.update_self, Function.update_of_ne hTC.symm, Function.update_of_ne hVC.symm, Function.update_of_ne hDC.symm, Function.update_of_ne hSC.symm, hCarry]; rfl) hFitOutW (by dsimp only [c4]; clear * - hTime; omega)
  have e5 : ramExec (spec := spec) w p maxTime c5 = ramExec (spec := spec) w p maxTime c6 :=
    exec_store c5 hp5 (by simp only [c5, r5, r4, r3, r2, Function.update_of_ne hDT, Function.update_of_ne hDV, Function.update_self]) (by simp only [c5, r5, Function.update_self]) (by dsimp only [c5]; clear * - hTime; omega)
  have e6 : ramExec (spec := spec) w p maxTime c6 = ramExec (spec := spec) w p maxTime c7 :=
    exec_bin c6 hp6 (by simp only [c6, r5, r4, r3, r2, r1, RAMBinOp.eval, Function.update_self, Function.update_of_ne hVT, Function.update_of_ne hT1.symm, Function.update_of_ne hV1.symm, Function.update_of_ne hD1.symm, Function.update_of_ne hS1.symm, hOne]; rfl) hFitB0 (by dsimp only [c6]; clear * - hTime; omega)
  have e7 : ramExec (spec := spec) w p maxTime c7 = ramExec (spec := spec) w p maxTime c8 :=
    exec_bin c7 hp7 (by simp only [c7, r7, r5, r4, r3, r2, r1, RAMBinOp.eval, Function.update_self, Function.update_of_ne hCW.symm, Function.update_of_ne hTW.symm, Function.update_of_ne hVW.symm, Function.update_of_ne hDW.symm, Function.update_of_ne hSW.symm, hW1]; rfl) hFitNewCarry (by dsimp only [c7]; clear * - hTime; omega)
  have hDropK : (shiftRightMemWords w m0 srcBase nw).drop k = outW :: (shiftRightMemWords w m0 srcBase nw).drop (k + 1) := by
    have hlt : k < (shiftRightMemWords w m0 srcBase nw).length := by rw [shiftRightMemWords_length]; exact hk
    rw [← List.cons_getElem_drop_succ (h := hlt)]; simp only [shiftRightMemWords, List.getElem_map, List.getElem_range]; rfl
  refine ⟨c8, e0.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7)))))), rfl,
    by simp only [c8, r8, r7, r5, r4, r3, r2, r1, Function.update_of_ne hSC, Function.update_of_ne hST, Function.update_of_ne hSV, Function.update_of_ne hSD, Function.update_self],
    by simp only [c8, r8, r7, r5, r4, r3, r2, Function.update_of_ne hDC, Function.update_of_ne hDT, Function.update_of_ne hDV, Function.update_self],
    by simp only [c8, r8, Function.update_self, newCarry, b0, v]; have hk_lt : k < nw := hk; rw [ite_eq_left_iff.2 fun h => absurd hk_lt h],
    by
      change Function.update c.data.mem (dstBase + k) outW = _
      rw [hMem, hDropK, writeWords_cons]; funext x
      rcases eq_or_ne x (dstBase + k) with rfl | hne
      · rw [Function.update_self, writeWords_out _ (dstBase + k + 1) _ _ (Or.inl (Nat.lt_succ_self _)), Function.update_self]
      · rw [Function.update_of_ne hne]
        by_cases hin : dstBase + k + 1 ≤ x ∧ x < dstBase + k + 1 + ((shiftRightMemWords w m0 srcBase nw).drop (k + 1)).length
        · simp only [writeWords, hin, and_self, ↓reduceIte]
        · simp only [writeWords, hin, ↓reduceIte, Function.update_of_ne hne],
    rfl,
    fun x hx => by
      change x ∈ insert (dstBase + k) (insert (srcBase + k) c.touched) at hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx),
    rfl, fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hrg
      obtain ⟨h1, h2, h3, h4, h5⟩ := hrg
      simp only [c8, r8, r7, r5, r4, r3, r2, r1, Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]⟩

/-- 2x-unrolled 1-bit right word-shift gadget (`36` instructions, `≤ 17 * (nw / 2) + 19` steps)
copying `(unpackWords w mem regOutPtr regOutLen).drop 1` into `(dstBase, regOutLen - 1)` with
`regStage = dstBase` and `regSrcB = regOutLen - 1`. -/
@[expose] def wordShiftRight1Code {r_R r_A : ℕ} (dstBase basePC : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  [ .bin .sub regSrcB regOutLen regOne,
    .bin .sub regTmp3 regW regOne,
    .bin .div regCur regSrcB regW,
    .bin .add regCur regCur regOne,
    .bin .add regTmp1 regOutPtr regCur,
    .const regStage dstBase,
    .bin .add regPaused regStage regCur,
    .bin .and regOutLen regCur regOne,
    .const regCur 0,
    .branch (.eq regOutLen regZero) (basePC + 19) ] ++
  shift1WordCode regTmp1 regPaused regTmp2 regOutLen regCur regOne regTmp3 ++
  [ .branch (.eq regTmp1 regOutPtr) (basePC + 36) ] ++
  shift1WordCode regTmp1 regPaused regTmp2 regOutLen regCur regOne regTmp3 ++
  shift1WordCode regTmp1 regPaused regTmp2 regOutLen regCur regOne regTmp3 ++
  [ .branch (.lt regOutPtr regTmp1) (basePC + 19) ]

@[simp] theorem wordShiftRight1Code_length {r_R r_A : ℕ} (dstBase basePC : ℕ) :
    (wordShiftRight1Code (r_R := r_R) (r_A := r_A) dstBase basePC).length = 36 := rfl

theorem wordShiftRight1Code_progAllowed {r_R r_A : ℕ} {tgtOK : ℕ → Prop}
    (dstBase basePC : ℕ)
    (h19 : tgtOK (basePC + 19)) (h36 : tgtOK (basePC + 36)) :
    ProgAllowed (fun x : Fin (linkRegs r_R r_A) => !isProtectedCapReg x) tgtOK
      (wordShiftRight1Code dstBase basePC) := by
  have okS : ∀ {k : ℕ} {hk : k < 22},
      k ≠ 0 → k ≠ 1 → k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 9 →
      (!isProtectedCapReg (sysReg (r_R := r_R) (r_A := r_A) k hk)) = true :=
    fun h0 h1 h6 h7 h8 h9 => by rw [not_isProtectedCapReg_sys h0 h1 h6 h7 h8 h9]; rfl
  have r5  : (!isProtectedCapReg (regStage  (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r15 : (!isProtectedCapReg (regOutLen (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r16 : (!isProtectedCapReg (regTmp1   (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r17 : (!isProtectedCapReg (regTmp2   (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r18 : (!isProtectedCapReg (regTmp3   (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r19 : (!isProtectedCapReg (regCur    (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r20 : (!isProtectedCapReg (regSrcB   (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r21 : (!isProtectedCapReg (regPaused (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [wordShiftRight1Code, shift1WordCode, InstrAllowed,
    r5, r15, r16, r17, r18, r19, r20, r21, h19, h36]

private theorem wordShiftRight1Code_evenLoop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    {dstBase basePC : ℕ}
    (hw : 2 ≤ w)
    (hProg : ProgAt p basePC (wordShiftRight1Code dstBase basePC))
    (m0 : ℕ → ℕ) (srcBase nw : ℕ) (t0 : Finset ℕ)
    (hDisj : srcBase + nw ≤ dstBase)
    (hWordsFit : ∀ q < nw, m0 (srcBase + q) < 2 ^ w)
    (hFitSrcEnd : Fits w (srcBase + nw))
    (hFitDstEnd : Fits w (dstBase + nw)) :
    ∀ (m : ℕ) (c : RAMCfg (linkRegs r_R r_A)),
      1 ≤ m →
      2 * m ≤ nw →
      c.pc = basePC + 19 →
      c.data.regs regOne = 1 →
      c.data.regs regTmp3 = w - 1 →
      c.data.regs regOutPtr = srcBase →
      c.data.regs regTmp1 = srcBase + 2 * m →
      c.data.regs regPaused = dstBase + 2 * m →
      c.data.regs regCur =
        ((if 2 * m < nw then m0 (srcBase + 2 * m) &&& 1 else 0) <<< (w - 1)) →
      c.data.mem = writeWords m0 (dstBase + 2 * m)
        ((shiftRightMemWords w m0 srcBase nw).drop (2 * m)) →
      c.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + nw) ∪ Finset.Ico dstBase (dstBase + nw) →
      c.time + 17 * m ≤ maxTime →
      ∃ c' : RAMCfg (linkRegs r_R r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 36 ∧
        c'.data.mem = writeWords m0 dstBase (shiftRightMemWords w m0 srcBase nw) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + nw) ∪ Finset.Ico dstBase (dstBase + nw) ∧
        c'.time ≤ c.time + 17 * m ∧
        ∀ rg : Fin (linkRegs r_R r_A),
          rg ∉ [regTmp1, regPaused, regTmp2, regOutLen, regCur] →
          c'.data.regs rg = c.data.regs rg := by
  have hND : List.Nodup
      ([regTmp1, regPaused, regTmp2, regOutLen, regCur, regOne, regTmp3] :
        List (Fin (linkRegs r_R r_A))) := by
    simp [regTmp1, regPaused, regTmp2, regOutLen, regCur, regOne, regTmp3, sysReg, Fin.ext_iff]
  obtain ⟨hP01234, hP5⟩ := ProgAt.split_append hProg
  obtain ⟨hP0123, hP4⟩ := ProgAt.split_append hP01234
  obtain ⟨hP012, hP3⟩ := ProgAt.split_append hP0123
  have hSub1 : ProgAt p (basePC + 19)
      (shift1WordCode (r := linkRegs r_R r_A)
        regTmp1 regPaused regTmp2 regOutLen regCur regOne regTmp3) := by
    simpa [Nat.add_assoc] using hP3
  have hSub2 : ProgAt p (basePC + 27)
      (shift1WordCode (r := linkRegs r_R r_A)
        regTmp1 regPaused regTmp2 regOutLen regCur regOne regTmp3) := by
    simpa [Nat.add_assoc] using hP4
  have hp35 : p[basePC + 35]? = some (.branch (.lt regOutPtr regTmp1) (basePC + 19)) := by
    simpa [Nat.add_assoc] using hP5 0 (by simp)
  intro m
  induction m with
  | zero => intro _ hm; omega
  | succ m' ih =>
      intro c _ h2m hpc hOne hW1 hOP hSrc hDst hCarry hMem hTc hTime
      let k1 := 2 * m' + 1
      let k2 := 2 * m'
      have hk1_eq : 2 * (m' + 1) = k1 + 1 := by dsimp [k1]; omega
      have hk2_eq : k1 = k2 + 1 := rfl
      obtain ⟨cA, hsA, hpcA, hSrcA, hDstA, hCarryA, hMemA, hqA, hTcA, htA, hFrA⟩ :=
        shift1WordCode_exec (spec := spec) (maxTime := maxTime) hw
          regTmp1 regPaused regTmp2 regOutLen regCur regOne regTmp3 hND
          m0 srcBase dstBase nw k1 (basePC + 19)
          (by clear * - h2m; omega) hDisj (hWordsFit k1 (by clear * - h2m; omega)) hSub1 c hpc hOne hW1
          (by rw [hSrc, hk1_eq, ← Nat.add_assoc])
          (by rw [hDst, hk1_eq, ← Nat.add_assoc])
          (by rw [hCarry, hk1_eq, ← Nat.add_assoc])
          (by rw [hMem, hk1_eq, ← Nat.add_assoc])
          (by unfold Fits at hFitSrcEnd ⊢; clear * - h2m hFitSrcEnd; omega)
          (by unfold Fits at hFitDstEnd ⊢; clear * - h2m hFitDstEnd; omega)
          (by clear * - hTime; omega)
      have hOneA : cA.data.regs regOne = 1 :=
        (hFrA regOne (by simp [regOne, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hOne
      have hW1A : cA.data.regs regTmp3 = w - 1 :=
        (hFrA regTmp3 (by simp [regTmp3, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hW1
      have hOPA : cA.data.regs regOutPtr = srcBase :=
        (hFrA regOutPtr (by simp [regOutPtr, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hOP
      obtain ⟨cB, hsB, hpcB, hSrcB, hDstB, hCarryB, hMemB, hqB, hTcB, htB, hFrB⟩ :=
        shift1WordCode_exec (spec := spec) (maxTime := maxTime) hw
          regTmp1 regPaused regTmp2 regOutLen regCur regOne regTmp3 hND
          m0 srcBase dstBase nw k2 (basePC + 27)
          (by clear * - h2m; omega) hDisj (hWordsFit k2 (by clear * - h2m; omega)) hSub2 cA
          (by clear * - hpcA; omega) hOneA hW1A
          (by rw [hSrcA, hk2_eq, ← Nat.add_assoc])
          (by rw [hDstA, hk2_eq, ← Nat.add_assoc])
          (by rw [hCarryA, hk2_eq, ← Nat.add_assoc])
          (by rw [hMemA, hk2_eq, ← Nat.add_assoc])
          (by unfold Fits at hFitSrcEnd ⊢; clear * - h2m hFitSrcEnd; omega)
          (by unfold Fits at hFitDstEnd ⊢; clear * - h2m hFitDstEnd; omega)
          (by clear * - htA hTime; omega)
      have hOPB : cB.data.regs regOutPtr = srcBase :=
        (hFrB regOutPtr (by simp [regOutPtr, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hOPA
      have hTcB' : cB.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + nw) ∪
          Finset.Ico dstBase (dstBase + nw) := by
        intro x hx
        rcases Finset.mem_union.1 (hTcB hx) with hx1 | hx2
        · rcases Finset.mem_union.1 hx1 with hx1a | hx1b
          · rcases Finset.mem_union.1 (hTcA hx1a) with hy1 | hy2
            · rcases Finset.mem_union.1 hy1 with hy1a | hy1b
              · exact hTc hy1a
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hy1b)
            · exact Finset.mem_union_right _ hy2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx1b)
        · exact Finset.mem_union_right _ hx2
      rcases m' with _ | m''
      · -- `m' = 0`: `k2 = 0`, branch `lt regOutPtr regTmp1` is false (`srcBase < srcBase + 0`)!
        let cEnd := RAMCfg.mk (basePC + 36) cB.data (cB.time + 1) cB.queries cB.touched
        have hsEnd : ramExec (spec := spec) w p maxTime cB =
            ramExec (spec := spec) w p maxTime cEnd := by
          have hpc36 : cB.pc + 1 = basePC + 36 := by clear * - hpcB; omega
          simpa [cEnd, hpc36] using exec_branch_lt_false (spec := spec) (maxTime := maxTime) cB
            (by rw [show cB.pc = basePC + 35 by clear * - hpcB; omega]; exact hp35)
            (by rw [hOPB, hSrcB]; dsimp [k2]; omega)
            (by clear * - htA htB hTime; omega)
        refine ⟨cEnd, hsA.trans (hsB.trans hsEnd), rfl, ?_, hqB.trans hqA, hTcB',
          by dsimp [cEnd]; clear * - htA htB; omega, fun rg hrg => (hFrB rg hrg).trans (hFrA rg hrg)⟩
        dsimp [cEnd]
        simpa [k2] using hMemB
      · -- `m' = m'' + 1`: branch `lt regOutPtr regTmp1` is true (`srcBase < srcBase + 2 * (m'' + 1)`)!
        let cNext := RAMCfg.mk (basePC + 19) cB.data (cB.time + 1) cB.queries cB.touched
        have hsNext : ramExec (spec := spec) w p maxTime cB =
            ramExec (spec := spec) w p maxTime cNext :=
          exec_branch_lt_true (spec := spec) (maxTime := maxTime) cB
            (by rw [show cB.pc = basePC + 35 by clear * - hpcB; omega]; exact hp35)
            (by rw [hOPB, hSrcB]; dsimp [k2]; omega)
            (by clear * - htA htB hTime; omega)
        have hOneB : cB.data.regs regOne = 1 :=
          (hFrB regOne (by simp [regOne, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hOneA
        have hW1B : cB.data.regs regTmp3 = w - 1 :=
          (hFrB regTmp3 (by simp [regTmp3, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hW1A
        obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
          ih cNext (by omega) (by clear * - h2m; omega) rfl hOneB hW1B hOPB hSrcB hDstB hCarryB hMemB hTcB'
            (by dsimp [cNext]; clear * - htA htB hTime; omega)
        refine ⟨c', hsA.trans (hsB.trans (hsNext.trans hc')), hpc', hmem',
          hq'.trans (hqB.trans hqA), htc', ?_,
          fun rg hrg => (hrg' rg hrg).trans ((hFrB rg hrg).trans (hFrA rg hrg))⟩
        dsimp [cNext] at ht'
        clear * - ht' htA htB; omega

theorem wordShiftRight1Code_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    {dstBase basePC : ℕ}
    (hw : 2 ≤ w)
    (hProg : ProgAt p basePC (wordShiftRight1Code dstBase basePC))
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0)
    (hOne : c.data.regs regOne = 1)
    (hW : c.data.regs regW = w)
    (hPos : 1 ≤ c.data.regs regOutLen)
    (hFitLen : Fits w (c.data.regs regOutLen))
    (hWordsFit : ∀ q < wordsFor w (c.data.regs regOutLen),
      c.data.mem (c.data.regs regOutPtr + q) < 2 ^ w)
    (hDisj : c.data.regs regOutPtr + wordsFor w (c.data.regs regOutLen) ≤ dstBase)
    (hFitDst : Fits w (dstBase + wordsFor w (c.data.regs regOutLen)))
    (hTime : c.time + (17 * (wordsFor w (c.data.regs regOutLen) / 2) + 19) ≤ maxTime) :
    let srcBase := c.data.regs regOutPtr
    let srcLen := c.data.regs regOutLen
    let nw := wordsFor w srcLen
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 36 ∧
      c'.data.regs regStage = dstBase ∧
      c'.data.regs regSrcB = srcLen - 1 ∧
      unpackWords w c'.data.mem dstBase (srcLen - 1) =
        (unpackWords w c.data.mem srcBase srcLen).drop 1 ∧
      (∀ addr, (addr < dstBase ∨ dstBase + nw ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + nw) ∪
        Finset.Ico dstBase (dstBase + nw) ∧
      c'.time ≤ c.time + (17 * (nw / 2) + 19) ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ [regSrcB, regTmp3, regCur, regTmp1, regStage, regPaused, regOutLen, regTmp2] →
        c'.data.regs rg = c.data.regs rg := by
  dsimp only
  set srcBase := c.data.regs regOutPtr
  set srcLen := c.data.regs regOutLen
  set chLen := srcLen - 1
  set nw := wordsFor w srcLen
  have hnw_eq : chLen / w + 1 = nw := by
    dsimp only [nw, chLen]
    unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte]
    have h1 : srcLen + w - 1 = (srcLen - 1) + w := by omega
    rw [h1, Nat.add_div_right _ (by omega : 0 < w)]
  have hnw_pos : 1 ≤ nw := hnw_eq ▸ Nat.le_add_left 1 (chLen / w)
  have hFitSrcEnd : Fits w (srcBase + nw) := by unfold Fits at hFitDst ⊢; omega
  have hFitDstBase : Fits w dstBase := by unfold Fits at hFitDst ⊢; omega
  have hFitChLen : Fits w chLen := by unfold Fits at hFitLen ⊢; omega
  have hFitW1 : Fits w (w - 1) := lt_of_lt_of_le (by omega : w - 1 < w) Nat.lt_two_pow_self.le
  have hFitDiv : Fits w (chLen / w) := lt_of_le_of_lt (Nat.div_le_self _ _) hFitChLen
  have hFitNw : Fits w nw := by
    unfold Fits at hFitLen ⊢
    rw [← hnw_eq]
    have := Nat.div_le_self chLen w
    omega
  have hFitMod2 : Fits w (nw &&& 1) := by
    unfold Fits
    have hle1 : nw &&& 1 ≤ 1 := Nat.and_le_right
    have h4 : (2 : ℕ) ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  obtain ⟨hP01234, _⟩ := ProgAt.split_append hProg
  obtain ⟨hP0123, _⟩ := ProgAt.split_append hP01234
  obtain ⟨hP012, _⟩ := ProgAt.split_append hP0123
  obtain ⟨hP01, hP2⟩ := ProgAt.split_append hP012
  obtain ⟨hP0, hP1⟩ := ProgAt.split_append hP01
  have hp9 : p[basePC + 9]? = some (.branch (.eq regOutLen regZero) (basePC + 19)) := hP0 9 (by simp)
  let bA1 : RAMProgram (linkRegs r_R r_A) := [.bin .sub regSrcB regOutLen regOne, .bin .sub regTmp3 regW regOne]
  let bA2 : RAMProgram (linkRegs r_R r_A) := [.bin .div regCur regSrcB regW, .bin .add regCur regCur regOne, .bin .add regTmp1 regOutPtr regCur]
  let bB : RAMProgram (linkRegs r_R r_A) := [.const regStage dstBase, .bin .add regPaused regStage regCur, .bin .and regOutLen regCur regOne, .const regCur 0]
  have hPAB : ProgAt p basePC (bA1 ++ (bA2 ++ (bB ++ [.branch (.eq regOutLen regZero) (basePC + 19)]))) := hP0
  obtain ⟨hPA1, hPA2B⟩ := ProgAt.split_append hPAB
  obtain ⟨hPA2, hPB0⟩ := ProgAt.split_append hPA2B
  obtain ⟨hPB, _⟩ := ProgAt.split_append hPB0
  have hsA1 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := bA1) hPA1 hpc
    ⟨by dsimp [RAMBinOp.eval]; rw [hOne]; exact hFitChLen,
     by ram_upd; rw [hW, hOne]; exact hFitW1, trivial⟩ (by dsimp [bA1]; omega)
  let r2 : Fin (linkRegs r_R r_A) → ℕ := Function.update (Function.update c.data.regs regSrcB chLen) regTmp3 (w - 1)
  have hD2 : straightData bA1 c.data = ⟨r2, c.data.mem⟩ := by
    dsimp only [bA1, straightData, RAMData.set, RAMBinOp.eval, r2]
    rw [hOne]; congr 1; funext rg; by_cases h1 : rg = regTmp3
    · subst h1; simp only [Function.update_self]; rw [Function.update_of_ne (sysReg_ne (by decide)), Function.update_of_ne (sysReg_ne (by decide)), hW, hOne]
    · rw [Function.update_of_ne h1, Function.update_of_ne h1]
  let s2 : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 2, ⟨r2, c.data.mem⟩, c.time + 2, c.queries, c.touched⟩
  have hsA1' : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime s2 := by
    rw [hsA1]; congr 1; dsimp only [s2, bA1, straightTouched, List.length_cons, List.length_nil]; rw [hD2]
  have hR2_SB : r2 regSrcB = chLen := by dsimp [r2]; rw [Function.update_of_ne (sysReg_ne (by decide)), Function.update_self]
  have hR2_W : r2 regW = w := by dsimp [r2]; rw [Function.update_of_ne (sysReg_ne (by decide)), Function.update_of_ne (sysReg_ne (by decide)), hW]
  have hR2_One : r2 regOne = 1 := by dsimp [r2]; rw [Function.update_of_ne (sysReg_ne (by decide)), Function.update_of_ne (sysReg_ne (by decide)), hOne]
  have hR2_OP : r2 regOutPtr = srcBase := by dsimp [r2]; rw [Function.update_of_ne (sysReg_ne (by decide)), Function.update_of_ne (sysReg_ne (by decide))]
  have hsA2 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := bA2) hPA2 (c := s2) rfl
    ⟨by dsimp [s2, RAMBinOp.eval]; rw [hR2_SB, hR2_W]; exact hFitDiv,
     by dsimp [s2]; ram_upd; rw [hR2_SB, hR2_W, hR2_One, hnw_eq]; exact hFitNw,
     by dsimp [s2]; ram_upd; rw [hR2_OP, hR2_SB, hR2_W, hR2_One, hnw_eq]; exact hFitSrcEnd,
     trivial⟩ (by dsimp [s2, bA2]; omega)
  let r5 : Fin (linkRegs r_R r_A) → ℕ := Function.update (Function.update r2 regCur nw) regTmp1 (srcBase + nw)
  have hD5 : straightData bA2 s2.data = ⟨r5, c.data.mem⟩ := by
    dsimp only [s2, bA2, straightData, RAMData.set, RAMBinOp.eval, r5]; congr 1; funext rg
    by_cases h1 : rg = regTmp1
    · subst h1; simp only [Function.update_self]
      repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (sysReg_ne (by decide))])
      rw [hR2_OP, hR2_SB, hR2_W, hR2_One, hnw_eq]
    · rw [Function.update_of_ne h1, Function.update_of_ne h1]
      by_cases h2 : rg = regCur
      · subst h2; simp only [Function.update_self]
        repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (sysReg_ne (by decide))])
        rw [hR2_SB, hR2_W, hR2_One, hnw_eq]
      · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h2]
  let s5 : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 5, ⟨r5, c.data.mem⟩, c.time + 5, c.queries, c.touched⟩
  have hsA2' : ramExec (spec := spec) w p maxTime s2 = ramExec (spec := spec) w p maxTime s5 := by
    rw [hsA2]; congr 1; dsimp only [s5, s2, bA2, bA1, straightTouched, List.length_cons, List.length_nil]; rw [hD5]
  have hR5_Cur : r5 regCur = nw := by dsimp [r5]; rw [Function.update_of_ne (sysReg_ne (by decide)), Function.update_self]
  have hR5_One : r5 regOne = 1 := by dsimp [r5]; rw [Function.update_of_ne (sysReg_ne (by decide)), Function.update_of_ne (sysReg_ne (by decide)), hR2_One]
  have hsB := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := bB) (by simpa [bA1, bA2, Nat.add_assoc] using hPB) (c := s5) rfl
    ⟨hFitDstBase,
     by dsimp [s5]; ram_upd; rw [hR5_Cur]; exact hFitDst,
     by dsimp [s5]; ram_upd; rw [hR5_Cur, hR5_One]; exact hFitMod2,
     hFit0, trivial⟩ (by dsimp [s5, bB]; omega)
  let s9 : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 9, straightData bB s5.data, c.time + 9, c.queries, c.touched⟩
  have hPre9 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime s9 :=
    hsA1'.trans (hsA2'.trans hsB)
  have hs9_Fr : ∀ rg : Fin (linkRegs r_R r_A),
      rg ∉ [regSrcB, regTmp3, regCur, regTmp1, regStage, regPaused, regOutLen, regTmp2] →
      s9.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := hrg
    rw [straightData_regs_of_not_mem bB s5.data rg (by dsimp [bB, AutoLinkNativeRamExec.straightWrittenRegs]; simp [h3, h5, h6, h7])]
    dsimp [s5, r5, r2]; rw [Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  have hs9_Z : s9.data.regs regZero = 0 := (hs9_Fr regZero (by simp [regZero, regSrcB, regTmp3, regCur, regTmp1, regStage, regPaused, regOutLen, regTmp2, sysReg, Fin.ext_iff])).trans hZero
  have hs9_1 : s9.data.regs regOne = 1 := (hs9_Fr regOne (by simp [regOne, regSrcB, regTmp3, regCur, regTmp1, regStage, regPaused, regOutLen, regTmp2, sysReg, Fin.ext_iff])).trans hOne
  have hs9_OP : s9.data.regs regOutPtr = srcBase := hs9_Fr regOutPtr (by simp [regOutPtr, regSrcB, regTmp3, regCur, regTmp1, regStage, regPaused, regOutLen, regTmp2, sysReg, Fin.ext_iff])
  have hs9_W1 : s9.data.regs regTmp3 = w - 1 := by dsimp [s9, s5, bB, r5, r2]; ram_upd
  have hs9_St : s9.data.regs regStage = dstBase := by dsimp [s9, bB]; ram_upd
  have hs9_SB : s9.data.regs regSrcB = chLen := by dsimp [s9, s5, bB, r5, r2]; ram_upd
  have hs9_T1 : s9.data.regs regTmp1 = srcBase + nw := by dsimp [s9, s5, bB, r5]; ram_upd
  have hs9_Ps : s9.data.regs regPaused = dstBase + nw := by dsimp [s9, s5, bB]; ram_upd; rw [hR5_Cur]
  have hs9_OL : s9.data.regs regOutLen = nw &&& 1 := by dsimp [s9, s5, bB]; ram_upd; rw [hR5_Cur, hR5_One]
  have hs9_Cu : s9.data.regs regCur = 0 := by dsimp [s9, bB]; ram_upd
  have hs9_Mem : s9.data.mem = c.data.mem := straightData_mem_of_no_store bB s5.data rfl
  have hInitMem : c.data.mem = writeWords c.data.mem (dstBase + nw)
      ((shiftRightMemWords w c.data.mem srcBase nw).drop nw) := by
    simp [List.drop_of_length_le (by simp : (shiftRightMemWords w c.data.mem srcBase nw).length ≤ nw),
      writeWords_nil]
  by_cases hEven : nw &&& 1 = 0
  · -- Even `nw ≥ 2`: jump at `basePC + 9` directly to `basePC + 19`!
    have hMod2 : nw % 2 = 0 := by rw [← Nat.and_one_is_mod]; exact hEven
    have hm_pos : 1 ≤ nw / 2 := by omega
    have h2m_eq : 2 * (nw / 2) = nw := by omega
    let s10 := RAMCfg.mk (basePC + 19) s9.data (s9.time + 1) s9.queries s9.touched
    have e9 : ramExec (spec := spec) w p maxTime s9 = ramExec (spec := spec) w p maxTime s10 :=
      exec_branch_eq_true s9 hp9 (by rw [hs9_OL, hs9_Z, hEven])
        (by dsimp [s9]; omega)
    obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
      wordShiftRight1Code_evenLoop (spec := spec) (maxTime := maxTime) hw hProg c.data.mem srcBase nw c.touched
        hDisj hWordsFit hFitSrcEnd hFitDst (nw / 2) s10 hm_pos (by clear * - h2m_eq; omega) rfl
        hs9_1 hs9_W1 hs9_OP
        (by dsimp [s10]; rw [hs9_T1, h2m_eq])
        (by dsimp [s10]; rw [hs9_Ps, h2m_eq])
        (by dsimp [s10]; rw [hs9_Cu, h2m_eq]; simp)
        (by dsimp [s10]; rw [h2m_eq]; exact hInitMem)
        (Finset.subset_union_left.trans Finset.subset_union_left)
        (by dsimp [s10, s9]; exact le_trans (by omega) hTime)
    refine ⟨c', hPre9.trans (e9.trans hc'), hpc',
      (hrg' regStage (by simp [regStage, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hs9_St,
      (hrg' regSrcB (by simp [regSrcB, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hs9_SB,
      ?_, ?_, hq', htc',
      by dsimp [s10, s9] at ht'; omega,
      fun rg hrg => (hrg' rg fun hm => hrg (by simp at hm; rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp)).trans (hs9_Fr rg hrg)⟩
    · rw [hmem']
      exact unpackWords_shiftRightMemWords hw c.data.mem srcBase dstBase srcLen hPos hWordsFit
    · intro addr hOut
      rw [hmem', writeWords_out]
      simpa using hOut
  · -- Odd `nw = 2 * (nw / 2) + 1`: peel 1 word at `basePC + 10`, check `nw = 1` at `basePC + 18`!
    have hMod2 : nw % 2 = 1 := by
      rw [Nat.and_one_is_mod] at hEven
      have := Nat.mod_lt nw (by decide : 0 < 2)
      omega
    have hnw_odd : nw = 2 * (nw / 2) + 1 := by omega
    let s10 := RAMCfg.mk (basePC + 10) s9.data (s9.time + 1) s9.queries s9.touched
    have e9 : ramExec (spec := spec) w p maxTime s9 = ramExec (spec := spec) w p maxTime s10 :=
      exec_branch_eq_false s9 hp9 (by rw [hs9_OL, hs9_Z]; exact hEven)
        (by dsimp [s9]; omega)
    have hND : List.Nodup
        ([regTmp1, regPaused, regTmp2, regOutLen, regCur, regOne, regTmp3] :
          List (Fin (linkRegs r_R r_A))) := by
      simp [regTmp1, regPaused, regTmp2, regOutLen, regCur, regOne, regTmp3, sysReg, Fin.ext_iff]
    have hSubPeel : ProgAt p (basePC + 10)
        (shift1WordCode (r := linkRegs r_R r_A)
          regTmp1 regPaused regTmp2 regOutLen regCur regOne regTmp3) := by
      simpa [Nat.add_assoc] using hP1
    have hp18 : p[basePC + 18]? = some (.branch (.eq regTmp1 regOutPtr) (basePC + 36)) := by
      simpa [Nat.add_assoc] using hP2 0 (by simp)
    obtain ⟨cP, hsP, hpcP, hSrcP, hDstP, hCarryP, hMemP, hqP, hTcP, htP, hFrP⟩ :=
      shift1WordCode_exec (spec := spec) (maxTime := maxTime) hw
        regTmp1 regPaused regTmp2 regOutLen regCur regOne regTmp3 hND
        c.data.mem srcBase dstBase nw (2 * (nw / 2)) (basePC + 10)
        (by clear * - hnw_odd; omega) hDisj (hWordsFit (2 * (nw / 2)) (by clear * - hnw_odd; omega)) hSubPeel s10 rfl
        hs9_1 hs9_W1
        (by dsimp [s10]; rw [hs9_T1]; clear * - hnw_odd; omega)
        (by dsimp [s10]; rw [hs9_Ps]; clear * - hnw_odd; omega)
        (by dsimp [s10]; rw [hs9_Cu]; have : ¬ (2 * (nw / 2) + 1 < nw) := by clear * - hnw_odd; omega
            simp [this, Nat.zero_shiftLeft])
        (by dsimp [s10]; have h1 : dstBase + 2 * (nw / 2) + 1 = dstBase + nw := by clear * - hnw_odd; omega
            have h2 : 2 * (nw / 2) + 1 = nw := by clear * - hnw_odd; omega
            rw [hs9_Mem, h1, h2]; exact hInitMem)
        (by unfold Fits at hFitSrcEnd ⊢; clear * - hnw_odd hFitSrcEnd; omega)
        (by unfold Fits at hFitDst ⊢; clear * - hnw_odd hFitDst; omega)
        (by dsimp [s10, s9]; exact le_trans (by omega) hTime)
    have hOPP : cP.data.regs regOutPtr = srcBase :=
      (hFrP regOutPtr (by simp [regOutPtr, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hs9_OP
    have hStP : cP.data.regs regStage = dstBase :=
      (hFrP regStage (by simp [regStage, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hs9_St
    have hSBP : cP.data.regs regSrcB = chLen :=
      (hFrP regSrcB (by simp [regSrcB, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hs9_SB
    by_cases hm0 : nw / 2 = 0
    · -- `nw = 1`: `regTmp1 = srcBase`, jumps at `basePC + 18` to `basePC + 36`!
      let cEnd := RAMCfg.mk (basePC + 36) cP.data (cP.time + 1) cP.queries cP.touched
      have hsEnd : ramExec (spec := spec) w p maxTime cP =
          ramExec (spec := spec) w p maxTime cEnd :=
        exec_branch_eq_true cP
          (by rw [show cP.pc = basePC + 18 by omega]; exact hp18)
          (by rw [hSrcP, hOPP, hm0]; simp)
          (by dsimp [s10, s9] at htP; omega)
      have hMemEnd : cEnd.data.mem = writeWords c.data.mem dstBase
          (shiftRightMemWords w c.data.mem srcBase nw) := by
        dsimp [cEnd]
        simpa [hm0] using hMemP
      refine ⟨cEnd, hPre9.trans (e9.trans (hsP.trans hsEnd)), rfl, hStP, hSBP,
        ?_, ?_, hqP, hTcP,
        by dsimp [cEnd]; dsimp [s10, s9] at htP; omega,
        fun rg hrg => (hFrP rg fun hm => hrg (by simp at hm; rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp)).trans (hs9_Fr rg hrg)⟩
      · rw [hMemEnd]
        exact unpackWords_shiftRightMemWords hw c.data.mem srcBase dstBase srcLen hPos hWordsFit
      · intro addr hOut
        rw [hMemEnd, writeWords_out]
        simpa using hOut
    · -- `nw ≥ 3` (`nw / 2 ≥ 1`): falls through `basePC + 18` into `basePC + 19`!
      let cLoop := RAMCfg.mk (basePC + 19) cP.data (cP.time + 1) cP.queries cP.touched
      have hsFall : ramExec (spec := spec) w p maxTime cP =
          ramExec (spec := spec) w p maxTime cLoop := by
        have hpc19 : cP.pc + 1 = basePC + 19 := by clear * - hpcP; omega
        have htP18 : cP.time = c.time + 18 := by
          dsimp [s10, s9] at htP
          clear * - htP; omega
        simpa [cLoop, hpc19] using exec_branch_eq_false (spec := spec) (maxTime := maxTime) cP
          (by rw [show cP.pc = basePC + 18 by clear * - hpcP; omega]; exact hp18)
          (by rw [hSrcP, hOPP]; clear * - hm0; omega)
          (by rw [htP18]; exact le_trans (by omega) hTime)
      have hOneP : cP.data.regs regOne = 1 :=
        (hFrP regOne (by simp [regOne, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hs9_1
      have hW1P : cP.data.regs regTmp3 = w - 1 :=
        (hFrP regTmp3 (by simp [regTmp3, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hs9_W1
      have htP18 : cP.time = c.time + 18 := by
        dsimp [s10, s9] at htP
        clear * - htP; omega
      obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hrg'⟩ :=
        wordShiftRight1Code_evenLoop (spec := spec) (maxTime := maxTime) hw hProg c.data.mem srcBase nw c.touched
          hDisj hWordsFit hFitSrcEnd hFitDst (nw / 2) cLoop
          (by clear * - hm0; omega) (by clear * - hnw_odd; omega) rfl
          hOneP hW1P hOPP hSrcP hDstP hCarryP hMemP hTcP
          (by dsimp [cLoop]; rw [htP18]; exact le_trans (by omega) hTime)
      refine ⟨c', hPre9.trans (e9.trans (hsP.trans (hsFall.trans hc'))), hpc',
        (hrg' regStage (by simp [regStage, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hStP,
        (hrg' regSrcB (by simp [regSrcB, regTmp1, regPaused, regTmp2, regOutLen, regCur, sysReg, Fin.ext_iff])).trans hSBP,
        ?_, ?_, hq'.trans hqP, htc',
        by dsimp [cLoop] at ht'; rw [htP18] at ht'; clear * - ht'; omega,
        fun rg hrg => ?_⟩
      · rw [hmem']
        exact unpackWords_shiftRightMemWords hw c.data.mem srcBase dstBase srcLen hPos hWordsFit
      · intro addr hOut
        rw [hmem', writeWords_out]
        simpa using hOut
      · have hNot5 : rg ∉ [regTmp1, regPaused, regTmp2, regOutLen, regCur] :=
          fun hm => hrg (by simp at hm; rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp)
        exact (hrg' rg hNot5).trans ((hFrP rg hNot5).trans (hs9_Fr rg hrg))

/-! ### `ShortAnsNonemptyAt`, `AllEmittedBudgetLe` (`AllChalAnsFit`), and `queries_le` upgrades -/

theorem shortAnsNonemptyAt_of_answersFitAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansBudget : W.Domain → ℕ} {impl : QueryImpl W ProbComp}
    (hFit : ∀ (q : W.Domain) (a : W.Range q), a ∈ support (impl q) → ShortAnsAt W ansBudget q a) :
    Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt W ansBudget := by
  intro q
  obtain ⟨a, ha⟩ := OracleComp.support_nonempty (impl q)
  exact ⟨a, hFit q a ha⟩

/-- Embedding `j : Fin r_A` into `Fin (linkRegs r_R (r_A + 2))`, leaving two dedicated preserved
registers `regAbortPtr` and `regAbortLen` for 1-instruction clean `.halt` at `abortPC`. -/
@[expose] def embA2 {r_R r_A : ℕ} (j : Fin r_A) : Fin (linkRegs r_R (r_A + 2)) :=
  fA ⟨j.val, by omega⟩

/-- Preserved register holding `abortOutBase` (`fA ⟨r_A, _⟩`). -/
abbrev regAbortPtr {r_R r_A : ℕ} : Fin (linkRegs r_R (r_A + 2)) :=
  fA ⟨r_A, by omega⟩

/-- Preserved register holding `dChBits.length` / `dOutBits.length` (`fA ⟨r_A + 1, _⟩`). -/
abbrev regAbortLen {r_R r_A : ℕ} : Fin (linkRegs r_R (r_A + 2)) :=
  fA ⟨r_A + 1, by omega⟩

theorem embA2_injective {r_R r_A : ℕ} :
    Function.Injective (embA2 (r_R := r_R) (r_A := r_A)) := by
  intro j₁ j₂ h
  have hf := fA_injective h
  simp [Fin.ext_iff] at hf
  exact Fin.ext hf

theorem embA2_ne_abortPtr {r_R r_A : ℕ} (j : Fin r_A) :
    embA2 (r_R := r_R) j ≠ regAbortPtr := by
  simp [embA2, regAbortPtr, fA, Fin.ext_iff]; omega

theorem embA2_ne_abortLen {r_R r_A : ℕ} (j : Fin r_A) :
    embA2 (r_R := r_R) j ≠ regAbortLen := by
  simp [embA2, regAbortLen, fA, Fin.ext_iff]; omega

theorem abortPtr_ne_abortLen {r_R r_A : ℕ} :
    (regAbortPtr : Fin (linkRegs r_R (r_A + 2))) ≠ regAbortLen := by
  simp [regAbortPtr, regAbortLen, fA, Fin.ext_iff]

/-- Static configuration parameters for a 2-stage linked `(linkProg1, linkProg2)` pair. -/
structure Link2Params : Type where
  w : ℕ
  addrBound : ℕ
  bankSize : ℕ
  n : ℕ
  nAns : ℕ
  nIO : ℕ
  qFuel₁ : ℕ
  qFuel₂ : ℕ
  dAOut : Bool
  dAnsBits : List Bool
  dChBits : List Bool
  dOutBits : List Bool
  mode₁ : CapMode
  mode₂ : CapMode
  caps₁ : Fin 4 → ℕ
  caps₂ : Fin 4 → ℕ

namespace Link2Params

@[expose] def saveWords (P : Link2Params) : ℕ := wordsFor P.w P.nIO + 2
@[expose] def bankBase (P : Link2Params) : ℕ := max P.addrBound P.saveWords
@[expose] def ioOutBase (P : Link2Params) : ℕ := P.bankBase + P.bankSize
@[expose] def qSaveBase (P : Link2Params) : ℕ := P.ioOutBase + P.bankSize
@[expose] def bSaveBase (P : Link2Params) : ℕ := P.qSaveBase + P.saveWords
@[expose] def x2SaveBase (P : Link2Params) : ℕ := P.bSaveBase + 2
@[expose] def saveBase (P : Link2Params) : ℕ := P.x2SaveBase + P.saveWords
@[expose] def abortOutBase (P : Link2Params) : ℕ := P.saveBase + P.saveWords
@[expose] def memTop (P : Link2Params) : ℕ := P.abortOutBase + 2

@[expose] def wCh (P : Link2Params) : ℕ := (packBits P.w P.dChBits).length
@[expose] def wOut (P : Link2Params) : ℕ := (packBits P.w P.dOutBits).length
@[expose] def wAns1 (P : Link2Params) : ℕ := (packBits P.w (false :: P.dAnsBits)).length
@[expose] def wAns2 (P : Link2Params) : ℕ := (packBits P.w P.dAnsBits).length

@[expose] def relocLen {r_R : ℕ} (mode : CapMode) (p_R : RAMProgram r_R) : ℕ :=
  (p_R.map (relocInstrLen mode)).sum

/-- Stage-1 PC landmarks (`linkProg1`). -/
@[expose] def initRelocPC₁ (P : Link2Params) : ℕ := 30 + 3 * P.wCh
@[expose] def postInitPC₁ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.initRelocPC₁ + relocLen P.mode₁ R.initP
@[expose] def qHandlerPC₁ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.postInitPC₁ R + 2
@[expose] def preRelocPC₁ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.qHandlerPC₁ R + 62
@[expose] def postPrePC₁ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.preRelocPC₁ R + relocLen P.mode₁ R.handlePreP
@[expose] def hHandlerPC₁ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.postPrePC₁ R + 105 + 3 * P.wAns1
@[expose] def chDoneRelocPC₁ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.hHandlerPC₁ R + 7
@[expose] def chDoneExitPC₁ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.chDoneRelocPC₁ R + relocLen P.mode₁ R.chDoneP
@[expose] def abortPC₁ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.chDoneExitPC₁ R + 2
@[expose] def advBasePC₁ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.abortPC₁ R + 1

/-- Stage-2 PC landmarks (`linkProg2`). -/
@[expose] def resRelocPC₂ (P : Link2Params) : ℕ := 71 + 3 * P.wOut
@[expose] def postResPC₂ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.resRelocPC₂ + relocLen P.mode₂ R.resumeP
@[expose] def qHandlerPC₂ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.postResPC₂ R + 53 + 3 * P.wAns2
@[expose] def postRelocPC₂ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.qHandlerPC₂ R + 56
@[expose] def postPostPC₂ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.postRelocPC₂ R + relocLen P.mode₂ R.handlePostP
@[expose] def hHandlerPC₂ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.postPostPC₂ R + 54 + 3 * P.wAns2
@[expose] def finPrepPC₂ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.hHandlerPC₂ R + 4
@[expose] def finRelocPC₂ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.finPrepPC₂ R + 52
@[expose] def finExitPC₂ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.finRelocPC₂ R + relocLen P.mode₂ R.finishP
@[expose] def abortPC₂ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.finExitPC₂ R + 1
@[expose] def advBasePC₂ (P : Link2Params) (R : TwoStageRAMTransducer) : ℕ :=
  P.abortPC₂ R + 1

end Link2Params

/-! ### Stage-1 non-reloc segments & `linkProg1` -/

@[expose] def segPreInit1 (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    RAMProgram (linkRegs R.r (r_A + 2)) :=
  writeConstWordsCode regTmp1 regTmp2 P.abortOutBase (packBits P.w P.dChBits) ++
  [ .const regAbortPtr P.abortOutBase,
    .const regAbortLen P.dChBits.length,
    .const regW P.w,
    .const regBank P.bankBase,
    .const regBankSz P.bankSize,
    .const regPaused 2,
    .load regTmp1 regZero,
    .const regTmp2 P.nIO,
    .branch (.lt regTmp2 regTmp1) (P.abortPC₁ R) ] ++
  copyWordsCode regOne regTmp1 regTmp2 regTmp3 regCur 0 P.bankBase P.saveWords
    (6 + 3 * P.wCh + 9) ++
  zeroWordsCode regZero regOne regTmp1 regTmp2 0 P.saveWords (6 + 3 * P.wCh + 18)

@[simp] theorem segPreInit1_length (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    (segPreInit1 P R r_A).length = 24 + 3 * P.wCh := by
  simp [segPreInit1, Link2Params.wCh]; omega

@[expose] def segPostInit1 (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    RAMProgram (linkRegs R.r (r_A + 2)) :=
  [ .const regStage P.qFuel₁,
    .jump (P.advBasePC₁ R) ]

@[expose] def segQPre1 (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    RAMProgram (linkRegs R.r (r_A + 2)) :=
  let base := P.qHandlerPC₁ R
  [ .branch (.eq regStage regZero) (base + 3),
    .bin .sub regStage regStage regOne,
    .jump (base + 13) ] ++
  writeConstWordsCode regTmp1 regTmp2 P.bSaveBase [if P.dAOut then 1 else 0] ++
  writeConstWordsCode regTmp1 regTmp2 P.bankBase [1, if P.dAOut then 1 else 0] ++
  [ .jump (P.chDoneRelocPC₁ R),
    .const regOutPtr P.qSaveBase,
    .const regSrcB 0 ] ++
  streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (base + 15) ++
  ramLoadAtBankCode regAPtr regALen (base + 37)

@[simp] theorem segQPre1_length (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    (segQPre1 P R r_A).length = 62 := by
  simp [segQPre1]

@[expose] def segPostPre1 (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) : RAMProgram (linkRegs R.r (r_A + 2)) :=
  let base := P.postPrePC₁ R
  let packPC := base + 56 + 3 * P.wAns1
  [ .branch (.eq regOutLen regZero) (base + 51),
    .load regTmp1 regOutPtr,
    .bin .and regTmp1 regTmp1 regOne,
    .branch (.eq regTmp1 regZero) (base + 51) ] ++
  -- Pause path (base + 4 .. base + 50): 2x-unrolled word-shift into `ioOutBase` + save bank 0 + halt
  wordShiftRight1Code P.ioOutBase (base + 4) ++
  [ .const regPaused 1 ] ++
  copyWordsCode regOne regTmp1 regTmp2 regTmp3 regCur 0 P.saveBase P.saveWords (base + 41) ++
  [ .halt regStage regSrcB,
    -- Continue path (base + 51 ..)
    .const regTmp1 (P.nAns + 1),
    .branch (.lt regTmp1 regOutLen) (base + 54),
    .jump packPC ] ++
  writeConstWordsCode regTmp1 regTmp2 P.ioOutBase (packBits P.w (false :: P.dAnsBits)) ++
  [ .const regOutPtr P.ioOutBase,
    .const regOutLen (P.dAnsBits.length + 1),
    -- Shared continue pack (packPC .. packPC + 48)
    .const regPaused P.qSaveBase,
    .const regSrcB 0 ] ++
  streamAppendCode regPaused regALen regAOut regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (packPC + 2) ++
  [ .const regPaused 2 ] ++
  bitSliceAppendCode regOutPtr regOutLen regAOut regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (packPC + 25) ++
  [ .jump (advDispBasePC (P.advBasePC₁ R) p_A) ]

@[simp] theorem segPostPre1_length (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) :
    (segPostPre1 P R p_A).length = 105 + 3 * P.wAns1 := by
  simp [segPostPre1, Link2Params.wAns1]; omega

@[expose] def segHPre1 (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    RAMProgram (linkRegs R.r (r_A + 2)) :=
  packBoolBitCode regOne regAPtr regCur regTmp1 P.bSaveBase ++
  [ .store regBank regOne,
    .bin .add regTmp1 regBank regOne,
    .store regTmp1 regCur ]

@[simp] theorem segHPre1_length (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    (segHPre1 P R r_A).length = 7 := rfl

/-- Complete Stage-1 native word-RAM program `linkProg1` (`r = linkRegs R.r (r_A + 2)`). -/
@[expose] def linkProg1 (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) : RAMProgram (linkRegs R.r (r_A + 2)) :=
  constBootHeader P.w (P.caps₁ 0) (P.caps₁ 1) (P.caps₁ 2) (P.caps₁ 3) ++
  segPreInit1 P R r_A ++
  relocProg P.w (2 ^ P.w - 1) P.mode₁ R.initP
    P.initRelocPC₁ (P.postInitPC₁ R) (P.abortPC₁ R) ++
  segPostInit1 P R r_A ++
  segQPre1 P R r_A ++
  relocProg P.w (2 ^ P.w - 1) P.mode₁ R.handlePreP
    (P.preRelocPC₁ R) (P.postPrePC₁ R) (P.abortPC₁ R) ++
  segPostPre1 P R p_A ++
  segHPre1 P R r_A ++
  relocProg P.w (2 ^ P.w - 1) P.mode₁ R.chDoneP
    (P.chDoneRelocPC₁ R) (P.chDoneExitPC₁ R) (P.abortPC₁ R) ++
  [ .const regPaused 0, .halt regOutPtr regOutLen ] ++
  [ .halt regAbortPtr regAbortLen ] ++
  compileAdvUnit embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) p_A

/-! ### Stage-2 non-reloc segments & `linkProg2` -/

@[expose] def segPre2 (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    RAMProgram (linkRegs R.r (r_A + 2)) :=
  writeConstWordsCode regTmp1 regTmp2 P.abortOutBase (packBits P.w P.dOutBits) ++
  [ .const regAbortPtr P.abortOutBase,
    .const regAbortLen P.dOutBits.length,
    .const regW P.w,
    .const regBank P.bankBase,
    .const regBankSz P.bankSize,
    .load regTmp1 regZero,
    .const regTmp2 P.nIO,
    .branch (.lt regTmp2 regTmp1) (P.abortPC₂ R),
    .const regTmp1 2,
    .branch (.eq regPaused regTmp1) (P.abortPC₂ R) ] ++
  copyWordsCode regOne regTmp1 regTmp2 regTmp3 regCur 0 P.x2SaveBase P.saveWords
    (14 + 3 * P.wOut + 10) ++
  [ .branch (.eq regPaused regZero) (P.finPrepPC₂ R) ] ++
  copyWordsCode regOne regTmp1 regTmp2 regTmp3 regCur P.saveBase 0 P.saveWords
    (14 + 3 * P.wOut + 20) ++
  [ .const regOutPtr (P.x2SaveBase + 1),
    .const regTmp1 P.x2SaveBase,
    .load regStage regTmp1 ] ++
  ramLoadAtBankCode regOutPtr regStage (14 + 3 * P.wOut + 32)

@[simp] theorem segPre2_length (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    (segPre2 P R r_A).length = 57 + 3 * P.wOut := by
  simp [segPre2, Link2Params.wOut]; omega

@[expose] def segPostRes2 (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) : RAMProgram (linkRegs R.r (r_A + 2)) :=
  let base := P.postResPC₂ R
  let packPC := base + 5 + 3 * P.wAns2
  [ .const regTmp1 P.nAns,
    .branch (.lt regTmp1 regOutLen) (base + 3),
    .jump packPC ] ++
  writeConstWordsCode regTmp1 regTmp2 P.ioOutBase (packBits P.w P.dAnsBits) ++
  [ .const regOutPtr P.ioOutBase,
    .const regOutLen P.dAnsBits.length,
    .const regStage P.qSaveBase ] ++
  concatPackToACode (packPC + 1) ++
  [ .const regStage P.qFuel₂,
    .jump (advDispBasePC (P.advBasePC₂ R) p_A) ]

@[simp] theorem segPostRes2_length (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) :
    (segPostRes2 P R p_A).length = 53 + 3 * P.wAns2 := by
  simp [segPostRes2, Link2Params.wAns2]; omega

@[expose] def segQPre2 (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    RAMProgram (linkRegs R.r (r_A + 2)) :=
  let base := P.qHandlerPC₂ R
  [ .branch (.eq regStage regZero) (base + 3),
    .bin .sub regStage regStage regOne,
    .jump (base + 7) ] ++
  writeConstWordsCode regTmp1 regTmp2 P.bSaveBase [if P.dAOut then 1 else 0] ++
  [ .jump (P.finPrepPC₂ R),
    .const regOutPtr P.qSaveBase,
    .const regSrcB 0 ] ++
  streamAppendCode regAPtr regALen regOutPtr regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (base + 9) ++
  ramLoadAtBankCode regAPtr regALen (base + 31)

@[simp] theorem segQPre2_length (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    (segQPre2 P R r_A).length = 56 := by
  simp [segQPre2]

@[expose] def segPostPost2 (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) : RAMProgram (linkRegs R.r (r_A + 2)) :=
  let base := P.postPostPC₂ R
  let packPC := base + 5 + 3 * P.wAns2
  [ .const regTmp1 P.nAns,
    .branch (.lt regTmp1 regOutLen) (base + 3),
    .jump packPC ] ++
  writeConstWordsCode regTmp1 regTmp2 P.ioOutBase (packBits P.w P.dAnsBits) ++
  [ .const regOutPtr P.ioOutBase,
    .const regOutLen P.dAnsBits.length,
    .copy regPaused regStage,
    .const regStage P.qSaveBase ] ++
  concatPackToACode (packPC + 2) ++
  [ .copy regStage regPaused,
    .jump (advDispBasePC (P.advBasePC₂ R) p_A) ]

@[simp] theorem segPostPost2_length (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) :
    (segPostPost2 P R p_A).length = 54 + 3 * P.wAns2 := by
  simp [segPostPost2, Link2Params.wAns2]; omega

@[expose] def segHAndFinPrep2 (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    RAMProgram (linkRegs R.r (r_A + 2)) :=
  let fp := P.finPrepPC₂ R
  packBoolBitCode regOne regAPtr regCur regTmp1 P.bSaveBase ++
  [ .const regTmp1 P.x2SaveBase,
    .load regStage regTmp1,
    .bin .add regTmp1 regStage regOne,
    .store regBank regTmp1,
    .bin .add regSrcB regBank regOne,
    .const regOutLen 0,
    .const regOutPtr P.bSaveBase ] ++
  streamAppendCode regOutPtr regOne regSrcB regOutLen regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (fp + 7) ++
  [ .const regOutPtr (P.x2SaveBase + 1) ] ++
  streamAppendCode regOutPtr regStage regSrcB regOutLen regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (fp + 30)

@[simp] theorem segHAndFinPrep2_length (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    (segHAndFinPrep2 P R r_A).length = 56 := by
  simp [segHAndFinPrep2]

/-- Complete Stage-2 native word-RAM program `linkProg2` (`r = linkRegs R.r (r_A + 2)`). -/
@[expose] def linkProg2 (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) : RAMProgram (linkRegs R.r (r_A + 2)) :=
  clampBootHeader P.w (P.caps₂ 0) (P.caps₂ 1) (P.caps₂ 2) (P.caps₂ 3) ++
  segPre2 P R r_A ++
  relocProg P.w (2 ^ P.w - 1) P.mode₂ R.resumeP
    P.resRelocPC₂ (P.postResPC₂ R) (P.abortPC₂ R) ++
  segPostRes2 P R p_A ++
  segQPre2 P R r_A ++
  relocProg P.w (2 ^ P.w - 1) P.mode₂ R.handlePostP
    (P.postRelocPC₂ R) (P.postPostPC₂ R) (P.abortPC₂ R) ++
  segPostPost2 P R p_A ++
  segHAndFinPrep2 P R r_A ++
  relocProg P.w (2 ^ P.w - 1) P.mode₂ R.finishP
    (P.finRelocPC₂ R) (P.finExitPC₂ R) (P.abortPC₂ R) ++
  [ .halt regOutPtr regOutLen ] ++
  [ .halt regAbortPtr regAbortLen ] ++
  compileAdvUnit embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A

/-! ### `ProgAt` segment projections & syntactic `WellFormedCapProg` (`isQueryBoundP_linkProg1/2`) -/

private theorem progAt_congr_pc {r : ℕ} {p seg : RAMProgram r} {a b : ℕ}
    (h : ProgAt p a seg) (hab : a = b) : ProgAt p b seg :=
  hab ▸ h

/-- Segment `ProgAt` decomposition of `linkProg1`. -/
theorem linkProg1_segments (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) :
    let p := linkProg1 P R p_A
    ProgAt p 0 (constBootHeader P.w (P.caps₁ 0) (P.caps₁ 1) (P.caps₁ 2) (P.caps₁ 3)) ∧
    ProgAt p 6 (segPreInit1 P R r_A) ∧
    ProgAt p P.initRelocPC₁ (relocProg P.w (2 ^ P.w - 1) P.mode₁ R.initP
      P.initRelocPC₁ (P.postInitPC₁ R) (P.abortPC₁ R)) ∧
    ProgAt p (P.postInitPC₁ R) (segPostInit1 P R r_A) ∧
    ProgAt p (P.qHandlerPC₁ R) (segQPre1 P R r_A) ∧
    ProgAt p (P.preRelocPC₁ R) (relocProg P.w (2 ^ P.w - 1) P.mode₁ R.handlePreP
      (P.preRelocPC₁ R) (P.postPrePC₁ R) (P.abortPC₁ R)) ∧
    ProgAt p (P.postPrePC₁ R) (segPostPre1 P R p_A) ∧
    ProgAt p (P.hHandlerPC₁ R) (segHPre1 P R r_A) ∧
    ProgAt p (P.chDoneRelocPC₁ R) (relocProg P.w (2 ^ P.w - 1) P.mode₁ R.chDoneP
      (P.chDoneRelocPC₁ R) (P.chDoneExitPC₁ R) (P.abortPC₁ R)) ∧
    ProgAt p (P.chDoneExitPC₁ R) [ .const regPaused 0, .halt regOutPtr regOutLen ] ∧
    ProgAt p (P.abortPC₁ R) [ .halt regAbortPtr regAbortLen ] ∧
    ProgAt p (P.advBasePC₁ R)
      (compileAdvUnit embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) p_A) ∧
    p.length = P.advBasePC₁ R +
      (compileAdvUnit (embA2 (r_R := R.r)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) p_A).length := by
  let p := linkProg1 P R p_A
  have hAll : ProgAt p 0
      (constBootHeader P.w (P.caps₁ 0) (P.caps₁ 1) (P.caps₁ 2) (P.caps₁ 3) ++
        segPreInit1 P R r_A ++
        relocProg P.w (2 ^ P.w - 1) P.mode₁ R.initP
          P.initRelocPC₁ (P.postInitPC₁ R) (P.abortPC₁ R) ++
        segPostInit1 P R r_A ++
        segQPre1 P R r_A ++
        relocProg P.w (2 ^ P.w - 1) P.mode₁ R.handlePreP
          (P.preRelocPC₁ R) (P.postPrePC₁ R) (P.abortPC₁ R) ++
        segPostPre1 P R p_A ++
        segHPre1 P R r_A ++
        relocProg P.w (2 ^ P.w - 1) P.mode₁ R.chDoneP
          (P.chDoneRelocPC₁ R) (P.chDoneExitPC₁ R) (P.abortPC₁ R) ++
        [ .const regPaused 0, .halt regOutPtr regOutLen ] ++
        [ .halt regAbortPtr regAbortLen ] ++
        compileAdvUnit embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) p_A) :=
    ProgAt.of_eq p
  obtain ⟨h010, h11⟩ := ProgAt.split_append hAll
  obtain ⟨h09, h10⟩ := ProgAt.split_append h010
  obtain ⟨h08, h9⟩ := ProgAt.split_append h09
  obtain ⟨h07, h8⟩ := ProgAt.split_append h08
  obtain ⟨h06, h7⟩ := ProgAt.split_append h07
  obtain ⟨h05, h6⟩ := ProgAt.split_append h06
  obtain ⟨h04, h5⟩ := ProgAt.split_append h05
  obtain ⟨h03, h4⟩ := ProgAt.split_append h04
  obtain ⟨h02, h3⟩ := ProgAt.split_append h03
  obtain ⟨h01, h2⟩ := ProgAt.split_append h02
  obtain ⟨h0, h1⟩ := ProgAt.split_append h01
  refine ⟨h0,
    progAt_congr_pc h1 (by simp [constBootHeader_length]),
    progAt_congr_pc h2 (by simp [constBootHeader_length, segPreInit1_length, Link2Params.initRelocPC₁]; omega),
    progAt_congr_pc h3 (by simp [constBootHeader_length, segPreInit1_length, relocProg_length,
      Link2Params.postInitPC₁, Link2Params.initRelocPC₁, Link2Params.relocLen]; omega),
    progAt_congr_pc h4 (by simp [constBootHeader_length, segPreInit1_length, relocProg_length,
      segPostInit1, Link2Params.qHandlerPC₁, Link2Params.postInitPC₁, Link2Params.initRelocPC₁,
      Link2Params.relocLen]; omega),
    progAt_congr_pc h5 (by simp [constBootHeader_length, segPreInit1_length, relocProg_length,
      segPostInit1, segQPre1_length, Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁,
      Link2Params.postInitPC₁, Link2Params.initRelocPC₁, Link2Params.relocLen]; omega),
    progAt_congr_pc h6 (by simp [constBootHeader_length, segPreInit1_length, relocProg_length,
      segPostInit1, segQPre1_length, Link2Params.postPrePC₁, Link2Params.preRelocPC₁,
      Link2Params.qHandlerPC₁, Link2Params.postInitPC₁, Link2Params.initRelocPC₁,
      Link2Params.relocLen]; omega),
    progAt_congr_pc h7 (by simp [constBootHeader_length, segPreInit1_length, relocProg_length,
      segPostInit1, segQPre1_length, segPostPre1_length, Link2Params.hHandlerPC₁,
      Link2Params.postPrePC₁, Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁,
      Link2Params.postInitPC₁, Link2Params.initRelocPC₁, Link2Params.relocLen]; omega),
    progAt_congr_pc h8 (by simp [constBootHeader_length, segPreInit1_length, relocProg_length,
      segPostInit1, segQPre1_length, segPostPre1_length, segHPre1_length,
      Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁, Link2Params.postPrePC₁,
      Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁, Link2Params.postInitPC₁,
      Link2Params.initRelocPC₁, Link2Params.relocLen]; omega),
    progAt_congr_pc h9 (by simp [constBootHeader_length, segPreInit1_length, relocProg_length,
      segPostInit1, segQPre1_length, segPostPre1_length, segHPre1_length,
      Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁,
      Link2Params.postPrePC₁, Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁,
      Link2Params.postInitPC₁, Link2Params.initRelocPC₁, Link2Params.relocLen]; omega),
    progAt_congr_pc h10 (by simp [constBootHeader_length, segPreInit1_length, relocProg_length,
      segPostInit1, segQPre1_length, segPostPre1_length, segHPre1_length, Link2Params.abortPC₁,
      Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁,
      Link2Params.postPrePC₁, Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁,
      Link2Params.postInitPC₁, Link2Params.initRelocPC₁, Link2Params.relocLen]; omega),
    progAt_congr_pc h11 (by simp [constBootHeader_length, segPreInit1_length, relocProg_length,
      segPostInit1, segQPre1_length, segPostPre1_length, segHPre1_length, Link2Params.advBasePC₁,
      Link2Params.abortPC₁, Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁,
      Link2Params.hHandlerPC₁, Link2Params.postPrePC₁, Link2Params.preRelocPC₁,
      Link2Params.qHandlerPC₁, Link2Params.postInitPC₁, Link2Params.initRelocPC₁,
      Link2Params.relocLen]; omega),
    ?_⟩
  simp [linkProg1, segPostInit1, Link2Params.advBasePC₁, Link2Params.abortPC₁,
    Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁,
    Link2Params.postPrePC₁, Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁,
    Link2Params.postInitPC₁, Link2Params.initRelocPC₁, Link2Params.relocLen, relocProg_length]
  omega

/-- Segment `ProgAt` decomposition of `linkProg2`. -/
theorem linkProg2_segments (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) :
    let p := linkProg2 P R p_A
    ProgAt p 0 (clampBootHeader P.w (P.caps₂ 0) (P.caps₂ 1) (P.caps₂ 2) (P.caps₂ 3)) ∧
    ProgAt p 14 (segPre2 P R r_A) ∧
    ProgAt p P.resRelocPC₂ (relocProg P.w (2 ^ P.w - 1) P.mode₂ R.resumeP
      P.resRelocPC₂ (P.postResPC₂ R) (P.abortPC₂ R)) ∧
    ProgAt p (P.postResPC₂ R) (segPostRes2 P R p_A) ∧
    ProgAt p (P.qHandlerPC₂ R) (segQPre2 P R r_A) ∧
    ProgAt p (P.postRelocPC₂ R) (relocProg P.w (2 ^ P.w - 1) P.mode₂ R.handlePostP
      (P.postRelocPC₂ R) (P.postPostPC₂ R) (P.abortPC₂ R)) ∧
    ProgAt p (P.postPostPC₂ R) (segPostPost2 P R p_A) ∧
    ProgAt p (P.hHandlerPC₂ R) (segHAndFinPrep2 P R r_A) ∧
    ProgAt p (P.finRelocPC₂ R) (relocProg P.w (2 ^ P.w - 1) P.mode₂ R.finishP
      (P.finRelocPC₂ R) (P.finExitPC₂ R) (P.abortPC₂ R)) ∧
    ProgAt p (P.finExitPC₂ R) [ .halt regOutPtr regOutLen ] ∧
    ProgAt p (P.abortPC₂ R) [ .halt regAbortPtr regAbortLen ] ∧
    ProgAt p (P.advBasePC₂ R)
      (compileAdvUnit embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A) ∧
    p.length = P.advBasePC₂ R +
      (compileAdvUnit (embA2 (r_R := R.r)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A).length := by
  let p := linkProg2 P R p_A
  have hAll : ProgAt p 0
      (clampBootHeader P.w (P.caps₂ 0) (P.caps₂ 1) (P.caps₂ 2) (P.caps₂ 3) ++
        segPre2 P R r_A ++
        relocProg P.w (2 ^ P.w - 1) P.mode₂ R.resumeP
          P.resRelocPC₂ (P.postResPC₂ R) (P.abortPC₂ R) ++
        segPostRes2 P R p_A ++
        segQPre2 P R r_A ++
        relocProg P.w (2 ^ P.w - 1) P.mode₂ R.handlePostP
          (P.postRelocPC₂ R) (P.postPostPC₂ R) (P.abortPC₂ R) ++
        segPostPost2 P R p_A ++
        segHAndFinPrep2 P R r_A ++
        relocProg P.w (2 ^ P.w - 1) P.mode₂ R.finishP
          (P.finRelocPC₂ R) (P.finExitPC₂ R) (P.abortPC₂ R) ++
        [ .halt regOutPtr regOutLen ] ++
        [ .halt regAbortPtr regAbortLen ] ++
        compileAdvUnit embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A) :=
    ProgAt.of_eq p
  obtain ⟨h010, h11⟩ := ProgAt.split_append hAll
  obtain ⟨h09, h10⟩ := ProgAt.split_append h010
  obtain ⟨h08, h9⟩ := ProgAt.split_append h09
  obtain ⟨h07, h8⟩ := ProgAt.split_append h08
  obtain ⟨h06, h7⟩ := ProgAt.split_append h07
  obtain ⟨h05, h6⟩ := ProgAt.split_append h06
  obtain ⟨h04, h5⟩ := ProgAt.split_append h05
  obtain ⟨h03, h4⟩ := ProgAt.split_append h04
  obtain ⟨h02, h3⟩ := ProgAt.split_append h03
  obtain ⟨h01, h2⟩ := ProgAt.split_append h02
  obtain ⟨h0, h1⟩ := ProgAt.split_append h01
  refine ⟨h0,
    progAt_congr_pc h1 (by simp [clampBootHeader_length]),
    progAt_congr_pc h2 (by simp [clampBootHeader_length, segPre2_length, Link2Params.resRelocPC₂]; omega),
    progAt_congr_pc h3 (by simp [clampBootHeader_length, segPre2_length, relocProg_length,
      Link2Params.postResPC₂, Link2Params.resRelocPC₂, Link2Params.relocLen]; omega),
    progAt_congr_pc h4 (by simp [clampBootHeader_length, segPre2_length, relocProg_length,
      segPostRes2_length, Link2Params.qHandlerPC₂, Link2Params.postResPC₂,
      Link2Params.resRelocPC₂, Link2Params.relocLen]; omega),
    progAt_congr_pc h5 (by simp [clampBootHeader_length, segPre2_length, relocProg_length,
      segPostRes2_length, segQPre2_length, Link2Params.postRelocPC₂, Link2Params.qHandlerPC₂,
      Link2Params.postResPC₂, Link2Params.resRelocPC₂, Link2Params.relocLen]; omega),
    progAt_congr_pc h6 (by simp [clampBootHeader_length, segPre2_length, relocProg_length,
      segPostRes2_length, segQPre2_length, Link2Params.postPostPC₂, Link2Params.postRelocPC₂,
      Link2Params.qHandlerPC₂, Link2Params.postResPC₂, Link2Params.resRelocPC₂,
      Link2Params.relocLen]; omega),
    progAt_congr_pc h7 (by simp [clampBootHeader_length, segPre2_length, relocProg_length,
      segPostRes2_length, segQPre2_length, segPostPost2_length, Link2Params.hHandlerPC₂,
      Link2Params.postPostPC₂, Link2Params.postRelocPC₂, Link2Params.qHandlerPC₂,
      Link2Params.postResPC₂, Link2Params.resRelocPC₂, Link2Params.relocLen]; omega),
    progAt_congr_pc h8 (by simp [clampBootHeader_length, segPre2_length, relocProg_length,
      segPostRes2_length, segQPre2_length, segPostPost2_length, segHAndFinPrep2_length,
      Link2Params.finRelocPC₂, Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂,
      Link2Params.postPostPC₂, Link2Params.postRelocPC₂, Link2Params.qHandlerPC₂,
      Link2Params.postResPC₂, Link2Params.resRelocPC₂, Link2Params.relocLen]; omega),
    progAt_congr_pc h9 (by simp [clampBootHeader_length, segPre2_length, relocProg_length,
      segPostRes2_length, segQPre2_length, segPostPost2_length, segHAndFinPrep2_length,
      Link2Params.finExitPC₂, Link2Params.finRelocPC₂, Link2Params.finPrepPC₂,
      Link2Params.hHandlerPC₂, Link2Params.postPostPC₂, Link2Params.postRelocPC₂,
      Link2Params.qHandlerPC₂, Link2Params.postResPC₂, Link2Params.resRelocPC₂,
      Link2Params.relocLen]; omega),
    progAt_congr_pc h10 (by simp [clampBootHeader_length, segPre2_length, relocProg_length,
      segPostRes2_length, segQPre2_length, segPostPost2_length, segHAndFinPrep2_length,
      Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂,
      Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂, Link2Params.postPostPC₂,
      Link2Params.postRelocPC₂, Link2Params.qHandlerPC₂, Link2Params.postResPC₂,
      Link2Params.resRelocPC₂, Link2Params.relocLen]; omega),
    progAt_congr_pc h11 (by simp [clampBootHeader_length, segPre2_length, relocProg_length,
      segPostRes2_length, segQPre2_length, segPostPost2_length, segHAndFinPrep2_length,
      Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂,
      Link2Params.finRelocPC₂, Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂,
      Link2Params.postPostPC₂, Link2Params.postRelocPC₂, Link2Params.qHandlerPC₂,
      Link2Params.postResPC₂, Link2Params.resRelocPC₂, Link2Params.relocLen]; omega),
    ?_⟩
  simp [linkProg2, Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂,
    Link2Params.finRelocPC₂, Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂,
    Link2Params.postPostPC₂, Link2Params.postRelocPC₂, Link2Params.qHandlerPC₂,
    Link2Params.postResPC₂, Link2Params.resRelocPC₂, Link2Params.relocLen, relocProg_length]
  omega

/-- Combined `DEntry` dispatch blocks of `linkProg1`. -/
@[expose] def dBlocks1 (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    List (DEntry R.r (r_A + 2)) :=
  relocDBlocks P.mode₁ R.initP P.initRelocPC₁ (P.abortPC₁ R) ++
  relocDBlocks P.mode₁ R.handlePreP (P.preRelocPC₁ R) (P.abortPC₁ R) ++
  relocDBlocks P.mode₁ R.chDoneP (P.chDoneRelocPC₁ R) (P.abortPC₁ R)

/-- Combined `DEntry` dispatch blocks of `linkProg2`. -/
@[expose] def dBlocks2 (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ) :
    List (DEntry R.r (r_A + 2)) :=
  relocDBlocks P.mode₂ R.resumeP P.resRelocPC₂ (P.abortPC₂ R) ++
  relocDBlocks P.mode₂ R.handlePostP (P.postRelocPC₂ R) (P.abortPC₂ R) ++
  relocDBlocks P.mode₂ R.finishP (P.finRelocPC₂ R) (P.abortPC₂ R)

private theorem pairwise_append3 {α : Type} {R : α → α → Prop} {l₁ l₂ l₃ : List α}
    (h1 : l₁.Pairwise R) (h2 : l₂.Pairwise R) (h3 : l₃.Pairwise R)
    (h12 : ∀ a ∈ l₁, ∀ b ∈ l₂, R a b)
    (h13 : ∀ a ∈ l₁, ∀ b ∈ l₃, R a b)
    (h23 : ∀ a ∈ l₂, ∀ b ∈ l₃, R a b) :
    (l₁ ++ l₂ ++ l₃).Pairwise R := by
  rw [List.pairwise_append]
  refine ⟨List.pairwise_append.2 ⟨h1, h2, h12⟩, h3, fun a ha b hb => ?_⟩
  rcases List.mem_append.1 ha with ha1 | ha2
  · exact h13 a ha1 b hb
  · exact h23 a ha2 b hb

private theorem regOK_sys {r_R r_A k : ℕ} {hk : k < 22}
    (h : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9) :
    (!isProtectedCapReg (sysReg (r_R := r_R) (r_A := r_A) k hk)) = true := by
  rw [not_isProtectedCapReg_sys h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2]; rfl

private theorem regOK_fA {r_R r_A : ℕ} (j : Fin r_A) :
    (!isProtectedCapReg (fA (r_R := r_R) j)) = true := by
  rw [not_isProtectedCapReg_fA]; rfl

private theorem relocDBlocksAux_range {r_R r_A : ℕ} (mode : CapMode) (abortPC : ℕ) :
    ∀ (curPC : ℕ) (rem : RAMProgram r_R) (blk : DEntry r_R r_A),
      blk ∈ Computational.Proofs.WordRAM.Link.NativePhaseReloc.relocDBlocksAux
        (r_A := r_A) mode abortPC curPC rem →
      curPC ≤ blk.1 ∧ blk.1 + queryDispatchLen mode ≤ curPC + (rem.map (relocInstrLen mode)).sum
  | _, [], _, h => by simp [Computational.Proofs.WordRAM.Link.NativePhaseReloc.relocDBlocksAux] at h
  | curPC, instr :: rest, blk, h => by
      have hPos := Computational.Proofs.WordRAM.Link.NativePhaseReloc.relocInstrLen_pos mode instr
      cases instr with
      | query _ _ _ _ =>
          simp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.relocDBlocksAux,
            List.mem_cons] at h
          rcases h with rfl | hrest
          · refine ⟨by omega, ?_⟩
            simp [List.map_cons, List.sum_cons, relocInstrLen,
              Computational.Proofs.WordRAM.Link.NativePhaseReloc.relocQueryLen]
            omega
          · obtain ⟨h1, h2⟩ := relocDBlocksAux_range mode abortPC _ rest blk hrest
            simp only [List.map_cons, List.sum_cons, relocInstrLen] at h1 h2 ⊢
            exact ⟨by omega, by omega⟩
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _
      | branch _ _ | rand _ _ | «macro» _ _ _ _ _ | halt _ _ =>
          dsimp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.relocDBlocksAux] at h
          obtain ⟨h1, h2⟩ := relocDBlocksAux_range mode abortPC _ rest blk h
          simp only [List.map_cons, List.sum_cons] at h2 ⊢
          exact ⟨by omega, by omega⟩

private theorem relocDBlocks_range {r_R r_A : ℕ} (mode : CapMode) (p_R : RAMProgram r_R)
    (basePC abortPC : ℕ) {blk : DEntry r_R r_A}
    (h : blk ∈ relocDBlocks (r_A := r_A) mode p_R basePC abortPC) :
    basePC ≤ blk.1 ∧ blk.1 + queryDispatchLen mode ≤ basePC + Link2Params.relocLen mode p_R :=
  relocDBlocksAux_range mode abortPC basePC p_R blk h

theorem wellFormedDispatchProg_of_3reloc {r_R r_A w capMask bootDone : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)}
    {p1 p2 p3 : RAMProgram r_R}
    {b1 e1 b2 e2 b3 e3 abortPC : ℕ}
    (hBootPos : 0 < bootDone)
    (hBootNoQ : ∀ pc < bootDone, ∀ q l o n, p[pc]? ≠ some (.query q l o n))
    (hBootStep : ∀ {ι : Type} {spec : OracleSpec ι}
      [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
      {maxTime : ℕ} {c c' : RAMCfg (linkRegs r_R r_A)}, c.pc < bootDone →
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
      c'.pc < bootDone ∨ c'.pc = bootDone)
    (hR1 : ProgAt p b1 (relocProg w capMask mode p1 b1 e1 abortPC))
    (hR2 : ProgAt p b2 (relocProg w capMask mode p2 b2 e2 abortPC))
    (hR3 : ProgAt p b3 (relocProg w capMask mode p3 b3 e3 abortPC))
    (hE1 : b1 + (relocProg (r_A := r_A) w capMask mode p1 b1 e1 abortPC).length = e1)
    (hE2 : b2 + (relocProg (r_A := r_A) w capMask mode p2 b2 e2 abortPC).length = e2)
    (hE3 : b3 + (relocProg (r_A := r_A) w capMask mode p3 b3 e3 abortPC).length = e3)
    (hOrd : bootDone ≤ b1 ∧ b1 ≤ e1 ∧ e1 ≤ b2 ∧ b2 ≤ e2 ∧ e2 ≤ b3 ∧ b3 ≤ e3)
    (hAbOrd : (bootDone ≤ abortPC ∧ abortPC ≤ b1) ∨ (e1 ≤ abortPC ∧ abortPC ≤ b2) ∨ (e2 ≤ abortPC ∧ abortPC ≤ b3) ∨ e3 ≤ abortPC)
    (hOutside :
      let dBlocks := relocDBlocks (r_A := r_A) mode p1 b1 abortPC ++ relocDBlocks (r_A := r_A) mode p2 b2 abortPC ++ relocDBlocks (r_A := r_A) mode p3 b3 abortPC
      let allDPCs := dBlocks.map Prod.fst
      let dLen := queryDispatchLen mode
      (∀ t, ((bootDone ≤ t ∧ t ≤ b1) ∨ (e1 ≤ t ∧ t ≤ b2) ∨ (e2 ≤ t ∧ t ≤ b3) ∨ e3 ≤ t) → ValidCapTarget bootDone dLen allDPCs t) →
      ∀ (pc : ℕ) (hpc : pc < p.length), bootDone ≤ pc →
        ((pc < b1) ∨ (e1 ≤ pc ∧ pc < b2) ∨ (e2 ≤ pc ∧ pc < b3) ∨ e3 ≤ pc) →
        CapInertInstr bootDone dLen allDPCs p[pc]) :
    WellFormedDispatchProg w capMask mode p bootDone
      (relocDBlocks (r_A := r_A) mode p1 b1 abortPC ++ relocDBlocks (r_A := r_A) mode p2 b2 abortPC ++ relocDBlocks (r_A := r_A) mode p3 b3 abortPC) := by
  let dBlocks := relocDBlocks (r_A := r_A) mode p1 b1 abortPC ++ relocDBlocks (r_A := r_A) mode p2 b2 abortPC ++ relocDBlocks (r_A := r_A) mode p3 b3 abortPC
  let allDPCs := dBlocks.map Prod.fst
  let dLen := queryDispatchLen mode
  have hRng1 : ∀ blk ∈ relocDBlocks (r_A := r_A) mode p1 b1 abortPC, b1 ≤ blk.1 ∧ blk.1 + dLen ≤ e1 := fun blk hb => by
    have ⟨a, b⟩ := relocDBlocks_range (r_A := r_A) mode p1 b1 abortPC hb
    have hL : (relocProg (r_A := r_A) w capMask mode p1 b1 e1 abortPC).length = Link2Params.relocLen mode p1 := by
      simp [Link2Params.relocLen, relocProg_length]
    exact ⟨a, by omega⟩
  have hRng2 : ∀ blk ∈ relocDBlocks (r_A := r_A) mode p2 b2 abortPC, b2 ≤ blk.1 ∧ blk.1 + dLen ≤ e2 := fun blk hb => by
    have ⟨a, b⟩ := relocDBlocks_range (r_A := r_A) mode p2 b2 abortPC hb
    have hL : (relocProg (r_A := r_A) w capMask mode p2 b2 e2 abortPC).length = Link2Params.relocLen mode p2 := by
      simp [Link2Params.relocLen, relocProg_length]
    exact ⟨a, by omega⟩
  have hRng3 : ∀ blk ∈ relocDBlocks (r_A := r_A) mode p3 b3 abortPC, b3 ≤ blk.1 ∧ blk.1 + dLen ≤ e3 := fun blk hb => by
    have ⟨a, b⟩ := relocDBlocks_range (r_A := r_A) mode p3 b3 abortPC hb
    have hL : (relocProg (r_A := r_A) w capMask mode p3 b3 e3 abortPC).length = Link2Params.relocLen mode p3 := by
      simp [Link2Params.relocLen, relocProg_length]
    exact ⟨a, by omega⟩
  have hAllBounds : ∀ dPC ∈ allDPCs, (b1 ≤ dPC ∧ dPC + dLen ≤ e1) ∨ (b2 ≤ dPC ∧ dPC + dLen ≤ e2) ∨ (b3 ≤ dPC ∧ dPC + dLen ≤ e3) := by
    intro dPC hd; obtain ⟨blk, hblk, rfl⟩ := List.mem_map.1 hd; simp only [dBlocks, List.mem_append] at hblk
    rcases hblk with (hb1 | hb2) | hb3
    · exact Or.inl (hRng1 blk hb1)
    · exact Or.inr (Or.inl (hRng2 blk hb2))
    · exact Or.inr (Or.inr (hRng3 blk hb3))
  have hSafeT : ∀ t, ((bootDone ≤ t ∧ t ≤ b1) ∨ (e1 ≤ t ∧ t ≤ b2) ∨ (e2 ≤ t ∧ t ≤ b3) ∨ e3 ≤ t) → ValidCapTarget bootDone dLen allDPCs t := fun t ht => by
    refine ⟨by rcases ht with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega, fun dPC hd ⟨_, _⟩ => ?_⟩
    rcases hAllBounds dPC hd with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases ht with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> omega
  have hAbV : ValidCapTarget bootDone dLen allDPCs abortPC := hSafeT _ hAbOrd
  have hWF1 := relocProg_wf_segment w capMask bootDone mode p1 b1 e1 abortPC (allDPCs := allDPCs) hR1 hOrd.1
    (hSafeT _ (Or.inr (Or.inl ⟨le_rfl, hOrd.2.2.1⟩))) hAbV
    (fun b hb => List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hb)))
    (fun dPC hd hnot => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd; simp only [dBlocks, List.mem_append] at hb
      rcases hb with (hb1 | hb2) | hb3
      · exact absurd (List.mem_map_of_mem hb1) hnot
      · have := hRng2 b hb2; right; rw [hE1]; omega
      · have := hRng3 b hb3; right; rw [hE1]; omega)
  have hWF2 := relocProg_wf_segment w capMask bootDone mode p2 b2 e2 abortPC (allDPCs := allDPCs) hR2 (by omega)
    (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨le_rfl, hOrd.2.2.2.2.1⟩)))) hAbV
    (fun b hb => List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ hb)))
    (fun dPC hd hnot => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd; simp only [dBlocks, List.mem_append] at hb
      rcases hb with (hb1 | hb2) | hb3
      · have := hRng1 b hb1; left; omega
      · exact absurd (List.mem_map_of_mem hb2) hnot
      · have := hRng3 b hb3; right; rw [hE2]; omega)
  have hWF3 := relocProg_wf_segment w capMask bootDone mode p3 b3 e3 abortPC (allDPCs := allDPCs) hR3 (by omega)
    (hSafeT _ (Or.inr (Or.inr (Or.inr le_rfl)))) hAbV
    (fun b hb => List.mem_map_of_mem (List.mem_append_right _ hb))
    (fun dPC hd hnot => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd; simp only [dBlocks, List.mem_append] at hb
      rcases hb with (hb1 | hb2) | hb3
      · have := hRng1 b hb1; left; omega
      · have := hRng2 b hb2; left; omega
      · exact absurd (List.mem_map_of_mem hb3) hnot)
  refine
    { bootDone_pos := hBootPos
      no_boot_query := hBootNoQ
      boot_step_pc := hBootStep
      blocks_ge := fun blk hm => by rcases hAllBounds blk.1 (List.mem_map_of_mem hm) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      blocks_disj := by
        simp only [List.map_append]
        refine pairwise_append3 hWF1.2.1 hWF2.2.1 hWF3.2.1
          (fun a ha b hb => by obtain ⟨ba, hba, rfl⟩ := List.mem_map.1 ha; obtain ⟨bb, hbb, rfl⟩ := List.mem_map.1 hb; have := hRng1 ba hba; have := hRng2 bb hbb; left; omega)
          (fun a ha b hb => by obtain ⟨ba, hba, rfl⟩ := List.mem_map.1 ha; obtain ⟨bb, hbb, rfl⟩ := List.mem_map.1 hb; have := hRng1 ba hba; have := hRng3 bb hbb; left; omega)
          (fun a ha b hb => by obtain ⟨ba, hba, rfl⟩ := List.mem_map.1 ha; obtain ⟨bb, hbb, rfl⟩ := List.mem_map.1 hb; have := hRng2 ba hba; have := hRng3 bb hbb; left; omega)
      blocks_ok := fun blk hm => by
        simp only [List.mem_append] at hm
        rcases hm with (h1 | h2) | h3
        · exact (hWF1.1 blk h1).2.2
        · exact (hWF2.1 blk h2).2.2
        · exact (hWF3.1 blk h3).2.2
      inert_outside := fun pc hpc hge hOut => by
        by_cases h1 : pc < b1
        · exact hOutside hSafeT pc hpc hge (Or.inl h1)
        · by_cases h2 : pc < e1
          · exact hWF1.2.2 pc hpc (by omega) (by rw [hE1]; exact h2) hOut
          · by_cases h3 : pc < b2
            · exact hOutside hSafeT pc hpc hge (Or.inr (Or.inl ⟨by omega, h3⟩))
            · by_cases h4 : pc < e2
              · exact hWF2.2.2 pc hpc (by omega) (by rw [hE2]; exact h4) hOut
              · by_cases h5 : pc < b3
                · exact hOutside hSafeT pc hpc hge (Or.inr (Or.inr (Or.inl ⟨by omega, h5⟩)))
                · by_cases h6 : pc < e3
                  · exact hWF3.2.2 pc hpc (by omega) (by rw [hE3]; exact h6) hOut
                  · exact hOutside hSafeT pc hpc hge (Or.inr (Or.inr (Or.inr (by omega)))) }

local macro "tl2_rok" : tactic =>
  `(tactic| first | exact regOK_sys (by decide) | exact regOK_fA _)

local macro "tl2_np_simp" : tactic =>
  `(tactic| (
    simp only [progAllowed_cons, progAllowed_nil, InstrAllowed, Bool.not_eq_true',
      not_isProtectedCapReg_fA, regAbortPtr, regAbortLen,
      regW, regBank, regBankSz, regStage, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused]
    repeat' first | assumption | refine And.intro ?_ ?_
    all_goals first
      | exact trivial
      | exact rfl
      | assumption
      | (apply not_isProtectedCapReg_sys <;> decide)))

theorem linkProg1_wellFormed_dispatch (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) :
    WellFormedDispatchProg P.w (2 ^ P.w - 1) P.mode₁ (linkProg1 P R p_A) 6 (dBlocks1 P R r_A) := by
  obtain ⟨hB, hPreI, hRelI, hPostI, hQPre, hRelPre, hPostPre, hHPre, hRelCD, hCDEx, hAb, hAdv, hLen⟩ :=
    linkProg1_segments P R p_A
  have hOrd : 6 ≤ P.initRelocPC₁ ∧ P.initRelocPC₁ ≤ P.postInitPC₁ R ∧
      P.postInitPC₁ R + 2 = P.qHandlerPC₁ R ∧ P.qHandlerPC₁ R + 62 = P.preRelocPC₁ R ∧
      P.preRelocPC₁ R ≤ P.postPrePC₁ R ∧ P.postPrePC₁ R + (105 + 3 * P.wAns1) = P.hHandlerPC₁ R ∧
      P.hHandlerPC₁ R + 7 = P.chDoneRelocPC₁ R ∧ P.chDoneRelocPC₁ R ≤ P.chDoneExitPC₁ R ∧
      P.chDoneExitPC₁ R + 2 = P.abortPC₁ R ∧ P.abortPC₁ R + 1 = P.advBasePC₁ R := by
    simp [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁,
      Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁, Link2Params.postPrePC₁,
      Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁, Link2Params.postInitPC₁, Link2Params.initRelocPC₁]; omega
  have hBoot := bootPrefixOK_const (spec := unifSpec) P.w 0 (linkProg1 P R p_A) P.caps₁ 0 hB
  refine wellFormedDispatchProg_of_3reloc (by decide) hBoot.no_query
    (fun hpc hst => boot_step_pc_const hB hpc hst) hRelI hRelPre hRelCD
    (by simp [Link2Params.postInitPC₁, Link2Params.relocLen, relocProg_length])
    (by simp [Link2Params.postPrePC₁, Link2Params.relocLen, relocProg_length])
    (by simp [Link2Params.chDoneExitPC₁, Link2Params.relocLen, relocProg_length])
    ⟨hOrd.1, hOrd.2.1, by omega, hOrd.2.2.2.2.1, by omega, hOrd.2.2.2.2.2.2.2.1⟩
    (Or.inr (Or.inr (Or.inr (by omega))))
    fun hSafeT pc hpc hge hReg => ?_
  have hAbV := hSafeT (P.abortPC₁ R) (Or.inr (Or.inr (Or.inr (by omega))))
  apply capInertInstr_of_instrAllowed
  rcases hReg with hc1 | ⟨hGe1, hc4⟩ | ⟨hGe2, hc7⟩ | hGe3
  · refine ProgAt.instrAllowed_of_range hPreI ?_ hpc hge (by simp only [segPreInit1_length, Link2Params.initRelocPC₁] at hc1 ⊢; omega)
    unfold segPreInit1
    refine progAllowed_append (progAllowed_append (progAllowed_append
      (writeConstWordsCode_progAllowed _ _ (by tl2_rok) (by tl2_rok) _ _) ?_) ?_) ?_
    · tl2_np_simp
    · exact copyWordsCode_progAllowed _ _ _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
        (hSafeT _ (Or.inl ⟨by omega, by simp [Link2Params.initRelocPC₁]; omega⟩))
        (hSafeT _ (Or.inl ⟨by omega, by simp [Link2Params.initRelocPC₁]; omega⟩))
    · exact zeroWordsCode_progAllowed _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok)
        (hSafeT _ (Or.inl ⟨by omega, by simp [Link2Params.initRelocPC₁]; omega⟩))
        (hSafeT _ (Or.inl ⟨by omega, by simp [Link2Params.initRelocPC₁]; omega⟩))
  · by_cases hc3 : pc < P.qHandlerPC₁ R
    · refine ProgAt.instrAllowed_of_range hPostI ?_ hpc hGe1 (by simp only [segPostInit1, List.length_cons, List.length_nil]; omega)
      have _ := hSafeT (P.advBasePC₁ R) (Or.inr (Or.inr (Or.inr (by omega))))
      unfold segPostInit1; tl2_np_simp
    · refine ProgAt.instrAllowed_of_range hQPre ?_ hpc (by omega) (by simp only [segQPre1_length]; omega)
      unfold segQPre1
      refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        (progAllowed_append ?_ (writeConstWordsCode_progAllowed _ _ (by tl2_rok) (by tl2_rok) _ _))
        (writeConstWordsCode_progAllowed _ _ (by tl2_rok) (by tl2_rok) _ _)) ?_) ?_) ?_
      · have _ := hSafeT (P.qHandlerPC₁ R + 3) (Or.inr (Or.inl ⟨by omega, by omega⟩))
        have _ := hSafeT (P.qHandlerPC₁ R + 13) (Or.inr (Or.inl ⟨by omega, by omega⟩))
        tl2_np_simp
      · have _ := hSafeT (P.chDoneRelocPC₁ R) (Or.inr (Or.inr (Or.inl ⟨by omega, le_rfl⟩)))
        tl2_np_simp
      · exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
          (hSafeT _ (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hSafeT _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          (hSafeT _ (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hSafeT _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact ramLoadAtBankCode_progAllowed _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
          (fun t ht1 ht2 => hSafeT t (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · by_cases hc6 : pc < P.hHandlerPC₁ R
    · refine ProgAt.instrAllowed_of_range hPostPre ?_ hpc hGe2 (by simp only [segPostPre1_length]; omega)
      unfold segPostPre1; dsimp only
      refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
          (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_)
          (writeConstWordsCode_progAllowed _ _ (by tl2_rok) (by tl2_rok) _ _)) ?_) ?_) ?_) ?_) ?_
      · have _ := hSafeT (P.postPrePC₁ R + 51) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))); tl2_np_simp
      · exact wordShiftRight1Code_progAllowed P.ioOutBase (P.postPrePC₁ R + 4)
          (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      · tl2_np_simp
      · exact copyWordsCode_progAllowed _ _ _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
          (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      · have _ := hSafeT (P.postPrePC₁ R + 54) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        have _ := hSafeT (P.postPrePC₁ R + 56 + 3 * P.wAns1) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        tl2_np_simp
      · tl2_np_simp
      · exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
          (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
          (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      · tl2_np_simp
      · exact bitSliceAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
          (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
          (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      · have _ := hSafeT (advDispBasePC (P.advBasePC₁ R) p_A) (Or.inr (Or.inr (Or.inr (by simp [advDispBasePC]; omega))))
        tl2_np_simp
    · refine ProgAt.instrAllowed_of_range hHPre ?_ hpc (by omega) (by simp only [segHPre1_length]; omega)
      unfold segHPre1; exact progAllowed_append (packBoolBitCode_progAllowed _ _ _ _ _ (by tl2_rok) (by tl2_rok)) (by tl2_np_simp)
  · by_cases hc9 : pc < P.abortPC₁ R
    · refine ProgAt.instrAllowed_of_range hCDEx ?_ hpc hGe3 (by simp only [List.length_cons, List.length_nil]; omega); tl2_np_simp
    · by_cases hc10 : pc < P.advBasePC₁ R
      · refine ProgAt.instrAllowed_of_range hAb ?_ hpc (by omega) (by simp only [List.length_cons, List.length_nil]; omega); tl2_np_simp
      · refine ProgAt.instrAllowed_of_range hAdv ?_ hpc (by omega) (by rw [← hLen]; exact hpc)
        exact compileAdvUnit_progAllowed embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
          (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) p_A
          (fun _ => regOK_fA _) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
          (hSafeT _ (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
          hAbV (fun t ht => hSafeT t (Or.inr (Or.inr (Or.inr (by omega)))))

private theorem segPre2_progAllowed (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ)
    {tgtOK : ℕ → Prop} (hAb : tgtOK (P.abortPC₂ R)) (hFP : tgtOK (P.finPrepPC₂ R))
    (hPre : ∀ t, 14 ≤ t → t ≤ P.resRelocPC₂ → tgtOK t) :
    ProgAllowed (fun x : Fin (linkRegs R.r (r_A + 2)) => !isProtectedCapReg x) tgtOK (segPre2 P R r_A) := by
  unfold segPre2
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    (progAllowed_append (progAllowed_append (writeConstWordsCode_progAllowed _ _ (by tl2_rok) (by tl2_rok) _ _) ?_) ?_) ?_) ?_) ?_) ?_
  · tl2_np_simp
  · exact copyWordsCode_progAllowed _ _ _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
      (hPre _ (by omega) (by simp [Link2Params.resRelocPC₂]; omega)) (hPre _ (by omega) (by simp [Link2Params.resRelocPC₂]; omega))
  · tl2_np_simp
  · exact copyWordsCode_progAllowed _ _ _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
      (hPre _ (by omega) (by simp [Link2Params.resRelocPC₂]; omega)) (hPre _ (by omega) (by simp [Link2Params.resRelocPC₂]; omega))
  · tl2_np_simp
  · exact ramLoadAtBankCode_progAllowed _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
      (fun t ht1 ht2 => hPre t (by omega) (by simp [Link2Params.resRelocPC₂]; omega))

private theorem segPostRes2_progAllowed (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) {tgtOK : ℕ → Prop}
    (hDisp : tgtOK (advDispBasePC (P.advBasePC₂ R) p_A))
    (hSeg : ∀ t, P.postResPC₂ R ≤ t → t ≤ P.qHandlerPC₂ R → tgtOK t) :
    ProgAllowed (fun x : Fin (linkRegs R.r (r_A + 2)) => !isProtectedCapReg x) tgtOK (segPostRes2 P R p_A) := by
  unfold segPostRes2; dsimp only
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    ?_ (writeConstWordsCode_progAllowed _ _ (by tl2_rok) (by tl2_rok) _ _)) ?_) ?_) ?_
  · have _ := hSeg (P.postResPC₂ R + 3) (by omega) (by simp [Link2Params.qHandlerPC₂]; omega)
    have _ := hSeg (P.postResPC₂ R + 5 + 3 * P.wAns2) (by omega) (by simp [Link2Params.qHandlerPC₂])
    tl2_np_simp
  · tl2_np_simp
  · exact concatPackToACode_progAllowed _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
      (fun t ht1 ht2 => hSeg t (by omega) (by simp [Link2Params.qHandlerPC₂]; omega))
  · tl2_np_simp

private theorem segQPre2_progAllowed (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ)
    {tgtOK : ℕ → Prop} (hFP : tgtOK (P.finPrepPC₂ R))
    (hSeg : ∀ t, P.qHandlerPC₂ R ≤ t → t ≤ P.postRelocPC₂ R → tgtOK t) :
    ProgAllowed (fun x : Fin (linkRegs R.r (r_A + 2)) => !isProtectedCapReg x) tgtOK (segQPre2 P R r_A) := by
  unfold segQPre2
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    ?_ (writeConstWordsCode_progAllowed _ _ (by tl2_rok) (by tl2_rok) _ _)) ?_) ?_) ?_
  · have _ := hSeg (P.qHandlerPC₂ R + 3) (by omega) (by simp [Link2Params.postRelocPC₂])
    have _ := hSeg (P.qHandlerPC₂ R + 7) (by omega) (by simp [Link2Params.postRelocPC₂])
    tl2_np_simp
  · tl2_np_simp
  · exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
      (hSeg _ (by omega) (by simp [Link2Params.postRelocPC₂])) (hSeg _ (by omega) (by simp [Link2Params.postRelocPC₂]))
      (hSeg _ (by omega) (by simp [Link2Params.postRelocPC₂])) (hSeg _ (by omega) (by simp [Link2Params.postRelocPC₂]))
  · exact ramLoadAtBankCode_progAllowed _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
      (fun t ht1 ht2 => hSeg t (by omega) (by simp [Link2Params.postRelocPC₂]; omega))

private theorem segPostPost2_progAllowed (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) {tgtOK : ℕ → Prop}
    (hDisp : tgtOK (advDispBasePC (P.advBasePC₂ R) p_A))
    (hSeg : ∀ t, P.postPostPC₂ R ≤ t → t ≤ P.hHandlerPC₂ R → tgtOK t) :
    ProgAllowed (fun x : Fin (linkRegs R.r (r_A + 2)) => !isProtectedCapReg x) tgtOK (segPostPost2 P R p_A) := by
  unfold segPostPost2; dsimp only
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    ?_ (writeConstWordsCode_progAllowed _ _ (by tl2_rok) (by tl2_rok) _ _)) ?_) ?_) ?_
  · have _ := hSeg (P.postPostPC₂ R + 3) (by omega) (by simp [Link2Params.hHandlerPC₂]; omega)
    have _ := hSeg (P.postPostPC₂ R + 5 + 3 * P.wAns2) (by omega) (by simp [Link2Params.hHandlerPC₂])
    tl2_np_simp
  · tl2_np_simp
  · exact concatPackToACode_progAllowed _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
      (fun t ht1 ht2 => hSeg t (by omega) (by simp [Link2Params.hHandlerPC₂]; omega))
  · tl2_np_simp

private theorem segHAndFinPrep2_progAllowed (P : Link2Params) (R : TwoStageRAMTransducer) (r_A : ℕ)
    {tgtOK : ℕ → Prop} (hSeg : ∀ t, P.hHandlerPC₂ R ≤ t → t ≤ P.finRelocPC₂ R → tgtOK t) :
    ProgAllowed (fun x : Fin (linkRegs R.r (r_A + 2)) => !isProtectedCapReg x) tgtOK (segHAndFinPrep2 P R r_A) := by
  unfold segHAndFinPrep2; dsimp only
  have hFP : P.hHandlerPC₂ R + 4 = P.finPrepPC₂ R := by simp [Link2Params.finPrepPC₂]
  have hFR : P.finPrepPC₂ R + 52 = P.finRelocPC₂ R := by simp [Link2Params.finRelocPC₂]
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    (packBoolBitCode_progAllowed _ _ _ _ _ (by tl2_rok) (by tl2_rok)) ?_) ?_) ?_) ?_
  · tl2_np_simp
  · exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
      (hSeg _ (by omega) (by omega)) (hSeg _ (by omega) (by omega)) (hSeg _ (by omega) (by omega)) (hSeg _ (by omega) (by omega))
  · tl2_np_simp
  · exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ _ (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
      (hSeg _ (by omega) (by omega)) (hSeg _ (by omega) (by omega)) (hSeg _ (by omega) (by omega)) (hSeg _ (by omega) (by omega))

private theorem linkProg2_wf_of_segs (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) (p : RAMProgram (linkRegs R.r (r_A + 2)))
    (hSegs :
      ProgAt p 0 (clampBootHeader P.w (P.caps₂ 0) (P.caps₂ 1) (P.caps₂ 2) (P.caps₂ 3)) ∧
      ProgAt p 14 (segPre2 P R r_A) ∧
      ProgAt p P.resRelocPC₂ (relocProg P.w (2 ^ P.w - 1) P.mode₂ R.resumeP P.resRelocPC₂ (P.postResPC₂ R) (P.abortPC₂ R)) ∧
      ProgAt p (P.postResPC₂ R) (segPostRes2 P R p_A) ∧
      ProgAt p (P.qHandlerPC₂ R) (segQPre2 P R r_A) ∧
      ProgAt p (P.postRelocPC₂ R) (relocProg P.w (2 ^ P.w - 1) P.mode₂ R.handlePostP (P.postRelocPC₂ R) (P.postPostPC₂ R) (P.abortPC₂ R)) ∧
      ProgAt p (P.postPostPC₂ R) (segPostPost2 P R p_A) ∧
      ProgAt p (P.hHandlerPC₂ R) (segHAndFinPrep2 P R r_A) ∧
      ProgAt p (P.finRelocPC₂ R) (relocProg P.w (2 ^ P.w - 1) P.mode₂ R.finishP (P.finRelocPC₂ R) (P.finExitPC₂ R) (P.abortPC₂ R)) ∧
      ProgAt p (P.finExitPC₂ R) [ .halt regOutPtr regOutLen ] ∧
      ProgAt p (P.abortPC₂ R) [ .halt regAbortPtr regAbortLen ] ∧
      ProgAt p (P.advBasePC₂ R) (compileAdvUnit embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A) ∧
      p.length = P.advBasePC₂ R + (compileAdvUnit (embA2 (r_R := R.r)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A).length) :
    WellFormedDispatchProg P.w (2 ^ P.w - 1) P.mode₂ p 14 (dBlocks2 P R r_A) := by
  obtain ⟨hB, hPre, hRelRes, hPostRes, hQPre, hRelPost, hPostPost, hHFin, hRelFin, hFinEx, hAb, hAdv, hLen⟩ := hSegs
  have hOrd : 14 ≤ P.resRelocPC₂ ∧ P.resRelocPC₂ ≤ P.postResPC₂ R ∧ P.postResPC₂ R + (53 + 3 * P.wAns2) = P.qHandlerPC₂ R ∧
      P.qHandlerPC₂ R + 56 = P.postRelocPC₂ R ∧ P.postRelocPC₂ R ≤ P.postPostPC₂ R ∧ P.postPostPC₂ R + (54 + 3 * P.wAns2) = P.hHandlerPC₂ R ∧
      P.hHandlerPC₂ R + 4 = P.finPrepPC₂ R ∧ P.finPrepPC₂ R + 52 = P.finRelocPC₂ R ∧ P.finRelocPC₂ R ≤ P.finExitPC₂ R ∧
      P.finExitPC₂ R + 1 = P.abortPC₂ R ∧ P.abortPC₂ R + 1 = P.advBasePC₂ R := by
    simp [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂,
      Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂, Link2Params.postPostPC₂, Link2Params.postRelocPC₂,
      Link2Params.qHandlerPC₂, Link2Params.postResPC₂, Link2Params.resRelocPC₂]; omega
  have hBoot := bootPrefixOK_clamp (spec := unifSpec) P.w 0 p P.caps₂ 0 hB
  refine wellFormedDispatchProg_of_3reloc (by decide) hBoot.no_query
    (fun hpc hst => boot_step_pc_clamp hB hpc hst) hRelRes hRelPost hRelFin
    (by simp [Link2Params.postResPC₂, Link2Params.relocLen, relocProg_length])
    (by simp [Link2Params.postPostPC₂, Link2Params.relocLen, relocProg_length])
    (by simp [Link2Params.finExitPC₂, Link2Params.relocLen, relocProg_length])
    ⟨hOrd.1, hOrd.2.1, by omega, hOrd.2.2.2.2.1, by omega, hOrd.2.2.2.2.2.2.2.2.1⟩
    (Or.inr (Or.inr (Or.inr (by omega))))
    fun hSafeT pc hpc hge hReg => ?_
  have hAbV := hSafeT (P.abortPC₂ R) (Or.inr (Or.inr (Or.inr (by omega))))
  apply capInertInstr_of_instrAllowed
  rcases hReg with hc1 | ⟨hGe1, hc4⟩ | ⟨hGe2, hc7⟩ | hGe3
  · exact ProgAt.instrAllowed_of_range hPre (segPre2_progAllowed P R r_A hAbV (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (fun t h1 h2 => hSafeT t (Or.inl ⟨h1, h2⟩))) hpc hge (by simp only [segPre2_length, Link2Params.resRelocPC₂] at hc1 ⊢; omega)
  · by_cases hc3 : pc < P.qHandlerPC₂ R
    · exact ProgAt.instrAllowed_of_range hPostRes (segPostRes2_progAllowed P R p_A (hSafeT _ (Or.inr (Or.inr (Or.inr (by simp [advDispBasePC]; omega))))) (fun t h1 h2 => hSafeT t (Or.inr (Or.inl ⟨h1, by omega⟩)))) hpc hGe1 (by simp only [segPostRes2_length]; omega)
    · exact ProgAt.instrAllowed_of_range hQPre (segQPre2_progAllowed P R r_A (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (fun t h1 h2 => hSafeT t (Or.inr (Or.inl ⟨by omega, h2⟩)))) hpc (by omega) (by simp only [segQPre2_length]; omega)
  · by_cases hc6 : pc < P.hHandlerPC₂ R
    · exact ProgAt.instrAllowed_of_range hPostPost (segPostPost2_progAllowed P R p_A (hSafeT _ (Or.inr (Or.inr (Or.inr (by simp [advDispBasePC]; omega))))) (fun t h1 h2 => hSafeT t (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))))) hpc hGe2 (by simp only [segPostPost2_length]; omega)
    · exact ProgAt.instrAllowed_of_range hHFin (segHAndFinPrep2_progAllowed P R r_A (fun t h1 h2 => hSafeT t (Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩))))) hpc (by omega) (by simp only [segHAndFinPrep2_length]; omega)
  · by_cases hc9 : pc < P.abortPC₂ R
    · exact ProgAt.instrAllowed_of_range hFinEx (by tl2_np_simp) hpc hGe3 (by simp only [List.length_cons, List.length_nil]; omega)
    · by_cases hc10 : pc < P.advBasePC₂ R
      · exact ProgAt.instrAllowed_of_range hAb (by tl2_np_simp) hpc (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
      · exact ProgAt.instrAllowed_of_range hAdv
          (compileAdvUnit_progAllowed embA2 regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
            (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A
            (fun _ => regOK_fA _) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok) (by tl2_rok)
            (hSafeT _ (Or.inr (Or.inl ⟨by omega, by omega⟩))) (hSafeT _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
            hAbV (fun t ht => hSafeT t (Or.inr (Or.inr (Or.inr (by omega))))))
          hpc (by omega) (by rw [← hLen]; exact hpc)

theorem linkProg2_wellFormed_dispatch (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A) :
    WellFormedDispatchProg P.w (2 ^ P.w - 1) P.mode₂ (linkProg2 P R p_A) 14
      (dBlocks2 P R r_A) :=
  linkProg2_wf_of_segs P R p_A (linkProg2 P R p_A) (linkProg2_segments P R p_A)

/-- **Syntactic per-class `IsQueryBoundP` on `linkProg1` (`evalRAMPhase`)** for every snapshot `snap`
and input `bs`! -/
theorem isQueryBoundP_linkProg1 {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    {clsPred : Fin 4 → spec.Domain → Bool} (hMode : ModeSpec P.mode₁ spec P.w clsPred)
    (cls : Fin 4) (hCls : cls.val < modeNumClasses P.mode₁) (T : ℕ)
    (snap : RAMSnapshot (linkRegs R.r (r_A + 2))) (bs : List Bool) :
    IsQueryBoundP (evalRAMPhase (spec := spec) P.w RAMMacros.none (linkProg1 P R p_A) T snap bs)
      (fun t => liftPred (clsPred cls) t = true) (P.caps₁ cls) := by
  have hB := (linkProg1_segments P R p_A).1
  exact isQueryBoundP_evalRAMPhase_of_wellFormed
    ⟨linkProg1_wellFormed_dispatch P R p_A,
      bootPrefixOK_const spec P.w T (linkProg1 P R p_A) P.caps₁ cls hB,
      hMode, hCls⟩
    snap bs

/-- **Syntactic per-class `IsQueryBoundP` on `linkProg2` (`evalRAMPhase`)** for **ALL** intermediate
snapshots `snap : RAMSnapshot (linkRegs R.r (r_A + 2))` and inputs `bs`! -/
theorem isQueryBoundP_linkProg2 {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : Link2Params) (R : TwoStageRAMTransducer) {r_A : ℕ} (p_A : RAMProgram r_A)
    {clsPred : Fin 4 → spec.Domain → Bool} (hMode : ModeSpec P.mode₂ spec P.w clsPred)
    (cls : Fin 4) (hCls : cls.val < modeNumClasses P.mode₂) (T : ℕ)
    (snap : RAMSnapshot (linkRegs R.r (r_A + 2))) (bs : List Bool) :
    IsQueryBoundP (evalRAMPhase (spec := spec) P.w RAMMacros.none (linkProg2 P R p_A) T snap bs)
      (fun t => liftPred (clsPred cls) t = true) (P.caps₂ cls) := by
  have hB := (linkProg2_segments P R p_A).1
  exact isQueryBoundP_evalRAMPhase_of_wellFormed
    ⟨linkProg2_wellFormed_dispatch P R p_A,
      bootPrefixOK_clamp spec P.w T (linkProg2 P R p_A) P.caps₂ cls hB,
      hMode, hCls⟩
    snap bs

/-! ### `r_A`-unbounded description-bit bound `linkProg12_ramProgramBits_le` -/

private theorem natFieldBits_add_le_pow {a b k : ℕ} (hk : 1 ≤ k) (ha : a < 2 ^ k) :
    natFieldBits (a + b) ≤ 2 * k + natFieldBits b := by
  rcases b with _ | b'
  · rw [Nat.add_zero]
    have h0 := natFieldBits_pos_two 0
    have ha0 := natFieldBits_le_of_lt_pow ha
    omega
  · by_cases hab : a ≤ b' + 1
    · have hle : a + (b' + 1) ≤ 2 * b' + 1 + 1 := by omega
      have hlen := natToBits_length_mono hle
      have hdiv : (2 * b' + 1 + 1) / 2 = b' + 1 := by omega
      have htb : (natToBits (2 * b' + 1 + 1)).length = 1 + (natToBits (b' + 1)).length := by
        simp [natToBits, hdiv]; omega
      unfold natFieldBits
      omega
    · have hlt2 : a + (b' + 1) < 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; omega
      have hb1 := natFieldBits_le_of_lt_pow hlt2
      have hbPos : 4 ≤ natFieldBits (b' + 1) := by
        unfold natFieldBits natToBits; simp
      omega

private def InstrGlueLtB {r : ℕ} (M : ℕ) : RAMInstr r → Bool
  | .const _ v => decide (v < M)
  | .jump t => decide (t < M)
  | .branch _ t => decide (t < M)
  | .copy _ _ | .load _ _ | .store _ _ | .bin _ _ _ _ | .rand _ _ | .halt _ _ => true
  | .«macro» _ _ _ _ _ | .query _ _ _ _ => false

private theorem ramInstrBits_le_of_glueLtB {r_R r_A M : ℕ}
    (hR : r_R < 2 ^ 45) (hM : M ≤ 2 ^ 198)
    {instr : RAMInstr (linkRegs r_R (r_A + 2))} (hF : InstrGlueLtB M instr = true) :
    ramInstrBits instr ≤ 704 + 3 * natFieldBits r_A := by
  have regB : ∀ x : Fin (linkRegs r_R (r_A + 2)), natFieldBits x.val ≤ 98 + natFieldBits r_A := by
    intro x
    have hx : x.val < (24 + r_R) + r_A := by
      have := x.isLt; unfold linkRegs at this; omega
    by_cases hlt : x.val < 24 + r_R
    · have h48 : x.val < 2 ^ 48 := by omega
      have := natFieldBits_le_of_lt_pow h48
      have := natFieldBits_pos_two r_A
      omega
    · have hle := natToBits_length_mono (show x.val ≤ (24 + r_R) + r_A by omega)
      have hadd := natFieldBits_add_le_pow (a := 24 + r_R) (b := r_A) (k := 49) (by decide) (by omega)
      unfold natFieldBits at hadd ⊢; omega
  cases instr with
  | const d v =>
      simp only [InstrGlueLtB, decide_eq_true_eq] at hF
      have := regB d; have := natFieldBits_le_398 le_rfl (lt_of_lt_of_le hF hM)
      simp only [ramInstrBits]; omega
  | copy d s | load d s | store d s | rand d s | halt d s =>
      have := regB d; have := regB s; simp only [ramInstrBits]; omega
  | bin _ d i j =>
      have := regB d; have := regB i; have := regB j; simp only [ramInstrBits]; omega
  | jump t =>
      simp only [InstrGlueLtB, decide_eq_true_eq] at hF
      have := natFieldBits_le_398 le_rfl (lt_of_lt_of_le hF hM)
      simp only [ramInstrBits]; omega
  | branch cnd t =>
      simp only [InstrGlueLtB, decide_eq_true_eq] at hF
      have := natFieldBits_le_398 le_rfl (lt_of_lt_of_le hF hM)
      cases cnd with
      | eq i j | lt i j =>
          have := regB i; have := regB j; simp only [ramInstrBits]; omega
  | query _ _ _ _ | «macro» _ _ _ _ _ =>
      simp [InstrGlueLtB] at hF

private theorem ramInstrBits_sum_le_of_glueAll {r_R r_A M : ℕ}
    (hR : r_R < 2 ^ 45) (hM : M ≤ 2 ^ 198) :
    ∀ (seg : RAMProgram (linkRegs r_R (r_A + 2))),
      seg.all (InstrGlueLtB M) = true →
      (seg.map ramInstrBits).sum ≤ (704 + 3 * natFieldBits r_A) * seg.length
  | [], _ => by simp
  | instr :: rest, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      have h1 := ramInstrBits_le_of_glueLtB hR hM h.1
      have h2 := ramInstrBits_sum_le_of_glueAll hR hM rest h.2
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega

private def InstrSysLtB {r : ℕ} (M : ℕ) : RAMInstr r → Bool
  | .const d v => decide (d.val < 32) && decide (v < M)
  | .copy d s | .load d s | .store d s | .rand d s | .halt d s =>
      decide (d.val < 32) && decide (s.val < 32)
  | .bin _ d i j => decide (d.val < 32) && decide (i.val < 32) && decide (j.val < 32)
  | .jump t => decide (t < M)
  | .branch (.eq i j) t | .branch (.lt i j) t =>
      decide (i.val < 32) && decide (j.val < 32) && decide (t < M)
  | _ => false

private theorem ramInstrBits_sum_le_of_sysAll {r M : ℕ} (hM : M ≤ 2 ^ 198) :
    ∀ (seg : RAMProgram r),
      seg.all (InstrSysLtB M) = true →
      (seg.map ramInstrBits).sum ≤ 450 * seg.length
  | [], _ => by simp
  | instr :: rest, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      have h2 := ramInstrBits_sum_le_of_sysAll hM rest h.2
      have reg12 : ∀ x : Fin r, x.val < 32 → natFieldBits x.val ≤ 12 := fun x hx =>
        le_trans (natFieldBits_le_of_lt_pow (k := 5) hx) (by omega)
      have h1 : ramInstrBits instr ≤ 450 := by
        cases instr with
        | const d v =>
            simp only [InstrSysLtB, Bool.and_eq_true, decide_eq_true_eq] at h
            have := reg12 d h.1.1; have := natFieldBits_le_398 le_rfl (lt_of_lt_of_le h.1.2 hM)
            simp only [ramInstrBits]; omega
        | copy d s | load d s | store d s | rand d s | halt d s =>
            simp only [InstrSysLtB, Bool.and_eq_true, decide_eq_true_eq] at h
            have := reg12 d h.1.1; have := reg12 s h.1.2; simp only [ramInstrBits]; omega
        | bin _ d i j =>
            simp only [InstrSysLtB, Bool.and_eq_true, decide_eq_true_eq] at h
            have := reg12 d h.1.1.1; have := reg12 i h.1.1.2; have := reg12 j h.1.2
            simp only [ramInstrBits]; omega
        | jump t =>
            simp only [InstrSysLtB, decide_eq_true_eq] at h
            have := natFieldBits_le_398 le_rfl (lt_of_lt_of_le h.1 hM)
            simp only [ramInstrBits]; omega
        | branch cnd t =>
            cases cnd with
            | eq i j | lt i j =>
                simp only [InstrSysLtB, Bool.and_eq_true, decide_eq_true_eq] at h
                have := reg12 i h.1.1.1; have := reg12 j h.1.1.2
                have := natFieldBits_le_398 le_rfl (lt_of_lt_of_le h.1.2 hM)
                simp only [ramInstrBits]; omega
        | query _ _ _ _ | «macro» _ _ _ _ _ =>
            simp [InstrSysLtB] at h
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem writeConstWordsCode_glueLtB {r : ℕ} (regAddr regVal : Fin r) (M : ℕ) :
    ∀ (dstCur : ℕ) (ws : List ℕ),
      (∀ v ∈ ws, v < M) → dstCur + ws.length ≤ M →
      (writeConstWordsCode regAddr regVal dstCur ws).all (InstrGlueLtB M) = true
  | _, [], _, _ => rfl
  | dstCur, v :: rest, hV, hD => by
      simp only [List.length_cons] at hD
      have hv : v < M := hV v List.mem_cons_self
      have hd : dstCur < M := by omega
      have hRest := writeConstWordsCode_glueLtB regAddr regVal M (dstCur + 1) rest
        (fun u hu => hV u (List.mem_cons_of_mem _ hu)) (by omega)
      simp [writeConstWordsCode, InstrGlueLtB, hd, hv, hRest]

private theorem writeConstWordsCode_sysLtB {r : ℕ} (regAddr regVal : Fin r) (M : ℕ)
    (hA : regAddr.val < 32) (hV0 : regVal.val < 32) :
    ∀ (dstCur : ℕ) (ws : List ℕ),
      (∀ v ∈ ws, v < M) → dstCur + ws.length ≤ M →
      (writeConstWordsCode regAddr regVal dstCur ws).all (InstrSysLtB M) = true
  | _, [], _, _ => rfl
  | dstCur, v :: rest, hV, hD => by
      simp only [List.length_cons] at hD
      have hv : v < M := hV v List.mem_cons_self
      have hd : dstCur < M := by omega
      have hRest := writeConstWordsCode_sysLtB regAddr regVal M hA hV0 (dstCur + 1) rest
        (fun u hu => hV u (List.mem_cons_of_mem _ hu)) (by omega)
      simp [writeConstWordsCode, InstrSysLtB, hA, hV0, hd, hv, hRest]

private theorem packBits_words_lt_M {w M : ℕ} (hw : 2 ^ w ≤ M) (bs : List Bool) :
    ∀ v ∈ packBits w bs, v < M := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  rw [packBits_getElem bs i hi]
  have hlt : bitsToNat ((bs.drop (i * w)).take w) < 2 ^ w := by
    refine lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) ?_)
    exact List.length_take_le _ _
  omega

local macro "tl2_glue_lt" : tactic =>
  `(tactic| (
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_eq_true, InstrGlueLtB, decide_eq_true_eq]
    repeat' refine And.intro ?_ ?_
    all_goals first | exact trivial | decide | omega))

local macro "tl2_sys_lt" : tactic =>
  `(tactic| (
    simp only [regZero, regOne, regW, regBank, regBankSz, regStage, regAPtr, regALen, regAOut,
      regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      capReg, sysReg, Fin.val_mk, List.all_append, List.all_cons, List.all_nil,
      Bool.and_eq_true, InstrSysLtB, decide_eq_true_eq]
    repeat' refine And.intro ?_ ?_
    all_goals first | exact trivial | decide | assumption | omega))

local macro "tl2_sys_lt_u" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [$ds,*, regZero, regOne, regW, regBank, regBankSz, regStage, regAPtr, regALen, regAOut,
      regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      capReg, sysReg, Fin.val_mk, List.all_append, List.all_cons, List.all_nil,
      Bool.and_eq_true, InstrSysLtB, decide_eq_true_eq]
    repeat' refine And.intro ?_ ?_
    all_goals first | exact trivial | decide | assumption | (exact min_lt_iff.2 (Or.inr ‹_›)) | omega))

private theorem list_all_glue_of_sys {r M : ℕ} {l : RAMProgram r}
    (h : l.all (InstrSysLtB M) = true) : l.all (InstrGlueLtB M) = true := by
  rw [List.all_eq_true] at h ⊢; intro i hi; have := h i hi
  cases i with
  | branch c _ => cases c <;> simp_all [InstrSysLtB, InstrGlueLtB]
  | _ => simp_all [InstrSysLtB, InstrGlueLtB]

private theorem wordShiftRight1Code_sysLtB {r_R r_A : ℕ} (M dstBase basePC : ℕ)
    (hDst : dstBase < M) (h19 : basePC + 19 < M) (h36 : basePC + 36 < M) (hM1 : 1 < M) :
    (wordShiftRight1Code (r_R := r_R) (r_A := r_A) dstBase basePC).all (InstrSysLtB M) = true := by
  tl2_sys_lt_u [wordShiftRight1Code, shift1WordCode]

private theorem bitSliceAppendCode_sysLtB {r_R r_A : ℕ} (M basePC : ℕ)
    (hEnd : basePC + 23 < M) (hM2 : 2 ≤ M) :
    (bitSliceAppendCode (r := linkRegs r_R r_A) regOutPtr regOutLen regAOut regSrcB
      regZero regOne regW regCur regTmp1 regTmp2 regTmp3 basePC).all (InstrSysLtB M) = true := by
  tl2_sys_lt_u [bitSliceAppendCode]

private theorem streamAppendCode_sysLtB {r_R r_A : ℕ} (M : ℕ)
    (rSrcBase rSrcLen rDstBase rDstLen : Fin (linkRegs r_R r_A)) (basePC : ℕ)
    (h1 : rSrcBase.val < 32) (h2 : rSrcLen.val < 32) (h3 : rDstBase.val < 32) (h4 : rDstLen.val < 32)
    (hEnd : basePC + 22 < M) (hM2 : 2 ≤ M) :
    (streamAppendCode (r := linkRegs r_R r_A) rSrcBase rSrcLen rDstBase rDstLen
      regZero regOne regW regCur regTmp1 regTmp2 regTmp3 basePC).all (InstrSysLtB M) = true := by
  tl2_sys_lt_u [streamAppendCode]

private theorem copyWordsCode_sysLtB {r_R r_A : ℕ} (M srcBase dstBase nWords basePC : ℕ)
    (hS : srcBase < M) (hD : dstBase < M) (hSE : srcBase + nWords < M) (hEnd : basePC + 9 < M) :
    (copyWordsCode (r := linkRegs r_R r_A) regOne regTmp1 regTmp2 regTmp3 regCur
      srcBase dstBase nWords basePC).all (InstrSysLtB M) = true := by
  tl2_sys_lt_u [copyWordsCode, copyWordsLoop]

private theorem zeroWordsCode_sysLtB {r_R r_A : ℕ} (M dstBase nWords basePC : ℕ)
    (hD : dstBase < M) (hDE : dstBase + nWords < M) (hEnd : basePC + 6 < M) :
    (zeroWordsCode (r := linkRegs r_R r_A) regZero regOne regTmp1 regTmp2
      dstBase nWords basePC).all (InstrSysLtB M) = true := by
  tl2_sys_lt_u [zeroWordsCode]

private theorem ramLoadAtBankCode_sysLtB {r_R r_A : ℕ} (M : ℕ)
    (rSrcBase rSrcLen : Fin (linkRegs r_R r_A)) (basePC : ℕ)
    (h1 : rSrcBase.val < 32) (h2 : rSrcLen.val < 32) (hEnd : basePC + 25 < M) (hM2 : 2 ≤ M) :
    (ramLoadAtBankCode (r_R := r_R) (r_A := r_A) rSrcBase rSrcLen basePC).all (InstrSysLtB M) = true := by
  unfold ramLoadAtBankCode; simp only [List.all_append, Bool.and_eq_true]
  exact ⟨by tl2_sys_lt, streamAppendCode_sysLtB M rSrcBase rSrcLen regSrcB regOutLen (basePC + 3) h1 h2 (by simp [regSrcB, sysReg]) (by simp [regOutLen, sysReg]) (by omega) hM2⟩

private theorem concatPackToACode_sysLtB {r_R r_A : ℕ} (M basePC : ℕ)
    (hEnd : basePC + 45 < M) (hM2 : 2 ≤ M) :
    (concatPackToACode (r_R := r_R) (r_A := r_A) basePC).all (InstrSysLtB M) = true := by
  unfold concatPackToACode; simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨by tl2_sys_lt,
    streamAppendCode_sysLtB M regStage regALen regAOut regSrcB (basePC + 1) (by simp [regStage, sysReg]) (by simp [regALen, sysReg]) (by simp [regAOut, sysReg]) (by simp [regSrcB, sysReg]) (by omega) hM2⟩,
    streamAppendCode_sysLtB M regOutPtr regOutLen regAOut regSrcB (basePC + 23) (by simp [regOutPtr, sysReg]) (by simp [regOutLen, sysReg]) (by simp [regAOut, sysReg]) (by simp [regSrcB, sysReg]) (by omega) hM2⟩

private theorem linkProg12_glue_bits_le_gen (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A)
    (M : ℕ) (hM : M ≤ 2 ^ 198) (hM100 : 100 ≤ M)
    (hwM : 2 ^ P.w ≤ M) (hwLtM : P.w < M)
    (hRr : R.r < 2 ^ 45) (hBS2 : 2 ≤ P.bankSize)
    (hMemM : P.memTop < M) (hNIOM : P.nIO < M) (hNAnsM : P.nAns + 1 < M)
    (hQF1M : P.qFuel₁ < M) (hQF2M : P.qFuel₂ < M)
    (hDef : P.dChBits.length ≤ 64 ∧ P.dOutBits.length ≤ 64 ∧ P.dAnsBits.length ≤ 64)
    (hwCh : P.wCh ≤ 2) (hwOut : P.wOut ≤ 2) (hwAns1 : P.wAns1 ≤ 2) (hwAns2 : P.wAns2 ≤ 2)
    (hAdv1M : P.advBasePC₁ R < M) (hAdv2M : P.advBasePC₂ R < M)
    (hDisp1M : advDispBasePC (P.advBasePC₁ R) p_A < M) (hDisp2M : advDispBasePC (P.advBasePC₂ R) p_A < M)
    (hOrd1 : P.qHandlerPC₁ R < P.advBasePC₁ R ∧ P.hHandlerPC₁ R < P.advBasePC₁ R ∧ P.abortPC₁ R < P.advBasePC₁ R)
    (hOrd2 : P.qHandlerPC₂ R < P.advBasePC₂ R ∧ P.hHandlerPC₂ R < P.advBasePC₂ R ∧ P.abortPC₂ R < P.advBasePC₂ R) :
    ((constBootHeader P.w (P.caps₁ 0) (P.caps₁ 1) (P.caps₁ 2) (P.caps₁ 3) : RAMProgram (linkRegs R.r (r_A + 2))).map ramInstrBits).sum +
      ((segPreInit1 P R r_A).map ramInstrBits).sum + ((segPostInit1 P R r_A).map ramInstrBits).sum +
      ((segQPre1 P R r_A).map ramInstrBits).sum + ((segPostPre1 P R p_A).map ramInstrBits).sum +
      ((segHPre1 P R r_A).map ramInstrBits).sum +
      (([ (.const regPaused 0 : RAMInstr (linkRegs R.r (r_A + 2))), .halt regOutPtr regOutLen ]).map ramInstrBits).sum +
      (([ (.halt regAbortPtr regAbortLen : RAMInstr (linkRegs R.r (r_A + 2))) ]).map ramInstrBits).sum +
      ((clampBootHeader P.w (P.caps₂ 0) (P.caps₂ 1) (P.caps₂ 2) (P.caps₂ 3) : RAMProgram (linkRegs R.r (r_A + 2))).map ramInstrBits).sum +
      ((segPre2 P R r_A).map ramInstrBits).sum + ((segPostRes2 P R p_A).map ramInstrBits).sum +
      ((segQPre2 P R r_A).map ramInstrBits).sum + ((segPostPost2 P R p_A).map ramInstrBits).sum +
      ((segHAndFinPrep2 P R r_A).map ramInstrBits).sum +
      (([ (.halt regOutPtr regOutLen : RAMInstr (linkRegs R.r (r_A + 2))) ]).map ramInstrBits).sum +
      (([ (.halt regAbortPtr regAbortLen : RAMInstr (linkRegs R.r (r_A + 2))) ]).map ramInstrBits).sum ≤
      300000 + 300 * natFieldBits r_A := by
  have hMaskLt : 2 ^ P.w - 1 < M := by have := Nat.pow_pos (a := 2) (n := P.w) (by decide); omega
  have hMemSub : P.abortOutBase + 2 < M ∧ P.saveBase + P.saveWords + 2 < M ∧ P.x2SaveBase + P.saveWords < M ∧
      P.bSaveBase + 2 < M ∧ P.qSaveBase + P.saveWords < M ∧ P.ioOutBase + P.bankSize < M ∧
      P.bankBase + P.bankSize < M ∧ P.saveWords < M ∧ 2 ≤ P.saveWords := by
    simp only [Link2Params.memTop, Link2Params.abortOutBase, Link2Params.saveBase, Link2Params.x2SaveBase,
      Link2Params.bSaveBase, Link2Params.qSaveBase, Link2Params.ioOutBase, Link2Params.bankBase, Link2Params.saveWords] at hMemM ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hAll_GP1 : (segPreInit1 P R r_A).all (InstrGlueLtB M) = true := by
    unfold segPreInit1; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨writeConstWordsCode_glueLtB _ _ M _ _ (packBits_words_lt_M hwM _) (by change P.abortOutBase + P.wCh ≤ M; omega),
      by tl2_glue_lt⟩,
      list_all_glue_of_sys (copyWordsCode_sysLtB M 0 P.bankBase P.saveWords _ (by omega) (by omega) (by omega) (by omega))⟩,
      list_all_glue_of_sys (zeroWordsCode_sysLtB M 0 P.saveWords _ (by omega) (by omega) (by omega))⟩
  have hAll_GPre2 : (segPre2 P R r_A).all (InstrGlueLtB M) = true := by
    have hOrdP2 : P.finPrepPC₂ R < P.advBasePC₂ R ∧ P.resRelocPC₂ ≤ P.advBasePC₂ R ∧ 71 + 3 * P.wOut = P.resRelocPC₂ := by
      simp [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂,
        Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂, Link2Params.postPostPC₂, Link2Params.postRelocPC₂,
        Link2Params.qHandlerPC₂, Link2Params.postResPC₂, Link2Params.resRelocPC₂]; omega
    unfold segPre2; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨writeConstWordsCode_glueLtB _ _ M _ _ (packBits_words_lt_M hwM _) (by change P.abortOutBase + P.wOut ≤ M; omega),
      by tl2_glue_lt⟩,
      list_all_glue_of_sys (copyWordsCode_sysLtB M 0 P.x2SaveBase P.saveWords _ (by omega) (by omega) (by omega) (by omega))⟩,
      by tl2_glue_lt⟩,
      list_all_glue_of_sys (copyWordsCode_sysLtB M P.saveBase 0 P.saveWords _ (by omega) (by omega) (by omega) (by omega))⟩,
      by tl2_glue_lt⟩,
      list_all_glue_of_sys (ramLoadAtBankCode_sysLtB M regOutPtr regStage _ (by simp [regOutPtr, sysReg]) (by simp [regStage, sysReg]) (by omega) (by omega))⟩
  have hAll_GAb : ([ (.halt regAbortPtr regAbortLen : RAMInstr (linkRegs R.r (r_A + 2))) ]).all (InstrGlueLtB M) = true := by simp [InstrGlueLtB]
  have hAll_GB1 : (constBootHeader P.w (P.caps₁ 0) (P.caps₁ 1) (P.caps₁ 2) (P.caps₁ 3) : RAMProgram (linkRegs R.r (r_A + 2))).all (InstrSysLtB M) = true := by tl2_sys_lt_u [constBootHeader]
  have hAll_GPostI1 : (segPostInit1 P R r_A).all (InstrSysLtB M) = true := by tl2_sys_lt_u [segPostInit1]
  have hAll_GQ1 : (segQPre1 P R r_A).all (InstrSysLtB M) = true := by
    have hOrdQ : P.qHandlerPC₁ R + 62 = P.preRelocPC₁ R ∧ P.preRelocPC₁ R ≤ P.chDoneRelocPC₁ R ∧ P.chDoneRelocPC₁ R < P.advBasePC₁ R := by
      simp [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁, Link2Params.chDoneRelocPC₁,
        Link2Params.hHandlerPC₁, Link2Params.postPrePC₁, Link2Params.preRelocPC₁]; omega
    unfold segQPre1; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨by tl2_sys_lt,
      writeConstWordsCode_sysLtB _ _ M (by simp [sysReg]) (by simp [sysReg]) _ _ (by intro v hv; simp at hv; subst hv; split_ifs <;> omega) (by simp; omega)⟩,
      writeConstWordsCode_sysLtB _ _ M (by simp [sysReg]) (by simp [sysReg]) _ _ (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> (try split_ifs) <;> omega) (by simp; omega)⟩,
      by tl2_sys_lt⟩,
      streamAppendCode_sysLtB M regAPtr regALen regOutPtr regSrcB _ (by simp [regAPtr, sysReg]) (by simp [regALen, sysReg]) (by simp [regOutPtr, sysReg]) (by simp [regSrcB, sysReg]) (by omega) (by omega)⟩,
      ramLoadAtBankCode_sysLtB M regAPtr regALen _ (by simp [regAPtr, sysReg]) (by simp [regALen, sysReg]) (by omega) (by omega)⟩
  have hAll_GPostPre1 : (segPostPre1 P R p_A).all (InstrSysLtB M) = true := by
    have hOrdPP : P.postPrePC₁ R + (105 + 3 * P.wAns1) = P.hHandlerPC₁ R ∧ P.hHandlerPC₁ R < P.advBasePC₁ R := by
      simp [Link2Params.hHandlerPC₁]; exact ⟨by omega, hOrd1.2.1⟩
    unfold segPostPre1; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · tl2_sys_lt
    · exact wordShiftRight1Code_sysLtB M P.ioOutBase (P.postPrePC₁ R + 4) (by omega) (by omega) (by omega) (by omega)
    · tl2_sys_lt
    · exact copyWordsCode_sysLtB M 0 P.saveBase P.saveWords _ (by omega) (by omega) (by omega) (by omega)
    · tl2_sys_lt
    · exact writeConstWordsCode_sysLtB _ _ M (by simp [sysReg]) (by simp [sysReg]) _ _ (packBits_words_lt_M hwM _) (by change P.ioOutBase + P.wAns1 ≤ M; omega)
    · tl2_sys_lt
    · exact streamAppendCode_sysLtB M regPaused regALen regAOut regSrcB _ (by simp [regPaused, sysReg]) (by simp [regALen, sysReg]) (by simp [regAOut, sysReg]) (by simp [regSrcB, sysReg]) (by omega) (by omega)
    · tl2_sys_lt
    · exact bitSliceAppendCode_sysLtB M _ (by omega) (by omega)
    · tl2_sys_lt
  have hAll_GH1 : (segHPre1 P R r_A).all (InstrSysLtB M) = true := by tl2_sys_lt_u [segHPre1, packBoolBitCode]
  have hAll_GCDEx : ([ (.const regPaused 0 : RAMInstr (linkRegs R.r (r_A + 2))), .halt regOutPtr regOutLen ]).all (InstrSysLtB M) = true := by tl2_sys_lt
  have hAll_GB2 : (clampBootHeader P.w (P.caps₂ 0) (P.caps₂ 1) (P.caps₂ 2) (P.caps₂ 3) : RAMProgram (linkRegs R.r (r_A + 2))).all (InstrSysLtB M) = true := by tl2_sys_lt_u [clampBootHeader, Computational.Proofs.WordRAM.Link.NativePhaseReloc.clampCapCode]
  have hAll_GPostRes2 : (segPostRes2 P R p_A).all (InstrSysLtB M) = true := by
    have hOrdPR : P.postResPC₂ R + (53 + 3 * P.wAns2) = P.qHandlerPC₂ R ∧ P.qHandlerPC₂ R < P.advBasePC₂ R := by
      simp [Link2Params.qHandlerPC₂]; exact ⟨by omega, hOrd2.1⟩
    unfold segPostRes2; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by tl2_sys_lt,
      writeConstWordsCode_sysLtB _ _ M (by simp [sysReg]) (by simp [sysReg]) _ _ (packBits_words_lt_M hwM _) (by change P.ioOutBase + P.wAns2 ≤ M; omega)⟩,
      by tl2_sys_lt⟩,
      concatPackToACode_sysLtB M _ (by omega) (by omega)⟩,
      by tl2_sys_lt⟩
  have hAll_GQ2 : (segQPre2 P R r_A).all (InstrSysLtB M) = true := by
    have hOrdQ2 : P.qHandlerPC₂ R + 56 = P.postRelocPC₂ R ∧ P.postRelocPC₂ R ≤ P.finPrepPC₂ R ∧ P.finPrepPC₂ R < P.advBasePC₂ R := by
      simp [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂,
        Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂, Link2Params.postPostPC₂, Link2Params.postRelocPC₂]; omega
    unfold segQPre2; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by tl2_sys_lt,
      writeConstWordsCode_sysLtB _ _ M (by simp [sysReg]) (by simp [sysReg]) _ _ (by intro v hv; simp at hv; subst hv; split_ifs <;> omega) (by simp; omega)⟩,
      by tl2_sys_lt⟩,
      streamAppendCode_sysLtB M regAPtr regALen regOutPtr regSrcB _ (by simp [regAPtr, sysReg]) (by simp [regALen, sysReg]) (by simp [regOutPtr, sysReg]) (by simp [regSrcB, sysReg]) (by omega) (by omega)⟩,
      ramLoadAtBankCode_sysLtB M regAPtr regALen _ (by simp [regAPtr, sysReg]) (by simp [regALen, sysReg]) (by omega) (by omega)⟩
  have hAll_GPostPost2 : (segPostPost2 P R p_A).all (InstrSysLtB M) = true := by
    have hOrdPP : P.postPostPC₂ R + (54 + 3 * P.wAns2) = P.hHandlerPC₂ R ∧ P.hHandlerPC₂ R < P.advBasePC₂ R := by
      simp [Link2Params.hHandlerPC₂]; exact ⟨by omega, hOrd2.2.1⟩
    unfold segPostPost2; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by tl2_sys_lt,
      writeConstWordsCode_sysLtB _ _ M (by simp [sysReg]) (by simp [sysReg]) _ _ (packBits_words_lt_M hwM _) (by change P.ioOutBase + P.wAns2 ≤ M; omega)⟩,
      by tl2_sys_lt⟩,
      concatPackToACode_sysLtB M _ (by omega) (by omega)⟩,
      by tl2_sys_lt⟩
  have hAll_GHFin2 : (segHAndFinPrep2 P R r_A).all (InstrSysLtB M) = true := by
    have hOrdHF : P.finPrepPC₂ R + 52 = P.finRelocPC₂ R ∧ P.finRelocPC₂ R ≤ P.advBasePC₂ R := by
      simp [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂, Link2Params.finRelocPC₂]; omega
    unfold segHAndFinPrep2; dsimp only; simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨by tl2_sys_lt_u [packBoolBitCode],
      by tl2_sys_lt⟩,
      streamAppendCode_sysLtB M regOutPtr regOne regSrcB regOutLen _ (by simp [regOutPtr, sysReg]) (by simp only [regOne, sysReg]; decide) (by simp [regSrcB, sysReg]) (by simp [regOutLen, sysReg]) (by omega) (by omega)⟩,
      by tl2_sys_lt⟩,
      streamAppendCode_sysLtB M regOutPtr regStage regSrcB regOutLen _ (by simp [regOutPtr, sysReg]) (by simp [regStage, sysReg]) (by simp [regSrcB, sysReg]) (by simp [regOutLen, sysReg]) (by omega) (by omega)⟩
  have hAll_GFinEx : ([ (.halt regOutPtr regOutLen : RAMInstr (linkRegs R.r (r_A + 2))) ]).all (InstrSysLtB M) = true := by simp [sysReg, InstrSysLtB]
  have hGP1 := ramInstrBits_sum_le_of_glueAll hRr hM _ hAll_GP1
  have hGPre2 := ramInstrBits_sum_le_of_glueAll hRr hM _ hAll_GPre2
  have hGAb := ramInstrBits_sum_le_of_glueAll hRr hM _ hAll_GAb
  have hGB1 := ramInstrBits_sum_le_of_sysAll hM _ hAll_GB1
  have hGPostI1 := ramInstrBits_sum_le_of_sysAll hM _ hAll_GPostI1
  have hGQ1 := ramInstrBits_sum_le_of_sysAll hM _ hAll_GQ1
  have hGPostPre1 := ramInstrBits_sum_le_of_sysAll hM _ hAll_GPostPre1
  have hGH1 := ramInstrBits_sum_le_of_sysAll hM _ hAll_GH1
  have hGCDEx := ramInstrBits_sum_le_of_sysAll hM _ hAll_GCDEx
  have hGB2 := ramInstrBits_sum_le_of_sysAll hM _ hAll_GB2
  have hGPostRes2 := ramInstrBits_sum_le_of_sysAll hM _ hAll_GPostRes2
  have hGQ2 := ramInstrBits_sum_le_of_sysAll hM _ hAll_GQ2
  have hGPostPost2 := ramInstrBits_sum_le_of_sysAll hM _ hAll_GPostPost2
  have hGHFin2 := ramInstrBits_sum_le_of_sysAll hM _ hAll_GHFin2
  have hGFinEx := ramInstrBits_sum_le_of_sysAll hM _ hAll_GFinEx
  have hPostI1Len : (segPostInit1 P R r_A).length = 2 := rfl
  rw [hPostI1Len] at hGPostI1
  simp only [constBootHeader_length, segPreInit1_length, segQPre1_length, segPostPre1_length,
    segHPre1_length, clampBootHeader_length, segPre2_length, segPostRes2_length, segQPre2_length,
    segPostPost2_length, segHAndFinPrep2_length, List.length_cons, List.length_nil] at hGP1 hGPre2 hGAb hGB1 hGQ1 hGPostPre1 hGH1 hGCDEx hGB2 hGPostRes2 hGQ2 hGPostPost2 hGHFin2 hGFinEx
  have hGP1' : ((segPreInit1 P R r_A).map ramInstrBits).sum ≤ 704 * 30 + 3 * 30 * natFieldBits r_A := by
    have hL : (segPreInit1 P R r_A).length ≤ 30 := by rw [segPreInit1_length]; omega
    have hMul := Nat.mul_le_mul_left (704 + 3 * natFieldBits r_A) hL; rw [segPreInit1_length] at hMul; linarith
  have hGPre2' : ((segPre2 P R r_A).map ramInstrBits).sum ≤ 704 * 63 + 3 * 63 * natFieldBits r_A := by
    have hL : (segPre2 P R r_A).length ≤ 63 := by rw [segPre2_length]; omega
    have hMul := Nat.mul_le_mul_left (704 + 3 * natFieldBits r_A) hL; rw [segPre2_length] at hMul; linarith
  omega

/-- **`r_A`-unbounded combined `ramProgramBits` bound for `(linkProg1 P R p_A, linkProg2 P R p_A)`:**
`ramProgramBits p₁ + ramProgramBits p₂ + |dChBits| + |dOutBits| ≤ 1024 * D_A + 250 * R.descBits + 2 ^ 20`,
with **no** upper bound on `r_A` or `(linkProg1/2).length < 2 ^ P.w`. -/
theorem linkProg12_ramProgramBits_le (P : Link2Params) (R : TwoStageRAMTransducer)
    {r_A : ℕ} (p_A : RAMProgram r_A)
    (hw64 : 64 ≤ P.w) (hw192 : P.w ≤ 192)
    (hRr : R.r < 2 ^ 45)
    (hBS2 : 2 ≤ P.bankSize)
    (hMem : P.memTop < 2 ^ 192)
    (hNIO : P.nIO < 2 ^ 192)
    (hNAns : P.nAns + 1 < 2 ^ 192)
    (hQF1 : P.qFuel₁ < 2 ^ 192) (hQF2 : P.qFuel₂ < 2 ^ 192)
    (hDef : P.dChBits.length ≤ 64 ∧ P.dOutBits.length ≤ 64 ∧ P.dAnsBits.length ≤ 64)
    (hDesc40 : R.descBits ≤ 2 ^ 40)
    (hABits : ramProgramBits p_A < 2 ^ 192) :
    ramProgramBits (linkProg1 P R p_A) + ramProgramBits (linkProg2 P R p_A) +
      P.dChBits.length + P.dOutBits.length ≤
      1024 * ramProgramBits p_A + 250 * R.descBits + 2 ^ 20 := by
  let M : ℕ := 2 ^ 198
  have hM : M ≤ 2 ^ 198 := le_rfl
  have hPow192_M : (2 : ℕ) ^ 192 ≤ M := Nat.pow_le_pow_right (by decide) (by decide)
  have hw1 : 1 ≤ P.w := by omega
  have hwLtM : P.w < M := lt_of_le_of_lt hw192 (by decide)
  have hwM : 2 ^ P.w ≤ M := le_trans (Nat.pow_le_pow_right (by decide) hw192) hPow192_M
  have hMemM : P.memTop < M := lt_of_lt_of_le hMem hPow192_M
  have hNIOM : P.nIO < M := lt_of_lt_of_le hNIO hPow192_M
  have hNAnsM : P.nAns + 1 < M := lt_of_lt_of_le hNAns hPow192_M
  have hQF1M : P.qFuel₁ < M := lt_of_lt_of_le hQF1 hPow192_M
  have hQF2M : P.qFuel₂ < M := lt_of_lt_of_le hQF2 hPow192_M
  have hM100 : 100 ≤ M := by decide
  have hwFor2 : ∀ k ≤ 65, wordsFor P.w k ≤ 2 := fun k hk => by
    unfold wordsFor
    split_ifs with hw0
    · omega
    · exact Nat.div_le_of_le_mul (by omega)
  have hwCh : P.wCh ≤ 2 := by
    unfold Link2Params.wCh; rw [packBits_length hw1]; exact hwFor2 _ (by omega)
  have hwOut : P.wOut ≤ 2 := by
    unfold Link2Params.wOut; rw [packBits_length hw1]; exact hwFor2 _ (by omega)
  have hwAns1 : P.wAns1 ≤ 2 := by
    unfold Link2Params.wAns1; rw [packBits_length hw1]; simp only [List.length_cons]
    exact hwFor2 _ (by omega)
  have hwAns2 : P.wAns2 ≤ 2 := by
    unfold Link2Params.wAns2; rw [packBits_length hw1]; exact hwFor2 _ (by omega)
  have hRLen_six : ∀ {r' : ℕ} (q : RAMProgram r'), 6 * q.length ≤ (q.map ramInstrBits).sum := by
    intro r' q
    induction q with
    | nil => simp
    | cons hd tl ih =>
        have := ramInstrBits_ge_six hd
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hALenLt : p_A.length < 2 ^ 192 := by
    have := hRLen_six p_A; unfold ramProgramBits at hABits; omega
  have hRelL : ∀ mode (q : RAMProgram R.r), Link2Params.relocLen mode q ≤ 34 * q.length :=
    fun mode q => by
      have := relocProg_length_le (r_A := r_A + 2) P.w (2 ^ P.w - 1) mode q 0 0 0
      simpa [relocProg_length, Link2Params.relocLen] using this
  have hInitL := hRelL P.mode₁ R.initP
  have hPreL := hRelL P.mode₁ R.handlePreP
  have hCDL := hRelL P.mode₁ R.chDoneP
  have hResL := hRelL P.mode₂ R.resumeP
  have hPostL := hRelL P.mode₂ R.handlePostP
  have hFinL := hRelL P.mode₂ R.finishP
  have hDescUnf :
      (R.initP.map ramInstrBits).sum + (R.handlePreP.map ramInstrBits).sum +
      (R.chDoneP.map ramInstrBits).sum + (R.resumeP.map ramInstrBits).sum +
      (R.handlePostP.map ramInstrBits).sum + (R.finishP.map ramInstrBits).sum ≤ R.descBits := by
    unfold TwoStageRAMTransducer.descBits ramProgramBits; omega
  have hRLens : R.initP.length + R.handlePreP.length + R.chDoneP.length +
      R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ 2 ^ 40 := by
    have := hRLen_six R.initP; have := hRLen_six R.handlePreP; have := hRLen_six R.chDoneP
    have := hRLen_six R.resumeP; have := hRLen_six R.handlePostP; have := hRLen_six R.finishP
    omega
  have hAdv1_47 : P.advBasePC₁ R < 2 ^ 47 := by
    simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁,
      Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁, Link2Params.postPrePC₁,
      Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁, Link2Params.postInitPC₁,
      Link2Params.initRelocPC₁]; omega
  have hAdv2_47 : P.advBasePC₂ R < 2 ^ 47 := by
    simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂,
      Link2Params.finRelocPC₂, Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂,
      Link2Params.postPostPC₂, Link2Params.postRelocPC₂, Link2Params.qHandlerPC₂,
      Link2Params.postResPC₂, Link2Params.resRelocPC₂]; omega
  have hAdv1M : P.advBasePC₁ R < M := lt_trans hAdv1_47 (by decide)
  have hAdv2M : P.advBasePC₂ R < M := lt_trans hAdv2_47 (by decide)
  have hQSitesLe : ∀ (k : ℕ) (xs : RAMProgram r_A), (advQuerySitesAux k xs).length ≤ xs.length := by
    intro k xs; induction xs generalizing k with
    | nil => simp [advQuerySitesAux]
    | cons hd tl ih => have := ih (k + 1); cases hd <;> simp [advQuerySitesAux] <;> omega
  have hHSitesLe : ∀ (k : ℕ) (xs : RAMProgram r_A), (advHaltSitesAux k xs).length ≤ xs.length := by
    intro k xs; induction xs generalizing k with
    | nil => simp [advHaltSitesAux]
    | cons hd tl ih => have := ih (k + 1); cases hd <;> simp [advHaltSitesAux] <;> omega
  have hCA1_len := compileAdvUnit_length_le (embA2 (r_R := R.r)) regAPtr regALen regAOut regRetIdx
    regTmp1 regSrcB (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R) (P.abortPC₁ R) p_A
  have hCA2_len := compileAdvUnit_length_le (embA2 (r_R := R.r)) regAPtr regALen regAOut regRetIdx
    regTmp1 regSrcB (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R) (P.abortPC₂ R) p_A
  have hEnd1 : P.advBasePC₁ R + (compileAdvUnit (embA2 (r_R := R.r)) regAPtr regALen regAOut
      regRetIdx regTmp1 regSrcB (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R)
      (P.abortPC₁ R) p_A).length < M := by
    have := hQSitesLe 0 p_A; have := hHSitesLe 0 p_A
    change _ < 2 ^ 198; omega
  have hEnd2 : P.advBasePC₂ R + (compileAdvUnit (embA2 (r_R := R.r)) regAPtr regALen regAOut
      regRetIdx regTmp1 regSrcB (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R)
      (P.abortPC₂ R) p_A).length < M := by
    have := hQSitesLe 0 p_A; have := hHSitesLe 0 p_A
    change _ < 2 ^ 198; omega
  have hDisp1M : advDispBasePC (P.advBasePC₁ R) p_A < M := by
    have := hQSitesLe 0 p_A; have := hHSitesLe 0 p_A
    unfold advDispBasePC; change _ < 2 ^ 198; omega
  have hDisp2M : advDispBasePC (P.advBasePC₂ R) p_A < M := by
    have := hQSitesLe 0 p_A; have := hHSitesLe 0 p_A
    unfold advDispBasePC; change _ < 2 ^ 198; omega
  have hEmbB : ∀ j : Fin r_A, natFieldBits (embA2 (r_R := R.r) j).val ≤ 386 + natFieldBits j.val := by
    intro j
    have hVal : (embA2 (r_R := R.r) j).val = (22 + R.r) + j.val := by simp [embA2, fA]
    rw [hVal]; exact le_trans (natFieldBits_add_le_pow (k := 49) (by decide) (by omega)) (by omega)
  have hSys32 : (regAPtr : Fin (linkRegs R.r (r_A + 2))).val < 32 ∧
      (regALen : Fin (linkRegs R.r (r_A + 2))).val < 32 ∧
      (regAOut : Fin (linkRegs R.r (r_A + 2))).val < 32 ∧
      (regRetIdx : Fin (linkRegs R.r (r_A + 2))).val < 32 ∧
      (regTmp1 : Fin (linkRegs R.r (r_A + 2))).val < 32 ∧
      (regSrcB : Fin (linkRegs R.r (r_A + 2))).val < 32 := by
    simp [sysReg]
  have hOrd1 : P.qHandlerPC₁ R < P.advBasePC₁ R ∧ P.hHandlerPC₁ R < P.advBasePC₁ R ∧
      P.abortPC₁ R < P.advBasePC₁ R := by
    simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁,
      Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁, Link2Params.postPrePC₁,
      Link2Params.preRelocPC₁]; omega
  have hOrd2 : P.qHandlerPC₂ R < P.advBasePC₂ R ∧ P.hHandlerPC₂ R < P.advBasePC₂ R ∧
      P.abortPC₂ R < P.advBasePC₂ R := by
    simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂,
      Link2Params.finRelocPC₂, Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂,
      Link2Params.postPostPC₂, Link2Params.postRelocPC₂]; omega
  have hCA1 := compileAdvUnit_instrSum_le_gen (embA2 (r_R := R.r)) regAPtr regALen regAOut
    regRetIdx regTmp1 regSrcB (P.advBasePC₁ R) (P.qHandlerPC₁ R) (P.hHandlerPC₁ R)
    (P.abortPC₁ R) 198 p_A le_rfl hSys32 hEmbB (Nat.le_of_lt hEnd1)
    (lt_trans hOrd1.1 hAdv1M) (lt_trans hOrd1.2.1 hAdv1M) (lt_trans hOrd1.2.2 hAdv1M)
  have hCA2 := compileAdvUnit_instrSum_le_gen (embA2 (r_R := R.r)) regAPtr regALen regAOut
    regRetIdx regTmp1 regSrcB (P.advBasePC₂ R) (P.qHandlerPC₂ R) (P.hHandlerPC₂ R)
    (P.abortPC₂ R) 198 p_A le_rfl hSys32 hEmbB (Nat.le_of_lt hEnd2)
    (lt_trans hOrd2.1 hAdv2M) (lt_trans hOrd2.2.1 hAdv2M) (lt_trans hOrd2.2.2 hAdv2M)
  have hFB47 : ∀ t < 2 ^ 47, natFieldBits t ≤ 96 := fun t ht =>
    le_trans (natFieldBits_le_of_lt_pow (k := 47) ht) (by decide)
  have hRelB : ∀ mode (q : RAMProgram R.r) (bPC ePC aPC : ℕ),
      ePC < 2 ^ 47 → aPC < 2 ^ 47 → bPC + 34 * q.length < 2 ^ 47 →
      ((relocProg (r_A := r_A + 2) P.w (2 ^ P.w - 1) mode q bPC ePC aPC).map ramInstrBits).sum ≤
        250 * (q.map ramInstrBits).sum := fun mode q bPC ePC aPC he ha hEndQ =>
    (relocProg_ramInstrBits_le (r_A := r_A + 2) P.w (2 ^ P.w - 1) 96 mode q bPC ePC aPC
      (hFB47 _ he) (hFB47 _ ha) (fun t ht => hFB47 t (by omega))).2 hw192 le_rfl
  have hAdv1_46 : P.advBasePC₁ R < 2 ^ 46 := by
    simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁,
      Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁, Link2Params.postPrePC₁,
      Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁, Link2Params.postInitPC₁,
      Link2Params.initRelocPC₁]; omega
  have hAdv2_46 : P.advBasePC₂ R < 2 ^ 46 := by
    simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂,
      Link2Params.finRelocPC₂, Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂,
      Link2Params.postPostPC₂, Link2Params.postRelocPC₂, Link2Params.qHandlerPC₂,
      Link2Params.postResPC₂, Link2Params.resRelocPC₂]; omega
  have hPCs1 : P.postInitPC₁ R < 2 ^ 46 ∧ P.postPrePC₁ R < 2 ^ 46 ∧ P.chDoneExitPC₁ R < 2 ^ 46 ∧
      P.initRelocPC₁ < 2 ^ 46 ∧ P.preRelocPC₁ R < 2 ^ 46 ∧ P.chDoneRelocPC₁ R < 2 ^ 46 := by
    simp only [Link2Params.advBasePC₁, Link2Params.abortPC₁, Link2Params.chDoneExitPC₁,
      Link2Params.chDoneRelocPC₁, Link2Params.hHandlerPC₁, Link2Params.postPrePC₁,
      Link2Params.preRelocPC₁, Link2Params.qHandlerPC₁, Link2Params.postInitPC₁,
      Link2Params.initRelocPC₁] at hAdv1_46 ⊢; omega
  have hPCs2 : P.postResPC₂ R < 2 ^ 46 ∧ P.postPostPC₂ R < 2 ^ 46 ∧ P.finExitPC₂ R < 2 ^ 46 ∧
      P.resRelocPC₂ < 2 ^ 46 ∧ P.postRelocPC₂ R < 2 ^ 46 ∧ P.finRelocPC₂ R < 2 ^ 46 := by
    simp only [Link2Params.advBasePC₂, Link2Params.abortPC₂, Link2Params.finExitPC₂,
      Link2Params.finRelocPC₂, Link2Params.finPrepPC₂, Link2Params.hHandlerPC₂,
      Link2Params.postPostPC₂, Link2Params.postRelocPC₂, Link2Params.qHandlerPC₂,
      Link2Params.postResPC₂, Link2Params.resRelocPC₂] at hAdv2_46 ⊢; omega
  have hRel1 := hRelB P.mode₁ R.initP P.initRelocPC₁ (P.postInitPC₁ R) (P.abortPC₁ R) (by omega) (by omega) (by omega)
  have hRel2 := hRelB P.mode₁ R.handlePreP (P.preRelocPC₁ R) (P.postPrePC₁ R) (P.abortPC₁ R) (by omega) (by omega) (by omega)
  have hRel3 := hRelB P.mode₁ R.chDoneP (P.chDoneRelocPC₁ R) (P.chDoneExitPC₁ R) (P.abortPC₁ R) (by omega) (by omega) (by omega)
  have hRel4 := hRelB P.mode₂ R.resumeP P.resRelocPC₂ (P.postResPC₂ R) (P.abortPC₂ R) (by omega) (by omega) (by omega)
  have hRel5 := hRelB P.mode₂ R.handlePostP (P.postRelocPC₂ R) (P.postPostPC₂ R) (P.abortPC₂ R) (by omega) (by omega) (by omega)
  have hRel6 := hRelB P.mode₂ R.finishP (P.finRelocPC₂ R) (P.finExitPC₂ R) (P.abortPC₂ R) (by omega) (by omega) (by omega)
  have hGlue := linkProg12_glue_bits_le_gen P R p_A M hM hM100 hwM hwLtM hRr hBS2 hMemM hNIOM
    hNAnsM hQF1M hQF2M hDef hwCh hwOut hwAns1 hwAns2 hAdv1M hAdv2M hDisp1M hDisp2M hOrd1 hOrd2
  have hLinkRegsB : natFieldBits (linkRegs R.r (r_A + 2)) ≤ 98 + natFieldBits r_A := by
    rw [show linkRegs R.r (r_A + 2) = (24 + R.r) + r_A by simp [linkRegs]; omega]
    exact le_trans (natFieldBits_add_le_pow (k := 49) (by decide) (by omega)) (by omega)
  have hFB_len1 : natFieldBits (linkProg1 P R p_A).length ≤ 398 := by
    rw [(linkProg1_segments P R p_A).2.2.2.2.2.2.2.2.2.2.2.2]; exact natFieldBits_le_398 le_rfl hEnd1
  have hFB_len2 : natFieldBits (linkProg2 P R p_A).length ≤ 398 := by
    rw [(linkProg2_segments P R p_A).2.2.2.2.2.2.2.2.2.2.2.2]; exact natFieldBits_le_398 le_rfl hEnd2
  unfold ramProgramBits
  generalize (linkProg1 P R p_A).length = L1 at hFB_len1 ⊢
  generalize (linkProg2 P R p_A).length = L2 at hFB_len2 ⊢
  conv_lhs => unfold linkProg1 linkProg2
  simp only [List.map_append, List.sum_append]
  omega

end PhaseRelocGadgetsAndBridges

end Computational.Proofs.WordRAM.Link.TransducerLink2
